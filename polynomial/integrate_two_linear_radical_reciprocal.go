package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateTwoLinearRadicalReciprocal integrates
//
//	∫ F(x, √(c·x+a), √(c·x+b)) dx
//
// — any integrand whose only radicals are two distinct square roots of linear functions of x
// with the SAME leading coefficient c — by the reciprocal (Abel/Euler) substitution
//
//	t = √(c·x+b) − √(c·x+a).
//
// Since (√(c·x+b)−√(c·x+a))(√(c·x+b)+√(c·x+a)) = b−a, we have √(c·x+b)+√(c·x+a) = (b−a)/t, so
//
//	√(c·x+a) = ((b−a)/t − t)/2,   √(c·x+b) = ((b−a)/t + t)/2,
//	c·x+a    = (((b−a)/t − t)/2)²  ⇒  x rational in t,   dx = (dx/dt) dt.
//
// Both radicals and x rationalize simultaneously, so the transformed integrand is a function of
// t alone, integrated by the ordinary pipeline and back-substituted. The canonical case is
// ∫arcsin(√(1+x)−√x)dx → ∫arcsin(t)·(t⁴−1)/(2t³)dt. Self-verifying numerically; declines on any
// mismatch, so it can never return a wrong closed form.
func tryIntegrateTwoLinearRadicalReciprocal(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	// Scope to the genuine gap: an inverse-trig/log of the radicals (e.g. arcsin(√(1+x)−√x)).
	// Purely rational R(x,√r1,√r2) — e.g. 1/(√x−√(x−1)) — is already rationalized cleanly by the
	// existing reciprocal-sqrt-binomial handlers, which produce nicer output; don't preempt them.
	if !exprContainsCallIn(expr, inverseTrigLogFuncNames) {
		return "", false
	}

	// Collect the distinct sqrt radicands; require exactly two.
	rads := map[string]ast.Expr{}
	collectSqrtRadicands(expr, rads)
	if len(rads) != 2 {
		return "", false
	}

	type lin struct {
		c, d *big.Rat
		str  string
	}
	var lins []lin
	for s, rad := range rads {
		coeffs, ok := polyExprToCoeffs(rad, variable)
		if !ok || len(coeffs) != 2 || coeffs[1] == nil || coeffs[1].Sign() == 0 {
			return "", false // not c·x + d with c ≠ 0
		}
		d := coeffs[0]
		if d == nil {
			d = new(big.Rat)
		}
		lins = append(lins, lin{c: coeffs[1], d: new(big.Rat).Set(d), str: s})
	}
	if lins[0].c.Cmp(lins[1].c) != 0 || lins[0].d.Cmp(lins[1].d) == 0 {
		return "", false // need the same leading coefficient and distinct constants
	}
	// Order deterministically so b−a > 0 (independent of map iteration order): r1 has the
	// smaller constant term, r2 the larger; t = √r2 − √r1.
	r1, r2 := lins[0], lins[1]
	if r1.d.Cmp(r2.d) > 0 {
		r1, r2 = r2, r1
	}
	cRat := r1.c
	bMinusA := new(big.Rat).Sub(r2.d, r1.d)
	if bMinusA.Sign() == 0 {
		return "", false
	}

	bma := ratLit(bMinusA)
	// √r1 = ((b−a)/t − t)/2 ; √r2 = ((b−a)/t + t)/2 ; x = ((((b−a)/t − t)/2)² − a)/c.
	sqrt1Str := "(((" + bma + ")/t - t)/2)"
	sqrt2Str := "(((" + bma + ")/t + t)/2)"
	xStr := "((((" + bma + ")/t - t)/2)^2 - (" + ratLit(r1.d) + "))/(" + ratLit(cRat) + ")"

	dxdt, derr := DifferentiateString(xStr, "t")
	if derr != nil || strings.TrimSpace(dxdt) == "" {
		return "", false
	}

	sqrt1AST, e1 := parser.Parse(sqrt1Str)
	sqrt2AST, e2 := parser.Parse(sqrt2Str)
	xAST, e3 := parser.Parse(xStr)
	dxdtAST, e4 := parser.Parse(dxdt)
	if len(e1) > 0 || len(e2) > 0 || len(e3) > 0 || len(e4) > 0 ||
		sqrt1AST == nil || sqrt2AST == nil || xAST == nil || dxdtAST == nil {
		return "", false
	}

	substituted := substituteSqrtsAndVar(expr, variable, r1.str, r2.str, sqrt1AST, sqrt2AST, xAST)
	if substituted == nil {
		return "", false
	}
	tIntegrand := strings.TrimSpace(formatExpr(ast.NewMul(substituted, dxdtAST)))
	if tIntegrand == "" {
		return "", false
	}
	// Simplify so the substituted radical combinations collapse (e.g. the arcsin argument
	// −√r1+√r2 → t); without this the integrand stays an unreduced rational-in-t inside the
	// transcendental call and the downstream field build is huge.
	if simplified, serr := SimplifyString(tIntegrand, "t"); serr == nil && strings.TrimSpace(simplified) != "" {
		tIntegrand = strings.TrimSpace(simplified)
	}

	// Integrate the t-integrand through BOUNDED routes only: the inverse-trig·rational
	// by-parts handler, or — for a purely rational t-integrand — the (terminating) rational
	// integrator. This avoids handing an inverse-trig·complex-rational form to the heavy field
	// core, which can be very slow; declining there is safe (the original stays unevaluated).
	tIntegrandAST, terrs := parser.Parse(tIntegrand)
	if len(terrs) > 0 || tIntegrandAST == nil {
		return "", false
	}
	// Complexity guard: a high-degree multiplier (e.g. ∫x²·arcsin(√(1+x)−√x)dx) yields a
	// high-degree rational t-integrand whose by-parts remainder integration is expensive.
	// Cap the degree so such cases decline cleanly rather than stalling the pipeline.
	if maxAbsPowerOfSymbol(tIntegrandAST, "t") > 6 {
		return "", false
	}
	var tAnti string
	if r, ok := tryIntegrateInverseTrigTimesRationalIBP(tIntegrandAST, "t"); ok {
		tAnti = r
	} else if isRationalFunctionOfVar(tIntegrandAST, "t") {
		r, rerr := integrateStringSentinel(tIntegrand, "t")
		if rerr != nil || r == "" || r == "Non-elementary integral" {
			return "", false
		}
		tAnti = r
	} else {
		return "", false
	}

	// Back-substitute t → √r2 − √r1.
	tAntiAST, errs := parser.Parse(tAnti)
	tBackAST, e5 := parser.Parse("(sqrt(" + r2.str + ") - sqrt(" + r1.str + "))")
	if len(errs) > 0 || tAntiAST == nil || len(e5) > 0 || tBackAST == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(substituteSymbolAST(tAntiAST, "t", tBackAST)))
	if out == "" {
		return "", false
	}

	if verifyAntiderivativeNumeric(strings.TrimSpace(formatExpr(expr)), out, variable, nil) {
		return out, true
	}
	return "", false
}

// exprContainsCallIn reports whether e contains a function call whose (lower-cased) name is in
// names.
func exprContainsCallIn(e ast.Expr, names map[string]bool) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && names[strings.ToLower(n.Callee.Name)] {
			return true
		}
		for _, a := range n.Args {
			if exprContainsCallIn(a, names) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return exprContainsCallIn(n.Expr, names)
	case *ast.BinaryExpr:
		return exprContainsCallIn(n.Left, names) || exprContainsCallIn(n.Right, names)
	}
	return false
}

// maxAbsPowerOfSymbol returns the largest integer exponent k appearing in any name^k
// subexpression of e (a bare occurrence of name counts as 1), used as a cheap complexity
// proxy for the substituted t-integrand.
func maxAbsPowerOfSymbol(e ast.Expr, name string) int {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == name {
			return 1
		}
		return 0
	case *ast.UnaryExpr:
		return maxAbsPowerOfSymbol(n.Expr, name)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if base, ok := n.Left.(*ast.Symbol); ok && base.Name == name {
				if c, okC := extractNumericConstant(n.Right); okC && c.IsInt() && c.Num().IsInt64() {
					k := c.Num().Int64()
					if k < 0 {
						k = -k
					}
					return int(k)
				}
			}
		}
		l := maxAbsPowerOfSymbol(n.Left, name)
		r := maxAbsPowerOfSymbol(n.Right, name)
		if l > r {
			return l
		}
		return r
	case *ast.CallExpr:
		m := 0
		for _, a := range n.Args {
			if v := maxAbsPowerOfSymbol(a, name); v > m {
				m = v
			}
		}
		return m
	}
	return 0
}

// collectSqrtRadicands records each distinct sqrt(...) radicand of e, keyed by its formatted
// string, into rads.
func collectSqrtRadicands(e ast.Expr, rads map[string]ast.Expr) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
			rads[strings.TrimSpace(formatExpr(n.Args[0]))] = n.Args[0]
		}
		for _, a := range n.Args {
			collectSqrtRadicands(a, rads)
		}
	case *ast.UnaryExpr:
		collectSqrtRadicands(n.Expr, rads)
	case *ast.BinaryExpr:
		collectSqrtRadicands(n.Left, rads)
		collectSqrtRadicands(n.Right, rads)
	}
}

// substituteSqrtsAndVar replaces √(r1)→sqrt1, √(r2)→sqrt2 (matched by formatted radicand) and
// every bare occurrence of variable→xRepl, returning a new AST in the substitution variable t.
// The sqrt replacements are NOT recursed into, so the variable inside a matched radicand is not
// further rewritten.
func substituteSqrtsAndVar(e ast.Expr, variable, r1Str, r2Str string, sqrt1, sqrt2, xRepl ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
			arg := strings.TrimSpace(formatExpr(n.Args[0]))
			if arg == r1Str {
				return cloneExprAST(sqrt1)
			}
			if arg == r2Str {
				return cloneExprAST(sqrt2)
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = substituteSqrtsAndVar(a, variable, r1Str, r2Str, sqrt1, sqrt2, xRepl)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: substituteSqrtsAndVar(n.Expr, variable, r1Str, r2Str, sqrt1, sqrt2, xRepl)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    n.Op,
			Left:  substituteSqrtsAndVar(n.Left, variable, r1Str, r2Str, sqrt1, sqrt2, xRepl),
			Right: substituteSqrtsAndVar(n.Right, variable, r1Str, r2Str, sqrt1, sqrt2, xRepl),
		}
	case *ast.Symbol:
		if n.Name == variable {
			return cloneExprAST(xRepl)
		}
		return n
	}
	return e
}
