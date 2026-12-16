package polynomial

import (
	"fmt"
	"math/big"

	"ferratica/ast"
	"ferratica/parser"
)

// Phase 2/3 of the general √-quadratic integrator (Bronstein Ch. 5): SYMBOLIC
// coefficients + a trig→algebraic substitution bridge. This lands the reported
// ∫ √(A²+B²·sin²x)/sin(x) dx (and the √(P+Q·sin²x)/sin x and cos analogues), where
// the radicand coefficients are symbolic constants/parameters.
//
// The bridge t=cos x (for integrands odd in sin) / t=sin x (odd in cos) turns
// √(P+Q·sin²x)/sin x into ±∫ √((P+Q)−Q·t²)/(1−t²) dt — an algebraic R(t,√Q) integral
// with a FIXED rational denominator (1−t², poles ±1) but SYMBOLIC radicand
// coefficients. The decomposition then runs as usual: reduce Q/(1−t²) = E + Nrem/(1−t²)
// (E, Nrem closed-form for this fixed D), integrate E/√Q via the base integral, and the
// proper part by partial fraction over the ±1 poles. Only the per-pole/base primitives
// need to accept symbolic a,b,c — they are the general C2/C3 with expression-string
// coefficients. The result is verified numerically over random parameter values.

// sqrtQuadInverseSqrtIntegralSym is C2 with symbolic coefficients, ASSUMING a<0
// (bounded radicand — the bridge always yields a=−Q<0):
//
//	∫1/√(a t²+b t+c) dt = (1/√(−a))·arcsin((−2a t − b)/√(b²−4ac)).
func sqrtQuadInverseSqrtIntegralSym(aE, bE, cE, v string) string {
	Q := fmt.Sprintf("((%s)*%s^2 + (%s)*%s + (%s))", aE, v, bE, v, cE)
	negA := fmt.Sprintf("(-1*(%s))", aE)
	disc := fmt.Sprintf("((%s)^2 - 4*(%s)*(%s))", bE, aE, cE)
	num := fmt.Sprintf("((-2*(%s))*%s - (%s))", aE, v, bE)
	_ = Q
	return fmt.Sprintf("(1/sqrt(%s))*arcsin((%s)/sqrt(%s))", negA, num, disc)
}

// sqrtQuadSimplePoleIntegralSym is C3 with symbolic a,b,c and a RATIONAL pole p,
// ASSUMING Q(p)>0 (the bridge poles ±1 give Q(±1)=A²>0):
//
//	∫1/((t−p)√Q) dt = −(1/√Qp)·log((2Qp + β(t−p) + 2√Qp·√Q)/(t−p)),
//	Qp = a p²+b p+c, β = 2a p+b.
func sqrtQuadSimplePoleIntegralSym(aE, bE, cE string, p *big.Rat, v string) string {
	pStr := ratLit(p)
	p2 := ratLit(new(big.Rat).Mul(p, p))
	twoP := ratLit(new(big.Rat).Mul(big.NewRat(2, 1), p))
	Qp := fmt.Sprintf("((%s)*(%s) + (%s)*(%s) + (%s))", aE, p2, bE, pStr, cE)
	beta := fmt.Sprintf("((%s)*(%s) + (%s))", twoP, aE, bE)
	Q := fmt.Sprintf("((%s)*%s^2 + (%s)*%s + (%s))", aE, v, bE, v, cE)
	xm := fmt.Sprintf("(%s - (%s))", v, pStr)
	return fmt.Sprintf("(-1/sqrt(%s))*log(((2*(%s)) + (%s)*%s + 2*sqrt(%s)*sqrt(%s))/%s)",
		Qp, Qp, beta, xm, Qp, Q, xm)
}

// integrateSqrtQuadOverOneMinusTSquaredSym integrates ∫ √(a t²+b t+c)/(1−t²) dt for
// symbolic a,b,c (a<0, Q(±1)>0), the algebraic form the trig bridge produces. With
// D=1−t² (poles ±1, D′=−2t): E = −a, Nrem = b t + (c+a), so
//
//	∫ = E·∫1/√Q + Σ_{p=±1} (Nrem(p)/D′(p))·∫1/((t−p)√Q).
func integrateSqrtQuadOverOneMinusTSquaredSym(aE, bE, cE, v string) string {
	C2 := sqrtQuadInverseSqrtIntegralSym(aE, bE, cE, v)
	// E = −a
	Efac := fmt.Sprintf("(-1*(%s))", aE)
	terms := fmt.Sprintf("(%s)*(%s)", Efac, C2)
	// Poles p=±1, D′(p) = −2p ⇒ D′(1)=−2, D′(−1)=2. Nrem(p)=b·p+(c+a).
	for _, pole := range []struct {
		p  *big.Rat
		dp *big.Rat
	}{
		{big.NewRat(1, 1), big.NewRat(-2, 1)},
		{big.NewRat(-1, 1), big.NewRat(2, 1)},
	} {
		nremP := fmt.Sprintf("((%s)*(%s) + ((%s)+(%s)))", bE, ratLit(pole.p), cE, aE)
		residue := fmt.Sprintf("((%s)/(%s))", nremP, ratLit(pole.dp))
		C3 := sqrtQuadSimplePoleIntegralSym(aE, bE, cE, pole.p, v)
		terms += fmt.Sprintf(" + (%s)*(%s)", residue, C3)
	}
	return terms
}

// tryIntegrateSqrtQuadraticInSinCos integrates ∫ √(P + Q·sin(x)²)/sin(x) dx and the
// cos analogue ∫ √(P + Q·cos(x)²)/cos(x) dx, with P,Q symbolic constants, via the
// t=cos x / t=sin x bridge into integrateSqrtQuadOverOneMinusTSquaredSym. Self-verifying.
func tryIntegrateSqrtQuadraticInSinCos(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		return "", false
	}
	// Denominator must be sin(variable) or cos(variable).
	denCall, ok := div.Right.(*ast.CallExpr)
	if !ok || denCall.Callee == nil || len(denCall.Args) != 1 {
		return "", false
	}
	trigName := denCall.Callee.Name
	if trigName != "sin" && trigName != "cos" {
		return "", false
	}
	if !isExactVarSymbol(denCall.Args[0], variable) {
		return "", false
	}
	// Numerator must be sqrt(RAD).
	rad, ok := sqrtCallArg(div.Left)
	if !ok || rad == nil {
		return "", false
	}
	// Extract P,Q from RAD = P + Q·trig(x)² structurally: split into additive terms,
	// route x-free terms to P, and terms of the form C·trig(x)² to Q (with C x-free).
	// This yields clean coefficients (e.g. A², B²) — important because the OUTER
	// IntegrateExpr verification runs SimplifyString on the result, which blows up on a
	// bloated answer. foldConstantExpr is a field-free constant fold (no hang). Any term
	// that is not x-free and not C·trig² (e.g. trig¹ or trig⁴) ⇒ decline.
	trigStr := formatExpr(denCall)
	trig2Str := formatExpr(&ast.BinaryExpr{Op: ast.BinaryPow, Left: denCall, Right: ast.NewNumberLiteral(big.NewRat(2, 1))})
	var pParts, qParts []string
	for _, term := range collectAddTerms(rad) {
		if !astMentionsSymbol(term, variable) {
			pParts = append(pParts, "("+formatExpr(term)+")")
			continue
		}
		// term must be C·trig² with C x-free: replacing trig² by 1 leaves C x-free, and
		// replacing trig by 0 annihilates the term.
		cand := foldConstantExpr(formatExpr(replaceSubtreeByString(term, trig2Str, ast.NewNumberLiteral(big.NewRat(1, 1)))))
		zero := foldConstantExpr(formatExpr(replaceSubtreeByString(term, trigStr, ast.NewNumberLiteral(big.NewRat(0, 1)))))
		if exprStringMentionsVar(cand, variable) || zero != "0" {
			return "", false
		}
		qParts = append(qParts, "("+cand+")")
	}
	if len(qParts) == 0 {
		return "", false // no trig² term ⇒ not this family
	}
	pExpr := joinTermsPlus(pParts)
	qExpr := joinTermsPlus(qParts)

	// Bridge to t. Both sin (t=cos x) and cos (t=sin x) give D=1−t²; a=−Q, b=0, c=P+Q.
	// sin: ∫ = −∫√Q/(1−t²)dt with t=cos x. cos: ∫ = +∫…dt with t=sin x.
	tVar := freshVariableName("tSinCos", expr)
	aE := fmt.Sprintf("(-1*(%s))", qExpr)
	bE := "0"
	cE := fmt.Sprintf("((%s) + (%s))", pExpr, qExpr)
	antiT := integrateSqrtQuadOverOneMinusTSquaredSym(aE, bE, cE, tVar)

	outerSign := "(-1)"
	backArg := "cos(" + variable + ")"
	if trigName == "cos" {
		outerSign = "(1)"
		backArg = "sin(" + variable + ")"
	}
	antiTAST, errs := parser.Parse(antiT)
	if len(errs) > 0 || antiTAST == nil {
		return "", false
	}
	backAST, errs := parser.Parse(backArg)
	if len(errs) > 0 || backAST == nil {
		return "", false
	}
	antiX := substituteSymbolAST(antiTAST, tVar, backAST)
	result := fmt.Sprintf("%s*(%s)", outerSign, formatExpr(antiX))

	integrandStr := formatExpr(expr)
	params := extractSymbolicParams(expr, variable)
	if !verifyAntiderivativeNumeric(integrandStr, result, variable, params) {
		return "", false
	}
	// Note: a full SimplifyString pass is deliberately NOT applied — it triggers the
	// Weierstrass tan(x/2) rewrite, which blows the answer up rather than tidying it.
	// The result stays in cos/sin form (close to the canonical closed form). The
	// per-coefficient P,Q simplification above keeps the building blocks (A², B²) clean.
	return result, true
}

// foldConstantExpr applies a lightweight, purely-local constant fold to an
// expression string (numeric arithmetic + the 0/1 identities) WITHOUT building a
// differential field — unlike SimplifyString, which can blow up/hang here. It tidies
// the substitution artifacts (0², 1²) in the extracted P,Q coefficients.
func foldConstantExpr(s string) string {
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		return s
	}
	return formatExpr(foldAST(e))
}

func foldAST(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		L, R := foldAST(n.Left), foldAST(n.Right)
		lv, lok := evalNumericRationalConstant(L)
		rv, rok := evalNumericRationalConstant(R)
		if lok && rok && lv != nil && rv != nil {
			if v, ok := foldRatBinary(n.Op, lv, rv); ok {
				return ast.NewNumberLiteral(v)
			}
		}
		switch n.Op {
		case ast.BinaryMul:
			if isRatVal(L, 0) || isRatVal(R, 0) {
				return ast.NewNumberLiteral(big.NewRat(0, 1))
			}
			if isRatVal(L, 1) {
				return R
			}
			if isRatVal(R, 1) {
				return L
			}
		case ast.BinaryAdd:
			if isRatVal(L, 0) {
				return R
			}
			if isRatVal(R, 0) {
				return L
			}
		case ast.BinarySub:
			if isRatVal(R, 0) {
				return L
			}
		case ast.BinaryDiv:
			if isRatVal(R, 1) {
				return L
			}
			if isRatVal(L, 0) {
				return ast.NewNumberLiteral(big.NewRat(0, 1))
			}
		case ast.BinaryPow:
			if isRatVal(R, 1) {
				return L
			}
			if isRatVal(R, 0) || isRatVal(L, 1) {
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			}
			if isRatVal(L, 0) {
				return ast.NewNumberLiteral(big.NewRat(0, 1))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: L, Right: R}
	case *ast.UnaryExpr:
		X := foldAST(n.Expr)
		if v, ok := evalNumericRationalConstant(X); ok && v != nil {
			switch n.Op {
			case ast.UnaryMinus:
				return ast.NewNumberLiteral(new(big.Rat).Neg(v))
			case ast.UnaryPlus:
				return X
			}
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: X}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = foldAST(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return e
	}
}

func isRatVal(e ast.Expr, n int64) bool {
	v, ok := evalNumericRationalConstant(e)
	return ok && v != nil && v.Cmp(big.NewRat(n, 1)) == 0
}

func foldRatBinary(op ast.BinaryOp, a, b *big.Rat) (*big.Rat, bool) {
	switch op {
	case ast.BinaryAdd:
		return new(big.Rat).Add(a, b), true
	case ast.BinarySub:
		return new(big.Rat).Sub(a, b), true
	case ast.BinaryMul:
		return new(big.Rat).Mul(a, b), true
	case ast.BinaryDiv:
		if b.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Quo(a, b), true
	case ast.BinaryPow:
		if b.IsInt() {
			exp := b.Num().Int64()
			if exp >= 0 && exp <= 16 {
				r := big.NewRat(1, 1)
				for i := int64(0); i < exp; i++ {
					r.Mul(r, a)
				}
				return r, true
			}
		}
	}
	return nil, false
}

// joinTermsPlus sums term strings (already parenthesized), or "0" if none.
func joinTermsPlus(parts []string) string {
	if len(parts) == 0 {
		return "0"
	}
	out := parts[0]
	for _, p := range parts[1:] {
		out += " + " + p
	}
	return out
}

// --- small AST helpers ---

func isExactVarSymbol(e ast.Expr, variable string) bool {
	s, ok := e.(*ast.Symbol)
	return ok && s != nil && s.Name == variable
}

func sqrtCallArg(e ast.Expr) (ast.Expr, bool) {
	c, ok := e.(*ast.CallExpr)
	if ok && c.Callee != nil && c.Callee.Name == "sqrt" && len(c.Args) == 1 {
		return c.Args[0], true
	}
	// (RAD)^(1/2) spelling
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
		if r, ok := evalNumericRationalConstant(b.Right); ok && r != nil && r.Cmp(big.NewRat(1, 2)) == 0 {
			return b.Left, true
		}
	}
	return nil, false
}

// replaceSubtreeByString returns a copy of e with every subtree whose formatted form
// equals targetStr replaced by replacement.
func replaceSubtreeByString(e ast.Expr, targetStr string, replacement ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	if formatExpr(e) == targetStr {
		return replacement
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op,
			Left:  replaceSubtreeByString(n.Left, targetStr, replacement),
			Right: replaceSubtreeByString(n.Right, targetStr, replacement)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: replaceSubtreeByString(n.Expr, targetStr, replacement)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = replaceSubtreeByString(a, targetStr, replacement)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return e
	}
}

// exprStringMentionsVar reports whether the parsed form of s contains the variable.
func exprStringMentionsVar(s, variable string) bool {
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		return true // be conservative
	}
	return astMentionsSymbol(parsed, variable)
}

func astMentionsSymbol(e ast.Expr, name string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n != nil && n.Name == name
	case *ast.BinaryExpr:
		return astMentionsSymbol(n.Left, name) || astMentionsSymbol(n.Right, name)
	case *ast.UnaryExpr:
		return astMentionsSymbol(n.Expr, name)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if astMentionsSymbol(a, name) {
				return true
			}
		}
	}
	return false
}
