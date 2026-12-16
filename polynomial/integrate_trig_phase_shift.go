package polynomial

// Trigonometric integrands in which the arithmetic of a phase-shifted sine hides inside a sum
// p cos(A) + q sin(A), e.g. sqrt(a + (c cos u + b sin u)^2) (RUBI 4.x, round 3 class I3). Post-failure route.
//
// MATHEMATICS. p cos A + q sin A = R sin(A + phi0) with R^2 = p^2 + q^2 and e^(i phi0) = (q + i p)/R, i.e.
// phi0 = 2 atan(t), t = p/(R + q). Indeed sin(2 atan t) = 2t/(1 + t^2) = 2 p (R + q)/((R + q)^2 + p^2)
// = p/R and cos(2 atan t) = (1 - t^2)/(1 + t^2) = q/R, using (R + q)^2 + p^2 = 2 R (R + q). The identity is
// algebraic in the chosen root R and holds for EVERY complex p, q with R + q != 0 (no atan2). R and phi0 are therefore LOCALLY
// CONSTANT symbols: the integrand is rewritten with the free symbols R, phi0 in place of the sum, handed to
// the one-radical reducer (integrate_trig_elliptic*.go, NIST 19.2.4, 19.2.5, 19.2.7: for the radicand
// a + R^2 sin(v)^2 its E2 mode, v = A + phi0), and R, phi0 are substituted back in its answer. The answer
// is accepted only by verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand. A decline is
// "not handled", never a verdict. The route is a post-failure fallback and declines in nested requests.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type phaseShiftMatch struct {
	p, q ast.Expr // p cos(arg) + q sin(arg)
	arg  ast.Expr
}

// phaseShiftTerm reads c * cos(arg) or c * sin(arg) (c free of the variable, possibly negated).
func phaseShiftTerm(e ast.Expr, variable string) (coef ast.Expr, name string, arg ast.Expr, ok bool) {
	neg := false
	if u, isU := e.(*ast.UnaryExpr); isU && u.Op == ast.UnaryMinus {
		e, neg = u.Expr, true
	}
	var coefExpr ast.Expr = sfbpOne()
	var call *ast.CallExpr
	switch n := e.(type) {
	case *ast.CallExpr:
		call = n
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryMul {
			return nil, "", nil, false
		}
		if c, isC := n.Right.(*ast.CallExpr); isC && !containsVariable(n.Left, variable) {
			call, coefExpr = c, n.Left
		} else if c, isC := n.Left.(*ast.CallExpr); isC && !containsVariable(n.Right, variable) {
			call, coefExpr = c, n.Right
		}
	}
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, "", nil, false
	}
	name = strings.ToLower(call.Callee.Name)
	if name != "sin" && name != "cos" {
		return nil, "", nil, false
	}
	if neg {
		coefExpr = ast.NewMul(ast.NewInteger(big.NewInt(-1)), coefExpr)
	}
	return coefExpr, name, call.Args[0], true
}

// phaseShiftFlatSum reads a sum (any association of + and -) as terms free of the variable plus exactly one
// c*cos(A) and one d*sin(A) with the same A (RUBI 4.7.6 a+b*cos(u)+c*sin(u)); ok=false otherwise.
func phaseShiftFlatSum(e ast.Expr, variable string) (m phaseShiftMatch, rest []ast.Expr, ok bool) {
	b, isB := e.(*ast.BinaryExpr)
	if !isB || (b.Op != ast.BinaryAdd && b.Op != ast.BinarySub) {
		return phaseShiftMatch{}, nil, false
	}
	var terms []ast.Expr
	var flatten func(x ast.Expr, neg bool)
	flatten = func(x ast.Expr, neg bool) {
		if bb, ok := x.(*ast.BinaryExpr); ok && (bb.Op == ast.BinaryAdd || bb.Op == ast.BinarySub) {
			flatten(bb.Left, neg)
			flatten(bb.Right, neg != (bb.Op == ast.BinarySub))
			return
		}
		if neg {
			x = negateExprAST(cloneExprAST(x))
		}
		terms = append(terms, x)
	}
	flatten(e, false)
	var p, q, arg ast.Expr
	for _, t := range terms {
		if !containsVariable(t, variable) {
			rest = append(rest, t)
			continue
		}
		c, name, a, okT := phaseShiftTerm(t, variable)
		if !okT || (arg != nil && sfbpKey(arg) != sfbpKey(a)) {
			return phaseShiftMatch{}, nil, false
		}
		arg = a
		if name == "cos" {
			if p != nil {
				return phaseShiftMatch{}, nil, false
			}
			p = c
		} else {
			if q != nil {
				return phaseShiftMatch{}, nil, false
			}
			q = c
		}
	}
	if p == nil || q == nil {
		return phaseShiftMatch{}, nil, false
	}
	return phaseShiftMatch{p: p, q: q, arg: arg}, rest, true
}

// phaseShiftRewrite replaces every sum p cos A + q sin A (beside terms free of the variable) by R sin(A + phi0):
// one shared (p, q, A), or a pair (p', q') = k (p, q) proportional to it, written k R sin(A + phi0) with
// k = (p' p + q' q)/(p^2 + q^2) (exact when p' q - q' p = 0, decided by the exact zero test).
func phaseShiftRewrite(e ast.Expr, variable, rName, phName string, found *[]phaseShiftMatch) (ast.Expr, bool) {
	if m, rest, ok := phaseShiftFlatSum(e, variable); ok && containsVariable(m.arg, variable) {
		var scale ast.Expr
		if len(*found) > 0 {
			f := (*found)[0]
			if sfbpKey(f.arg) != sfbpKey(m.arg) {
				return nil, false
			}
			if sfbpKey(f.p) != sfbpKey(m.p) || sfbpKey(f.q) != sfbpKey(m.q) {
				cross := ast.NewSub(ast.NewMul(cloneExprAST(m.p), cloneExprAST(f.q)), ast.NewMul(cloneExprAST(m.q), cloneExprAST(f.p)))
				if !radicalStringIsZero(strings.TrimSpace(formatExpr(cross))) {
					return nil, false
				}
				two := func() ast.Expr { return ast.NewInteger(big.NewInt(2)) }
				scale = ast.NewDiv(
					ast.NewAdd(ast.NewMul(cloneExprAST(m.p), cloneExprAST(f.p)), ast.NewMul(cloneExprAST(m.q), cloneExprAST(f.q))),
					ast.NewAdd(ast.NewPower(cloneExprAST(f.p), two()), ast.NewPower(cloneExprAST(f.q), two())))
			}
		} else {
			*found = append(*found, m)
		}
		shifted := ast.NewAdd(cloneExprAST(m.arg), ast.NewVar(phName))
		out := ast.Expr(ast.NewMul(ast.NewVar(rName), ast.NewCall("sin", shifted)))
		if scale != nil {
			out = ast.NewMul(scale, out)
		}
		for _, r := range rest {
			out = ast.NewAdd(cloneExprAST(r), out)
		}
		return out, true
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, okL := phaseShiftRewrite(n.Left, variable, rName, phName, found)
		r, okR := phaseShiftRewrite(n.Right, variable, rName, phName, found)
		if !okL || !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.UnaryExpr:
		x, ok := phaseShiftRewrite(n.Expr, variable, rName, phName, found)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: x}, true
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			x, ok := phaseShiftRewrite(a, variable, rName, phName, found)
			if !ok {
				return nil, false
			}
			args[i] = x
		}
		return ast.NewCall(n.Callee.Name, args...), true
	}
	return e, true
}

func trigPhaseShiftFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !ellipticTrigShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	back, ok := phaseShiftAnswer(parsed, variable, params, opts)
	if !ok {
		// (a + b sec u + c tan u)^r = (a cos u + c sin u + b)^r cos(u)^(-r) up to a locally constant unit
		// (integrate_trig_elliptic_radical_split.go), RUBI 4.7.6.
		back, ok = runOnRadicalSplits(parsed, variable, true, func(split ast.Expr) (string, bool) {
			return phaseShiftAnswer(split, variable, params, opts)
		})
	}
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, back, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-phase-shift not certified on %q: %s (%s)\n", expr, back, ver.Details)
		}
		return nil, false
	}
	reason := "p cos A + q sin A = R sin(A + phi0), R^2 = p^2 + q^2, phi0 = 2 atan(p/(R + q)) (exact for all complex p, q), then the " +
		"Legendre reduction to F, E, Pi (NIST Handbook 19.2.4, 19.2.5, 19.2.7); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, back, ver, "trig-phase-shift-elliptic", "Phase-Shifted Trigonometric Elliptic Reduction", reason), true
}

// phaseShiftAnswer rewrites the phase-shifted sums, runs the one-radical reducer and substitutes R, phi0 back.
func phaseShiftAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	rName, phName := freshVariableName("Rsh", parsed), freshVariableName("phsh", parsed)
	var found []phaseShiftMatch
	rewritten, ok := phaseShiftRewrite(parsed, variable, rName, phName, &found)
	if !ok || len(found) != 1 {
		return "", false
	}
	answer, ok := ellipticRun(rewritten, variable, append(append([]string(nil), params...), rName, phName), opts)
	if !ok {
		return "", false
	}
	return phaseShiftSubstituteBack(answer, found[0], rName, phName)
}

func phaseShiftSubstituteBack(answer string, m phaseShiftMatch, rName, phName string) (string, bool) {
	parsed, ok := sfbpParse(answer)
	if !ok {
		return "", false
	}
	norm := ast.NewAdd(ast.NewPower(cloneExprAST(m.p), ast.NewInteger(big.NewInt(2))), ast.NewPower(cloneExprAST(m.q), ast.NewInteger(big.NewInt(2))))
	r := ast.NewCall("sqrt", norm)
	// phi0 = 2 atan(p/(R + q)): sin(2 atan t) = 2t/(1 + t^2) = p/R and cos(2 atan t) = (1 - t^2)/(1 + t^2) = q/R.
	ph := ast.NewMul(ast.NewInteger(big.NewInt(2)), ast.NewCall("atan", ast.NewDiv(cloneExprAST(m.p), ast.NewAdd(cloneExprAST(r), cloneExprAST(m.q)))))
	out := substituteSymbolAST(substituteSymbolAST(parsed, rName, r), phName, ph)
	return sfbpKey(out), true
}

// phaseShiftChartAnswer is the phase shift feeding the trig linear-form chart (integrate_trig_linear_chart.go)
// instead of the elliptic reducer: (a cos u + b sin u)^n = (R sin(u + phi0))^n with R, phi0 locally constant
// stand-in symbols substituted back in the answer (RUBI 4.7.6 (a*cos(c+d*x)+b*sin(c+d*x))^n).
func phaseShiftChartAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	rName, phName := freshVariableName("Rsh", parsed), freshVariableName("phsh", parsed)
	var found []phaseShiftMatch
	rewritten, ok := phaseShiftRewrite(parsed, variable, rName, phName, &found)
	if !ok || len(found) != 1 {
		return "", false
	}
	answer, ok := trigLinearChartRun(rewritten, variable, append(append([]string(nil), params...), rName, phName))
	if !ok {
		return "", false
	}
	return phaseShiftSubstituteBack(answer, found[0], rName, phName)
}
