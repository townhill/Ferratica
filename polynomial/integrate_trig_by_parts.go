package polynomial

// Integration by parts for trig integrands (Ferratica-3pgle, RUBI 4.7.7). Two post-failure
// strategies, each an exact identity checked at the end against the ORIGINAL integrand:
//
// (A) POLYNOMIAL FACTOR. f = x^n * g with g a function of x only through trig calls, n in 1..4:
//	int x^n g dx = x^n G - n int x^(n-1) G dx,   G = int g dx    (x*cos(x)/(a+b*sin(x))^2).
//
// (B) SQUARED DENOMINATOR. f = F/D^2 with F, D polynomials in x, S = sin(theta), C = cos(theta),
// theta = alpha + beta*x. With the formal derivation D(x) = 1, D(S) = beta*C, D(C) = -beta*S (the chain
// rule), (1/D)' = -D'/D^2, so for U = -F/D' (a rational function of x, S, C)
//	int F/D^2 dx = int U*(1/D)' dx = U/D - int U'/D dx,
// and the route is taken only when D divides U' exactly as polynomials in x, S, C (W = U'/D has no
// factor of D left): sin(a*x)^3/(x*(a*x*cos(a*x)-sin(a*x))^2) has D' = -a^2*x*S, U = S^2/(a^2*x^2) and
// U' = 2*S*D/(a^2*x^3), so W = 2*S/(a^2*x^3) and the rest is a sine integral.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigByPartsPolynomial is strategy (A); it returns the answer text or ok=false.
func trigByPartsPolynomial(parsed ast.Expr, variable string, params []string) (string, bool) {
	// f = x^n * g, the factor x^n read off the top-level product.
	var n int64
	var rest []ast.Expr
	var walk func(e ast.Expr, inDen bool) bool
	walk = func(e ast.Expr, inDen bool) bool {
		switch v := e.(type) {
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryMul:
				return walk(v.Left, inDen) && walk(v.Right, inDen)
			case ast.BinaryDiv:
				return walk(v.Left, inDen) && walk(v.Right, !inDen)
			case ast.BinaryPow:
				if s, ok := v.Left.(*ast.Symbol); ok && s.Name == variable && !inDen {
					if lit, isLit := extractSimpleRationalLiteral(v.Right); isLit && lit != nil && lit.IsInt() && lit.Sign() > 0 && lit.Num().IsInt64() {
						n += lit.Num().Int64()
						return true
					}
				}
			}
		case *ast.Symbol:
			if v.Name == variable && !inDen {
				n++
				return true
			}
		}
		if inDen {
			rest = append(rest, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e)))
		} else {
			rest = append(rest, cloneExprAST(e))
		}
		return true
	}
	if !walk(parsed, false) || n < 1 || n > 4 || len(rest) == 0 {
		return "", false
	}
	var g ast.Expr
	for _, r := range rest {
		if g == nil {
			g = r
		} else {
			g = ast.NewMul(g, r)
		}
	}
	if !containsTrigCall(g) || !trigOnlyDependence(g, variable) {
		return "", false
	}
	gAns, err := trigLinInner(g, variable, params)
	if err != nil {
		return "", false
	}
	gAST, perrs := parser.Parse(gAns)
	if len(perrs) > 0 || gAST == nil {
		return "", false
	}
	xPow := func(k int64) ast.Expr {
		if k == 1 {
			return ast.NewVariable(variable)
		}
		return ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(k, 1)))
	}
	var second ast.Expr = ast.NewMul(ast.NewNumberLiteral(big.NewRat(n, 1)), cloneExprAST(gAST))
	if n > 1 {
		second = ast.NewMul(second, xPow(n-1))
	}
	secondAns, err := trigLinInner(second, variable, params)
	if err != nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(ast.NewMul(xPow(n), gAST))) + " - (" + secondAns + ")", true
}

// trigFormalDeriv is the formal derivative of p(x, S, C): dp/dx + beta*C*dp/dS - beta*S*dp/dC.
func trigFormalDeriv(p *PolyMV, x, s, c string, beta *PolyMV) *PolyMV {
	sym := func(name string) *PolyMV { return NewPolyVar(name) }
	out := partialDerivative(p, x)
	out = out.Add(beta.Mul(sym(c)).Mul(partialDerivative(p, s)))
	out = out.Sub(beta.Mul(sym(s)).Mul(partialDerivative(p, c)))
	return out
}

// trigFormalDerivRF differentiates N/Dn formally: (N'Dn - N Dn')/Dn^2.
func trigFormalDerivRF(r *RationalFunc, x, s, c string, beta *PolyMV) *RationalFunc {
	nd := trigFormalDeriv(r.Num, x, s, c, beta)
	dd := trigFormalDeriv(r.Den, x, s, c, beta)
	return NewRationalFunc(nd.Mul(r.Den).Sub(r.Num.Mul(dd)), r.Den.Mul(r.Den)).Simplify()
}

// trigByPartsSquaredDenominator is strategy (B); it returns the answer text or ok=false.
func trigByPartsSquaredDenominator(parsed ast.Expr, variable string, params []string) (string, bool) {
	// The single trig argument theta and its slope beta.
	theta, ok := commonTrigArgument(rewriteTrigToSinCos(cloneExprAST(parsed)))
	if !ok || !containsVariable(theta, variable) {
		return "", false
	}
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(theta)), variable)
	if err != nil {
		return "", false
	}
	betaAST, err := parseStandaloneExpr(dText)
	if err != nil || betaAST == nil || containsVariable(betaAST, variable) {
		return "", false
	}
	// f = F / D^2: the factor with exponent -2 that is a sum depending on x.
	var dAST ast.Expr
	var fParts []ast.Expr
	var walk func(e ast.Expr, inDen bool) bool
	walk = func(e ast.Expr, inDen bool) bool {
		switch v := e.(type) {
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryMul:
				return walk(v.Left, inDen) && walk(v.Right, inDen)
			case ast.BinaryDiv:
				return walk(v.Left, inDen) && walk(v.Right, !inDen)
			case ast.BinaryPow:
				if lit, isLit := extractSimpleRationalLiteral(v.Right); isLit && lit != nil && dAST == nil &&
					((inDen && lit.Cmp(big.NewRat(2, 1)) == 0) || (!inDen && lit.Cmp(big.NewRat(-2, 1)) == 0)) {
					if b, isSum := v.Left.(*ast.BinaryExpr); isSum && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) &&
						containsVariable(b, variable) && containsTrigCall(b) {
						dAST = v.Left
						return true
					}
				}
			}
		}
		if inDen {
			fParts = append(fParts, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e)))
		} else {
			fParts = append(fParts, cloneExprAST(e))
		}
		return true
	}
	if !walk(parsed, false) || dAST == nil {
		return "", false
	}
	var fAST ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	for _, p := range fParts {
		fAST = ast.NewMul(fAST, p)
	}
	sName := freshVariableName("Sbp", parsed)
	cName := freshVariableName("Cbp", parsed)
	toSC := func(e ast.Expr) (ast.Expr, bool) {
		okAll := true
		var rec func(x ast.Expr) ast.Expr
		rec = func(x ast.Expr) ast.Expr {
			switch n := x.(type) {
			case *ast.CallExpr:
				if n.Callee != nil && len(n.Args) == 1 && isCircularTrigName(strings.ToLower(n.Callee.Name)) {
					if !sameExprKey(n.Args[0], theta) {
						okAll = false
						return x
					}
					switch strings.ToLower(n.Callee.Name) {
					case "sin":
						return &ast.Symbol{Name: sName}
					case "cos":
						return &ast.Symbol{Name: cName}
					case "tan":
						return ast.NewDiv(&ast.Symbol{Name: sName}, &ast.Symbol{Name: cName})
					case "cot":
						return ast.NewDiv(&ast.Symbol{Name: cName}, &ast.Symbol{Name: sName})
					case "sec":
						return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), &ast.Symbol{Name: cName})
					case "csc":
						return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), &ast.Symbol{Name: sName})
					}
				}
				args := make([]ast.Expr, len(n.Args))
				for i, a := range n.Args {
					args[i] = rec(a)
				}
				return &ast.CallExpr{Callee: n.Callee, Args: args}
			case *ast.BinaryExpr:
				return &ast.BinaryExpr{Op: n.Op, Left: rec(n.Left), Right: rec(n.Right)}
			case *ast.UnaryExpr:
				return &ast.UnaryExpr{Op: n.Op, Expr: rec(n.Expr)}
			}
			return cloneExprAST(x)
		}
		out := rec(e)
		return out, okAll && !containsTrigCall(out)
	}
	fSC, ok1 := toSC(fAST)
	dSC, ok2 := toSC(dAST)
	if !ok1 || !ok2 {
		return "", false
	}
	allParams := append(append([]string(nil), params...), sName, cName)
	build := func(e ast.Expr) (*RationalFunc, bool) {
		b := NewFieldBuilderWithParams(variable, allParams)
		rf, err := b.BuildNormalized(cloneExprAST(e))
		if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
			return nil, false
		}
		return rf.Simplify(), true
	}
	rfF, okF := build(fSC)
	rfD, okD := build(dSC)
	rfBeta, okB := build(betaAST)
	if !okF || !okD || !okB || !rfBeta.Den.IsConstant() {
		return "", false
	}
	beta := rfBeta.Num.Mul(NewPolyConst(new(big.Rat).Inv(brownPolyMVConstValue(rfBeta.Den))))
	if rfD.Den == nil || !rfD.Den.IsConstant() {
		return "", false
	}
	dPrime := trigFormalDerivRF(rfD, variable, sName, cName, beta)
	if dPrime.IsZero() {
		return "", false
	}
	u := rfF.Div(dPrime).Simplify()
	u = NewRationalFunc(u.Num.Neg(), u.Den).Simplify()
	uPrime := trigFormalDerivRF(u, variable, sName, cName, beta)
	w := uPrime.Div(rfD).Simplify()
	// D must have divided out: no factor of D's numerator may remain in W's denominator.
	if g := PolyMVGCD(w.Den, rfD.Num); g != nil && !g.IsConstant() {
		return "", false
	}
	back := func(rf *RationalFunc) (ast.Expr, bool) {
		e, perr := parseStandaloneExpr(rf.String())
		if perr != nil || e == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(e, variable) {
			found := name == sName || name == cName
			for _, pn := range params {
				if pn == name {
					found = true
				}
			}
			if !found {
				return nil, false
			}
		}
		e = substituteSymbolAST(e, sName, ast.NewCall("sin", cloneExprAST(theta)))
		e = substituteSymbolAST(e, cName, ast.NewCall("cos", cloneExprAST(theta)))
		return e, true
	}
	uOverD, okU := back(u.Div(rfD).Simplify())
	wAST, okW := back(w)
	if !okU || !okW {
		return "", false
	}
	wAns, err := trigLinInner(wAST, variable, params)
	if err != nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(uOverD)) + " - (" + wAns + ")", true
}

// trigByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	for _, strategy := range []struct {
		name string
		fn   func(ast.Expr, string, []string) (string, bool)
	}{
		{"squared-denominator", trigByPartsSquaredDenominator},
		{"polynomial-factor", trigByPartsPolynomial},
	} {
		answer, ok := strategy.fn(parsed, variable, params)
		if !ok {
			continue
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() && verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
			continue
		}
		reason := fmt.Sprintf("Integration by parts (%s): an exact identity, the remaining integral computed by the full "+
			"pipeline and the answer checked against the original integrand.", strategy.name)
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		var structured *StructuredTracer
		if opts != nil && opts.CollectTrace {
			structured = NewStructuredTracer(variable)
		}
		tracePushBoth(structured, user, "Post-Failure Integration by Parts")
		traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
		appendServiceVerificationTrace(structured, ver)
		tracePopBoth(structured, user)
		if ver == nil || !ver.Certifies() {
			// Reached only after a certificate or a both-sign complex Match against the original integrand.
			ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
		}
		result := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      answer,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-postcore-substitution",
				Method:       "trig-by-parts-" + strategy.name,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       reason,
			},
			Trace: structuredTraceEntries(structured),
		}
		result.Semantics = classifyIntegrationOutcomeSemantics(result)
		result.Certificate.TraceEntries = len(result.Trace)
		return result, true
	}
	return nil, false
}
