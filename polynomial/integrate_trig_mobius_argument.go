package polynomial

// Trig, hyperbolic or exp of a Moebius argument, or trig of the square root of one (Ferratica-3pgle,
// RUBI 4.7.7; hyperbolic and exp: Ferratica-b16, RUBI 6.1.5 / 6.2.5):
//
//	sin((a+b*x)/(c+d*x))^2,   cos(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2),   sinh(a/(c+d*x))^3,   exp(a/x).
//
// THEOREM. Let g be the argument of every trig, hyperbolic or exp call of the integrand, with M = g (or M = g^2 for
// g = sqrt(P)/sqrt(Q), sqrt(P/Q), sqrt(P)) a Moebius function (alpha + beta*x)/(gamma + delta*x),
// beta*gamma - alpha*delta != 0. On the domain, u = g(x) satisfies u^k = M(x) (k = 1 or 2) as values, so
// x = X(u) = (alpha - gamma*u^k)/(delta*u^k - beta), a rational function of u. If the integrand is
// f = T(g) * S(x) with S rational in x, then by the chain rule (Bronstein, Symbolic Integration I,
// Lemma 3.2.2) int f dx = H(g(x)) for H an antiderivative of h(u) = T(u) * S(X(u)) * X'(u) (D(X(g(x))) = 1
// wherever g is differentiable). S(X(u))*X'(u) is normalized as a rational function of u. The answer is
// accepted only after the complex-AD certificate or a both-sign complex Match against the ORIGINAL
// integrand. A POST-FAILURE fallback; anything else is "not handled".

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigMobiusArgumentImage returns the u-image h(u) and the argument g, or ok=false.
func trigMobiusArgumentImage(expr ast.Expr, variable, uVar string, params []string) (ast.Expr, ast.Expr, bool) {
	// The common trig argument g.
	var g ast.Expr
	okArg := true
	circular := true // every recognized call is a circular trig function
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && isMobiusArgumentCallName(strings.ToLower(n.Callee.Name)) &&
				containsVariable(n.Args[0], variable) {
				if !isCircularTrigName(strings.ToLower(n.Callee.Name)) {
					circular = false
				}
				if g == nil {
					g = n.Args[0]
				} else if !sameExprKey(g, n.Args[0]) {
					okArg = false
				}
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(expr)
	if !okArg || g == nil {
		return nil, nil, false
	}
	// k = 1 (g itself Moebius) or k = 2 (g a square root of a Moebius function).
	var m ast.Expr
	k := 1
	if sq, ok := trigMobiusSquare(g); ok {
		if !circular {
			// sinh(sqrt(P)/sqrt(Q)) and its relatives are the Moebius-radical pullback's business
			// (integrate_mobius_radical_reparametrization.go, Ferratica-unfbp), which already
			// certifies them; this route keeps the square-root case for the circular functions only.
			return nil, nil, false
		}
		m, k = sq, 2
	} else {
		m = g
	}
	b := NewFieldBuilderWithParams(variable, params)
	rf, err := b.BuildNormalized(cloneExprAST(m))
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, nil, false
	}
	rf = rf.Simplify()
	num := convertPolyMVToPolyOverField(rf.Num, variable)
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	if num.Degree() > 1 || den.Degree() > 1 || (num.Degree() < 1 && den.Degree() < 1) {
		return nil, nil, false
	}
	if k == 1 && den.Degree() < 1 {
		return nil, nil, false // a linear argument is the other routes' business
	}
	coef := func(p *PolyOverField, i int) (ast.Expr, bool) {
		c := polyOverFieldCoeffRF(p, i)
		out, perr := parseStandaloneExpr(c.Simplify().String())
		if perr != nil || out == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(out, variable) {
			found := false
			for _, pn := range params {
				if pn == name {
					found = true
				}
			}
			if !found {
				return nil, false
			}
		}
		return out, true
	}
	alpha, ok1 := coef(num, 0)
	beta, ok2 := coef(num, 1)
	gamma, ok3 := coef(den, 0)
	delta, ok4 := coef(den, 1)
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return nil, nil, false
	}
	detText := "(" + formatExpr(beta) + ")*(" + formatExpr(gamma) + ")-(" + formatExpr(alpha) + ")*(" + formatExpr(delta) + ")"
	if radicalStringIsZero(detText) {
		return nil, nil, false
	}
	u := &ast.Symbol{Name: uVar}
	uk := ast.Expr(cloneExprAST(u))
	if k == 2 {
		uk = ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1)))
	}
	// X(u) = (alpha - gamma*u^k)/(delta*u^k - beta)
	xOfU := ast.NewDiv(ast.NewSub(cloneExprAST(alpha), ast.NewMul(cloneExprAST(gamma), cloneExprAST(uk))),
		ast.NewSub(ast.NewMul(cloneExprAST(delta), cloneExprAST(uk)), cloneExprAST(beta)))
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(xOfU)), uVar)
	if err != nil {
		return nil, nil, false
	}
	dX, err := parseStandaloneExpr(dText)
	if err != nil || dX == nil {
		return nil, nil, false
	}
	// Split f into trig factors (functions of g) and the rest S(x).
	gKey := strings.TrimSpace(formatExpr(g))
	var trigPart, rest ast.Expr
	var split func(e ast.Expr, inDen bool) bool
	split = func(e ast.Expr, inDen bool) bool {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return split(n.Left, inDen) && split(n.Right, inDen)
			case ast.BinaryDiv:
				return split(n.Left, inDen) && split(n.Right, !inDen)
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				rest = trigMobiusMul(rest, ast.NewNumberLiteral(big.NewRat(-1, 1)), false)
				return split(n.Expr, inDen)
			}
		}
		if containsMobiusArgumentCall(e) && containsVariable(e, variable) {
			img := ddReplace(e, gKey, u)
			if containsVariable(img, variable) {
				return false
			}
			trigPart = trigMobiusMul(trigPart, img, inDen)
			return true
		}
		rest = trigMobiusMul(rest, cloneExprAST(e), inDen)
		return true
	}
	if !split(expr, false) || trigPart == nil {
		return nil, nil, false
	}
	var sOfX ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	if rest != nil {
		sOfX = rest
	}
	jac := ast.NewMul(substituteSymbolAST(cloneExprAST(sOfX), variable, xOfU), dX)
	// Normalize the rational part in u.
	jb := NewFieldBuilderWithParams(uVar, params)
	jrf, err := jb.BuildNormalized(jac)
	if err != nil || jrf == nil || jb.Field == nil || len(jb.Field.Extensions) > 0 {
		return nil, nil, false
	}
	jAST, ok := rationalFuncFactoredDenominatorAST(jrf.Simplify(), uVar)
	if !ok {
		return nil, nil, false
	}
	for _, name := range collectFreeParams(jAST, uVar) {
		found := false
		for _, pn := range params {
			if pn == name {
				found = true
			}
		}
		if !found {
			return nil, nil, false
		}
	}
	return ast.NewMul(trigPart, jAST), g, true
}

// isMobiusArgumentCallName reports a call whose argument the substitution u = g replaces: the circular
// functions, the hyperbolic functions and exp. The theorem above holds for each of them verbatim, since
// it only needs f = T(g)*S(x) with S rational in x: the image T(u)*S(X(u))*X'(u) is then a trig,
// hyperbolic or exponential function of u times a rational function of u, a tower of one monomial over
// K(u) that Bronstein Ch.5 covers (Ferratica-b16: sinh(a/(c+d*x)), sinh((a+b*x)/(c+d*x))^3 and
// exp(a/x), whose images sinh(u)*S(X(u))*X'(u) carry the Shi/Chi and Ei terms RUBI 6.1.5 prints).
func isMobiusArgumentCallName(name string) bool {
	if isCircularTrigName(name) {
		return true
	}
	switch name {
	case "sinh", "cosh", "tanh", "coth", "sech", "csch", "exp":
		return true
	}
	return false
}

// containsMobiusArgumentCall reports a call named by isMobiusArgumentCallName anywhere in expr.
func containsMobiusArgumentCall(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && isMobiusArgumentCallName(strings.ToLower(e.Callee.Name)) {
			return true
		}
		for _, arg := range e.Args {
			if containsMobiusArgumentCall(arg) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return containsMobiusArgumentCall(e.Expr)
	case *ast.BinaryExpr:
		return containsMobiusArgumentCall(e.Left) || containsMobiusArgumentCall(e.Right)
	}
	return false
}

func trigMobiusMul(acc, f ast.Expr, inDen bool) ast.Expr {
	if inDen {
		f = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), f)
	}
	if acc == nil {
		return f
	}
	return ast.NewMul(acc, f)
}

// trigMobiusSquare returns g^2 for g = sqrt(P)/sqrt(Q), sqrt(P)*sqrt(Q)^(-1), sqrt(P/Q) or sqrt(P).
func trigMobiusSquare(g ast.Expr) (ast.Expr, bool) {
	sqrtArg := func(e ast.Expr) (ast.Expr, bool) {
		if c, ok := e.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "sqrt") && len(c.Args) == 1 {
			return c.Args[0], true
		}
		if p, ok := e.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			if lit, isLit := extractSimpleRationalLiteral(p.Right); isLit && lit != nil && lit.Cmp(big.NewRat(1, 2)) == 0 {
				return p.Left, true
			}
		}
		return nil, false
	}
	if a, ok := sqrtArg(g); ok {
		return cloneExprAST(a), true
	}
	if d, ok := g.(*ast.BinaryExpr); ok && d.Op == ast.BinaryDiv {
		p, okP := sqrtArg(d.Left)
		q, okQ := sqrtArg(d.Right)
		if okP && okQ {
			return ast.NewDiv(cloneExprAST(p), cloneExprAST(q)), true
		}
	}
	return nil, false
}

// trigMobiusArgumentFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigMobiusArgumentFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsMobiusArgumentCall(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	uVar := freshVariableName("u", parsed)
	h, g, ok := trigMobiusArgumentImage(parsed, variable, uVar, params)
	if !ok {
		return nil, false
	}
	hText := strings.TrimSpace(formatExpr(h))
	inner, err := integrateInnerOutcome(hText, uVar, params)
	if err != nil || inner == nil {
		return nil, false
	}
	hAns := strings.TrimSpace(inner.Formatted)
	if hAns == "" || isNonElementaryOutputString(hAns) || strings.Contains(strings.ToLower(hAns), "non-elementary") {
		return nil, false
	}
	var answer string
	if parsedH, perrs := parser.Parse(hAns); len(perrs) == 0 && parsedH != nil {
		answer = strings.TrimSpace(formatExpr(substituteSymbolAST(parsedH, uVar, cloneExprAST(g))))
	} else if text, okT := chartBackSubstituteText(hAns, uVar, variable, strings.TrimSpace(formatExpr(g)), nil); okT {
		answer = text
	} else {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() && verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
		return nil, false
	}
	reason := fmt.Sprintf("Moebius-argument substitution u = %s with x a rational function of u; the image was integrated "+
		"by the full pipeline and the answer checked against the original integrand.", strings.TrimSpace(formatExpr(g)))
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Moebius-Argument Substitution")
	traceAddStepBoth(structured, user, "Method", "Substituted u = "+strings.TrimSpace(formatExpr(g))+".", hText)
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
			Method:       "trig-moebius-argument",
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

// rationalFuncFactoredDenominatorAST prints N/D with D in Yun's squarefree-factored form
// content * Prod A_i^i, so that a power of a linear factor stays visible as (c0 + c1*u)^i to the
// recognizers (the expanded d^2*u^2 - 2*b*d*u + b^2 hides (d*u - b)^2 from the Si/Ci route).
func rationalFuncFactoredDenominatorAST(rf *RationalFunc, v string) (ast.Expr, bool) {
	numAST, err := parseStandaloneExpr(NewRationalFunc(rf.Num, polyOne).String())
	if err != nil || numAST == nil {
		return nil, false
	}
	den := convertPolyMVToPolyOverField(rf.Den, v)
	if den.Degree() <= 0 {
		out, perr := parseStandaloneExpr(rf.String())
		return out, perr == nil && out != nil
	}
	factors, ferr := Squarefree(den)
	if ferr != nil || len(factors) < 2 {
		out, perr := parseStandaloneExpr(rf.String())
		return out, perr == nil && out != nil
	}
	var denAST ast.Expr
	mul := func(e ast.Expr) {
		if denAST == nil {
			denAST = e
		} else {
			denAST = ast.NewMul(denAST, e)
		}
	}
	content, perr := parseStandaloneExpr(normalizePolyOverFieldInput(factors[0]).String())
	if perr != nil || content == nil {
		return nil, false
	}
	mul(content)
	for i := 1; i < len(factors); i++ {
		f := normalizePolyOverFieldInput(factors[i])
		if f == nil || f.IsOne() || f.Degree() <= 0 {
			continue
		}
		fAST, ferr2 := parseStandaloneExpr(f.String())
		if ferr2 != nil || fAST == nil {
			return nil, false
		}
		if i == 1 {
			mul(fAST)
		} else {
			mul(ast.NewPower(fAST, ast.NewNumberLiteral(big.NewRat(int64(i), 1))))
		}
	}
	return ast.NewDiv(numAST, denAST), true
}
