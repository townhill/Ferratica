package polynomial

// Inverse circular functions of tan and cot of an affine argument (Ferratica-egnyy, RUBI 5.3.7
// and 5.4.1):
//
//	x^2*arctan(tan(a+b*x)),   arctan(cot(a+b*x))/x,   acot(tan(a+b*x)).
//
// The field builder refuses them: the primitive arctan(tan(u)) has derivative u' = b, algebraically
// dependent on x, and the conversion stopped with an error.
//
// THEOREM. For u = alpha*x + beta, D arctan(tan(u)) = u'*sec(u)^2/(1+tan(u)^2) = u', and likewise
// D arctan(cot(u)) = -u', D arccot(tan(u)) = -u', D arccot(cot(u)) = u' (NIST Handbook 4.24.9, 4.24.12
// and 4.14.4). So w = F(g(u)) = s*u + kappa with s = +-1 and kappa = w - s*u, D(kappa) = 0: kappa is
// LOCALLY CONSTANT (it jumps by pi at the poles of g, where w is discontinuous; Bronstein, Symbolic
// Integration I, Lemma 3.3.2 for D(kappa) = 0 on each interval). Writing w = s*u + K with K a constant
// symbol, int f dx = H(x, K) for an antiderivative H computed by the full pipeline, and with K = w - s*u
// written back D H = f off the singular set.
//
// The same holds for arcsin/arccos of sin/cos with a locally constant SLOPE: D arcsin(w) = w'/sqrt(1-w^2)
// and D arccos(w) = -w'/sqrt(1-w^2) (NIST Handbook 4.24.1-4.24.2), so with 1 - sin(u)^2 = cos(u)^2,
// D arcsin(sin(u)) = sigma*u' with sigma = cos(u)/sqrt(cos(u)^2), sigma^2 = 1, hence D(sigma) = 0
// (likewise arccos(cos(u)): sin(u)/sqrt(sin(u)^2); arcsin(cos(u)): -sin(u)/sqrt(sin(u)^2); arccos(sin(u)):
// -cos(u)/sqrt(cos(u)^2)). Then w = S*u + K with S = sigma and K = w - sigma*u both locally constant, the
// integrand is integrated with S and K as constant symbols, and both are written back (x/arcsin(sin(x)),
// RUBI 5.1.6).
//
// HYPERBOLIC COUNTERPARTS (RUBI 7.1-7.4). D arctanh(v) = D arccoth(v) = v'/(1-v^2) (NIST Handbook 4.38.5, 4.38.9),
// and 1 - tanh(u)^2 = sech(u)^2, 1 - coth(u)^2 = -csch(u)^2 (4.32.1), so each of arctanh and arccoth of tanh(u)
// and coth(u) has derivative u'. D arcsinh(v) = v'/sqrt(1+v^2) gives D arcsinh(sinh(u)) = sigma*u' with
// sigma = cosh(u)/sqrt(cosh(u)^2); D arccosh(v) = v'/(sqrt(v-1)*sqrt(v+1)) gives D arccosh(cosh(u)) = sigma*u'
// with sigma = sinh(u)/(sqrt(cosh(u)-1)*sqrt(cosh(u)+1)); both have sigma^2 = 1. Here w = sigma*alpha*x + K: the
// carrier is alpha*x rather than u = alpha*x + beta, so beta goes into K and leaves the image, which has one
// parameter fewer, the form RUBI's b*x - atanh(tanh(a+b*x)) reads.
//
// The answer is accepted only when it passes the both-sign complex Match or the complex-AD certificate
// against the ORIGINAL integrand. A POST-FAILURE fallback of integrateExprPipeline.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// inverseOfTrigCall recognizes F(g(u)) with F in {arctan, arccot}, g in {tan, cot} and u affine in x; it
// returns s and u.
func inverseOfTrigCall(e ast.Expr, variable string) (int64, ast.Expr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return 0, nil, false
	}
	outer := invTrigCanonicalName(call.Callee.Name)
	if outer != "arctan" && outer != "arccot" {
		return 0, nil, false
	}
	inner, ok := call.Args[0].(*ast.CallExpr)
	if !ok || inner.Callee == nil || len(inner.Args) != 1 {
		return 0, nil, false
	}
	g := strings.ToLower(inner.Callee.Name)
	if g != "tan" && g != "cot" {
		return 0, nil, false
	}
	if _, _, affine := invTrigAffine(inner.Args[0], variable); !affine {
		return 0, nil, false
	}
	s := int64(1)
	if (outer == "arctan") != (g == "tan") {
		s = -1
	}
	return s, inner.Args[0], true
}

// inverseOfTrigSlope extends inverseOfTrigCall to arcsin/arccos of sin/cos: it returns the slope sigma
// of w = sigma*u + kappa as an expression (sigma^2 = 1), or unit = +-1 for the tan/cot cases, and u.
func inverseOfTrigSlope(e ast.Expr, variable string) (ast.Expr, int64, ast.Expr, bool) {
	if s, u, ok := inverseOfTrigCall(e, variable); ok {
		return nil, s, u, true
	}
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil, 0, nil, false
	}
	outer := invTrigCanonicalName(call.Callee.Name)
	if slope, unit, carrier, hit := inverseOfHyperbolicSlope(outer, call.Args[0], variable); hit {
		return slope, unit, carrier, true
	}
	if outer != "arcsin" && outer != "arccos" {
		return nil, 0, nil, false
	}
	inner, ok := call.Args[0].(*ast.CallExpr)
	if !ok || inner.Callee == nil || len(inner.Args) != 1 {
		return nil, 0, nil, false
	}
	g := strings.ToLower(inner.Callee.Name)
	if g != "sin" && g != "cos" {
		return nil, 0, nil, false
	}
	u := inner.Args[0]
	if _, _, affine := invTrigAffine(u, variable); !affine {
		return nil, 0, nil, false
	}
	// D w = +-D(g(u))/sqrt(1-g(u)^2); 1 - sin^2 = cos^2 and 1 - cos^2 = sin^2.
	co := "cos"
	if g == "cos" {
		co = "sin"
	}
	c := ast.NewCall(co, cloneExprAST(u))
	slope := ast.Expr(ast.NewDiv(c, ast.NewCall("sqrt", ast.NewPower(cloneExprAST(c), ast.NewNumberLiteral(big.NewRat(2, 1))))))
	// D sin(u) = cos(u)*u' (positive), D cos(u) = -sin(u)*u'; arccos contributes another minus.
	negative := (g == "cos") != (outer == "arccos")
	if negative {
		slope = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: slope}
	}
	return slope, 0, cloneExprAST(u), true
}

// inverseOfHyperbolicSlope is inverseOfTrigSlope for F(g(u)) with F inverse hyperbolic and g hyperbolic, u
// affine in x, and the carrier alpha*x in place of u.
func inverseOfHyperbolicSlope(outer string, arg ast.Expr, variable string) (ast.Expr, int64, ast.Expr, bool) {
	inner, ok := arg.(*ast.CallExpr)
	if !ok || inner.Callee == nil || len(inner.Args) != 1 {
		return nil, 0, nil, false
	}
	g := strings.ToLower(inner.Callee.Name)
	u := inner.Args[0]
	var slope ast.Expr
	switch {
	case (outer == "arctanh" || outer == "arccoth") && (g == "tanh" || g == "coth"):
	case outer == "arcsinh" && g == "sinh":
		c := itsCosh(u)
		slope = ast.NewDiv(c, ast.NewCall("sqrt", itsSq(c)))
	case outer == "arccosh" && g == "cosh":
		root := invHyperbolicFamilies["arccosh"].root(itsCosh(u))
		slope = ast.NewDiv(itsSinh(u), root)
	default:
		return nil, 0, nil, false
	}
	alpha, _, affine := invTrigAffine(u, variable)
	if !affine {
		return nil, 0, nil, false
	}
	carrier := ast.NewMul(alpha, ast.NewVar(variable))
	if slope != nil {
		return slope, 0, carrier, true
	}
	return nil, 1, carrier, true
}

// inverseOfTrigFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseOfTrigFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	kVar := freshVariableName("K", parsed)
	sVar := freshVariableName("S", parsed)
	var callText string
	var callAST ast.Expr
	var sign int64
	var slope ast.Expr
	var u ast.Expr
	found, ok := false, true
	var rewrite func(e ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		if !ok {
			return e
		}
		if sl, s, arg, hit := inverseOfTrigSlope(e, variable); hit {
			text := strings.TrimSpace(formatExpr(e))
			if found && text != callText {
				ok = false // two different such calls: out of scope
				return e
			}
			found, callText, callAST, sign, slope, u = true, text, cloneExprAST(e), s, sl, cloneExprAST(arg)
			su := ast.Expr(cloneExprAST(arg))
			switch {
			case sl != nil:
				su = ast.NewMul(ast.NewVar(sVar), su)
			case s < 0:
				su = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: su}
			}
			return ast.NewAdd(su, ast.NewVar(kVar))
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		}
		return cloneExprAST(e)
	}
	img := rewrite(parsed)
	if !ok || !found {
		return nil, false
	}
	imgText := strings.TrimSpace(formatExpr(img))
	innerParams := append(append([]string(nil), params...), kVar)
	if slope != nil {
		innerParams = append(innerParams, sVar)
	}
	inner, err := integrateInnerOutcome(imgText, variable, innerParams)
	if err != nil || inner == nil {
		return nil, false
	}
	hAns := strings.TrimSpace(inner.Formatted)
	if hAns == "" || isNonElementaryOutputString(hAns) || strings.Contains(strings.ToLower(hAns), "non-elementary") {
		return nil, false
	}
	hParsed := mustParseOrNil(hAns)
	if hParsed == nil {
		return nil, false
	}
	su := ast.Expr(cloneExprAST(u))
	switch {
	case slope != nil:
		su = ast.NewMul(cloneExprAST(slope), su)
	case sign < 0:
		su = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: su}
	}
	kappa := ast.NewSub(cloneExprAST(callAST), su)
	back := substituteSymbolAST(hParsed, kVar, kappa)
	if slope != nil {
		back = substituteSymbolAST(back, sVar, cloneExprAST(slope))
	}
	answer := strings.TrimSpace(formatExpr(back))
	ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !okV {
		return nil, false
	}
	reason := fmt.Sprintf("Inverse of trig: %s = s*u + kappa with D(kappa) = 0 (D %s = s*u', NIST Handbook 4.24.9, 4.24.12, 4.14.4), "+
		"so the integrand was integrated with %s replaced by s*u + K and K written back; the answer was checked against the original integrand.", callText, callText, callText)
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Inverse-of-Trig Rewrite")
	traceAddStepBoth(structured, user, "Method", "Wrote the inverse call as s*u + K, K locally constant.", imgText)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	if ver != nil {
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
	}
	tracePopBoth(structured, user)
	if ver == nil || !ver.Certifies() {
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
			Method:       "inverse-of-trig-linear",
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
