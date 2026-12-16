package polynomial

// The linear-radical pullback with a root of the radicand's constant term (Ferratica-egnyy,
// RUBI 6.1.2):
//
//	sinh(a+b*sqrt(c+d*x))/x,   sinh(a+b*sqrt(c+d*x))/x^2.
//
// integrateByLinearRadicalReparametrization pulls these back by y = sqrt(c+d*x) to
// sinh(a+b*y)*2*y/(y^2 - c), whose rational part has the denominator y^2 - c: over Q(c) it does not
// split into the affine factors the Ei partial-fraction recurrence needs, so the image declines and
// the pre-core route with it. The answer RUBI gives carries sqrt(c) (Shi and Chi of b*(sqrt(c) +-
// sqrt(c+d*x))).
//
// THEOREM. When the constant term beta of the radicand is a declared parameter p, Q(params) is a
// subfield of Q(params minus p)(s) with p = s^n (Lang, Algebra, Ch. VI §9 Thm 9.1: T^n - p is
// irreducible over Q(params), p being transcendental, so Q(params)(s) is a field of degree n over it
// and purely transcendental in s). An antiderivative of the image over Q(params')(y) with p replaced
// by s^n is an antiderivative for EVERY root s of T^n = p, since the image depends on s only through
// s^n; writing s = p^(1/n) and y = (alpha*x + beta)^(1/n) back (the chain rule of the pullback route)
// gives an antiderivative of the original integrand. Over Q(s), y^2 - s^2 = (y - s)*(y + s) splits; for n = 3,
// y^3 - s^3 = (y - s)*(y^2 + s*y + s^2) keeps an irreducible quadratic factor, whose two roots the Ei route
// takes through the quadratic formula (special_functions_ei_low_degree_poles.go, RUBI 6.1.2
// sinh(a+b*(c+d*x)^(1/3))/x and /x^2); n = 4 gives (y - s)*(y + s)*(y^2 + s^2).
//
// The answer is accepted only when it passes inverseTrigSubstitutionCheck against the ORIGINAL
// integrand. A POST-FAILURE fallback of integrateExprPipeline; a decline is "not handled".

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// linearRadicalOffsetRootCompute is the pullback of the theorem; the caller checks the answer.
func linearRadicalOffsetRootCompute(expr, variable string, params []string) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !integrandHasTranscendentalPart(parsed, variable) {
		return "", "", false
	}
	info, ok := collectLinearRadicandRadicals(parsed, variable)
	if !ok || info.offset == nil || info.n < 2 || info.n > 4 {
		return "", "", false
	}
	p, isSym := info.offset.(*ast.Symbol)
	if !isSym || p.Name == variable {
		return "", "", false
	}
	declared := false
	for _, q := range params {
		if q == p.Name {
			declared = true
		}
	}
	if !declared {
		return "", "", false
	}
	y := variable
	s := freshVariableName(p.Name+"Rt", parsed)
	sn := ast.NewPower(ast.NewVar(s), ast.NewNumberLiteral(big.NewRat(info.n, 1)))
	yn := ast.Expr(ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(info.n, 1))))
	xOfY := ast.Expr(ast.NewDiv(ast.NewSub(yn, cloneExprAST(info.offset)), cloneExprAST(info.slope)))
	var dxdy ast.Expr = ast.NewNumberLiteral(big.NewRat(info.n, 1))
	if info.n-1 == 1 {
		dxdy = ast.NewMul(dxdy, ast.NewVariable(y))
	} else {
		dxdy = ast.NewMul(dxdy, ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(info.n-1, 1))))
	}
	dxdy = ast.NewDiv(dxdy, cloneExprAST(info.slope))
	image := ast.Expr(ast.NewMul(pullBackToRadicalVariable(parsed, variable, info, y, xOfY), dxdy))
	if _, still := collectLinearRadicandRadicals(image, y); still {
		return "", "", false
	}
	image = substituteSymbolAST(image, p.Name, sn)
	imageText := strings.TrimSpace(formatExpr(image))
	imageParams := []string{s}
	for _, q := range params {
		if q != p.Name {
			imageParams = append(imageParams, q)
		}
	}
	out, err := integrateInnerOutcome(imageText, y, imageParams)
	if err != nil || out == nil {
		return "", "", false
	}
	got := strings.TrimSpace(out.Formatted)
	if got == "" || isNonElementaryOutputString(got) || strings.Contains(strings.ToLower(got), "non-elementary") {
		return "", "", false
	}
	ans := mustParseOrNil(got)
	if ans == nil {
		return "", "", false
	}
	back := pushForwardRadicalVariable(ans, y, info)
	root := ast.Expr(ast.NewCall("sqrt", ast.NewVar(p.Name)))
	if info.n != 2 {
		root = ast.NewPower(ast.NewVar(p.Name), ast.NewNumberLiteral(big.NewRat(1, info.n)))
	}
	back = substituteSymbolAST(back, s, root)
	answer := strings.TrimSpace(formatExpr(back))
	line := fmt.Sprintf("y = %s, %s = %s^%d: image %s", formatExpr(info.display), p.Name, s, info.n, imageText)
	return answer, line, true
}

// linearRadicalOffsetRootAccept is the acceptance gate: the answer ships only when the check against the
// ORIGINAL integrand accepts it. The accept flag was once discarded, so a rendered-sweep Mismatch or an
// uncertified complex-AD verdict still shipped the answer under a "Match" label (Ferratica-b15).
// inverseTrigSubstitutionCheck returns (nil, true) only for the both-sign rendered sweep's Match, and
// otherwise (ver, ver.Certifies()); an answer that names a special function (Ei, Shi, ...) always
// takes the complex-AD certificate.
func linearRadicalOffsetRootAccept(expr, answer, variable string) (*VerificationResult, bool) {
	ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !accepted {
		return nil, false
	}
	if ver == nil {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	return ver, true
}

// linearRadicalOffsetRootFallbackOutcome is the post-failure route of integrateExprPipeline.
func linearRadicalOffsetRootFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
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
	answer, line, ok := computeWithParameterERenamed(expr, variable, params, linearRadicalOffsetRootCompute)
	if !ok {
		return nil, false
	}
	ver, accepted := linearRadicalOffsetRootAccept(expr, answer, variable)
	if !accepted {
		return nil, false
	}
	reason := "Linear radical pullback with a root of the radicand's constant term: y = (alpha*x + p)^(1/n) and p = s^n, so the image's " +
		"denominator y^n - s^n splits (Lang VI §9 Thm 9.1: T^n - p is irreducible over Q(params)); the image antiderivative holds for every root s " +
		"and was pushed forward with s = p^(1/n). The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Linear Radical Pullback With an Offset Root")
	traceAddStepBoth(structured, user, "Method", "Pulled back to y and wrote the constant term as s^n.", line)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "linear-radical-offset-root",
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
