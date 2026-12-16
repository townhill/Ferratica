package polynomial

// Exponential-carrier split (Ferratica-egnyy, RUBI 6.1.1):
//
//	sinh(a+b*x)^2/(c+d*x)^3,   (a+i*a*sinh(e+f*x))^2/(c+d*x),   (a+b*sinh(e+f*x))/(c+d*x)^2.
//
// The Ei route (special_functions_phase3_ei_partial_fraction.go) reads ONE carrier exp(lambda*x) times a
// rational function of x; a hyperbolic power is a sum of carriers, and exp(a+b*x) with a constant term
// was not read at all.
//
// THEOREM. Let u = alpha*x + beta and let every occurrence of x outside a rational function of x be in
// sinh, cosh, tanh, coth, sech, csch or exp of an integer multiple m*u. With E = exp(u) the definitions
// (NIST Handbook 4.28.1-4.28.7) make f a rational function R(x, E). When the denominator of R is
// D0(x)*E^k, f = Sum_m c_m(x)*E^m with c_m rational in x, and E^m = exp(m*beta)*exp(m*alpha*x)
// (exp(s+t) = exp(s)*exp(t)). By linearity int f = Sum_m exp(m*beta) * int c_m(x)*exp(m*alpha*x) dx,
// each term integrated by the full pipeline (single-carrier Ei recurrence or the exact core).
//
// The answer is accepted only when real differentiation (VerifyByDifferentiation, which builds the
// hyperbolic calls from the same definitions) accepts it or the complex-AD certificate confirms it against
// the ORIGINAL integrand. The outcome is labelled by THAT record, not by the acceptance: a numeric
// finite-difference agreement (VerdictNumericallyConsistent) or a route recomputation ships the answer but
// is not a certificate, so the outcome is pending review, not verified (Ferratica-x3lna). A
// POST-FAILURE fallback of integrateExprPipeline.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const expCarrierMaxTerms = 16

// expCarrierVerify is VerifyByDifferentiation as the exponential-carrier split calls it. It is a variable,
// assigned in init (VerifyByDifferentiation reaches this route through the pipeline, so a package-level
// initializer would be an initialization cycle), so that a test can hand the route a numerically
// consistent, route-recomputation or certifying record and watch the label follow it.
var expCarrierVerify func(integrand, answer, variable string) *VerificationResult

func init() { expCarrierVerify = VerifyByDifferentiation }

// expCarrierSplitAnswer returns the checked answer, the carrier image text and the record that accepted the
// answer (a certificate, or a sample that ships it pending review), or ok=false. The carrier terms are
// integrated as fresh requests that share parent's algebraic-core memo (shareAlgebraicCoreMemo,
// Ferratica-i6r87); nil parent: fully fresh requests.
func expCarrierSplitAnswer(expr, variable string, params []string, parent *IntegrateOptions) (string, string, *VerificationResult, bool) {
	share := shareAlgebraicCoreMemo(parent)
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", nil, false
	}
	hypNames := map[string]bool{"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true, "exp": true}
	var base, alpha, beta ast.Expr
	multipleOf := func(arg ast.Expr) (int64, bool) {
		if base == nil {
			a, b, isAffine := invTrigAffine(arg, variable)
			if !isAffine {
				return 0, false
			}
			base, alpha, beta = cloneExprAST(arg), a, b
			return 1, true
		}
		q := strings.TrimSpace(formatExpr(ast.NewDiv(cloneExprAST(arg), cloneExprAST(base))))
		d, err := DifferentiateString(q, variable)
		if err != nil || !radicalStringIsZero(d) {
			return 0, false
		}
		qAST := mustParseOrNil(q)
		if qAST == nil {
			return 0, false
		}
		m, okM := itsConstantRational(substituteSymbolAST(qAST, variable, ast.NewNumberLiteral(big.NewRat(7, 3))))
		if !okM || m == nil || !m.IsInt() || !m.Num().IsInt64() || m.Sign() == 0 || m.Num().Int64() > 12 || m.Num().Int64() < -12 {
			return 0, false
		}
		return m.Num().Int64(), true
	}
	eVar := freshVariableName("w", parsed)
	ePow := func(m int64) ast.Expr { return ast.NewPower(ast.NewVar(eVar), ast.NewNumberLiteral(big.NewRat(m, 1))) }
	hasCarrier := false
	var rewrite func(e ast.Expr) (ast.Expr, bool)
	rewrite = func(e ast.Expr) (ast.Expr, bool) {
		switch n := e.(type) {
		case *ast.CallExpr:
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(n.Callee.Name)
			}
			if len(n.Args) == 1 && hypNames[name] && containsVariable(n.Args[0], variable) {
				m, okM := multipleOf(n.Args[0])
				if !okM {
					return nil, false
				}
				hasCarrier = true
				two := ast.NewNumberLiteral(big.NewRat(2, 1))
				p, q := ePow(m), ePow(-m)
				switch name {
				case "exp":
					return p, true
				case "sinh":
					return ast.NewDiv(ast.NewSub(p, q), two), true
				case "cosh":
					return ast.NewDiv(ast.NewAdd(p, q), two), true
				case "tanh":
					return ast.NewDiv(ast.NewSub(p, q), ast.NewAdd(cloneExprAST(p), cloneExprAST(q))), true
				case "coth":
					return ast.NewDiv(ast.NewAdd(p, q), ast.NewSub(cloneExprAST(p), cloneExprAST(q))), true
				case "sech":
					return ast.NewDiv(two, ast.NewAdd(p, q)), true
				case "csch":
					return ast.NewDiv(two, ast.NewSub(p, q)), true
				}
			}
			if containsVariable(n, variable) {
				return nil, false
			}
			return cloneExprAST(n), true
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
				if lit, ok := extractSimpleRationalLiteral(n.Right); !ok || lit == nil || !lit.IsInt() {
					return nil, false
				}
			}
			l, ok1 := rewrite(n.Left)
			r, ok2 := rewrite(n.Right)
			if !ok1 || !ok2 {
				return nil, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
		case *ast.UnaryExpr:
			in, ok := rewrite(n.Expr)
			if !ok {
				return nil, false
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: in}, true
		}
		return cloneExprAST(e), true
	}
	img, ok := rewrite(parsed)
	if !ok || !hasCarrier || base == nil {
		return "", "", nil, false
	}
	// R(x, E) normalized with every parameter opaque (the builder reads e as Euler's number).
	val, syms, abstracted, ok := itsAbstract(img, variable, func(e ast.Expr) bool { return false })
	if !ok {
		return "", "", nil, false
	}
	var eSym string
	for _, s := range syms {
		if v, isSym := val[s].(*ast.Symbol); isSym && v.Name == eVar {
			eSym = s
		}
	}
	if eSym == "" {
		return "", "", nil, false
	}
	b := NewFieldBuilderWithParams(variable, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return "", "", nil, false
	}
	rf = rf.Simplify()
	denCoeffs, denDeg, ok := polyMVCoeffsByVar(rf.Den, eSym)
	if !ok {
		return "", "", nil, false
	}
	k, d0 := -1, (*PolyMV)(nil)
	for j := 0; j <= denDeg && j < len(denCoeffs); j++ {
		if denCoeffs[j] != nil && !denCoeffs[j].IsZero() {
			if d0 != nil {
				return "", "", nil, false // the denominator is not a monomial in E
			}
			k, d0 = j, denCoeffs[j]
		}
	}
	if d0 == nil {
		return "", "", nil, false
	}
	numCoeffs, numDeg, ok := polyMVCoeffsByVar(rf.Num, eSym)
	if !ok {
		return "", "", nil, false
	}
	back := func(p *PolyMV) (ast.Expr, bool) {
		e := mustParseOrNil(NewRationalFunc(p, d0).Simplify().String())
		if e == nil {
			return nil, false
		}
		for _, s := range syms {
			e = substituteSymbolAST(e, s, val[s])
		}
		return e, true
	}
	// One carrier is the single-carrier routes' business, and handing it back to the pipeline would
	// re-enter this fallback on the same term without end: decide the shape BEFORE integrating.
	terms := 0
	for j := 0; j <= numDeg && j < len(numCoeffs); j++ {
		if numCoeffs[j] != nil && !numCoeffs[j].IsZero() {
			terms++
		}
	}
	if terms < 2 || terms > expCarrierMaxTerms {
		return "", "", nil, false
	}
	var answers []string
	var imgTerms []string
	for j := 0; j <= numDeg && j < len(numCoeffs); j++ {
		if numCoeffs[j] == nil || numCoeffs[j].IsZero() {
			continue
		}
		cm, okC := back(numCoeffs[j])
		if !okC {
			return "", "", nil, false
		}
		m := int64(j - k)
		term := cm
		var shift ast.Expr
		if m != 0 {
			rate := ast.NewMul(ast.NewNumberLiteral(big.NewRat(m, 1)), cloneExprAST(alpha))
			term = ast.NewMul(cm, ast.NewCall("exp", ast.NewMul(rate, ast.NewVar(variable))))
			if beta != nil {
				shift = ast.NewCall("exp", ast.NewMul(ast.NewNumberLiteral(big.NewRat(m, 1)), cloneExprAST(beta)))
			}
		}
		termText := strings.TrimSpace(formatExpr(term))
		imgTerms = append(imgTerms, termText)
		inner, err := integrateInnerSplitOutcomeWith(termText, variable, params, share)
		if err != nil || inner == nil {
			return "", "", nil, false
		}
		ans := strings.TrimSpace(inner.Formatted)
		if ans == "" || isNonElementaryOutputString(ans) || strings.Contains(strings.ToLower(ans), "non-elementary") {
			return "", "", nil, false
		}
		if shift != nil {
			ans = "(" + strings.TrimSpace(formatExpr(shift)) + ")*(" + ans + ")"
		} else {
			ans = "(" + ans + ")"
		}
		answers = append(answers, ans)
	}
	answer := strings.Join(answers, " + ")
	// The answer ships on whatever real differentiation accepts (a certificate, or a sample or a route
	// recomputation, as before), and the record that accepted it is the one the outcome carries. Only the
	// complex-AD certificate can take the place of a rejected differentiation, as before.
	ver := expCarrierVerify(expr, answer, variable)
	if ver == nil || !ver.AcceptsUnskipped() {
		cert := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !cert.Certifies() {
			return "", "", nil, false
		}
		ver = cert
	}
	return answer, strings.Join(imgTerms, " + "), ver, true
}

// expCarrierSplitFallbackOutcome is the post-failure route of integrateExprPipeline.
func expCarrierSplitFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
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
	answer, imgText, ver, ok := expCarrierSplitAnswer(expr, variable, params, opts)
	if !ok {
		return nil, false
	}
	reason := "Exponential-carrier split: with E = exp(u) the hyperbolic calls are rational in E (NIST Handbook 4.28.1-4.28.7), " +
		"the integrand is Sum_m c_m(x)*exp(m*u), and each carrier term was integrated by the full pipeline; the sum was checked against the original integrand."
	if !ver.Certifies() {
		// The record that accepted the answer is not a certificate (a finite-difference sample or a route
		// recomputation), so the outcome says so instead of claiming a check it does not have.
		reason = strings.Replace(reason, "the sum was checked against the original integrand.",
			"the sum agrees with the original integrand only as a sample, not a certificate: "+strings.TrimSpace(ver.Details), 1)
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Exponential-Carrier Split")
	traceAddStepBoth(structured, user, "Method", "Wrote the integrand as a sum of exponential carriers.", imgText)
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
			Method:       "exp-carrier-split",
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
