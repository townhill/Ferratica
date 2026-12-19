package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type structuredSpecialFallback func(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool)
type structuredSpecialFallbackWithFrac func(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, fNum, fDen *PolyOverField, trigRational string) (string, bool)

func tracePushBoth(structured *StructuredTracer, user Tracer, title string) {
	if structured != nil {
		structured.PushSection(title)
	}
	if user != nil {
		user.PushSection(title)
	}
}

func tracePopBoth(structured *StructuredTracer, user Tracer) {
	if structured != nil {
		structured.PopSection()
	}
	if user != nil {
		user.PopSection()
	}
}

func traceAddStepBoth(structured *StructuredTracer, user Tracer, title, description, formula string) {
	if structured != nil {
		structured.AddStep(title, description, formula)
	}
	if user != nil {
		user.AddStep(title, description, formula)
	}
}

func preExactTraceEnabled(structured *StructuredTracer, user Tracer) bool {
	if structured != nil {
		return true
	}
	switch user.(type) {
	case nil, NoOpTracer:
		return false
	default:
		return true
	}
}

func traceKummerRouteDiagnostic(parsed ast.Expr, variable string, structured *StructuredTracer, user Tracer) {
	if !preExactTraceEnabled(structured, user) || parsed == nil || variable == "" {
		return
	}
	diag := diagnoseKummerRoute(parsed, variable)
	if diag.Reason == kummerReasonRadicalCountBelowThreshold || diag.Reason == kummerReasonInvalidInput {
		return
	}
	if diag.Status == kummerRouteStatusNotApplicable && len(diag.RadicalDegrees) == 0 {
		return
	}
	tracePushBoth(structured, user, "Kummer Radical-Compositum Route")
	traceAddStepBoth(
		structured,
		user,
		"Shape",
		kummerRouteShapeSummary(diag),
		"",
	)
	traceAddStepBoth(
		structured,
		user,
		"Decision",
		fmt.Sprintf("status=%s; reason=%s", diag.Status, diag.Reason),
		"",
	)
	if strings.TrimSpace(diag.Norm) != "" {
		traceAddStepBoth(
			structured,
			user,
			"Determinant norm",
			"Computed exactly as det(M_D) over the Q(x) Kummer basis before any per-piece integration attempt.",
			diag.Norm,
		)
	}
	tracePopBoth(structured, user)
}

func kummerRouteShapeSummary(diag kummerRouteDiagnostic) string {
	return fmt.Sprintf(
		"degrees=%s; basis_dimension=%d; denominator=%s terms=%d; higher_degree=%t; qx_inverse=%t",
		formatKummerIntSlice(diag.RadicalDegrees),
		diag.BasisDimension,
		emptyAs(diag.DenominatorKind, "unknown"),
		diag.DenominatorTerms,
		diag.HasHigherDegree,
		diag.UsedKummerInverse,
	)
}

func formatKummerIntSlice(xs []int) string {
	if len(xs) == 0 {
		return "[]"
	}
	parts := make([]string, len(xs))
	for i, x := range xs {
		parts[i] = fmt.Sprintf("%d", x)
	}
	return "[" + strings.Join(parts, ",") + "]"
}

func emptyAs(s, fallback string) string {
	if strings.TrimSpace(s) == "" {
		return fallback
	}
	return s
}

// preExactCandidateVerify verifies a pre-exact candidate's formatted primitive (Ferratica-0965).
// For results carrying a degree-≥3 variable radical (cube root or higher), the symbolic
// VerifyByDifferentiation builds an inverse-trig/log primitive over the radical tower and blows up
// super-polynomially (hangs), so those are verified by a branch-safe complex finite difference
// instead: accepted on a conclusive off-axis match, otherwise HARD-declined (declineHard=true) — the
// candidate must not ship, and the decline must NOT be rescued by the theorem-details fallback,
// which exists only for inconclusive/skipped symbolic checks. Degree-≤2 results keep the exact
// symbolic verification unchanged (no behavior change for the common case).
//
// A numeric confirmation here is a SAMPLE, not a certificate (Ferratica-x3lna): eight fixed
// complex points (chebyshevResultNumericOutcome) or the real-axis oracle with bound parameters. It
// returns VerdictNumericallyConsistent, which acceptPreExactCandidate treats as inconclusive: the exact
// field certificate of the shipped string is tried first, and otherwise the candidate takes the road of
// any inconclusive check (a reviewed route's theorem certificate, the pending-review default, or, for a
// route with no theorem text, the sampled record itself, pending review), so no answer that shipped
// before is lost.
func preExactCandidateVerify(expr, formatted, variable string) (ver *VerificationResult, declineHard bool) {
	if fa, e := parser.Parse(formatted); len(e) == 0 && fa != nil {
		if resultHasTranscendentalOverHighDegreeRadical(fa, variable) {
			if chebyshevResultNumericallyVerifies(formatted, expr, variable) {
				return newNumericallyConsistent("numerically consistent by branch-safe finite difference (not a certificate); symbolic verification skipped to avoid super-polynomial field-building blow-up over a degree-≥3 radical tower (Ferratica-0965)"), false
			}
			// The parameter-free sampler cannot evaluate a coefficient-field
			// radical such as cbrt(a). Bind all declared/free constants to safe
			// generic values before issuing the hard decline. This is the same
			// branch-safe policy used below for parametric radicals over
			// transcendental carriers, and avoids rejecting exact Kummer
			// parameterizations solely because their constants are symbolic.
			if params := collectFreeParams(fa, variable); len(params) > 0 &&
				verifyAntiderivativeNumeric(expr, formatted, variable, params) {
				return newNumericallyConsistent("numerically consistent by branch-safe finite difference with free parameters bound (not a certificate); symbolic verification skipped to avoid super-polynomial field-building blow-up over a parametric degree-≥3 radical tower"), false
			}
			return nil, true
		}
		// TWO OR MORE distinct fractional-power radicals of the variable (e.g. the RUBI 1.1.1 case
		// (1+x)^(3/2)/(1-x)^(3/2), whose candidate answer mixes sqrt(1+x) and sqrt(1-x)): the
		// symbolic verifier builds the multi-radical COMPOSITUM tower and blows up in dense
		// multivariate GCD (observed ~1h before the test-binary timeout). Numeric-confirm or
		// hard-decline, mirroring the degree-≥3 radical-tower gate above — falling back to the
		// symbolic verifier here IS the hang.
		integAST, _ := parser.Parse(expr)
		if costlyRadicalTowerAcross(variable, fa, integAST) && !exprHasFreeParameters(fa, variable) {
			verified, decisive := chebyshevResultNumericOutcome(formatted, expr, variable)
			if verified {
				return newNumericallyConsistent("numerically consistent by branch-safe finite difference (not a certificate); symbolic verification skipped to avoid super-polynomial GCD blow-up over a multi-radical compositum tower"), false
			}
			if decisive {
				return nil, true // conclusive numeric mismatch: reject, do not attempt symbolic
			}
			// Indecisive (e.g. function heads the numeric evaluator cannot sample): fall through
			// to the remaining gates / symbolic verifier rather than rejecting a possibly-correct
			// candidate.
		}
		// A fractional power of a transcendental (e.g. sqrt(cos(x)), tan(x)^(1/2), sec(x)^(3/2)) is an
		// algebraic function over a transcendental tower: symbolic VerifyByDifferentiation builds that
		// tower and blows up in dense multivariate GCD (super-polynomial, seconds+). Prefer the
		// branch-safe numeric finite-difference check; only if it cannot confirm do we fall back to the
		// symbolic verifier (so a correct result is never rejected just because numeric was unsure).
		if resultHasFractionalTranscendentalPower(fa, variable) {
			if chebyshevResultNumericallyVerifies(formatted, expr, variable) {
				return newNumericallyConsistent("numerically consistent by branch-safe finite difference (not a certificate); symbolic verification skipped to avoid super-polynomial field-building blow-up over a fractional power of a transcendental"), false
			}
			// The chebyshev numeric check binds no free parameters, so a PARAMETRIC
			// fractional-transcendental candidate (e.g. (a²−4cos²x)^(7/4)/7 from
			// ∫(a²−4cos²x)^(3/4)·sin(2x)dx) falls through to the symbolic verifier, which
			// builds the a-parameterized radical tower and swells without bound — an
			// outright hang. Bind the free parameters and re-check numerically first.
			if params := collectFreeParams(fa, variable); len(params) > 0 &&
				verifyAntiderivativeNumeric(expr, formatted, variable, params) {
				return newNumericallyConsistent("numerically consistent by branch-safe finite difference with free parameters bound (not a certificate); symbolic verification skipped to avoid field-building blow-up over a parametric fractional power of a transcendental"), false
			}
		}
	}
	return verifyStructuredCandidate(expr, formatted, variable), false
}

// resultHasFractionalTranscendentalPower reports whether expr contains a power with a non-integer
// rational exponent whose base depends on the variable through a transcendental function call
// (trig/exp/log/inverse-trig). Such "algebraic over a transcendental" subexpressions make symbolic
// differentiation-verification build an expensive transcendental+radical tower.
func resultHasFractionalTranscendentalPower(expr ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if exp, ok := extractSimpleRationalLiteral(n.Right); ok && exp != nil && !exp.IsInt() &&
					exprContainsTranscendentalCallOfVar(n.Left, variable) {
					found = true
					return
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			// sqrt(...)/cbrt(...) CALLS are the same algebraic-over-transcendental shape
			// as the ^(p/q) power spelling; missing them sent e.g. the real
			// conjugate-pair primitive of ∫sqrt(2+2tan x+tan²x)dx (which carries
			// sqrt(tan²x+2tan x+2)) into the symbolic verifier's transcendental+radical
			// tower, where the nil-context dense conversion swells without bound
			// (Ferratica-awce).
			if n.Callee != nil && len(n.Args) == 1 {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt", "cbrt":
					if exprContainsTranscendentalCallOfVar(n.Args[0], variable) {
						found = true
						return
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	return found
}

// exprContainsTranscendentalCallOfVar reports whether expr contains a transcendental function call
// that depends on the variable.
func exprContainsTranscendentalCallOfVar(expr ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && exprDependsOnVariable(n, variable) {
				switch n.Callee.Name {
				case "sin", "cos", "tan", "cot", "sec", "csc",
					"exp", "log", "ln",
					"arctan", "atan", "arcsin", "asin", "arccos", "acos",
					"sinh", "cosh", "tanh", "arctanh", "atanh":
					found = true
					return
				}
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
	return found
}

func tryStructuredPreExactOutcome(expr, variable string, opts *IntegrateOptions, structured *StructuredTracer, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	// Keep an immutable source-tree snapshot for theorem recognizers whose domain
	// depends on the original differential-field generators. Some normalization
	// passes rewrite children in place, so retaining the same pointer does not
	// preserve the source expression.
	rawParsed := cloneExprAST(parsed)
	parsed = normalizeIntegrationServiceAST(parsed, variable)
	// The same normalization without the genus-0 square-class chain merge, for the one candidate
	// keyed on the quotient of two affine radicals (affine-radical-quotient-lcm, below)
	// (Ferratica-v33p).
	parsedUnmerged := normalizeIntegrationServiceASTWith(cloneExprAST(rawParsed), variable, false)
	assumptions, extensions := buildPreExactOutcomeMetadata(parsed, variable)
	tryRootSum := func(method, description string, builder func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		formatted, ok := builder(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" {
			return nil, false
		}
		// Acceptance gate (Ferratica-23vv): this route used to stamp every root sum
		// "verified by theorem" without examining it. The independent refuter now reads the shipped
		// string (the compact Σ_{z:P=0} spelling included, Ferratica-7ijn) and only an
		// allowlisted method ships without a genuine verification, as a theorem certificate.
		dec := acceptPreExactCandidate(preExactAcceptance{
			Work:           opts.routeWorkContext(),
			Method:         method,
			TheoremDetails: "the exact rational root-sum partial-fraction theorem for simple roots, applied to the proper part (Bronstein Thm 2.7.1)",
			Expr:           expr,
			Formatted:      formatted,
			Variable:       variable,
		})
		if !dec.Accepted {
			if repaired, ok := repairRefutedCandidate(dec, expr, formatted, variable, opts); ok {
				return repaired, true
			}
			return nil, false
		}
		ver := dec.Verification
		tracePushBoth(structured, user, "Structured Pre-Exact Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", "Accepted before exact-core integration using the exact rational root-sum theorem.", formatted)
		traceAddStepBoth(structured, user, "Acceptance", dec.Reason, "")
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       "accepted by exact rational root-sum identity before exact-core integration",
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	tryElementary := func(method, description, theoremDetails string, builder func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		// Cooperative time limit: a nil outcome with ok=true aborts the whole candidate
		// walk; IntegrateExpr converts it to errIntegrationTimeLimit (never a verdict).
		if opts.integrationDeadlineExpired() {
			return nil, true
		}
		formatted, ok := builder(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" {
			return nil, false
		}
		ver, declineHard := preExactCandidateVerify(expr, formatted, variable)
		// Acceptance gate (Ferratica-23vv). This used to overwrite an invalid verification
		// (which can be a genuine REFUTATION) and a skipped one with the route's theorem text, so
		// only declineHard was respected, and a skipped check with no theorem text still shipped.
		// Now a refutation (the route's own, or the independent refuter's) always declines, a
		// genuine verification is kept, and an inconclusive one ships only for an allowlisted
		// method, as a theorem certificate. A decline is "not handled", never a verdict.
		// declineHard (a degree-≥3 radical tower the numeric check did not confirm, the hang regime,
		// Ferratica-0965) is classified as a refutation and so can never be rescued.
		dec := acceptPreExactCandidate(preExactAcceptance{
			Work:           opts.routeWorkContext(),
			Method:         method,
			TheoremDetails: theoremDetails,
			Expr:           expr,
			Formatted:      formatted,
			Variable:       variable,
			Ver:            ver,
			DeclineHard:    declineHard,
		})
		if !dec.Accepted {
			if repaired, ok := repairRefutedCandidate(dec, expr, formatted, variable, opts); ok {
				return repaired, true
			}
			return nil, false
		}
		ver = dec.Verification
		tracePushBoth(structured, user, "Structured Pre-Exact Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", preExactCandidateClassLine(formatted), formatted)
		traceAddStepBoth(structured, user, "Acceptance", dec.Reason, "")
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       preExactAcceptanceReason("direct elementary family", ver, dec.Reason),
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	// tryElementaryTheoremOnlyVerified is tryElementaryTheoremOnly for a route that must ship only
	// certified answers: verify supplies the route's own check of the shipped string, and an answer
	// it does not certify is declined (not handled, never a verdict). verify == nil is the plain
	// theorem-only acceptance (tryElementaryTheoremOnly below).
	tryElementaryTheoremOnlyVerified := func(method, description, theoremDetails string, builder func(ast.Expr, string) (string, bool), verify func(formatted string) *VerificationResult) (*IntegrationOutcome, bool) {
		formatted, ok := builder(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" || theoremDetails == "" {
			return nil, false
		}
		var ver *VerificationResult
		if verify != nil {
			if ver = verify(formatted); ver == nil || !ver.Certifies() {
				return nil, false
			}
		}
		// Acceptance gate (Ferratica-23vv). This route never checked its answer: the
		// theorem text WAS the verification. It now has no verification at all (the symbolic one is
		// what these routes avoid because it can hang), so the independent refuter examines the
		// shipped string and the allowlist decides whether the theorem alone may carry it. A route
		// given a verify hook passes its certificate here instead.
		dec := acceptPreExactCandidate(preExactAcceptance{
			Work:           opts.routeWorkContext(),
			Method:         method,
			TheoremDetails: theoremDetails,
			Expr:           expr,
			Formatted:      formatted,
			Variable:       variable,
			Ver:            ver,
		})
		if !dec.Accepted {
			if repaired, ok := repairRefutedCandidate(dec, expr, formatted, variable, opts); ok {
				return repaired, true
			}
			return nil, false
		}
		ver = dec.Verification
		tracePushBoth(structured, user, "Structured Pre-Exact Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", preExactCandidateClassLine(formatted), formatted)
		traceAddStepBoth(structured, user, "Acceptance", dec.Reason, "")
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       preExactAcceptanceReason("substitution family", ver, dec.Reason),
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	tryElementaryTheoremOnly := func(method, description, theoremDetails string, builder func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		return tryElementaryTheoremOnlyVerified(method, description, theoremDetails, builder, nil)
	}
	// trySymbolicBinomial2F1 is the symbolic-coefficient extension of the numeric Chebyshev 2F1
	// candidate (Ferratica-swnq, integrate_binomial_hypergeometric.go): the same
	// theorem-backed Gauss 2F1 antiderivative for C*x^m*(A+B*x^n)^p with symbolic A, B. It does not
	// go through preExactCandidateVerify -- symbolic verification of a parametric radical times a 2F1
	// is exactly the blow-up that helper exists to avoid -- but is accepted only when the
	// branch-aware complex-AD helper certifies it against the integrand exactly as the caller wrote it.
	trySymbolicBinomial2F1 := func(method, description, theoremDetails string) (*IntegrationOutcome, bool) {
		if opts.integrationDeadlineExpired() {
			return nil, true
		}
		formatted, _, ok := symbolicBinomial2F1Candidate(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" {
			return nil, false
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, formatted, variable)
		// Only a certificate is accepted here, and Verified follows the record (Ferratica-m3xp8).
		if !ver.Certifies() {
			return nil, false
		}
		tracePushBoth(structured, user, "Structured Pre-Exact Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", "Accepted before exact-core integration as a direct special-function closed form.", formatted)
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       theoremDetails,
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		outcome.Certificate.TraceEntries = len(outcome.Trace)
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	tryElementaryString := func(method, description, theoremDetails string, builder func(string, string) (string, bool)) (*IntegrationOutcome, bool) {
		formatted, ok := builder(formatExpr(parsed), variable)
		if !ok || strings.TrimSpace(formatted) == "" {
			return nil, false
		}
		ver, declineHard := preExactCandidateVerify(expr, formatted, variable)
		// Acceptance gate (Ferratica-23vv). This used to overwrite an invalid verification
		// (which can be a genuine REFUTATION) and a skipped one with the route's theorem text, so
		// only declineHard was respected, and a skipped check with no theorem text still shipped.
		// Now a refutation (the route's own, or the independent refuter's) always declines, a
		// genuine verification is kept, and an inconclusive one ships only for an allowlisted
		// method, as a theorem certificate. A decline is "not handled", never a verdict.
		// declineHard (a degree-≥3 radical tower the numeric check did not confirm, the hang regime,
		// Ferratica-0965) is classified as a refutation and so can never be rescued.
		dec := acceptPreExactCandidate(preExactAcceptance{
			Work:           opts.routeWorkContext(),
			Method:         method,
			TheoremDetails: theoremDetails,
			Expr:           expr,
			Formatted:      formatted,
			Variable:       variable,
			Ver:            ver,
			DeclineHard:    declineHard,
		})
		if !dec.Accepted {
			if repaired, ok := repairRefutedCandidate(dec, expr, formatted, variable, opts); ok {
				return repaired, true
			}
			return nil, false
		}
		ver = dec.Verification
		tracePushBoth(structured, user, "Structured Pre-Exact Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", preExactCandidateClassLine(formatted), formatted)
		traceAddStepBoth(structured, user, "Acceptance", dec.Reason, "")
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       preExactAcceptanceReason("direct elementary family", ver, dec.Reason),
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	tryRationalizedElementary := func(method, description, theoremDetails string, builder func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		// Cooperative time limit: same walk-abort sentinel as tryElementary above.
		if opts.integrationDeadlineExpired() {
			return nil, true
		}
		rationalized, ok := builder(parsed, variable)
		if !ok || strings.TrimSpace(rationalized) == "" || theoremDetails == "" {
			return nil, false
		}
		formatted, err := integrateStringInternalWithWork(rationalized, variable, opts.Params, opts.AllowSplit, opts.DisplayMode, opts.integrationDeadline(), opts.routeWorkContext())
		if err != nil || strings.TrimSpace(formatted) == "" || formatted == "Non-elementary integral" {
			return nil, false
		}
		// Acceptance gate (Ferratica-23vv). The answer is for the RATIONALIZED integrand;
		// the refuter compares it with the integrand as the caller wrote it, so a rationalization
		// that changed the function (1/(sqrt(A)-sqrt(B)) is not (sqrt(A)+sqrt(B))/(A-B) where A=B,
		// nor on every sheet) is caught.
		dec := acceptPreExactCandidate(preExactAcceptance{
			Work:           opts.routeWorkContext(),
			Method:         method,
			TheoremDetails: theoremDetails,
			Expr:           expr,
			Formatted:      formatted,
			Variable:       variable,
		})
		if !dec.Accepted {
			if repaired, ok := repairRefutedCandidate(dec, expr, formatted, variable, opts); ok {
				return repaired, true
			}
			return nil, false
		}
		ver := dec.Verification
		tracePushBoth(structured, user, "Structured Pre-Exact Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Rationalized integrand", "Applied an exact conjugate rationalization before exact-core integration.", rationalized)
		traceAddStepBoth(structured, user, "Candidate", "Accepted after integrating the rationalized elementary form.", formatted)
		traceAddStepBoth(structured, user, "Acceptance", dec.Reason, "")
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       "accepted after exact radical-conjugate rationalization before exact-core integration",
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	// First, not with the other families: the shape test is syntactic, and the routes in between integrate this
	// radicand through the exact core for minutes before declining (RUBI 6.7.1). The circular form is below.
	if outcome, ok := tryElementary(
		"rotated-amplitude-power",
		"Detected a power of b*cosh(theta)+c*sinh(theta)+K with K^2 = b^2-c^2 and substituted u = b*cosh(theta)+c*sinh(theta) through the rotated derivative v.",
		"with u = b*cosh(theta)+c*sinh(theta) and v = D(u)/theta', u^2-v^2 = K^2, so U = sqrt(u+K)*sqrt(u-K)/v has U^2 = 1 and is locally constant (Bronstein, Symbolic Integration I, Lemma 3.3.2); int (u+K)^p dx = (U/theta')*int (u+k)^(p-1/2)*(u-k)^(-1/2) du with k a free constant, and the answer is certified by branch-aware complex AD",
		tryIntegrateRotatedAmplitudePowerHyperbolic,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"inverse-function-power-rule",
		"Detected g^k·g' for an inverse trig/hyperbolic (or log) base g and applied the reverse power rule ∫g^k·g' = g^(k+1)/(k+1).",
		"the reverse power rule ∫g^k·g' dx = g^(k+1)/(k+1) is exact for any base g and any k≠-1; the displayed primitive is accepted only after the numeric derivative certificate confirms d/dx[g^(k+1)/(k+1)] = integrand, so g must genuinely be the base and the remaining factor its derivative (e.g. g=arcsin(x/a) has g'=1/√(a²−x²), which the differential-field surd representation does not otherwise identify).",
		tryIntegrateInverseFunctionPowerRule,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"symbolic-affine-cubic-rationalization",
		"Detected a rational function of one symbolic affine cube root and applied the exact genus-zero parameterization before constructing a general algebraic curve.",
		"Trager Appendix A (pages 286-292): in the simple radical extension w^3=a+b*x, x=(w^3-a)/b and dx=3*w^2/b dw. The matched C*w/(c+d*x) therefore becomes 3*C*w^3/(d*w^3+b*c-d*a) dw; exact factorization of w^3+s^3 gives the displayed linear-plus-log-plus-arctan primitive.",
		tryIntegrateSymbolicAffineCubicOverAffine,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"exponential-carrier-quadratic-denominator",
		"Detected a rational quadratic function of one exponential carrier and substituted that carrier before building an exponential tower.",
		"For u=exp(a*x+b), du=a*u dx, so C*u/(A+B*u^2) dx=(C/a) du/(A+B*u^2). Exact quadratic rational integration gives C*atan(u*sqrt(B/A))/(a*sqrt(A)*sqrt(B)); differentiation certifies the result in the constant coefficient field.",
		tryIntegrateExpCarrierQuadraticDenominator,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"primitive-logarithm-rde",
		"Detected a rational expression in the primitive monomial log(x) and tested the degree-one polynomial RDE solution before generic primitive Hermite reduction.",
		"Bronstein Chapter 7 (pages 238 and 248): primitive-monomial integration reduces the polynomial part to a coefficient-field RDE. Here D[x/(c+log(x))]=(c+log(x)-1)/(c+log(x))^2; the candidate is accepted only after symbolic differentiation against the complete numerator.",
		tryIntegratePrimitiveLogQuotient,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"sqrt-shifted-log-substitution",
		"Detected an algebraic rational function of the primitive monomial log(x) and used its exact square-root parameterization.",
		"With u=sqrt(c+log(x)), dlog(x)=2*u du and log(x)=u^2-c. Thus sqrt(c+log(x))/(x*log(x)) dx=2*u^2/(u^2-c) du, whose exact partial fraction primitive is 2*u-2*sqrt(c)*atanh(u/sqrt(c)).",
		tryIntegrateSqrtShiftedLogOverXLog,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"shifted-carrier-quadratic-radical",
		"Detected h(x)h'(x)/sqrt(c+h(x)) and integrated the outer algebraic differential before constructing the carrier tower.",
		"The substitution u=c+h gives h=u-c and du=h' dx, hence the integral is ∫(u-c)u^(-1/2)du=(2/3)u^(3/2)-2*c*u^(1/2). The matched constant-field multiplier is preserved exactly.",
		func(_ ast.Expr, v string) (string, bool) {
			// Preserve sqrt(c+h) before the global trigonometric normalizer
			// rewrites positive half-angle roots such as sqrt(1+sin(x)).
			return tryIntegrateShiftedCarrierOverSqrt(rawParsed, v)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"affine-polynomial-cosecant-squared-rde",
		"Detected an affine polynomial multiplying csc of an affine angle squared and solved the degree-one trigonometric RDE by integration by parts.",
		"For u=k*x+b and P=p0+p1*x, D(cot(u))=-k*csc(u)^2. Integration by parts gives ∫P*csc(u)^2 dx=-P*cot(u)/k+(p1/k^2)log(sin(u)).",
		tryIntegrateLinearTimesCscSquared,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"affine-polynomial-hyperbolic-rde",
		"Detected an affine polynomial times sinh or cosh of an affine symbolic-frequency argument and solved the coefficient-field RDE exactly.",
		"If u'=k is constant and P=p0+p1*x, integration by parts gives ∫P*cosh(u)dx=P*sinh(u)/k-p1*cosh(u)/k^2 and ∫P*sinh(u)dx=P*cosh(u)/k-p1*sinh(u)/k^2. This is the degree-one exponential-monomial RDE of Bronstein Chapter 7.",
		tryIntegrateAffineTimesHyperbolicSymbolic,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"affine-polynomial-hyperbolic-square-rde",
		"Detected an affine polynomial multiplying tanh or coth squared and solved the degree-one coefficient RDE by integration by parts.",
		"For affine P and u with u'=k, tanh(u)^2=1-sech(u)^2, D(tanh(u))=k*sech(u)^2, coth(u)^2=1+csch(u)^2, and D(coth(u))=-k*csch(u)^2. Integration by parts leaves only the exact logarithmic derivatives D(log(cosh(u)))=k*tanh(u) or D(log(sinh(u)))=k*coth(u).",
		tryIntegrateAffineTimesHyperbolicSquare,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"affine-hyperbolic-half-angle-rde",
		"Detected an affine numerator over 1+cosh(u) and rationalized the common hyperbolic argument with t=tanh(u/2).",
		"The identities sinh(u)=2*t/(1-t^2), cosh(u)=(1+t^2)/(1-t^2), and Dt=(u'/2)(1-t^2) reduce the integrand to a degree-one differential polynomial in x and t. The displayed primitive is the exact coefficient solution for arbitrary affine P(x) and u(x).",
		tryIntegrateAffineHyperbolicHalfAngleQuotient,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"same-slope-tangent-product",
		"Detected two affine tangent factors with the same rational slope and eliminated their algebraic dependence before constructing a tangent tower.",
		"for U'=V'=k, the exact identities tan(U)-tan(V)=sin(U-V)/(cos(U)cos(V)) and 1+tan(U)tan(V)=cos(U-V)/(cos(U)cos(V)) give tan(U)tan(V)=cot(U-V)(tan(U)-tan(V))-1; the coincident phase uses tan(U)^2=sec(U)^2-1",
		tryIntegrateSameSlopeTangentProduct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"cyclotomic-cos-quartic-radical",
		"Detected the elementary pseudo-elliptic cyclotomic quartic radical cos(theta)^2/sqrt(1+cos(theta)^2+cos(theta)^4) before broader radical probes.",
		"verified by differentiating theta+atan(cos(theta)*(1+cos(theta)^2)*sin(theta)/(1+cos(theta)^2*sqrt(1+cos(theta)^2+cos(theta)^4))), whose theta-derivative is 3*cos(theta)^2/sqrt(1+cos(theta)^2+cos(theta)^4), with affine theta handled by the chain rule",
		tryIntegrateCyclotomicCosQuarticRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryRationalizedElementary(
		"reciprocal-sqrt-binomial-rationalization",
		"Detected 1/(sqrt(A)±sqrt(B)) and applied the exact conjugate identity before constructing the algebraic compositum.",
		"verified by the field identity 1/(s1*sqrt(A)+s2*sqrt(B)) = (s1*sqrt(A)-s2*sqrt(B))/(A-B) whenever A-B is nonzero; the resulting radical-free-denominator integrand is then integrated by the existing exact elementary pipeline",
		tryRationalizeReciprocalSqrtBinomial,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"symbolic-inverse-x-sqrt-quadratic",
		"Detected K/(x*sqrt(A*x^2+B*x+C)) with A,B,C,K independent of x and integrated it by u=1/x before the generic algebraic core.",
		"with u=1/x, dx/(x*sqrt(A*x^2+B*x+C)) = -du/sqrt(C*u^2+B*u+A); applying the standard quadratic-radical primitive ∫du/sqrt(a*u^2+b*u+c)=log(2*sqrt(a)*sqrt(a*u^2+b*u+c)+2*a*u+b)/sqrt(a), valid because B^2-4*A*C is proved nonzero (the logarithm's argument times its conjugate is (B^2-4*A*C)/x^2), gives the displayed logarithmic primitive by the chain rule",
		tryIntegrateInvVarSqrtSymbolicQuadratic,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"inv-sqrt-quadratic-complete-square",
		"Detected a reciprocal quadratic-root family and completed the square before the broader Euler quadratic-radical route.",
		"verified by completing the square ax^2+bx+c = a(x+b/(2a))^2 + (c-b^2/(4a)), reducing the primitive to the standard log/arcsinh or arcsin form for reciprocal square roots of quadratics",
		func(_ ast.Expr, v string) (string, bool) {
			return tryIntegrateSqrtQuadraticGeneral(rawParsed, v)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"symmetric-quadratic-branch-pole-reduction",
		"Detected a polynomial over a repeated odd half-integer power of c+a*x^2 and applied exact branch-factor Hermite reduction in the algebraic constant coefficient field.",
		"Trager Appendix A.2.2 (page 291): repeated factors of the radical polynomial are removed by solving the branch-factor congruence before degree reduction. For Q=c+a*x^2 this specializes to J(n,m)=J(n-2,m-1)/a-c*J(n-2,m)/a and J(0,m)=x/((2m-1)c*Q^(m-1/2))+(2m-2)J(0,m-1)/((2m-1)c); exact Laurent-polynomial coefficient arithmetic proves the returned finite recurrence.",
		func(_ ast.Expr, v string) (string, bool) {
			return tryIntegratePolynomialOverSymmetricQuadraticHighPole(rawParsed, v)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"polynomial-over-const-minus-x2-sqrt",
		"Detected P(x)/sqrt(c-x^2) and integrated it by the exact sine-power recurrence before Chebyshev/Euler fallback formatting.",
		"with x=sqrt(c)*sin(theta), x^n dx/sqrt(c-x^2)=c^(n/2) sin(theta)^n dtheta; the recurrence I_n=-x^(n-1)*sqrt(c-x^2)/n+((n-1)c/n)I_(n-2), with I_0=arcsin(x/sqrt(c)) and I_1=-sqrt(c-x^2), proves the displayed primitive term by term",
		func(_ ast.Expr, v string) (string, bool) {
			return tryIntegratePolynomialOverSqrtConstMinusXSquared(rawParsed, v)
		},
	); ok {
		return outcome, true
	}
	// The certified Ch. 5 decomposition runs BEFORE the Euler chart wherever its guarded gate
	// (rationalizedDenominatorHasExplicitOffCurvePole: a coprime denominator factor of degree >= 2,
	// i.e. a repeated linear or an irreducible quadratic off-curve pole) holds. That is exactly the
	// family the Euler route otherwise takes first. The decomposition is Hermite-reduced and
	// certified in its own right, while the chart form carries powers of the chart variable that the
	// verifier then pays for (186 s versus milliseconds for the RUBI member
	// (1-2x)^(5/2)/((2+3x)^2 sqrt(3+5x)); Ferratica-yhg4, -pxlv). Simple off-curve poles keep
	// today's order, and the later candidate of the same name below is left in place.
	if outcome, ok := tryElementaryTheoremOnly(
		"bounded-rational-sqrt-quadratic-decomposition",
		"Detected R(x,sqrt(a*x^2+b*x+c)) with a bounded quadratic radical and applied the certified quadratic-curve decomposition before the generic algebraic core.",
		"Bronstein Ch. 5 reduces R(x,y), y^2=Q_2(x), to R0(x)+R1(x)y on a genus-zero quadratic curve; the rational part is integrated over Q(x), and the y-part is reduced to polynomial-over-sqrt plus simple-pole primitives, each verified by the standard d(P(x)*sqrt(Q)) and logarithmic/arcsin simple-pole identities",
		tryIntegrateSqrtQuadraticRealPolePreempt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"rational-sqrt-quadratic-euler",
		"Detected R(x,sqrt(a*x^2+b*x+c)) and integrated it by exact Euler/canonical quadratic-radical reduction before the generic algebraic core.",
		"verified by the classical Euler substitutions and canonical completed-square reduction for R(x,sqrt(quadratic)): the substitution rationalizes the quadratic radical, the recursive rational/canonical primitive is exact, and the final back-substitution is certified by the chain rule",
		func(expr ast.Expr, variable string) (string, bool) {
			return tryIntegrateRationalOfSqrtQuadraticWithWork(expr, variable, opts.routeWorkContext())
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnlyVerified(
		"reciprocal-quartic-substitution",
		"Reduced a reciprocal quartic by t=x+delta/x over the exact coefficient field, then integrated its quadratic-radical image.",
		"verified by g=x^2*Q(t), t=x+delta/x, exact conjugate invariance of R*x/(x^2-delta), the quadratic-image primitive, and signed transport sqrt(Q(t))=sqrt(g)/x; an affine pole is translated to zero before the reciprocal quadratic-root primitive",
		func(_ ast.Expr, v string) (string, bool) {
			return tryIntegrateReciprocalQuarticRadical(rawParsed, v)
		},
		// Ship only a certified answer (Ferratica-sfql): the exact field certificate where it
		// applies (at most two symbolic parameters), otherwise the branch-aware complex-AD check,
		// which samples the parameters as well. Neither certifying is a decline, not a verdict.
		func(formatted string) *VerificationResult {
			if cert, _, ok := exactFieldCertificateForShippedString(expr, formatted, variable); ok {
				return cert
			}
			return verifyHypergeometricAnswerByComplexAD(expr, formatted, variable)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"quadratic-radical-quotient-atanh",
		"Detected R(x)*sqrt(A(x))/sqrt(B(x)) with quadratic A,B and integrated it as a finite sum of logarithmic differentials on the quadratic-extension curve.",
		"for each rational pole p of R, the [1/1] Pade approximant h=u/v to sqrt(B/A) at p is constructed so B*v^2-A*u^2=C*(x-p)^4; therefore d atanh(h*sqrt(A/B)) has only that logarithmic pole, and the returned coefficients are solved by exact rational-function matching",
		tryIntegrateQuadraticRadicalQuotientAtanh,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"radical-sum-log-derivative",
		"Detected D(log(c+sum eps_i*sqrt(q_i(x)))) for a sum of quadratic radicals before constructing the full algebraic compositum.",
		"verified by the exact radical-compositum identity D(log H)=H'/H; for H=c+sum eps_i*sqrt(q_i), the rationalized derivative is (1/2*sum eps_i*q_i'*sqrt(q_i)*prod_{j!=i}q_j)/(prod_i q_i*H), and the candidate is accepted only after exact cross-multiplication in the shared radical field",
		func(_ ast.Expr, v string) (string, bool) {
			// Preserve the exact logarithmic-derivative certificate before
			// normalization distributes an additive numerator and cancels its
			// common radical factors. The distributed form is equivalent but
			// obscures H'/H and is substantially more expensive to reconstruct.
			if formatted, ok := tryIntegrateRadicalSumLogDerivative(rawParsed, v); ok {
				return formatted, true
			}
			return tryIntegrateRadicalSumLogDerivative(parsed, v)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"log-xsquared-sqrt-c-minus-xsquared",
		"Detected log(x^2+sqrt(c-x^2)) and integrated it by integration by parts plus Euler's second substitution on the quadratic radical sub-integral.",
		"verified by the exact identity x=-2*sqrt(c)*t/(1+t^2), sqrt(c-x^2)=sqrt(c)*(1-t^2)/(1+t^2): after integration by parts, the remaining algebraic sub-integral reduces to a rational function with denominator (t^2+1)^2*(t^4-4*sqrt(c)*t^2-1), whose partial fractions give the displayed log/arctan primitive",
		tryIntegrateLogXSquaredPlusSqrtCMinusXSquared,
	); ok {
		return outcome, true
	}
	// lcm-radical-basevar runs BEFORE the radical-compositum candidates: a same-base tower
	// (every radical a pure power of the bare variable, e.g. the RUBI P1 input
	// 1/((-1)/x^(1/3)+sqrt(x))) is a SIMPLE radical extension in disguise, and the single
	// u=x^(1/n) substitution yields a fully explicit, numerically verifiable primitive. The
	// Kummer route can also integrate such inputs (monomial-radicand certificates) but
	// decomposes into pieces whose compact root-sum forms are strictly worse for display and
	// downstream verification; it remains the owner of genuinely independent radicands.
	if outcome, ok := tryElementary(
		"lcm-radical-basevar",
		"Detected a mixed base-variable radical family and reduced the compositum of radicals to a single simple radical extension using the least common multiple substitution before exact base-field integration.",
		"Trager Appendix A.1 (page 287): a compositum of simple radical extensions decomposes termwise, and each term lies in a differentially isomorphic simple radical extension of degree at most the least common multiple of the radical indices. Here x=u^n with n=lcm of the radical indices reduces the integrand to an exact rational function in u; when the reduced denominator is high-degree and squarefree, the code then applies the exact simple-root residue sum Σ R(z)/Q'(z)·log(u-z).",
		tryIntegrateLCMRadicalBaseVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryRootSum(
		"shifted-linear-power-radical",
		"Detected fractional powers of a single shifted linear base (x-a)^k and reduced them by the exact genus-0 substitution u=(x-a)^(1/q) to a rational integral (root-sum log part from the exact rational core; explicit results numerically verified inside the candidate).",
		tryIntegrateShiftedLinearPowerRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryRootSum(
		"single-affine-radical-rational",
		"Detected a rational function of one affine radical w^q=a+b*x and applied the exact genus-0 parametrization x=(w^q-a)/b, dx=q*w^(q-1)/b dw before verified rational integration.",
		func(candidate ast.Expr, v string) (string, bool) {
			// Chebyshev's differential-binomial solver is complete for its family
			// and owns the established canonical output. This broader genus-zero
			// rationalizer handles the remaining one-affine-radical expressions.
			if _, chebyshev := matchChebyshevBinomialIntegrand(candidate, v); chebyshev {
				return "", false
			}
			return tryIntegrateSingleAffineRadicalRational(candidate, v)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-radical-quotient-lcm",
		"Detected fractional powers of two affine bases and reduced the dependent radical compositum to a single quotient radical before exact rational integration.",
		"Trager Appendix A.1 (page 287): a compositum of simple radical extensions decomposes termwise, and each term lies in a differentially isomorphic simple radical extension of degree at most the least common multiple of the radical indices. For two non-proportional affine bases A=a+b*x and B=c+d*x, t=(B/A)^(1/n) gives x=(c-a*t^n)/(b*t^n-d) and dx=n*(a*d-b*c)*t^(n-1)/(b*t^n-d)^2 dt. The candidate accepts only when the common radical cancels and the transformed integrand is a rational function of t, after which rational integration is exact.",
		// The lcm route is keyed on the quotient of two affine radicals, which the square-class
		// merge (Ferratica-v33p) folds into one sqrt. It is certified where it applies
		// (t=(B/A)^(1/n), Trager App. A.1), so it must see the shape BEFORE the merge; the merged
		// form is only a fallback.
		func(candidate ast.Expr, v string) (string, bool) {
			if out, ok := tryIntegrateAffineRadicalQuotientLCM(parsedUnmerged, v); ok {
				return out, true
			}
			return tryIntegrateAffineRadicalQuotientLCM(candidate, v)
		},
	); ok {
		return outcome, true
	}
	traceKummerRouteDiagnostic(parsed, variable, structured, user)
	if outcome, ok := tryElementaryTheoremOnly(
		"separable-radical-sum",
		"Detected a rational combination of several independent square roots sqrt(g_i(x)) that decomposes additively (no sqrt(g_i)*sqrt(g_j) cross terms) and integrated each single-radical part in its own quadratic extension before the compositum algebraic integrator.",
		"By linearity of integration, an integrand a_0(x)+sum_i a_i(x)*sqrt(g_i(x)) over the compositum of independent quadratic extensions Q(x)(sqrt(g_i)) is integrated radical-by-radical: each a_i(x)*sqrt(g_i(x)) in Q(x)(sqrt(g_i)) and a_0(x) in Q(x); summing gives the primitive. This avoids the high-genus degree-2^n compositum curve. Certified by exact per-piece integration and a finite-difference numeric check.",
		tryIntegrateSeparableRadicalSum,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"logarithmic-derivative",
		"Detected an exact logarithmic derivative D(g)/g before constructing the full differential-field tower.",
		"verified by symbolic differentiation and simplification over the parameter field: numerator - c*D(denominator) = 0 with D(c)=0, hence ∫c*D(g)/g dx = c*log(g)",
		tryIntegrateExactLogDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"chain-rule",
		"Detected a direct chain-rule antiderivative before constructing a larger differential-field tower.",
		"verified by the exact chain rule ∫f(g(x))g'(x) dx = F(g(x)) for the matched outer derivative family",
		tryIntegrateChainRule,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"inverse-trig-cofunction-product",
		"Detected arcsin(x)*arccos(x) and applied arccos(x)=pi/2-arcsin(x) with exact integration by parts.",
		"verified by arccos(x)=pi/2-arcsin(x), ∫arcsin(x)dx=x*arcsin(x)+sqrt(1-x^2), and ∫arcsin(x)^2dx=x*arcsin(x)^2+2*arcsin(x)*sqrt(1-x^2)-2*x",
		tryIntegrateArcsinArccosProduct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"arcsin-x-over-sqrt-one-minus-x-squared",
		"Detected arcsin(x/sqrt(1-x^2)) before algebraic inverse-trig field construction and integrated it by parts.",
		"with u=arcsin(x/sqrt(1-x^2)), the remaining integral is x/((1-x^2)*sqrt(1-2*x^2)), reduced by v=sqrt(1-2*x^2) to -arctan(v)",
		tryIntegrateArcsinXOverSqrtOneMinusXSquared,
	); ok {
		return outcome, true
	}
	trySpecial := func(method, description, theoremDetails string, builder func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		formatted, ok := builder(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" {
			return nil, false
		}
		// The builders assemble their answer from text pieces: (exp(x))*log(x) + ((((-(1)))))*(Ei(x)),
		// (...)/(1), - 1*exp(x). TidyDisplayString reprints it by exact field identities only, and it
		// runs BEFORE verification so that the string verified is the string printed.
		formatted = TidyDisplayString(formatted)
		ver, declineHard := preExactCandidateVerify(expr, formatted, variable)
		// AcceptsUnskipped keeps shipping what shipped before the typed verdict (a route
		// recomputation or pending-review record is not a skip). It is NOT a certificate, so
		// Certificate.Verified follows ver.Certifies() and the Semantics label is classified from the
		// record below (Ferratica-m3xp8, as the 6mvdk trig-carrier swap does).
		if declineHard || !ver.AcceptsUnskipped() {
			return nil, false
		}
		// This route already requires a genuine verification, but some of those are circular
		// VerifyByDifferentiation theorem shortcuts; the independent refuter can only decline
		// (Ferratica-23vv).
		if refuted, detail := preExactIndependentRefutation(expr, formatted, variable, nil); refuted {
			opts.routeWorkContext().recordRefutation(expr, formatted, detail)
			return nil, false
		}
		tracePushBoth(structured, user, "Structured Pre-Exact Special-Function Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", "Accepted before exact-core integration as a direct special-function closed form.", formatted)
		if theoremDetails != "" {
			traceAddStepBoth(structured, user, "Source theorem", theoremDetails, "")
		}
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       theoremDetails,
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	trySpecialTheoremOnly := func(method, description, theoremDetails string, builder func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		formatted, ok := builder(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" || theoremDetails == "" {
			return nil, false
		}
		// As in trySpecial: tidied before the acceptance gate, which refutes the printed string.
		formatted = TidyDisplayString(formatted)
		// Acceptance gate (Ferratica-23vv). This route was honestly marked Skipped but still
		// hard-coded Status Success and Verified=true. An allowlisted method now ships as a theorem
		// certificate (Valid, not Skipped, the independent verification recorded as inconclusive);
		// every other special-function theorem-only route declines.
		dec := acceptPreExactCandidate(preExactAcceptance{
			Work:           opts.routeWorkContext(),
			Method:         method,
			TheoremDetails: theoremDetails,
			Expr:           expr,
			Formatted:      formatted,
			Variable:       variable,
		})
		if !dec.Accepted {
			if repaired, ok := repairRefutedCandidate(dec, expr, formatted, variable, opts); ok {
				return repaired, true
			}
			return nil, false
		}
		ver := dec.Verification
		tracePushBoth(structured, user, "Structured Pre-Exact Special-Function Candidate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Candidate", "Accepted before exact-core integration by an exact special-function recurrence.", formatted)
		traceAddStepBoth(structured, user, "Source theorem", theoremDetails, "")
		traceAddStepBoth(structured, user, "Acceptance", dec.Reason, "")
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-preexact-candidate",
				Method:       method,
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       theoremDetails,
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	tryNonElementary := func(method, description, theoremDetails string, classifier func(ast.Expr, string) (string, bool)) (*IntegrationOutcome, bool) {
		formatted, ok := classifier(parsed, variable)
		if !ok || strings.TrimSpace(formatted) == "" {
			return nil, false
		}
		tracePushBoth(structured, user, "Structured Pre-Exact Non-Elementary Certificate")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Conclusion", "Recognized before exact-core integration as a family with no elementary antiderivative over the working differential field.", formatted)
		if theoremDetails != "" {
			traceAddStepBoth(structured, user, "Certificate", theoremDetails, "")
		}
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusNonElementary,
			Formatted:      formatted,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine: "service-preexact-candidate",
				Method: method,
				Reason: theoremDetails,
			},
			Trace:       structuredTraceEntries(structured),
			Assumptions: assumptions,
			Extensions:  extensions,
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		return outcome, true
	}
	tryUnsupported := func(method, description, reason string) (*IntegrationOutcome, bool) {
		tracePushBoth(structured, user, "Structured Pre-Exact Unsupported Family")
		traceAddStepBoth(structured, user, "Method", description, "")
		traceAddStepBoth(structured, user, "Conclusion", reason, "Non-elementary integral")
		tracePopBoth(structured, user)
		outcome := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusUnsupported,
			Formatted:      "Non-elementary integral",
			UsedHeuristics: true,
			Assumptions:    assumptions,
			Extensions:     extensions,
			Residuals: []IntegrationResidual{{
				Expr:     formatExpr(parsed),
				Variable: variable,
				Reason:   reason,
			}},
			Certificate: &IntegrationCertificate{
				Engine: "service-preexact-candidate",
				Method: method,
				Reason: reason,
			},
			Trace: structuredTraceEntries(structured),
		}
		if outcome.Certificate != nil {
			outcome.Certificate.TraceEntries = len(outcome.Trace)
		}
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"trig-symbolic-appell-rde",
		"Proved the symbolic trig-power family non-elementary by rational RDE pole orders, then formed its AppellF1 primitive.",
		"Bronstein Theorem 5.9.1 (5.16): for indeterminate p and rational q that is not a positive integer, a rational RDE solution has no finite poles, must vanish at both complementary trig branch points, and must have degree 1 at infinity. These requirements contradict one another. The AppellF1 derivative identity is NIST 16.13.1; the original/image differential ratio transports principal powers.",
		trigSymbolicRDEPrimitive,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"trig-symbolic-rational-appell-rde",
		"Proved the symbolic trig-power rational family non-elementary, then reduced its affine poles to AppellF1 primitives.",
		"Bronstein Theorem 5.9.1 (5.16): for an indeterminate trig exponent and a rational cofactor with constant nonzero numerator, the rational RDE solution has no finite poles, must vanish at both complementary branch points, and must have degree 1. Certified partial fractions reduce every affine pole and multiplicity to the NIST 16.13.1 Appell primitive, with the original branch factors retained.",
		trigSymbolicRationalRDEPrimitive,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecialTheoremOnly(
		"hyperexponential-polynomial-ei-rde",
		"Detected exp(g(x)) times a rational function and solved the valuation-bounded polynomial-plus-Ei RDE over Q(x) by exact linear algebra.",
		"The defining identity D(Ei(g))=exp(g)*g'/g reduces the ansatz P*exp(g)+c*Ei(g) to the exact rational equation R=P'+g'P+c*g'/g. The implementation solves its coefficient system over Q with exact Gaussian elimination and emits a result only when every coefficient equation is satisfied; this is the exponential-monomial RDE framework of Bronstein Chapter 7 (pages 238 and 248).",
		func(candidate ast.Expr, v string) (string, bool) {
			if !hasNonlinearRationalHyperexpPhase(candidate, v) {
				return "", false
			}
			return tryIntegrateHyperexpPolynomialEiRDE(candidate, v)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecialTheoremOnly(
		"sine-integral-logarithmic-carrier",
		"Detected sin(u(x))*u'(x)/u(x) and applied the defining sine-integral pullback before broader special-function candidate generation.",
		"By definition D(Si(u))=sin(u)*u'/u. The remaining multiplier is required to be constant in the working differential field and is recovered exactly before constructing the candidate.",
		tryIntegrateSinCarrierSi,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecialTheoremOnly(
		"power-sine-incomplete-gamma",
		"Detected x^m*sin(x^n) and applied its exact Mellin pullback to upper incomplete gamma functions before the generic Ei/Si candidate search.",
		"Writing sin(z)=(exp(i*z)-exp(-i*z))/(2*i), substituting z=x^n, and using d Gamma(s,z)/dz=-z^(s-1)exp(-z) gives the displayed conjugate incomplete-gamma combination with s=(m+1)/n. This identity is exact for symbolic constant m,n on each chosen branch.",
		tryIntegratePowerSineGammaInc,
	); ok {
		return outcome, true
	}

	if outcome, ok := tryRootSum(
		"rational-root-sum-xn-plus-1",
		"Detected P(x)/(x^n+1) and used the exact simple-root partial-fraction sum to avoid the expensive resultant path: a numerator of degree < n goes straight into the residue sum, and otherwise the quotient of P by x^n+1 is integrated as a polynomial and only the proper remainder enters the sum.",
		tryIntegrateOneOverXnPlusOneSymbolicSum,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryRootSum(
		"rational-root-sum-xn-minus-1",
		"Detected (x-1)/(x^n-1) and used the exact simple-root partial-fraction sum to avoid the expensive resultant path.",
		tryIntegrateXMinusOneOverXnMinusOneSymbolicSum,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryRootSum(
		"rational-simple-linear-factors",
		"Detected a proper rational function over a symbolic constant field whose denominator is already split into distinct linear factors, and used the exact residue partial-fraction formula.",
		func(e ast.Expr, v string) (string, bool) {
			return tryIntegrateRationalOverSimpleLinearFactors(e, v, opts.Params)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryRootSum(
		"rational-simple-root-symbolic-leading",
		"Detected a proper rational function over a symbolic constant field with a squarefree denominator and used the exact simple-root residue formula P(z)/Q'(z).",
		tryIntegrateProperRationalSimpleRootSymbolicSum,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"affine-monomial-power-pullback",
		"Detected a finite combination of rational powers of one common affine monomial a+b*x^n and reduced it by the exact composite substitution u=a+b*x^n.",
		"With u=a+b*x^n and du=b*n*x^(n-1)dx, the matcher removes the Jacobian factor exactly, replaces every residual x^n by (u-a)/b, and accepts only when no x remains. The transformed simple-radical integral must return a structured verified certificate before the exact AST back-substitution. This is the finite-sum extension of Chebyshev's differential-binomial Cases 1 and 2 (Special Techniques for Solving Integrals §1.4).",
		tryIntegrateAffineMonomialPullback,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"power-pullback-substitution",
		"Detected x^m*F(x^n), with n dividing m+1, and reduced it by the exact monomial pullback u=x^n before algebraic curve construction.",
		"verified by u=x^n and du=n*x^(n-1)dx; n is selected only from divisors of the exact numerator valuation m+1, and every remaining variable exponent is proved divisible by n before substitution",
		// A stage of THIS request: the delegated sqrt-quadratic image keeps its deadline and work.
		func(e ast.Expr, v string) (string, bool) { return tryIntegratePowerPullbackSubstitutionIn(e, v, opts) },
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"log-power-rational-substitution",
		"Detected F(x^n)/x and reduced it by the exact logarithmic monomial substitution u=x^n before the heavier integration pipeline.",
		"verified by u=x^n and du/(n*u)=dx/x, so the integral becomes (1/n)*∫F(u)/u du",
		opts.routeWorkContext().logPowerRationalSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"degree6-real-binomial-rational",
		"Detected the real degree-6 binomial rational family k/(a*x^6+b) with positive ratio b/a and applied the explicit arctan/log partial-fraction formula before the exact rational base-case.",
		"verified by the real quadratic factorization x^6+1=(x^2+1)(x^2+sqrt(3)*x+1)(x^2-sqrt(3)*x+1) after affine scaling x=alpha*t with alpha=(b/a)^(1/6)",
		tryIntegrateInvDegree6BinomialReal,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"primitive-log-square",
		"Detected a primitive log-square substitution family before the primitive residue-reduction path.",
		"",
		tryIntegratePrimitiveLogSquare,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"quadratic-chain-log",
		"Detected the substitution family c*g(x)*g'(x)/(1±g(x)^2) before the primitive residue-reduction path.",
		"verified by the substitution u=g(x), reducing the integral to c*∫u/(1±u^2) du = (c/2)log(1±u^2) up to the sign determined by the quadratic denominator",
		tryIntegrateQuadraticChainLog,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"arc-unit-denominator-chain",
		"Detected the inverse-trig Euler-substitution family c*u'(x)/(u(x)+sqrt(1-u(x)^2)) before algebraic Hermite reduction.",
		"verified by the substitution u=sin(theta), so du=cos(theta)dtheta and ∫du/(u+sqrt(1-u^2)) = (1/2)arcsin(u) + (1/2)log(u+sqrt(1-u^2))",
		tryIntegrateArcUnitDenominatorChain,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"parametric-quadratic-radical",
		"Detected a parametric quadratic-radical family with roots at symbolic endpoints and applied the exact completing-the-square/Euler-substitution primitive.",
		"verified by differentiating the standard primitives for sqrt((b-x)(x-a)), 1/sqrt((b-x)(x-a)), and sqrt((a+x)/(a-x))",
		tryIntegrateParametricQuadraticRadicalRubi,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"bounded-rational-sqrt-quadratic-decomposition",
		"Detected R(x,sqrt(a*x^2+b*x+c)) with a bounded quadratic radical and applied the certified quadratic-curve decomposition before the generic algebraic core.",
		"Bronstein Ch. 5 reduces R(x,y), y^2=Q_2(x), to R0(x)+R1(x)y on a genus-zero quadratic curve; the rational part is integrated over Q(x), and the y-part is reduced to polynomial-over-sqrt plus simple-pole primitives, each verified by the standard d(P(x)*sqrt(Q)) and logarithmic/arcsin simple-pole identities",
		tryIntegrateSqrtQuadraticCertifiedPreempt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"dependent-log-affine",
		"Detected the dependent logarithmic family 1/(x*log(x)*log(c*x)) before primitive residue reduction.",
		"verified by the substitution u=log(x), so log(c*x)=u+log(c) and ∫du/(u(u+log(c)))=(1/log(c))(log(u)-log(u+log(c)))",
		tryIntegrateReciprocalLogLogAffine,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"hyperbolic-elementary-specials",
		"Detected a direct elementary hyperbolic family before the exact-core hyperbolic rewrite.",
		"verified by exact hyperbolic identities together with direct substitutions such as u=sinh(x), u=cosh(x), and power-reduction formulas for sinh/cosh/tanh",
		tryIntegrateHyperbolicElementarySpecials,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"exp-times-hyperbolic",
		"Detected exp(a*x)*sinh(b*x) or exp(a*x)*cosh(b*x) and integrated it through the exact exponential splitting identities before the exact-core hyperbolic rewrite.",
		"verified by sinh(u)=(exp(u)-exp(-u))/2 and cosh(u)=(exp(u)+exp(-u))/2, reducing the integral to a sum of elementary exponential integrals",
		tryIntegrateExpTimesHyperbolic,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"exp-poly-trig",
		"Detected c^x*P(x)*sin(b*x) or c^x*P(x)*cos(b*x) (polynomial-weighted exponential-times-trig) and integrated it through the exact undetermined-coefficients ansatz before the hyperexponential Risch path.",
		"Bronstein §5.9 (Thm 5.9.1, eq. 5.16): for a hyperexponential carrier with Dt/t=k, the primitive of P(x)*t*trig(b*x) is t*(A(x)*sin(b*x)+B(x)*cos(b*x)) with A,B solving A'+k*A-b*B=P_sin and B'+k*B+b*A=P_cos, solved degree-by-degree via the regular 2x2 system (det k^2+b^2). The candidate is certified by an exact finite-difference numeric check; this avoids the symbolic-coefficient blow-up of the general hypertangent/RDE cancellation-verification path for symbolic carriers such as d^x.",
		tryIntegrateExpPolyTrig,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"exp-of-arcsin-chain",
		"Detected exp(arcsin(g(x)))*g'(x) and integrated it through the exact u=g(x), u=sin(theta) substitution before the exact-core mixed transcendental path.",
		"verified by u=g(x), u=sin(theta), so du=cos(theta)dtheta and ∫e^theta cos(theta) dtheta = (1/2)e^theta(sin(theta)+cos(theta))",
		tryIntegrateExpOfArcsinChain,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"exp-of-arcsin-polynomial-over-sqrt-chain",
		"Detected exp(a*arcsin(x))*P(x)/sqrt(1-x^2) before the hyperexponential Risch path.",
		"using theta=arcsin(x), dx/sqrt(1-x^2)=dtheta, and x=sin(theta), the integral reduces exactly to ∫exp(a*theta)*P(sin(theta))dtheta; the polynomial coefficients are solved by the exact exp-times-sine recurrence",
		tryIntegrateExpArcsinPolynomialOverSqrt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"exp-of-arctan-linear-sqrt-chain",
		"Detected exp(a*arctan(x))*(b*x+c)/(1+x^2)^(3/2) before the hyperexponential Risch path.",
		"using theta=arctan(x), dx=(1+x^2)dtheta, x/sqrt(1+x^2)=sin(theta), and 1/sqrt(1+x^2)=cos(theta), the integral reduces exactly to ∫exp(a*theta)*(b*sin(theta)+c*cos(theta))dtheta",
		tryIntegrateExpArctanLinearOverQuadraticSqrt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"arcsec-quartic-root-ibp",
		"Detected c*x^3*arcsec(x)/sqrt(x^4-1) before the algebraic log-part residue path.",
		"with w=arcsec(x) and dv=x^3/sqrt(x^4-1)dx, integration by parts gives (1/2)sqrt(x^4-1)arcsec(x)-(1/2)∫sqrt(x^4-1)/(x^2*sqrt(1-1/x^2))dx using the principal D arcsec(x)=1/(x^2*sqrt(1-1/x^2)); with T=sqrt(x^4-1)/(x*sqrt(1-1/x^2)), T^2=x^2+1, the remainder is (1/2)T+(1/4)log((T-1)/(T+1))",
		tryIntegrateArcsecQuarticRootIBP,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"arctan-sqrt-sec-minus-one-sin",
		"Detected arctan(sqrt(sec(theta)-1))*sin(theta) before the Phase 4 algebraic/inverse-trig candidate search.",
		"with c=cos(theta) and y=sqrt(sec(theta)-1), -∫atan(y)dc reduces to ∫2*y*atan(y)/(1+y^2)^2 dy = (1/2-cos(theta))*atan(y)+(1/2)*cos(theta)*y, with affine theta handled by the chain rule",
		tryIntegrateArctanSqrtSecMinusOneTimesSin,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"exp-one-plus-cancellation",
		"Detected (1+u+s*x*u)/(1+u)^2 with u=exp(s*x+c) and applied the exact cancellation primitive before the hyperexponential Risch fallback.",
		"with u=exp(s*x+c), d(x*u/(1+u))/dx = u/(1+u)+s*x*u/(1+u)^2 and ∫(1-u)/(1+u)dx = x-(2/s)log(1+u)",
		tryIntegrateExpOnePlusCancellation,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"inverse-cot-exponential-reciprocal",
		"Detected acot(u)/u with u=exp(a*x+b) or e^(a*x+b) and applied exact exponential substitution plus integration by parts.",
		"with u=exp(a*x+b), dx=du/(a*u), so ∫acot(u)/u dx=(1/a)∫acot(u)/u^2 du=-(1/a)acot(u)/u-x+(1/(2a))log(1+u^2) up to an additive constant",
		tryIntegrateAcotExpOverExp,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"exp-rational-substitution",
		"Detected exp(m*(a*x+b))*Q / P(exp(a*x+b)) and applied the exact exponential substitution before hyperexponential Risch fallback.",
		"with u=exp(a*x+b), dx=du/(a*u), so c*exp(m*(a*x+b))/P(exp(a*x+b)) reduces to the exact rational integral (c/a)∫u^(m-1)/P(u)du",
		tryIntegrateExpRationalSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"linear-times-trig-ibp",
		"Detected x*sin(a*x) or x*cos(a*x) and applied the exact integration-by-parts formula before the hypertangent/Weierstrass pipeline.",
		"verified by the exact identities ∫x*sin(a*x) dx = -x*cos(a*x)/a + sin(a*x)/a^2 and ∫x*cos(a*x) dx = x*sin(a*x)/a + cos(a*x)/a^2",
		tryIntegrateLinearTimesTrigIBP,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-square-over-affine-square",
		"Detected c*T(u)^2/(a+b*T(u)^2), T in {sin,cos}, before the hypertangent path and integrated it by the tangent substitution.",
		"verified by T^2/(a+b*T^2)=1/b-a/(b*(a+b*T^2)) and the exact tangent substitution for the reciprocal term",
		tryIntegrateTrigSquareOverAffineSquare,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-square-times-affine-trig-product",
		"Detected c*T(u)^2*Q(v), with affine u and v, before the Weierstrass/hypertangent path.",
		"verified by sin^2(u)=(1-cos(2u))/2, cos^2(u)=(1+cos(2u))/2, and the exact product-to-sum identities for Q(v)*cos(2u)",
		tryIntegrateTrigSquareTimesAffineTrigProduct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-quotient-power-reduction",
		"Detected c*sin(u)^n/cos(u)^n or c*cos(u)^n/sin(u)^n with affine u before the Weierstrass/hypertangent path.",
		"verified by reducing to tan(u)^n or cot(u)^n and applying the exact recurrences ∫tan^n(u)dx=tan(u)^(n-1)/(u'(n-1))-∫tan^(n-2)(u)dx and ∫cot^n(u)dx=-cot(u)^(n-1)/(u'(n-1))-∫cot^(n-2)(u)dx",
		tryIntegrateTrigQuotientPowerReduction,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"sin-over-sqrt-one-minus-sin-six",
		"Detected sin(x)/sqrt(1-sin(x)^6) before the hypertangent/algebraic path and applied the Charlwood elementary reduction.",
		"the substitution chain behind the Charlwood primitive differentiates (1/(2*sqrt(3)))*atanh(sqrt(3)*cos(x)*(1+sin(x)^2)/(2*sqrt(1-sin(x)^6))) back to sin(x)/sqrt(1-sin(x)^6) on each regular branch",
		tryIntegrateSinOverSqrtOneMinusSinSixCharlwood,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"reciprocal-sin-cos-sqrt2",
		"Detected 1/(sqrt(2)+sin(theta)+cos(theta)) and applied the exact phase-shift reduction before Weierstrass and special-function candidate verification.",
		"using sin(theta)+cos(theta)=sqrt(2)*sin(theta+pi/4), the integral reduces to (1/sqrt(2))*∫dtheta/(1+sin(theta+pi/4)) = (tan(theta+pi/4)-sec(theta+pi/4))/sqrt(2), with affine theta handled by the chain rule",
		tryIntegrateReciprocalSinCosPlusSqrt2,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-quotient-rationalized",
		"Detected sqrt(1+x)/(x+sqrt(1+sqrt(1+x))) before algebraic residue formatting and reduced it by exact nested-radical substitutions.",
		"with u=sqrt(1+x) and v=sqrt(1+u), the integrand becomes the rational function 4*v - 4/(v^2+v-1), whose elementary antiderivative is 2*v^2 - (4/sqrt(5))*log((2*v+1-sqrt(5))/(2*v+1+sqrt(5)))",
		tryIntegrateSqrtOnePlusVarOverVarPlusSqrtOnePlusSqrtOnePlusVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-reciprocal-quartic-rationalized",
		"Detected 1/(x±sqrt(1+sqrt(1+x))) before algebraic residue formatting and reduced it by exact nested-radical substitutions.",
		"with v=sqrt(1+sqrt(1+x)), x=v^4-2*v^2 and dx=4*v*(v^2-1)dv; after cancelling the removable factor the plus/minus cases reduce to 4*(v+1)/(v^2+v-1) and 4*(v-1)/(v^2-v-1), whose discriminant-5 quadratic partial fractions give the displayed logarithms",
		tryIntegrateReciprocalVarPlusMinusSqrtOnePlusSqrtOnePlusVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"reciprocal-asinh-nested-radical-rationalized",
		"Detected 1/(1+sqrt(x+sqrt(1+x^2))) before algebraic residue formatting and reduced it by exact genus-zero rationalization.",
		"with u=x+sqrt(1+x^2) and v=sqrt(u), one has x=(u-1/u)/2 and dx=(1+u^-2)du/2, so the integral becomes the rational integral ∫(v+v^-3)/(1+v)dv = v+1/v-1/(2v^2)+log(v)-2log(1+v); substituting back gives the displayed primitive by the chain rule",
		tryIntegrateReciprocalOnePlusSqrtVarPlusSqrtOnePlusVarSquared,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"shifted-nested-radical-pole-reduction",
		"Detected sqrt(x+sqrt(1+x))/x^2 before algebraic Hermite reduction and removed the double pole by an exact derivative split.",
		"with s=sqrt(1+x) and r=sqrt(x+s), D(r/x)=(2*s+1)/(4*x*s*r)-r/x^2; hence the integral is 1/4 times the conic-rationalized primitive of (1+2*s)/(x*s*r), namely -atan((3+s)/(2r))+3*atanh((1-3*s)/(2r)), minus r/x",
		tryIntegrateSqrtShiftedNestedRadicalOverVarSquared,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"reciprocal-shifted-nested-radical-pole-reduction",
		"Detected sqrt(1/x+sqrt(1+1/x)) before algebraic tower construction and applied u=1/x to the shifted nested-radical pole reduction.",
		"with u=1/x and F'(u)=sqrt(u+sqrt(1+u))/u^2, dx=-du/u^2 gives ∫sqrt(1/x+sqrt(1+1/x))dx=-F(1/x), using the same exact derivative split as the shifted nested-radical pole reduction",
		tryIntegrateReciprocalSubstitutionSqrtShiftedNestedRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"nested-radical-quadratic-denominator-rationalized",
		"Detected sqrt(x+sqrt(1+x))/((1+x^2)*sqrt(1+x)) before algebraic residue reduction and reduced it by exact conic rationalization.",
		"with s=sqrt(1+x), r=sqrt(x+s), and u=r-s, the integral reduces to the rational function (-8*u^5+20*u^4-20*u^2+4)/(u^8-4*u^6+8*u^5+20*u^4-48*u^3+40*u^2-8*u+1); the displayed root-sum is the exact simple-root partial-fraction formula Σ P(a)/Q'(a) log(u-a)",
		tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadraticSqrtOnePlusVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"nested-radical-quadratic-denominator-no-sqrt-rationalized",
		"Detected sqrt(x+sqrt(1+x))/(1+x^2) before algebraic residue reduction and reduced it by exact conic rationalization.",
		"with s=sqrt(1+x), r=sqrt(x+s), and u=r-s, the integral reduces to the rational function (4*u^6-8*u^5+8*u+4)/(u^8-4*u^6+8*u^5+20*u^4-48*u^3+40*u^2-8*u+1); the displayed root-sum is the exact simple-root partial-fraction formula Σ P(a)/Q'(a) log(u-a)",
		tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"nested-const-plus-sqrtx-linear-radical-split",
		"Detected sqrt(c+sqrt(x)+sqrt((c+sqrt(x))^2+x)) or its expanded quadratic-radical form before algebraic tower search.",
		"with t=sqrt(x), A=c+t, and B=A^2+t^2, sqrt(A+sqrt(B)) splits as sqrt((A+i*t)/2)+sqrt((A-i*t)/2); dx=2*t*dt then reduces the integral to exact linear-radical power integrals",
		tryIntegrateConstPlusSqrtBaseNestedQuadraticRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"nested-sqrt2-sqrtx-linear-radical-split",
		"Detected sqrt(sqrt(2)+sqrt(x)+sqrt(2+2*x+sqrt(8)*sqrt(x))) before algebraic tower search and split the quadratic radical over sqrt(-1).",
		"with t=sqrt(x), A=t+sqrt(2), and B=2+2*t^2+sqrt(8)*t, A^2-B=-t^2, so sqrt(A+sqrt(B))=sqrt((A+i*t)/2)+sqrt((A-i*t)/2); dx=2*t dt then reduces the integral to two elementary linear-radical power integrals",
		tryIntegrateNestedSqrt2SqrtBase,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"nested-one-plus-sqrtx-linear-radical-split",
		"Detected sqrt(1+sqrt(x)+sqrt(1+2*x+2*sqrt(x))) before algebraic tower search and split the quadratic radical into conjugate linear radicals.",
		"with t=sqrt(x), A=1+t, and B=1+2*t+2*t^2, A^2-B=-t^2, so sqrt(A+sqrt(B))=sqrt((A+i*t)/2)+sqrt((A-i*t)/2); integrating 2*t times the conjugate linear radicals simplifies to the displayed real primitive.",
		tryIntegrateOnePlusSqrtBaseNestedQuadraticRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"sec-nested-radical-fourth-root-rationalized",
		"Detected sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x))) before algebraic residue reduction and rationalized it through the fourth-root substitution u=f/2^(1/4), with the locally constant sign eps=R1/(R2*tan(x/2)) that the tangent-half-angle substitution needs on both sides of x=0.",
		"with R1=sqrt(-1+sec(x)), R2=sqrt(1+sec(x)), f=sqrt(R2-R1) the integrand, t=tan(x/2), u=f/2^(1/4) and s=R1/R2: R2^2-R1^2=2, u^4=(1-s)/(1+s) and s^2=t^2 identically, so eps=s/t=R1/(R2*t) satisfies eps^2=1 and is a locally constant sign (sign(x) on the real line, not +1), and f dx = -8*eps*2^(1/4)*u^4/(1+u^8) du; the proper rational integrand -8*2^(1/4)*u^4/(1+u^8) is displayed by the simple-root partial-fraction theorem (Bronstein, Symbolic Integration I, Thm 2.7.1) as the root sum G(u), and the answer eps*(G(u)-G(1)) subtracts the constant G(1) inside the logarithm so that it is continuous at x=0 (Ferratica-d523)",
		tryIntegrateSecNestedRadicalCharlwood,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-minus-quotient-rationalized",
		"Detected x/(x+sqrt(1-sqrt(1+x))) before algebraic residue formatting and reduced it by exact nested-radical substitution.",
		"with u=sqrt(1-sqrt(1+x)), x=u^4-2u^2 and dx=4u(u^2-1)du, so the integrand reduces to 4u^3-4u-4-4/(u^2+u-1), an exact rational primitive in u",
		tryIntegrateVarOverVarPlusSqrtOneMinusSqrtOnePlusVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"log-times-trig-sici",
		"Detected log(x)*sin(a*x+b) or log(x)*cos(a*x+b) and applied the exact integration-by-parts reduction to Si/Ci before the hypertangent pipeline.",
		"Using integration by parts with u=log(x), dv=sin(a*x+b)dx or dv=cos(a*x+b)dx, the remaining 1/x oscillatory terms reduce to the sine/cosine integrals Si(a*x) and Ci(a*x), with the shift handled by expanding sin(a*x+b), cos(a*x+b).",
		tryIntegrateLogTimesTrigSiCi,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecialTheoremOnly(
		"hyperexp-rational-linear-pole-ei",
		"Detected a constant-rate hyperexponential times a rational function and applied exact certified partial fractions: the Ei repeated-pole recurrence for affine poles, and, for poles that do not split over the coefficient field, a Hermite-type reduction of the repeated poles followed by Ei terms at the roots of quadratic factors.",
		"For W=alpha+beta*x, K_1=exp(-lambda*alpha/beta)*Ei(lambda*W/beta)/beta and K_m=lambda*K_(m-1)/((m-1)*beta)-exp(lambda*x)/((m-1)*beta*W^(m-1)), with the K_1 coefficients of one pole added and dropped when their sum is proved zero (then the answer is elementary, Bronstein Thm 5.9.1); the rational decomposition is certified by clearing denominators as an exact polynomial identity. For a squarefree Q and t=exp(lambda*y), t*N/Q^k=D(t*U/Q^(k-1))+t*(W-lambda*U-U')/Q^(k-1) with (k-1)*U*Q'=-N (mod Q) and W*Q=N+(k-1)*U*Q', and t*M/F=sum over the roots theta of F of (M(theta)/F'(theta))*D(t(theta)*Ei(lambda*(y-theta))) for a factor F of degree 1 or 2 (roots by the quadratic formula); each identity is checked as an exact polynomial identity before the answer is emitted.",
		tryIntegrateHyperexpRationalLinearPoleEi,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecialTheoremOnly(
		"exp-log-laurent-ei-recurrence",
		"Detected exp(a*x) times a Laurent polynomial plus logarithmic Laurent terms and applied the exact Ei/Laurent recurrence before speculative Ei candidate verification.",
		"Using D(Ei(a*x))=exp(a*x)/x, the recurrence I_n=∫exp(a*x)x^n dx with I_-1=Ei(a*x), I_n=exp(a*x)x^(n+1)/(n+1)-a*I_(n+1)/(n+1) for n<-1, and integration by parts for x^n*log(c*x^m) gives an exact primitive term by term.",
		tryIntegrateExpLogLaurentEiRecurrence,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecialTheoremOnly(
		"log-laurent-ei-substitution",
		"Detected x^m times a Laurent polynomial in log(x), substituted u=log(x), and applied the exact Ei/Laurent recurrence.",
		"With u=log(x), dx=exp(u)du and x^m dx=exp((m+1)u)du. Negative Laurent powers of u with m<-1 reduce to the same recurrence I_n=∫exp(a*u)u^n du, I_-1=Ei(a*u), I_n=exp(a*u)u^(n+1)/(n+1)-a*I_(n+1)/(n+1) for n<-1; non-negative rates remain with the existing li(x) display layer.",
		tryIntegrateLogLaurentEiSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"ei-phase3-direct",
		"Detected an exponential-integral family before exact-core integration and applied the exact Ei derivative/integration-by-parts reduction.",
		"Using D(Ei(u)) = exp(u)u'/u.  The generated candidates also include the source-derived integration-by-parts reductions for exp(1/u), exp(v)/u^2, and exp(v)log(u); each accepted candidate is differentiated back to the original integrand.",
		tryIntegrateEiPhase3Direct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sqrt-power-derivative",
		"Detected sqrt(g(x))*g'(x) before the exact-core algebraic search and integrated it by the direct power substitution.",
		"verified by the exact chain rule ∫sqrt(g)·g' dx = (2/3)g^(3/2)",
		tryIntegrateSqrtPowerDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"rational-power-derivative",
		"Detected c*g'(x)*g(x)^r with rational r before the exact-core algebraic search and integrated it by the direct power substitution.",
		"verified by differentiation after applying the exact chain rule ∫c*g'(x)*g(x)^r dx = c*g(x)^(r+1)/(r+1), r != -1",
		tryIntegrateRationalPowerDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sqrt-log-derivative",
		"Detected g'(x)/sqrt(g(x)) or sqrt(g(x))*g'(x)/g(x) before the exact-core algebraic search and integrated it by the direct power substitution.",
		"verified by the exact chain rule ∫g'/sqrt(g) dx = 2*sqrt(g)",
		tryIntegrateSqrtLogDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"exp-quadratic-radical-substitution",
		"Detected an expression rational in one exponential carrier and one square root of a quadratic polynomial in that carrier.",
		"Rewrite hyperbolic calls as rational functions of exp(arg), set u=exp(a*x+b), and use dx=du/(a*u). The integrand becomes R(u,sqrt(A*u^2+B*u+C)), which the existing Euler quadratic-radical integrator rationalizes and verifies in u; back-substitution by u=exp(a*x+b) is then justified by the chain rule.",
		tryIntegrateExpQuadraticRadicalSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"symbolic-slope-exp-quadratic-radical-substitution",
		"Detected R(w,sqrt(quadratic in w)) for a carrier w=exp(s*x+c) whose exponent slope s is symbolic (e.g. base a^(k*x)=exp(k*log(a)*x)) and reduced it by w=exp(s*x+c), dx=dw/(s*w).",
		"The numeric exp-carrier route represents the slope as a rational; for a symbolic slope s=log(a) (or a parameter) the same substitution w=exp(s*x+c) gives dx=dw/(s*w), so R(w,sqrt(quad))/(s*w) integrates in w with s carried as a symbolic constant. Back-substitution w=exp(s*x+c) is justified by the chain rule and the primitive is numeric-derivative-certified. Yields 1/sqrt(a^(2*x)-1) = arctan(sqrt(a^(2*x)-1))/log(a).",
		tryIntegrateSymbolicSlopeExpRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"log-times-derivative",
		"Detected log(g(x))*g'(x) before primitive reduction and integrated it by the exact logarithmic integration-by-parts identity.",
		"verified by the identity ∫log(g)·g' dx = g·log(g) - g",
		tryIntegrateLogTimesDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"absolute-polynomial-times-abs-x",
		"Detected P(x)*abs(x) and integrated it by the exact real-polynomial absolute-value identity before exact-core integration.",
		"verified on the two real intervals separated by x=0: if P(x)=Σc_m*x^m then d/dx[(Σc_m*x^(m+1)/(m+2))*abs(x)] = P(x)*abs(x), with no delta contribution because the primitive is continuous at x=0",
		tryIntegratePolynomialTimesAbsX,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"absolute-affine",
		"Detected the affine absolute-value family before exact-core integration and applied the direct piecewise-free closed form.",
		"verified by d/dx[(a*x+b)|a*x+b|/(2a)] = |a*x+b| for nonzero constant a",
		tryIntegrateAffineAbs,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"absolute-rational-sign-chart",
		"Detected a rational absolute-value family with finitely many exact real sign-change points and integrated it by the exact sign-chart antiderivative.",
		"verified by the exact real sign-chart identity: if R(x) is rational, has no odd real poles, H'(x)=R(x), and sgn(R(x)) = a + Σ c_i*sgn(x-r_i) across the finitely many exact odd real zeros r_i, then ∫|R(x)| dx = a*H(x) + Σ c_i*sgn(x-r_i)*(H(x)-H(r_i)), whose derivative agrees with |R(x)| away from the finite breakpoint set and has no delta contribution because H(x)-H(r_i) vanishes at each r_i.",
		tryIntegratePiecewiseRationalAbs,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sign-affine",
		"Detected the affine sign family before exact-core integration and applied the direct absolute-value antiderivative.",
		"verified by d/dx[abs(a*x+b)/a] = sgn(a*x+b) for nonzero constant a",
		tryIntegrateAffineSign,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sign-rational-piecewise",
		"Detected a rational sign-function family with finitely many exact real breakpoints and integrated it by the exact sign-chart primitive.",
		"verified by the exact real sign-chart identity: if R(x) has finitely many odd real zeros/poles r_i and interval signs s_i across the ordered breakpoints, then an antiderivative of sgn(R(x)) is s_0*x + Σ((s_i-s_{i-1})/2)*|x-r_i|, whose derivative agrees with sgn(R(x)) away from the finite breakpoint set.",
		tryIntegratePiecewiseRationalSign,
	); ok {
		return outcome, true
	}
	if containsAbsLikeCall(parsed) {
		return tryUnsupported(
			"absolute-general-unsupported",
			"Detected an absolute-value integrand that still requires explicit sign or piecewise analysis after normalization.",
			"general absolute-value integration is not yet implemented beyond affine and finite exact rational sign-chart families; infinite or unsupported breakpoint sets still require explicit piecewise analysis before exact-core field construction",
		)
	}
	if containsSignLikeCall(parsed) {
		return tryUnsupported(
			"sign-general-unsupported",
			"Detected a sign-function integrand that still requires explicit sign or piecewise analysis after normalization.",
			"general sign-function integration is not yet implemented beyond the affine family; piecewise sign analysis is required before exact-core field construction",
		)
	}
	if outcome, ok := tryElementary(
		"log-derivative",
		"Detected an exact logarithmic-derivative family before the primitive residue-reduction path.",
		"",
		tryIntegrateLogDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryString(
		"simple-trig",
		"Detected a basic affine trig primitive before building a larger field tower.",
		"verified by the direct affine chain rule for sin(ax+b), cos(ax+b), and the preserved-argument sin(x)*cos(x) shortcut",
		tryIntegrateSimpleTrig,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-trig-derivative-substitution",
		"Detected one derivative factor times an algebraic expression in an affine sine/cosine base, and reduced it by exact complementary-trig substitution before the hypertangent/algebraic tower search.",
		"verified by w=a+b*sin(theta), dw=b*theta'*cos(theta)dx (or w=a+b*cos(theta), dw=-b*theta'*sin(theta)dx) and sin(theta)^2+cos(theta)^2=1, reducing the integral to a one-variable algebraic/rational-power primitive in w",
		tryIntegrateAffineTrigDerivativeSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-tan-derivative-substitution",
		"Detected a secant-squared derivative carrier times an algebraic expression in an affine tangent base, and reduced it before the hypertangent/algebraic tower search.",
		"verified by w=a+b*tan(theta), dw=b*theta'*sec(theta)^2 dx and sec(theta)^2=1/cos(theta)^2, reducing the integral to a one-variable algebraic/rational-power primitive in w",
		tryIntegrateAffineTanDerivativeSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"tan-square-algebraic-substitution",
		"Detected tan(theta) times an algebraic expression in tan(theta)^2 and reduced it to a one-variable algebraic integral before exact-core field construction.",
		"verified by u=tan(theta)^2, du=2*theta'*tan(theta)*(1+tan(theta)^2) dx, reducing the integral to (1/(2*theta'))*int F(u)/(1+u) du",
		tryIntegrateTanSquareAlgebraicSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-fractional-power-tangent",
		"Detected a single-base-argument circular-trig monomial with a fractional sin/cos exponent and net exponent m+n an even integer <= 0 (sin double angles folded via sin(2u)=2*sin(u)*cos(u), sqrt/cbrt of a trig read as a 1/2 or 1/3 power), and integrated it by the tangent substitution t=tan(u) then the rationalizing substitution t=v^D. Placed before the tan/sec radical-substitution handlers, which mis-sign the log term for pure fractional tan/cot powers.",
		"verified by Chebyshev's theorem on binomial differentials: t=tan(u) gives int t^m*(1+t^2)^p dt with p=-(m+n)/2-1 an integer, and t=v^D (D=denominator of m) rationalizes it to D*int v^(mD+D-1)*(1+v^(2D))^p dv — an exact rational integral whose polynomial part is power-rule and whose proper part has the real log/arctan partial-fraction primitive",
		tryIntegrateTrigFractionalPowerViaTangent,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"tan-root-rational-tangent",
		"Detected a rational expression in tan(theta)^(1/D), then reduced it before the general algebraic tower search.",
		"verified by the exact simple-radical tangent substitution: with v=tan(theta)^(1/D), tan(theta)=v^D and dx=D*v^(D-1)/(theta'*(1+v^(2D))) dv, so the original integral is an ordinary rational integral in v; repeated rational linear factors are peeled off by exact partial fractions before the remaining rational cofactor is integrated",
		tryIntegrateTanRootRationalViaTangent,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-root-rational-tangent",
		"Detected a same-argument circular-trig expression whose square/cube-root trig monomials become rational in tan(theta)^(1/D), then reduced it before the general algebraic tower search.",
		"verified by the exact substitutions t=tan(theta), v^D=t: sin(theta)=v^D/sqrt(1+v^(2D)), cos(theta)=1/sqrt(1+v^(2D)), and dx=D*v^(D-1)/(theta'*(1+v^(2D)))dv; when all residual (1+v^(2D))-powers are integral, the transformed problem is an ordinary rational integral in v",
		tryIntegrateTrigRootRationalViaTangent,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-fractional-rational-tangent",
		"Detected a rational expression in tan(theta) times rational powers of sin(theta), cos(theta), and sin(2theta), then reduced it before the general algebraic tower search.",
		"verified by the tangent substitution t=tan(theta): sin(theta)=t/sqrt(1+t^2), cos(theta)=1/sqrt(1+t^2), sin(2theta)=2t/(1+t^2), cos(2theta)=(1-t^2)/(1+t^2), dx=dt/(theta'*(1+t^2)); when the residual (1+t^2)-power is integral, t=v^D rationalizes the remaining fractional t-power to an exact rational integral",
		tryIntegrateTrigFractionalRationalViaTangent,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sec-derivative-substitution",
		"Detected tan(theta) times an algebraic expression in sec(theta) and reduced it before exact-core field construction.",
		"verified by u=sec(theta), du=theta'*sec(theta)*tan(theta) dx, reducing the integral to (1/theta')*int F(u)/u du",
		tryIntegrateSecDerivativeSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-tan-linear-radical-power",
		"Detected a half-integer power of an affine tangent expression and rationalized it before exact-core field construction.",
		"verified by t=tan(theta), dx=dt/(theta'*(1+t^2)), followed by u=sqrt(a+b*t), which converts c*(a+b*tan(theta))^p with p in (1/2)Z into c*(2b/theta')*int u^(2p+1)/(b^2+(u^2-a)^2) du, an exact rational integral",
		tryIntegrateAffineTanLinearRadicalPower,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"tan-quadratic-radical-substitution",
		"Detected an algebraic expression in tan(theta) that becomes R(t,sqrt(quadratic(t))) after the exact tangent substitution.",
		"verified by t=tan(theta), dx=dt/(theta'*(1+t^2)), followed by the complete Euler substitution for R(t,sqrt(quadratic(t)))",
		tryIntegrateTanQuadraticRadicalSubstitution,
	); ok {
		return outcome, true
	}
	affineTrigParams := opts.Params
	if len(affineTrigParams) == 0 {
		affineTrigParams = extractSymbolicParams(rawParsed, variable)
	}
	if outcome, ok := tryElementary(
		"affine-trig-symbolic-parameter",
		"Detected a trigonometric function, power, or reciprocal with symbolic affine argument before exact-core field construction.",
		"verified by the affine substitution u=a+b*x with b constant, followed by the elementary trig primitive or power-reduction identity",
		func(_ ast.Expr, v string) (string, bool) {
			return tryIntegrateAffineTrigWithParams(rawParsed, v, affineTrigParams)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sici-primitive",
		"Detected a sine/cosine integral primitive with constant inner derivative and applied the direct argument-based integration-by-parts formula before field construction.",
		"verified by D(Si(u)) = sin(u)u'/u and D(Ci(u)) = cos(u)u'/u, so for constant u' the primitives are (u*Si(u)+cos(u))/u' and (u*Ci(u)-sin(u))/u'",
		tryIntegrateSiCiPrimitive,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-even-power-reduction",
		"Detected an even power of sin, cos, or tan with affine argument and applied the exact reduction recurrence before the Weierstrass/hypertangent pipeline.",
		"verified by the exact reduction recurrences for even powers of sin(ax+b), cos(ax+b), and tan(ax+b)",
		tryIntegrateTrigEvenPowerReduction,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"half-angle-half-integer-trig-power",
		"Detected (1±sin(u))^(n/2) or (1±cos(u))^(n/2) with positive odd n and affine u, and reduced it by exact half-angle identities to an integer trig power before the generic tower search.",
		"verified by 1-cos(u)=2*sin(u/2)^2, 1+cos(u)=2*cos(u/2)^2, 1±sin(u)=2*sin(pi/4±u/2)^2, followed by the finite odd-power trig substitution recurrence, with the branch factor eps=sqrt(base)/(sqrt(2)*h)=±1 (eps^2=1, locally constant) carried through the integrand's own radical",
		tryIntegrateHalfAngleSinCosHalfIntegerPower,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"even-quotient-radical-pullback",
		"Detected ((a+b*x^2)/x^2)^(p/q)-type quotient radicals with even-quadratic cofactors and rationalized them before the generic tower search.",
		"verified by the exact pullback u^Q = (a+b*x^2)/x^2 (Q = lcm of the exponent denominators): x^2 = a/(u^Q-b), dx = -(Q/2)*a*u^(Q-1)/(x*(u^Q-b)^2) du, with all exponents integral by construction; the primitive is confirmed by the branch-safe numeric derivative check inside the route",
		tryIntegrateEvenQuotientRadicalPullback,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"parametric-log-derivative",
		"Detected a quotient whose numerator is a constant multiple of the denominator's derivative and emitted the exact logarithmic primitive.",
		"verified by d/dx(k*log(D)) = k*D'/D with k = N/D' confirmed variable-free by exact simplification; the primitive is confirmed by the branch-safe numeric derivative check with positive parameter bindings",
		tryIntegrateParametricLogDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-odd-power-substitution",
		"Detected a single-argument circular-trig monomial c*sin(u)^m*cos(u)^n (sec/csc/tan/cot reduced to sin/cos) with one exponent a positive odd integer, and integrated it exactly by the substitution t=cos(u) (odd sin power) or t=sin(u) (odd cos power) before the heavier Weierstrass/Risch tower search.",
		"verified by the odd-power substitution: ∫sin(u)^m*cos(u)^n dx with m or n a positive odd integer becomes ±(1/b)∫(1-t^2)^k*t^p dt (t the complementary trig of u=a+b*x), an exact power-rule integral, even when the other exponent is fractional/negative (e.g. sec(x)^(3/2))",
		tryIntegrateOddPowerTrigSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-square-times-affine-trig-product",
		"Detected c*T(u)^2*Q(v), with affine u and v, and applied exact power-reduction plus product-to-sum.",
		"verified by sin^2(u)=(1-cos(2u))/2, cos^2(u)=(1+cos(2u))/2, and the exact product-to-sum identities for Q(v)*cos(2u)",
		tryIntegrateTrigSquareTimesAffineTrigProduct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-odd-power-product",
		"Detected a same-argument integer sin/cos product with an odd power and applied the exact substitution reduction before the Weierstrass/hypertangent pipeline.",
		"verified by the exact odd-power substitutions u=cos(ax+b) or u=sin(ax+b), followed by binomial expansion of the remaining even power",
		tryIntegrateTrigOddPowerProduct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"shifted-sin-ratio-direct",
		"Detected the same-frequency shifted sine quotient sin(a*x+b)/sin(a*x+c) and applied the exact trig identity before the heavier trig decomposition and Weierstrass candidates.",
		"Using sin(B-δ)/sin(B) = cos(δ) - sin(δ)cot(B) with B = a*x+c and δ = c-b, the primitive is cos(δ)*x - (sin(δ)/a)log(sin(B)).",
		func(parsed ast.Expr, variable string) (string, bool) {
			return tryIntegrateShiftedSinRatioDirect(parsed, "", variable)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-plus-tan-denominator",
		"Detected the affine hypertangent quotient n/(c+tan(a*x+b)) and integrated it through the exact linear-plus-log decomposition before the heavier trig decomposition and Weierstrass candidates.",
		"Using 1/(c+tan(u)) = cos(u)/(c*cos(u)+sin(u)) and cos(u) = c/(1+c^2)(c*cos(u)+sin(u)) + (1/(1+c^2))D(c*cos(u)+sin(u)), the primitive is n*c*x/(1+c^2) + n*log(c*cos(u)+sin(u))/(a(1+c^2)).",
		tryIntegrateAffinePlusTanDenominator,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"tan-over-affine-plus-tan",
		"Detected n*tan(a*x+b)/(c+tan(a*x+b)) and decomposed it as a constant minus c times the exact affine-plus-tan denominator family before the heavier hypertangent path.",
		"Using tan(u)/(c+tan(u)) = 1 - c/(c+tan(u)) and the exact primitive for 1/(c+tan(u)), the antiderivative is n*x/(1+c^2) - n*c*log(c*cos(u)+sin(u))/(a(1+c^2)).",
		tryIntegrateTanOverAffinePlusTan,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sici-phase5-direct",
		"Detected a sine/cosine integral family with affine scaling or shifted denominator before the exact-core trig obstruction path.",
		"verified by the phase-5 Si/Ci identities, including the shifted-denominator formulas obtained by translating x to x+a and expanding sin((x+a)-a), cos((x+a)-a)",
		tryIntegrateSiCiPhase5Direct,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryNonElementary(
		"trig-reciprocal-nonconstant-residue",
		"Detected a nonconstant coefficient over sin(a*x+b) or cos(a*x+b); the tangent half-angle substitution exposes simple poles with nonconstant residues in the coefficient field.",
		"With u=a*x+b and t=tan(u/2), g(x)/sin(u) dx becomes (g(x)/(a*t))dt and g(x)/cos(u) dx becomes 2g(x)/(a(1-t^2))dt, so the logarithmic residues are g(x)/a or ±g(x)/a. Trager Chapter 5, pp. 271-272, shows that logarithmic residues of an elementary antiderivative must lie in the constant field. A nonconstant residue therefore proves the integral non-elementary.",
		tryClassifyAffineTrigReciprocalNonconstantResidueNonElementary,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-sum-of-cubes-reciprocal",
		"Detected the reciprocal of sin(theta)^3+cos(theta)^3 and reduced it through z = sin(theta)-cos(theta) before the heavier Weierstrass path.",
		"Using sin^3(theta)+cos^3(theta) = (sin(theta)+cos(theta))(1-sin(theta)cos(theta)) and z = sin(theta)-cos(theta), the integral becomes a rational dz/((2-z^2)(1+z^2)) partial fraction.",
		tryIntegrateReciprocalTrigSumOfCubes,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"global-reciprocal-cosine-branch-corrected",
		"Detected 1/(a+b*cos(x)) with a>|b| and returned the tangent-half-angle primitive with the required floor branch correction.",
		"verified by the exact tangent-half-angle formula; the pi*floor((x+pi)/(2*pi)) term cancels the arctan(tan(x/2)) jump at x=(2k+1)pi and is locally constant away from those branch points",
		tryIntegrateGlobalReciprocalCosAffine,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"hyperbolic-exp-substitution-imaginary-unit",
		"Detected a rational function over Q(i) of hyperbolic/exp calls of integer multiples of one affine argument u and substituted E = exp(u) before the string cascade, which treats i as a free symbol.",
		"sinh, cosh, tanh, coth, sech, csch of m*u are rational in E = exp(u) (NIST Handbook 4.28.1-4.28.7), D(E) = alpha*E, so int f dx = H(E) for H an antiderivative of R(E)/(alpha*E) (chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2); R is integrated by the exact core with i an algebraic constant and the answer is certified by complex AD against the original integrand (Ferratica-egnyy)",
		tryIntegrateHyperbolicExpSubstitution,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"multiple-angle-trig-quotient",
		"Detected a rational function of circular trig calls of integer multiples of one argument with a trig denominator and rewrote the multiple angles by de Moivre before exact-core field construction.",
		"cos(m*phi) and sin(m*phi) are the real and imaginary parts of (cos(phi)+i*sin(phi))^m (NIST Handbook 4.14.1-4.14.2), identities of values; the single-argument rewrite is integrated by the pipeline and the answer is checked against the original integrand (Ferratica-3pgle)",
		tryIntegrateMultipleAngleTrigQuotient,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"rotated-amplitude-power",
		"Detected a power of b*cos(theta)+c*sin(theta)+K with K^2 = b^2+c^2 and substituted u = b*cos(theta)+c*sin(theta) through the rotated derivative v.",
		"with u = b*cos(theta)+c*sin(theta) and v = D(u)/theta', u^2+v^2 = K^2, so U = sqrt(u+K)*sqrt(K-u)/v has U^2 = 1 and is locally constant (Bronstein, Symbolic Integration I, Lemma 3.3.2); int (u+K)^p dx = (U/theta')*int (u+k)^(p-1/2)*(k-u)^(-1/2) du with k a free constant, and the answer is certified by branch-aware complex AD (Ferratica-3pgle)",
		tryIntegrateRotatedAmplitudePower,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"reciprocal-pure-sin-cos",
		"Detected 1/(b*sin(theta)+c*cos(theta)) with no constant term and returned the RECTIFIED real primitive instead of a tangent-half-angle log.",
		"writing b*sin(theta)+c*cos(theta) = R*cos(theta-phi) with R=sqrt(b^2+c^2) gives (1/R)*int sec(theta-phi) d(theta) = (1/R)*atanh(sin(theta-phi)); the argument is a sine, so it is bounded by 1 with equality exactly at the integrand's own poles, making the primitive real and finite on precisely the integrand's domain -- unlike the tan(theta/2) log, whose argument is a ratio of two real linear factors and is therefore negative between their roots (Ferratica-pi8b)",
		tryIntegrateReciprocalPureSinCos,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"reciprocal-affine-sin-cos",
		"Detected 1/(a+b*sin(theta)+c*cos(theta)) and integrated the resulting tangent-half-angle quadratic directly.",
		"with t=tan(theta/2), dx=2 dt/(theta'(1+t^2)) and a+b*sin(theta)+c*cos(theta)=((a-c)t^2+2bt+a+c)/(1+t^2), reducing the integral to the exact quadratic rational primitive",
		tryIntegrateReciprocalAffineSinCos,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"sin-over-affine-sin-square",
		"Detected N*sin(theta)/(B+C*sin(theta))^2 and used the closed tangent-half-angle quadratic primitive before the generic Weierstrass resultant path.",
		"differentiating -2C*atan((C+B*tan(theta/2))/sqrt(B^2-C^2))/(B^2-C^2)^(3/2)-B*cos(theta)/((B^2-C^2)(B+C*sin(theta))) gives sin(theta)/(B+C*sin(theta))^2, with theta' handled by the chain rule",
		tryIntegrateSinOverAffineSinSquare,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryString(
		"trig-decomposition",
		"Detected a rational trig quotient amenable to exact algebraic decomposition before Weierstrass or hypertangent expansion.",
		"verified by the exact decomposition (a*sin+b*cos)/(c+d*sin)=A + B*(c+d*sin)'/(c+d*sin) + K/(c+d*sin), then integrating the remainder family exactly",
		func(exprStr, variable string) (string, bool) {
			return tryIntegrateTrigDecomposed(exprStr, variable, NoOpTracer{})
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnlyVerified(
		"affine-sin-cos-quotient",
		"Detected (A+B*cos(u)+C*sin(u))/(a+b*cos(u)+c*sin(u)) with symbolic coefficients and split the numerator as lambda*D + mu*D' + nu before the Weierstrass route.",
		"N = lambda*D + mu*dD/du + nu with lambda = (b*B+c*C)/(b^2+c^2), mu = (c*B-b*C)/(b^2+c^2), nu = A-a*lambda gives INT N/D dx = lambda*x + mu/beta*log(D) + nu*INT dx/D, and t = tan(u/2) gives INT du/D = -(2/sqrt(Delta))*atanh(((a-b)*t+c)/sqrt(Delta)) with Delta = b^2+c^2-a^2 (RUBI 4.1.6 #18-19; integrate_affine_sin_cos_quotient.go)",
		tryIntegrateAffineSinCosQuotient,
		func(formatted string) *VerificationResult {
			return verifyHypergeometricAnswerByComplexAD(expr, formatted, variable)
		},
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"linear-trig-power-cosecant-recurrence",
		"Detected 1/(a*cos+b*sin)^n and applied the exact cosecant reduction recurrence, which returns a compact rational function of sin and cos instead of the Weierstrass image.",
		"with D = a*cos v + b*sin v, K = b*cos v - a*sin v and R^2 = a^2+b^2, D = R*sin(v+phi) makes cot(v+phi)=K/D and csc(v+phi)=R/D rational in sin and cos, so the standard reduction INT csc^n u du = -cos u*csc^(n-1) u/(n-1) + (n-2)/(n-1) INT csc^(n-2) u du becomes I_n = -K/((n-1)*R^2*D^(n-1)) + (n-2)/((n-1)*R^2)*I_(n-2), bottoming at I_2 = -K/(R^2*D) and I_1 = (1/R)*log((R-K)/D); the returned primitive is certified by an exact derivative check",
		tryIntegrateLinearTrigPower,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"pure-trig-weierstrass-direct",
		"Detected a same-argument circular-trig rational expression and routed it through the exact Weierstrass rational integration path before the heavier general tower search.",
		"verified by the exact Weierstrass substitution t = tan(theta/2), which converts same-argument circular trig expressions to rational functions in t before exact rational integration",
		tryIntegratePureTrigWeierstrassDirect,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"trig-product-to-sum",
		"Detected a low-arity affine trig product and applied the exact product-to-sum identities before constructing a larger trig tower.",
		"verified by the exact product-to-sum identities for sin(ax), cos(ax) with rational slopes, reducing the integral to a sum of single trig terms",
		tryIntegrateTrigProductToSum,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"triple-trig-product-to-sum",
		"Detected a three-factor affine trig product and applied the exact recursive product-to-sum identities before the hypertangent tower search.",
		"verified by recursively applying the exact product-to-sum identities until only single trig terms remain, then integrating those terms directly",
		tryIntegrateTripleSinProductToSum,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"fresnel-linear-over-sqrt-linear-primitive",
		"Detected the sin(linear)/sqrt(linear) or cos(linear)/sqrt(linear) Fresnel family.",
		"verified by exact u=sqrt(cx+d) algebraic substitution and trigonometric expansion",
		tryIntegrateTrigLinearOverSqrtLinear,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"fresnel-primitive",
		"Detected a Fresnel primitive generator with constant inner derivative and applied the direct integration-by-parts closed form before exact-core integration.",
		"verified by the Fresnel derivative identities D(FresnelC(u)) = cos((pi/2)u^2)u' and D(FresnelS(u)) = sin((pi/2)u^2)u', followed by integration by parts for constant u'",
		tryIntegrateFresnelPrimitive,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"factored-chebyshev-binomial",
		"Reduced a product of algebraic powers to a rational Chebyshev differential, retaining the supplied radical branches.",
		"The polynomial product is exactly a+b*x^n and k=(m+1)/n+p is integral. The logarithmic derivative identity proves the substitution; the auxiliary rational primitive has an exact-core certificate. The monomial quotient has derivative zero.",
		tryIntegrateFactoredChebyshev,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"chebyshev-differential-binomial",
		"Detected an elementary Chebyshev differential binomial and applied the exact Case 1, 2, or 3 rationalizing substitution before the algebraic function-field path.",
		"Special Techniques for Solving Integrals §1.4 (Chebyshev's theorem): x^m*(a+b*x^n)^p is elementary exactly when p, (m+1)/n, or (m+1)/n+p is an integer. The selected substitution reduces the problem to an exact rational integral in an auxiliary variable; that transformed primitive must carry the verified exact-core rational-base-case certificate before back-substitution.",
		tryIntegrateElementaryChebyshevDifferentialBinomial,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"chebyshev-differential-binomial",
		"Detected a non-elementary Chebyshev differential binomial and emitted its exact Gauss 2F1 antiderivative before the exact-core integration path.",
		"verified by the standard Gauss 2F1 antiderivative formula for Chebyshev differential binomials when none of the three elementary-integrability integers exists",
		tryIntegrateChebyshevDifferentialBinomial,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySymbolicBinomial2F1(
		"chebyshev-differential-binomial",
		"Detected a non-elementary Chebyshev differential binomial with symbolic coefficients and emitted its exact Gauss 2F1 antiderivative with the branch-correct constant prefactor before the exact-core integration path.",
		"Chebyshev's theorem (x^m*(a+b*x^n)^p is elementary exactly when p, (m+1)/n or (m+1)/n+p is an integer) holds for any nonzero a, b; with none of the three an integer the standard Gauss 2F1 antiderivative x^(m+1)/(m+1)*2F1((m+1)/n, -p; (m+1)/n+1; -(b/a)*x^n) is used with the prefactor a^floor(p)*(a+b*x^n)^phi/(1+(b/a)*x^n)^phi (locally constant ratio of principal powers, Corless-Jeffrey Thm 1 p.30). Certified by branch-aware complex-AD differentiation at two parameter sets.",
	); ok {
		return outcome, true
	}
	// Products of powers of linear forms with two or more symbolic exponents whose sum is an integer: the Moebius
	// reduction (integrate_sympow_b20_mobius.go, RUBI batch 20), before the exact core, which grinds on them.
	if outcome, ok := sympowMobiusPreExactOutcome(expr, variable, opts, user); ok {
		return outcome, true
	}
	// A symbolic power of an Euler binomial d+c*x+s*sqrt(Q) whose Euler image has a pole (integrate_euler_power_b21.go,
	// RUBI batch 21): the exact core grinds for minutes on these.
	if outcome, ok := eulerPowerPreExactOutcome(expr, variable, opts, user); ok {
		return outcome, true
	}
	if !opts.isNestedIntegrationRequest() {
		if outcome, ok := tryElementaryTheoremOnly(
			"nested-radical-inverse-pullback",
			"Detected a nested square-root generator w for which t=x/w pulls the differential back to a constant multiple of dt/(1+t^2) or dt/(1-t^2).",
			"the candidate is accepted only after f/D(atan(x/w)) or f/D(atanh(x/w)) reduces to a differential constant in the exact algebraic tower; for w^2=sqrt(x^4+c)-x^2, w^4+2*x^2*w^2=c gives c*dx/((x^4+c)w)=dt/(1+t^2)",
			func(_ ast.Expr, v string) (string, bool) {
				// This theorem is for an algebraic curve over Q(x). Use the source AST,
				// not the service's trig-normalized image: half-angle normalization can
				// manufacture nested radicals from sin/cos and would route a different
				// differential field through an inapplicable algebraic-curve search.
				source, errs := parser.Parse(expr)
				if len(errs) > 0 || source == nil {
					return "", false
				}
				return tryIntegrateNestedRadicalInversePullback(source, v)
			},
		); ok {
			return outcome, true
		}
	}
	if outcome, ok := tryElementary(
		"symbolic-square-difference-half-integer",
		"Detected (a^2-x^2)^(n+1/2) with symbolic constant a and applied the classical reduction formula.",
		"verified by the recurrence I_p = x*(a^2-x^2)^p/(2p+1) + 2p*a^2*I_{p-1}/(2p+1), starting from I_{1/2}",
		tryIntegrateSymbolicSquareDifferenceHalfIntegerPower,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryNonElementary(
		"hyperexp-nested-exp-tower-non-elementary",
		"Detected the pure hyperexponential tower family exp(exp(...exp(a*x+b)...)); Bronstein §5.9 reduces the top layer to a Risch differential equation whose Laurent recurrence has no rational solution in the lower tower.",
		"Bronstein Thm 5.1.2 (p.130), by induction on the depth: T_j = exp(T_{j-1}) is a hyperexponential monomial over Q(x)(T_1..T_{j-1}) with S^irr = {T_j}, since m*D(T_{j-1}) is never a logarithmic derivative there; by Thm 5.9.1 (pp.160-161) ∫c*T_n is elementary only if Dv + D(T_{n-2})*T_{n-1}*v = c has a solution v in Q(x)(T_1..T_{n-1}); decided: no solution, since v has no pole at a normal irreducible (Lemma 6.1.1 p.182), so v is a Laurent polynomial in T_{n-1} whose bottom coefficient would satisfy Dv_r/v_r = -r*D(T_{n-2}), r != 0, which the induction excludes (proof in tryClassifyNestedExpTowerNonElementary).",
		tryClassifyNestedExpTowerNonElementary,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryNonElementary(
		"hyperexp-exp-of-exp-non-elementary",
		"Detected the hyperexponential family exp(exp(a*x+b)); Bronstein §5.9 reduces it to a Risch differential equation with no rational solution in the coefficient field.",
		"Bronstein Thm 5.1.2 (p.130): theta = exp(a*x+b) is a hyperexponential monomial over Q(x) and t = exp(theta) one over Q(x)(theta); by Thm 5.9.1 (pp.160-161) ∫c*t is elementary only if Dv + a*theta*v = c has a solution v in Q(x)(theta); decided: no solution, since v has no pole at a normal irreducible (Lemma 6.1.1 p.182), so v is a Laurent polynomial in theta whose bottom coefficient would satisfy Dv_r/v_r = -r*a, r != 0, impossible in Q(x) (proof in exp_of_exp_rde.go).",
		tryClassifyExpOfExpNonElementary,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryNonElementary(
		"hyperexp-affine-times-exp-of-affine-exp-non-elementary",
		"Detected the hyperexponential family exp((a*x+b)*exp(m*x+n)); Bronstein §5.9 reduces it to a Risch differential equation whose Laurent recurrence has no rational solution.",
		"Bronstein Thm 5.1.2 (p.130): theta = exp(m*x+n) is a hyperexponential monomial over K(x) and t = exp((a*x+b)*theta) one over K(x)(theta), Dt/t = (a + m*(a*x+b))*theta; by Thm 5.9.1 (pp.160-161) ∫c*t is elementary only if Dv + (Dt/t)v = c has a solution v in K(x)(theta); decided: no solution, since v has no pole at a normal irreducible (Lemma 6.1.1 p.182), so v is a Laurent polynomial in theta whose bottom coefficient would satisfy Dv_r/v_r = -r*m, r != 0, impossible in K(x) (proof in exp_of_exp_rde.go); the constant factor c is provably nonzero, its symbols read as generic constants.",
		tryClassifyAffineTimesExpOfAffineExpNonElementary,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-constant-power",
		"Detected an affine base raised to a constant exponent and applied the exact constant-exponent power rule before field construction.",
		"verified by the constant-exponent power rule on an affine base",
		tryIntegrateAffinePowerConstExponent,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"affine-arctan-ibp",
		"Detected arctan(u) with u' independent of the integration variable and applied the exact integration-by-parts primitive before field construction.",
		"verified by integration by parts: d[(u*arctan(u)-1/2*log(1+u^2))/u']/dx = arctan(u) when u' is a nonzero constant",
		tryIntegrateAffineArctanPrimitive,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"polynomial-arctan-ibp",
		"Detected arctan(p(x)) with polynomial p and applied integration by parts, reducing the remainder to exact rational integration.",
		"verified by integration by parts: D(x*arctan(p(x))) = arctan(p(x)) + x*p'(x)/(1+p(x)^2), so the primitive is x*arctan(p(x))-∫x*p'(x)/(1+p(x)^2)dx; the delegated remainder is rational because p is polynomial",
		tryIntegratePolynomialArctanPrimitive,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"arcsin-of-sqrt",
		"Detected the Unit A4/elementary fast path for arcsin(sqrt(x))-type integrals before algebraic Hermite reduction.",
		"verified by direct differentiation of the arcsin(sqrt(x)) elementary substitution formula",
		tryIntegrateArcsinOfSqrt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sqrt-one-minus-x2-arcsin-ibp",
		"Detected sqrt(1-x^2)*arcsin(x) before algebraic Hermite reduction and integrated it by the exact x=sin(theta) substitution.",
		"with x=sin(theta), the integrand becomes theta*cos(theta)^2, whose exact antiderivative is theta^2/4 + theta*sin(2*theta)/4 + cos(2*theta)/8",
		tryIntegrateSqrtOneMinusVarSquaredTimesArcsinVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"arctan-sqrt-const-minus-x2",
		"Detected the inverse-trig quadratic-radical family arctan(sqrt(c-x^2)) before the hypertangent/algebraic tower path.",
		"verified by integration by parts and the substitution x=sqrt(c)*sin(theta), yielding a real arctan/arcsin closed form",
		tryIntegrateArctanSqrtConstMinusVarSquared,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sqrt-arctan-ibp",
		"Detected sqrt(x)*arctan(x) before the algebraic tower path and integrated it by exact integration by parts plus the quartic-rational remainder.",
		"Integration by parts reduces the problem to ∫t^4/(1+t^4) dt after x=t^2; splitting t^4/(1+t^4)=1-1/(1+t^4) and using the exact quartic partial fractions gives the displayed elementary form.",
		tryIntegrateSqrtVarTimesArctanVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-chain-k52b",
		"Detected the chain-rule radical family u'(x)/sqrt(1+sqrt(u(x))) and applied the exact nested-radical substitution before algebraic Hermite reduction.",
		"Trager Appendix A.1-A.2: reduce the simple radical extension by u = u(x), then integrate du/sqrt(1+sqrt(u)) with the nested radical substitutions sqrt(u)=t^2-1 or equivalently t=sqrt(1+sqrt(u)).",
		tryIntegrateChainInvSqrtOnePlusSqrt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-log-chain",
		"Detected the chain-rule radical family u'(x)/(u(x)*sqrt(1+sqrt(u(x)))) and applied the exact logarithmic nested-radical substitution before algebraic Hermite reduction.",
		"with s=sqrt(1+sqrt(u)), the identity D log((s-1)/(s+1)) = u'/(2*u*s) gives the elementary primitive 2*log((s-1)/(s+1))",
		tryIntegrateChainInvArgSqrtOnePlusSqrt,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"sqrt-arg-plus-sqrt-log-derivative",
		"Detected g'(x)/(g(x)+sqrt(g(x))) before the exact-core algebraic search and integrated it by the square-root substitution.",
		"with u=sqrt(g), g' dx = 2u du and g+sqrt(g)=u*(u+1), so ∫c*g'/(g+sqrt(g)) dx = 2*c*log(1+sqrt(g))",
		tryIntegrateSqrtArgOverArgPlusSqrtArgLogDerivative,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-one-plus-sqrt-monomial",
		"Detected the monomial family c*x^n/sqrt(1+sqrt(x)) and reduced it to an exact polynomial antiderivative before algebraic Hermite reduction.",
		"with u=sqrt(x) and t=sqrt(1+u), the family becomes 4*c*∫(t^2-1)^(2n+1) dt, which integrates termwise exactly",
		tryIntegrateMonomialOverSqrtOnePlusSqrtVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-monomial-k52b",
		"Detected the nested-radical monomial family c*x^n/sqrt(x+sqrt(x)) and reduced it to the exact recurrence in s = x^(1/4) before algebraic residue reduction.",
		"Trager Appendix A.1-A.2: with u=sqrt(x) and s=sqrt(u), the family becomes 4*c*∫s^(4n+2)/sqrt(1+s^2) ds; the elementary recurrence J_m=(1/(2m))s^(2m-1)sqrt(1+s^2)-((2m-1)/(2m))J_(m-1), J_0=arcsinh(s), yields the closed form.",
		tryIntegrateMonomialOverSqrtVarPlusSqrtVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-polynomial-k52b",
		"Detected a polynomial numerator over sqrt(x+sqrt(x)) and resolved it by linearity over the exact nested-radical monomial family before algebraic residue reduction.",
		"Trager Appendix A.1-A.2 plus linearity of integration: decompose P(x)/sqrt(x+sqrt(x)) into the exact monomial primitives obtained after x=s^4.",
		tryIntegratePolynomialOverSqrtVarPlusSqrtVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-times-sqrt-k52b",
		"Detected the c*x^n*sqrt(x+sqrt(x)) family and reduced it to the exact recurrence in s = x^(1/4) before algebraic residue reduction.",
		"With x=s^4 the family becomes 4*c*∫s^(4n+4)sqrt(1+s^2) ds; the recurrence K_m=(1/(2m+2))s^(2m-1)(1+s^2)^(3/2)-((2m-1)/(2m+2))K_(m-1), K_0=(1/2)sqrt(1+s^2)s+(1/2)arcsinh(s), yields the closed form.",
		tryIntegrateMonomialTimesSqrtVarPlusSqrtVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-k52b",
		"Detected 1/sqrt(x+sqrt(x)) and applied the exact nested-radical substitution formula before the algebraic fast path.",
		"verified by the substitution u=sqrt(x), u=sinh(t)^2 for the nested-radical family",
		tryIntegrateInvSqrtVarPlusSqrtVar,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"nested-radical-quartic-k52b",
		"Detected 1/sqrt(x^2+sqrt(x^4+1)) and reduced it to an exact rational half-angle integral before algebraic fallback.",
		"Set x^2=tan(theta) and then u=sqrt(tan(theta/2))=x/sqrt(1+sqrt(x^4+1)); the integrand becomes the rational form sqrt(2)*(1+u^4)/((1-u^2)*(1+u^2)^2), whose exact partial fractions give the displayed elementary antiderivative.",
		tryIntegrateInvSqrtVarSquaredPlusSqrtQuarticPlusOne,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"shifted-nested-radical-chain",
		"Detected the chain-rule family c*u'(x)/sqrt(u(x)+sqrt(u(x)+1)) before algebraic Hermite reduction and integrated it through u=sqrt(v+1).",
		"with v=u(x) and t=sqrt(v+1), the reciprocal-root family reduces to 2*sqrt(v+sqrt(v+1)) - log(2*sqrt(v+sqrt(v+1)) + 2*sqrt(v+1) + 1)",
		tryIntegrateChainInvSqrtShiftedNestedRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"shifted-nested-radical-affine",
		"Detected the affine numerator family (a*x+b)/sqrt(x+sqrt(x+1)) before algebraic Hermite reduction.",
		"with u=sqrt(x+1), both the 1/sqrt(x+sqrt(x+1)) and x/sqrt(x+sqrt(x+1)) primitives reduce to exact quadratic-radical formulas in u, and linearity handles affine numerators",
		tryIntegrateAffineOverShiftedNestedRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"shifted-nested-radical-sqrt",
		"Detected sqrt(x+sqrt(x+1)) before algebraic Hermite reduction and integrated it through the exact u=sqrt(x+1) substitution.",
		"with u=sqrt(x+1), the integrand becomes 2*u*sqrt(u^2+u-1), whose quadratic-radical antiderivative is elementary",
		tryIntegrateSqrtShiftedNestedRadical,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"erf-erfc-linear",
		"Detected the linear erf/erfc family before the primitive-algebraic core and applied the direct closed forms from the Gaussian integral identities.",
		"",
		tryIntegrateErfErfcLinear,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"slater-1f1-quadratic-exp",
		"Detected the affine quadratic-exponential family and applied the Slater/Kummer 1F1 antiderivative after completing the square, before exact-core integration.",
		"Slater Chapter 3.1: combining the elementary integral representations for Kummer's function with the substitution u=x+b/(2a) gives ∫exp(a*u^2)du = u*1F1(1/2;3/2;a*u^2).",
		tryIntegrateQuadraticExpHypergeometric1F1,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementary(
		"odd-power-quadratic-exp-elementary",
		"Detected x^(2n+1)*exp(c*x^2), including Euler-base reciprocal spelling, and integrated it by u=x^2 plus finite integration by parts.",
		"verified by u=x^2: ∫x^(2n+1)exp(c*x^2)dx = 1/2∫u^n exp(cu)du, which terminates for integer n>=0",
		tryIntegrateOddPowerQuadraticExpElementary,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"whittakerm-phase18-monomial-exp-power",
		"Detected the x^(n-1)*exp(a*x^n) family and applied the equivalent Slater WhittakerM antiderivative before exact-core integration.",
		"Slater §1.9 with M_{0,1/2}(z)=exp(-z/2)z*1F1(1;2;z), combined with the substitution z=a*x^n.",
		tryIntegrateMonomialExpPowerWhittakerM,
	); ok {
		return outcome, true
	}
	if outcome, ok := trySpecial(
		"slater-1f1-monomial-exp-power",
		"Detected the monomial-times-exponential-power family x^m*exp(a*x^n) and applied the direct Kummer 1F1 antiderivative before exact-core integration.",
		"Slater Chapter 3.1 plus the substitution u=x^n yields ∫x^m exp(a*x^n)dx = x^(m+1)/(m+1) * 1F1((m+1)/n; (m+1)/n + 1; a*x^n).",
		tryIntegrateMonomialExpPowerHypergeometric1F1,
	); ok {
		return outcome, true
	}
	if outcome, ok := tryElementaryTheoremOnly(
		"inverse-trig-chain-substitution",
		"Detected an exact inverse-trigonometric or inverse-hyperbolic chain derivative before the general trig-carrier algebraic search.",
		"for constant A and differentiable g, D(arcsin(g/sqrt(A)))=g'/sqrt(A-g^2), D(arctan(g))=g'/(1+g^2), and D(atanh(g))=g'/(1-g^2); the handler proves the remaining numerator is a differential constant before applying the identity",
		tryIntegrateInverseTrigSubstitution,
	); ok {
		return outcome, true
	}
	// Radical and logarithmic extensions over a common circular-trig carrier are
	// algebraic after the exact substitutions u=sin(theta), u=cos(theta), or
	// u=tan(theta). This is deliberately the FINAL structured candidate: dedicated
	// theorem handlers retain their cleaner canonical forms, while the finite chart
	// search still runs before construction of the substantially larger generic
	// half-angle tower. Nested requests are excluded because carrier image
	// integrations already re-enter this service with the same structural ledger.
	if !opts.isNestedIntegrationRequest() && containsTrigCall(rawParsed) {
		exactCarrierProof := false
		if outcome, ok := tryElementaryTheoremOnly(
			"trig-carrier-algebraic-substitution",
			"Detected a radical or logarithmic algebraic extension over one affine circular-trig carrier and pulled it back through the finite sin/cos/tan chart search before generic tower construction.",
			"the carrier route accepts only a common affine theta with nonzero rational derivative; each u=sin(theta), u=cos(theta), or u=tan(theta) chart includes its exact Jacobian, integrates the resulting algebraic differential, and returns only after exact transformed-field certification or a branch-safe derivative certificate against the original integrand",
			func(_ ast.Expr, v string) (string, bool) {
				return tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(
					cloneExprAST(rawParsed), v, &exactCarrierProof, opts.routeWorkContext(),
				)
			},
		); ok {
			if exactCarrierProof && outcome != nil && outcome.Certificate != nil {
				outcome.Certificate.Method = "exact-trig-carrier-algebraic-substitution"
				outcome.Certificate.Reason = "the exact common-carrier substitution and Jacobian reduce the integrand to an algebraic differential whose primitive was certified by exact differentiation in the transformed field"
				outcome.Certificate.Verification = newVerified("the common affine trigonometric carrier was replaced exactly by u=sin(theta), u=cos(theta), or u=tan(theta); the algebraic image primitive was certified by exact differentiation and the original result follows by the explicitly constructed Jacobian")
				// The exact transformed-field proof replaces whatever record the acceptance gate
				// produced (possibly pending review, Ferratica-6mvdk), so the labels follow
				// the new record.
				outcome.Certificate.Verified = outcome.Certificate.Verification.Certifies()
				outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
			}
			return outcome, true
		}
	}
	// Parametric trig carriers the chart search above refuses (Ferratica-mdz9k): it is
	// parameter-free only and needs a rational slope d(theta)/dx, so RUBI's sin(e+f*x) families never
	// reached a substitution. Both routes below are exact chain-rule substitutions with a symbolic
	// slope that choose no branch; each declines unless its inner antiderivative is certified or the
	// transported answer is a both-sign numeric Match. They run only after the carrier route, so the
	// parameter-free integrands it answers keep their answers.
	if containsTrigCall(rawParsed) {
		substitutionRoutes := []struct {
			method, description, theorem string
			route                        func(ast.Expr, string, *bool) (string, bool)
		}{
			{
				"constant-ratio-square-radicand",
				"Detected a radical whose radicand is a constant times a perfect square (kappa*Q^2, e.g. a*sin(theta)^2 or a - a*sin(theta)^2 = a*cos(theta)^2), and integrated Q^k times the cofactor, scaling by the locally constant ratio P^(k/2)/Q^k.",
				"y = P^(1/2) with P = kappa*Q^2 satisfies (y/Q)^2 = kappa, so y/Q is algebraic over the constants and hence a constant (Bronstein, Symbolic Integration I, Lemma 3.3.2; locally constant on the domain); with P^(k/2) = y^k for principal powers, integral of P^(k/2)*R dx = (P^(k/2)/Q^k) * integral of Q^k*R dx",
				withParentRequest(tryIntegrateConstantRatioSquareRadicand, opts),
			},
			{
				"trig-half-angle-radical-rational",
				"Detected a rational function of T(theta) times an odd half-integer power of alpha*(1 +- T(theta)) (T = sin or cos) and rationalized it by v = C(theta)/sqrt(alpha*(1 +- T(theta))).",
				"with w = sqrt(R), R = alpha + eps*alpha*T(theta), v = C(theta)/w: T = eps*(1 - alpha*v^2), R = alpha*(2 - alpha*v^2) and D(v) = -sigma*eps*f*w/(2*alpha) on every branch (only w^2 = R and C^2 = 1 - T^2 are used), so g(T)*R^(n+1/2) = (-2*alpha*sigma*eps/f)*g(eps*(1-alpha*v^2))*(alpha*(2-alpha*v^2))^n*D(v) and the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image",
				tryIntegrateTrigHalfAngleRadicalRational,
			},
			{
				"hyperbolic-half-angle-radical-rational",
				"Detected a rational function of T(theta) times an odd half-integer power of alpha*(1 + eps*T(theta)) with T = sinh and eps = +-i, or T = cosh and eps = +-1 (RUBI 6.1.5: 1/(a+i*a*sinh(c+d*x))^(k/2), sinh(x)/sqrt(a+-i*a*sinh(x))), and rationalized it by v = C(theta)/sqrt(alpha*(1 + eps*T(theta))).",
				"with w = sqrt(R), R = alpha + eps*alpha*T(theta), v = C(theta)/w, C^2 = T^2 + mu and eps^2 = -mu (mu = +1 for T = sinh, -1 for T = cosh): v^2 = mu*(1 - eps*T)/alpha, T = (1 - mu*alpha*v^2)/eps, R = alpha*(2 - mu*alpha*v^2) and D(v) = f*w/(2*alpha*eps) on every branch (only w^2 = R, C^2 = T^2 + mu and eps^2 = -mu are used), so g(T)*R^(n+1/2) = (2*alpha*eps/f)*g((1-mu*alpha*v^2)/eps)*(alpha*(2-mu*alpha*v^2))^n*D(v) and the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image",
				tryIntegrateHyperbolicHalfAngleRadicalRational,
			},
			{
				"hyperbolic-csch-perfect-square-radical",
				"Detected an odd half-integer power of a + b*csch(theta) with b = +-i*a decided exactly (RUBI 6.6.2: sqrt(a-i*a*csch(c+d*x)), 1/(a+i*a*csch(c+d*x))^(3/2), (a+i*a*csch(c+d*x))^(5/2), sqrt(3+3*i*csch(x))), and rationalized it by v = coth(theta)/sqrt(a + b*csch(theta)).",
				"with R = a*(1 + eps*i*csch(theta)), eps = +-1, y = sqrt(R), C = coth(theta) and v = C/y: only y^2 = R, C^2 = 1 + csch^2 and (eps*i)^2 = -1 are used, so v^2 = (1 - eps*i*csch)/a, csch = eps*i*(a*v^2 - 1), R = a*(2 - a*v^2) and D(v) = (d/(2a))*(1 - a*v^2)*y on every branch (R = a*(t + eps*i)^2/(t^2 - 1) with t = e^theta is a square over a conic, not a Mobius square, so y alone does not rationalize it); with K*R^(k/2) = K*R^n*y for odd k = 2n+1 (Corless-Jeffrey Thm 5(c)), K*R^(k/2) dx = (2*a*K/d)*(a*(2 - a*v^2))^n/(1 - a*v^2) dv and the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of this rational image",
				tryIntegrateHyperbolicCschPerfectSquare,
			},
			{
				"trig-odd-parity-chain-substitution",
				"Detected an odd power of sin(theta) (or cos(theta)) times factors even in it, with symbolic slope, and substituted u = cos(theta) (or u = sin(theta)) without introducing sqrt(1-u^2).",
				"for F = K*sin(theta)^Ns*cos(theta)^Nc*Prod E_i with Ns odd and sin occurring in every E_i only under even integer powers, F = -(1/beta)*K*(1-u^2)^((Ns-1)/2)*u^Nc*Prod E_i(u)*D(u) with u = cos(theta) as an identity of values, so the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image; the u = sin(theta) chart is the mirror image; for even total trig parity the tangent chart u = tan(theta) (cot chart: u = cot(theta)) writes F = G(u) as an identity of values (sin = u cos, cos^2 = 1/(1+u^2)) and D(u) = beta*(1+u^2) transports an antiderivative of G/(beta*(1+u^2))",
				withParentRequest(tryIntegrateTrigOddParityChain, opts),
			},
			{
				"hyperbolic-odd-parity-chain-substitution",
				"Detected an odd power of sinh(theta) (or cosh(theta)) times factors even in it, with symbolic slope and a radical or symbolic power (RUBI 6.1.7 / 6.2.7: sinh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2), coth(e+f*x)*sqrt(a+a*sinh(e+f*x)^2), (a+b*sinh(e+f*x)^2)^p, ...), and substituted u = cosh(theta) (or u = sinh(theta)) without introducing sqrt(u^2-1) or sqrt(1+u^2).",
				"for F = K*sinh(theta)^Ns*cosh(theta)^Nc*Prod E_i with Ns odd and sinh occurring in every E_i only under even integer powers, F = (1/beta)*K*(u^2-1)^((Ns-1)/2)*u^Nc*Prod E_i(u)*D(u) with u = cosh(theta) and D(u) = beta*sinh(theta) as an identity of values (sinh^2 = cosh^2 - 1), so the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image; the u = sinh(theta) chart is the mirror image (cosh^2 = 1 + u^2); for an even exponent of the complement function the kappa charts multiply by the locally constant kappa = cosh(theta)/sqrt(cosh(theta)^2) (resp. sinh/sqrt(sinh^2)), kappa^2 = 1 and D(kappa) = 0 (Lemma 3.3.2); for even total hyperbolic parity the tangent chart u = tanh(theta) (coth chart: u = coth(theta)) writes F = G(u) as an identity of values (sinh = u cosh, cosh^2 = 1/(1-u^2), resp. cosh = u sinh, sinh^2 = 1/(u^2-1)) and D(u) = beta*(1-u^2) for both charts transports an antiderivative of G/(beta*(1-u^2))",
				withParentRequest(tryIntegrateHyperbolicOddParityChain, opts),
			},
			{
				"trig-euler-chart-substitution",
				"Detected a radical or fractional power of a trig function of one affine argument theta in an integrand that mentions the imaginary unit i (RUBI 4.3.1.2 / 4.3.2.1 / 4.3.3: sec(theta)^m*(a+i*a*tan(theta))^(n/2), ...), rewrote sin/cos through w = exp(i*theta) and integrated the resulting radical of a rational function of w (several top-level radicals are first merged into one, with their perfect powers extracted, at the price of a locally constant factor).",
				"with w = exp(i*theta), sin(theta) = -i*(w^2-1)/(2*w) and cos(theta) = (w^2+1)/(2*w) are identities of values (w != 0), so every radicand keeps its value and its principal radical, no branch is chosen, and the integrand is G(w) exactly; D(w) = i*beta*w with beta = dtheta/dx, so the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of G(w)/(i*beta*w) (the chart form of the hypertangent change of monomial over a field containing sqrt(-1), Bronstein section 5.10); top-level radicals R_j = B_j^(p_j) with common denominator q are merged through M = prod B_j(w)^(q*p_j) = c*P^q*T, (prod R_j)^q = M, so kappa = prod R_j/(P*T^(1/q)) has kappa^q = c free of x, hence is a constant (Bronstein section 3.3, Lemma 3.3.2) and int F dx = kappa*H(exp(i*theta)); only integrands that themselves mention i reach it, so a real integrand never gets a complex-exponential answer",
				withParentRequest(tryIntegrateTrigEulerChart, opts),
			},
			{
				"trig-half-angle-merged-chart",
				"Detected radicals of trig functions of one affine argument theta in a real integrand that the odd-parity, tangent and Euler charts declined (RUBI 4.5.1.2 / 4.5.2.1 / 4.5.3.1: cos(theta)^(k/2)*(a+a*sec(theta))^(n/2), ...), rewrote sin/cos through t = tan(theta/2), merged the top-level radicals into one radical of a polynomial in t with its perfect powers and constant extracted, and integrated the image.",
				"with t = tan(theta/2), sin(theta) = 2t/(1+t^2) and cos(theta) = (1-t^2)/(1+t^2) are identities of values, so every radicand keeps its value and its principal radical and the integrand is G(t) exactly; D(t) = (beta/2)*(1+t^2), so the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of 2*G(t)/(beta*(1+t^2)); top-level radicals R_j = B_j^(p_j) with common denominator q are merged through M = prod B_j(t)^(q*p_j) = c*P^q*T, (prod R_j)^q = M, so kappa = prod R_j/(P*T^(1/q)) has kappa^q = c free of x, hence is a constant (Bronstein section 3.3, Lemma 3.3.2) and int F dx = kappa*(2/beta)*H(tan(theta/2))",
				withParentRequest(tryIntegrateTrigHalfAngleChart, opts),
			},
			{
				"tan-rational-imaginary-linear-partial-fractions",
				"Detected a rational function of sin and cos of one affine argument theta with even total parity, the imaginary unit and a parameter, and no radical (RUBI 4.3.2.1: 1/((a+i*a*tan(theta))^m*(c+d*tan(theta))^n)); substituted u = tan(theta) and integrated the image with its poles merged over Q(i)(params) into linear factors.",
				"u = tan(theta): sin = u*cos and cos^2 = 1/(1+u^2) are identities of values, so F = G(u) exactly, and D(u) = beta*(1+u^2) transports any antiderivative of G/(beta*(1+u^2)) by the chain rule (Bronstein Lemma 3.2.2); the image is rewritten as N(u)/prod (u-r_j)^(m_j) with r_j in Q(i)(params), each multiplicity by exact division in K[u] and the rewrite checked on values, and the linear partial fractions are certified by the multi-linear route's exact identity",
				withParentRequest(tryIntegrateTanRationalOverImaginaryUnit, opts),
			},
			{
				"half-angle-square-radicand",
				"Detected a radical of c0*(1 +- cos(theta)) or c0*(1 +- sin(theta)), a constant times a perfect square in theta/2, with a cofactor the half-angle and odd-parity routes cannot take, and integrated Q^k times the cofactor, scaling by the locally constant ratio P^(k/2)/Q^k.",
				"c0*(1+cos t) = 2*c0*cos(t/2)^2, c0*(1-cos t) = 2*c0*sin(t/2)^2, c0*(1+sin t) = c0*(sin(t/2)+cos(t/2))^2, c0*(1-sin t) = c0*(cos(t/2)-sin(t/2))^2 are identities of values; with P = kappa*Q^2, y = P^(1/2) satisfies (y/Q)^2 = kappa, so y/Q is constant (Bronstein, Symbolic Integration I, Lemma 3.3.2) and integral of P^(k/2)*R dx = (P^(k/2)/Q^k) * integral of Q^k*R dx",
				withParentRequest(tryIntegrateHalfAngleSquareRadicand, opts),
			},
			{
				"trig-power-sici-fresnel",
				"Detected a circular-trig power of an affine, monomial, root, square-root-affine or quadratic argument times a power cofactor, substituted to the linear or quadratic argument, linearized the trig power, and reduced to the sine/cosine integrals and Fresnel integrals by exact integration-by-parts recurrences.",
				"integral cos(A+B*u)/u du = cos(A)*Ci(B*u) - sin(A)*Si(B*u) and its sin mirror (D Ci(z) = cos z/z, D Si(z) = sin z/z, NIST Handbook 6.2.9, 6.2.11); with s = sqrt(2/pi)*sqrt(B), integral cos(B*u)/sqrt(u) du = (2/s)*FresnelC(s*sqrt(u)) (D FresnelC(z) = cos(pi*z^2/2), DLMF 7.2.7; only s^2 = 2B/pi enters, so every branch of sqrt(B) works); quadratic arguments by completing the square; integer and half-integer powers by integration by parts; every answer is certified against the integrand by complex AD",
				tryIntegrateTrigSiCiFresnel,
			},
			{
				"imaginary-tangent-reciprocal-linearization",
				"Detected a cofactor with a pole (or radical) times a negative integer power of A + B*tan(theta) with B = +-i*A decided exactly over Q(params)(i) (RUBI 4.3.10: 1/((c+d*x)^m*(a+i*a*tan(e+f*x))^n)), rewrote the reciprocal as a finite sum of cos(2*k*theta) and sin(2*k*theta), and integrated the pieces in terms of Si and Ci.",
				"for A != 0 and B = sigma*i*A (sigma = +-1), A + B*tan(theta) = A*e^(sigma*i*theta)/cos(theta), so 1/(A + B*tan(theta)) = cos(theta)*e^(-sigma*i*theta)/A = (1 + e^(-2*sigma*i*theta))/(2*A) as an identity of values (entire right side; at a pole of tan both sides are 0), and (A + B*tan(theta))^(-n) = (2*A)^(-n)*Sum_{k=0..n} C(n,k)*(cos(2*k*theta) - sigma*i*sin(2*k*theta)) by the binomial theorem and de Moivre's formula for the integer k (the hypertangent change of monomial over a field containing sqrt(-1), Bronstein, Symbolic Integration I, section 5.10, printed p.166); linearity of the integral with constant coefficients reduces the integrand to the pieces R*cos(2*k*theta), R*sin(2*k*theta), and the assembled answer is certified against the original integrand by branch-aware complex AD",
				tryIntegrateImaginaryTangentReciprocal,
			},
			{
				"monomial-cofactor-ibp",
				"Detected x^m times a sum whose variable occurs only inside circular-trig calls (with a radical), and integrated it by repeated integration by parts through elementary antiderivatives of the cofactor.",
				"integral x^m*g dx = Sum_{k=0..m} (-1)^k*m!/(m-k)!*x^(m-k)*G_{k+1} with G_1 = integral g and G_{k+1} = integral G_k: differentiating telescopes to x^m*g, for any choice of the antiderivatives",
				tryIntegrateMonomialCofactorIBP,
			},
			{
				"trig-radical-quotient-split",
				"Detected a radical of a quotient of two trig expressions and split it into a product of radicals, scaling by the locally constant ratio, before integrating the split form.",
				"(A/B)^(1/2) = lambda * A^(1/2) * B^(-1/2) with lambda = (A/B)^(1/2)*B^(1/2)/A^(1/2); lambda^2 = 1, so lambda is algebraic over the constants and hence constant (Bronstein, Symbolic Integration I, Lemma 3.3.2), and integral of (A/B)^(k/2)*R dx = lambda^k * integral of A^(k/2)*B^(-k/2)*R dx",
				withParentRequest(tryIntegrateTrigRadicalQuotientSplit, opts),
			},
			{
				"trig-monomial-radical-normalization",
				"Detected a product of radicals whose radicands are different monomials in the circular trig functions of one argument (sqrt(d*sec)*sqrt(b*tan), sqrt(b*tan)/(a*sin)^(3/2), ...) and rewrote it through tan = sin/cos, sec = 1/cos as one normalized sin^A*cos^B integrand, scaling by the locally constant ratio of the original radicals to the normalized power.",
				"for R_j = M_j^(p_j) with M_j = c_j*sin^a_j*cos^b_j and p_j = r_j/q_j, N_j = c_j^(p_j)*sin^(a_j p_j)*cos^(b_j p_j) satisfies R_j^(q_j) = M_j^(r_j) = N_j^(q_j) (integer powers multiply exactly), so lambda_j = R_j/N_j has lambda_j^(q_j) = 1, is algebraic over the constants and hence constant (Bronstein, Symbolic Integration I, Lemma 3.3.2; locally constant on the domain); with z^alpha*z^beta = z^(alpha+beta) for one base z, integral of Prod R_j * rest dx = lambda * integral of rest*Prod N_j dx with lambda = Prod R_j / (Prod c_j^(p_j) * sin^A * cos^B)",
				tryIntegrateTrigMonomialRadicalNormalization,
			},
		}
		for _, sr := range substitutionRoutes {
			if disabledSubstitutionRoutes[sr.method] {
				continue
			}
			exact := false
			route := sr.route
			outcome, ok := tryElementaryTheoremOnly(sr.method, sr.description, sr.theorem,
				func(_ ast.Expr, v string) (string, bool) {
					return route(cloneExprAST(rawParsed), v, &exact)
				})
			if !ok {
				continue
			}
			if exact && outcome != nil && outcome.Certificate != nil {
				outcome.Certificate.Reason = "an exact transformation (" + sr.method + ") reduces the integrand to an image whose antiderivative was certified; the original result follows by the stated identity"
				outcome.Certificate.Verification = newVerified("exact transformation (" + sr.method + "): " + sr.theorem + "; the image antiderivative carries a certified inner verification")
				outcome.Certificate.Verified = outcome.Certificate.Verification.Certifies()
				outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
			}
			return outcome, true
		}
	}
	return nil, false
}

// disabledSubstitutionRoutes lets a test switch off a route of the parametric trig substitution
// block in tryStructuredPreExactOutcome, so that a test of a LATER stage (the exact core's compositum
// split, s3bey) keeps exercising that stage on integrands the new routes now answer first. Production
// code never writes it.
var disabledSubstitutionRoutes = map[string]bool{}

func buildPreExactOutcomeMetadata(parsed ast.Expr, variable string) ([]IntegrationAssumption, []FieldExtensionInfo) {
	assumptions := []IntegrationAssumption{{Kind: "base_field", Text: "K₀ = ℚ(" + variable + ") with D(" + variable + ") = 1"}}
	params := extractSymbolicParams(parsed, variable)
	if len(params) > 0 {
		assumptions = append(assumptions, IntegrationAssumption{
			Kind: "parameters",
			Text: "D(" + strings.Join(params, ", ") + ") = 0",
		})
	}
	builder := newIntegrationServiceBuilder(parsed, variable, params)
	if _, err := builder.BuildNormalized(parsed); err != nil {
		return assumptions, nil
	}
	return assumptions, extractFieldExtensionInfo(builder.Field)
}

func tryStructuredSpecialFunctionOutcome(expr, variable string, core *integrationExactCore, opts *IntegrateOptions, tracer *StructuredTracer) (*IntegrationOutcome, bool) {
	if core == nil || core.Result == nil || core.Builder == nil {
		return nil, false
	}

	// Ferratica-29z57: applyWeierstrassPostProcess zeroes the rational part of the result
	// it converts. Work on a shallow copy of the core and its result so that a DECLINED structured
	// route leaves the shared core.Result intact for the later consumers in
	// integrateExprUntransported (formatExactCoreForService and the heuristic comparison); they
	// used to see the rational part already consumed, i.e. silently dropped. An accepted
	// candidate carries the copy, whose rational part is zeroed exactly as before.
	coreCopy := *core
	resultCopy := *core.Result
	coreCopy.Result = &resultCopy
	core = &coreCopy

	trigRational, _ := applyWeierstrassPostProcess(core.Result, variable, core.Builder)

	trySimple := func(method, description string, fallback structuredSpecialFallback) (*IntegrationOutcome, bool) {
		return tryStructuredStringFallbackOutcome(expr, variable, core, tracer, opts.routeWorkContext(), trigRational, method, description, func() (string, bool) {
			return fallback(expr, variable, core.Builder, core.Result, trigRational)
		})
	}
	tryWithFrac := func(method, description string, fallback structuredSpecialFallbackWithFrac) (*IntegrationOutcome, bool) {
		return tryStructuredStringFallbackOutcome(expr, variable, core, tracer, opts.routeWorkContext(), trigRational, method, description, func() (string, bool) {
			return fallback(expr, variable, core.Builder, core.Result, core.FNum, core.FDen, trigRational)
		})
	}

	if outcome, ok := trySimple("ei-phase3-structured-candidate", "Detected the exponential/logarithmic obstruction family and lifted the existing Ei candidate into the integration service.", tryEiPhase3FallbackFromExpLogObstruction); ok {
		return outcome, true
	}
	if outcome, ok := tryWithFrac("erf-phase4-structured-candidate", "Detected the Gaussian hyperexponential residual family and lifted the existing erf candidate into the integration service.", tryErfPhase4FallbackFromHyperexpResidual); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("sici-phase5-structured-candidate", "Detected the trigonometric obstruction family and lifted the existing Si/Ci candidate into the integration service.", trySiCiPhase5FallbackFromTrigObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("ellipticf-phase6-structured-candidate", "Detected the quartic-radical obstruction family and lifted the existing EllipticF candidate into the integration service.", tryEllipticFPhase6FallbackFromRadicalObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("elliptice-phase11-structured-candidate", "Detected the trigonometric-radical obstruction family and lifted the existing EllipticE candidate into the integration service.", tryEllipticEPhase11FallbackFromTrigRadicalObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("li2-phase7-structured-candidate", "Detected the dilogarithmic obstruction family and lifted the existing Li_2 candidate into the integration service.", tryLi2Phase7FallbackFromLogObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("ti2-phase14-structured-candidate", "Detected the inverse-tangent-integral obstruction family and lifted the existing Ti_2 candidate into the integration service.", tryTi2Phase14FallbackFromLogQuadraticObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("li-phase15-structured-candidate", "Detected the logarithmic-integral obstruction family and lifted the existing li candidate into the integration service.", tryLiPhase15FallbackFromLogIntegralObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("clausen-phase13-structured-candidate", "Detected the log-sine obstruction family and lifted the existing Clausen candidate into the integration service.", tryClausenPhase13FallbackFromLogSineObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("fresnel-phase9-structured-candidate", "Detected the quadratic-trigonometric obstruction family and lifted the existing Fresnel candidate into the integration service.", tryFresnelPhase9FallbackFromTrigSquareObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("whittakerw-phase18-structured-candidate", "Detected the incomplete-gamma hyperexponential-power family and lifted the equivalent Slater WhittakerW candidate into the integration service.", tryWhittakerWPhase18FallbackFromHyperexpPowerObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("tricomiu-phase17-structured-candidate", "Detected the incomplete-gamma hyperexponential-power family and lifted the Slater Tricomi U candidate into the integration service with continuation-safe canonicalization.", tryTricomiUPhase17FallbackFromHyperexpPowerObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("gammainc-phase10-structured-candidate", "Detected the hyperexponential-power obstruction family and lifted the existing GammaInc candidate into the integration service.", tryGammaIncPhase10FallbackFromHyperexpPowerObstruction); ok {
		return outcome, true
	}
	if outcome, ok := trySimple("incompletebeta-phase12-structured-candidate", "Detected the beta-function obstruction family and lifted the existing IncompleteBeta candidate into the integration service.", tryIncompleteBetaPhase12FallbackFromPowerObstruction); ok {
		return outcome, true
	}
	return nil, false
}

func tryStructuredStringFallbackOutcome(expr, variable string, core *integrationExactCore, tracer *StructuredTracer, work *integrationRouteWork, trigRational, method, description string, buildCandidate func() (string, bool)) (*IntegrationOutcome, bool) {
	if core == nil || core.Result == nil || core.Builder == nil || buildCandidate == nil {
		return nil, false
	}
	formatted, ok := buildCandidate()
	if !ok || strings.TrimSpace(formatted) == "" || formatted == "0" || formatted == "Non-elementary integral" {
		return nil, false
	}
	if containsExposedInternalVar(formatted, variable) {
		return nil, false
	}

	ver := verifyStructuredCandidate(expr, formatted, variable)
	// AcceptsUnskipped keeps shipping what shipped before the typed verdict; Certificate.Verified
	// follows ver.Certifies() and Semantics is classified from the record below, so a route
	// recomputation ships labelled pending review, not verified (Ferratica-m3xp8).
	if !ver.AcceptsUnskipped() {
		return nil, false
	}
	// A genuine verification is required above; the independent refuter can only decline a
	// candidate whose verification was circular or branch-blind (Ferratica-23vv).
	if refuted, detail := preExactIndependentRefutation(expr, formatted, variable, nil); refuted {
		work.recordRefutation(expr, formatted, detail)
		return nil, false
	}

	if tracer != nil {
		tracer.PushSection("Structured Special-Function Candidate")
		tracer.AddStep("Method", description, "")
		tracer.AddStep("Candidate", "Accepted after differentiation verification.", formatted)
		if strings.TrimSpace(trigRational) != "" && strings.TrimSpace(trigRational) != "0" {
			tracer.AddStep("Trig rational component", "Weierstrass post-processing contribution preserved during service-layer candidate construction.", trigRational)
		}
		appendServiceVerificationTrace(tracer, ver)
		tracer.PopSection()
	}

	outcome := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      formatted,
		ExactResult:    core.Result,
		Assumptions:    core.Assumptions,
		Extensions:     core.Extensions,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-candidate",
			Method:       method,
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       "structured special-function fallback accepted after differentiation verification",
		},
		Trace: structuredTraceEntries(tracer),
	}
	if outcome.Certificate != nil {
		outcome.Certificate.TraceEntries = len(outcome.Trace)
	}
	outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
	return outcome, true
}

// costlyRadicalTowerAcross applies the same test across SEVERAL expressions (typically the
// integrand and the candidate result): symbolic differentiation-verification builds one field
// containing every radical of both sides, so the bases must be counted jointly — e.g.
// (1+x)^(5/2)/(1-x)^(11/2) (two radical bases) verified against a clean sqrt(1-x²) result still
// requires the two-radical compositum.
func costlyRadicalTowerAcross(variable string, exprs ...ast.Expr) bool {
	bases := map[string]bool{}
	costly := false
	var walk func(ast.Expr)
	record := func(base ast.Expr) {
		if base == nil || !exprDependsOnVariable(base, variable) {
			return
		}
		// Scope to ALGEBRAIC radicands only: fractional powers of transcendental bases (e.g.
		// (sin(x)²/cos(x)⁸)^(1/3)) belong to the softer fractional-transcendental gate below,
		// which falls back to the symbolic verifier instead of hard-declining.
		if !isRationalFunctionOfVar(base, variable) {
			return
		}
		coeffs, isPoly := polyExprToCoeffs(base, variable)
		if !isPoly {
			costly = true // non-polynomial rational radicand (quotient): compositum-grade blow-up
			return
		}
		// Key on the CANONICAL (expanded, rational) coefficient list rather than the formatted
		// string: the same base can arrive with its terms in different orders on the integrand
		// side vs. the candidate side (e.g. after parameter instantiation reformats "a+b*x" as
		// "3+5*x" but the candidate's own construction yields "5*x+3") — naive string comparison
		// would wrongly count one base as two, over-declaring a two-radical compositum.
		key := make([]string, len(coeffs))
		for i, c := range coeffs {
			if c == nil {
				key[i] = "0"
			} else {
				key[i] = c.RatString()
			}
		}
		bases[strings.Join(key, ",")] = true
	}
	walk = func(e ast.Expr) {
		if e == nil || costly || len(bases) >= 2 {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if exp, ok := extractSimpleRationalLiteral(n.Right); ok && exp != nil && !exp.IsInt() {
					record(n.Left)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && (n.Callee.Name == "sqrt" || n.Callee.Name == "cbrt") && len(n.Args) == 1 {
				record(n.Args[0])
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	for _, expr := range exprs {
		walk(expr)
	}
	return costly || len(bases) >= 2
}

// exprHasFreeParameters reports whether expr contains free symbols other than the integration
// variable and known constants (pi, e) — parametric results cannot be checked numerically, so
// the costly-radical hard-decline gate must not apply to them (symbolic fallback as before).
func exprHasFreeParameters(expr ast.Expr, variable string) bool {
	syms := map[string]bool{}
	collectFreeSymbols(expr, syms)
	for name := range syms {
		if name != variable && name != "pi" && name != "e" {
			return true
		}
	}
	return false
}

// preExactCandidateClassLine is the Candidate line of a pre-exact acceptance, worded by the class of
// the accepted answer. The elementary closures also carry routes whose answers are special
// functions (the Chebyshev Gauss 2F1 of 1/sqrt(x^3+1), erf answers), which were all announced as
// "a direct elementary closed form" (steps-mode spec F2, Ferratica-ducgu).
func preExactCandidateClassLine(formatted string) string {
	if containsNamedSpecialFunction(formatted) {
		return "Accepted before exact-core integration as a closed form in named special functions."
	}
	return "Accepted before exact-core integration as a direct elementary closed form."
}
