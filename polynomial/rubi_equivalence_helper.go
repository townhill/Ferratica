package polynomial

import (
	"regexp"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// RubiResultEquivalent reports whether a computed integration result should be treated
// as matching the RUBI reference answer, accepting mathematically equivalent primitives
// that differ only by output form or an additive constant.
//
// Source / rationale (Ferratica-cm98): the RUBI comparison suites previously used
// exact string equality, so equivalent antiderivatives were flagged as DIFFER purely from
// display forms (x^1, nested radical powers like ((1+x)^(1/2))^3, redundant signs) or from
// the integration-constant freedom. Equality is decided here in three escalating steps:
//
//  1. exact string match (fast path);
//  2. canonical display-form match (prunes the pure-display power artifacts);
//  3. differentiation: a computed primitive F and the reference G are antiderivatives of
//     the same integrand iff D(F) = D(G), i.e. F and G differ by a constant. We validate
//     D(F) = integrand via VerifyByDifferentiation, which certifies F as a correct
//     antiderivative (hence equivalent to G up to a constant). The check runs only after
//     a cheap syntactic preflight; VerifyByDifferentiation is intentionally not wrapped in
//     a timeout goroutine because it cannot be cancelled safely.
//
// "Non-elementary"/"CannotIntegrate" placeholders and empty results are never treated as
// equivalent.
func RubiResultEquivalent(integrand, variable, result, expected string) bool {
	r := strings.TrimSpace(result)
	e := strings.TrimSpace(expected)
	if r == e {
		return true
	}
	if rubiStripDisplayWhitespace(r) == rubiStripDisplayWhitespace(e) {
		return true
	}
	if r == "" {
		return false
	}
	lr := strings.ToLower(r)
	if strings.Contains(lr, "non-elementary") || strings.Contains(lr, "cannotintegrate") {
		return false
	}

	// Step 2: canonical display-form match.
	if CanonicalizeDisplayForm(r) == CanonicalizeDisplayForm(e) {
		return true
	}

	// Unspecified functions f(x), Derivative(n)(f)(x): only a check with them instantiated can decide.
	if hasAbstractFunctionCall(integrand) || hasAbstractFunctionCall(r) {
		return abstractFunctionCheck(integrand, r, variable)
	}

	// Appell F1 answers (Ferratica-swnq): the symbolic verifier has no F1 extension, so
	// rubiVerifiesIfCheap could only decline. The computed primitive is certified against the
	// integrand by branch-aware complex AD instead (the same helper the integration route uses);
	// like the other numeric comparison shortcuts, only a certificate (Valid and not Skipped) is
	// evidence, and a skipped or refuted check is a comparison decline, never equality.
	//
	// The same certificate decides every answer that CALLS a special function the symbolic verifier
	// has no extension for -- Hypergeometric2F1, the Fresnel integrals, the sine/cosine integrals
	// and erf/erfi (Ferratica-mdz9k): rubiSpecialFunctionCall matches a call with a word
	// boundary, so arcsin( or Sin( never trigger it.
	//
	// This block runs BEFORE the exp-poly-trig and trig-carrier shortcuts below: a trig integrand
	// with a sqrt or fractional power (cos(x)/sqrt(x)) is exactly the trig-carrier family, whose
	// numeric check cannot evaluate FresnelC/Ci/Si/erf and would DECIDE "not equal" on a correct
	// answer before this certificate was ever consulted.
	if strings.Contains(r, "AppellF1(") || rubiSpecialFunctionCall.MatchString(r) {
		ver := verifyHypergeometricAnswerByComplexAD(integrand, r, variable)
		return ver.Certifies()
	}
	// An integrand or answer in the functions of RUBI chapter 8, which the symbolic verifier has no
	// extension for (special_function_cdeval.go): a certificate settles it, anything else goes on.
	if rubiChapter8Call.MatchString(integrand) || rubiChapter8Call.MatchString(r) {
		if verifyHypergeometricAnswerByComplexAD(integrand, r, variable).Certifies() {
			return true
		}
	}
	// Polylogarithm and Legendre elliptic answers (RUBI batch 22): the symbolic verifier has no extension
	// for them either, and it skips outright when the answer carries explicit algebraic roots, as
	// log(-1+x+x^2)^2/x^3 does with sqrt(5). Only a certificate is evidence; anything else goes on.
	if rubiPolylogEllipticCall.MatchString(r) {
		if verifyHypergeometricAnswerByComplexAD(integrand, r, variable).Certifies() {
			return true
		}
	}

	// Step 2.5: theorem-backed exp-polynomial-trig families. The general
	// string verifier can spend minutes simplifying the rational field for
	// d^x*x^n*sin(x)/cos(x) outputs, even though this family is handled by the
	// exact Bronstein hyperexponential 2x2 coefficient system in
	// tryIntegrateExpPolyTrig. Use that recognizer as the proof that the
	// integrand is in the family, then validate the displayed primitive with
	// the same bounded numeric derivative certificate used by that theorem
	// route. This is a RUBI comparison shortcut, not an integration rule.
	if ok, decided := rubiExpPolyTrigEquivalent(integrand, variable, r); decided {
		return ok
	}

	// Algebraic extensions over a circular-trig carrier are certified by the
	// integration route after the exact u=sin/cos/tan pullback. Rebuilding the
	// original trig/radical compositum here is redundant and can dominate an
	// entire shard under contention. For parameter-free members of that same
	// structural family, use the route's finite branch-aware derivative check.
	// A failed or unavailable sample is a comparison decline, never equality.
	if ok, decided := rubiTrigCarrierEquivalent(integrand, variable, r); decided {
		return ok
	}

	// Trig of several distinct arguments (or of a logarithm): the symbolic verifier declines, so the
	// bounded numeric checks decide (rubiMultiArgumentTrigEquivalent).
	if ok, decided := rubiMultiArgumentTrigEquivalent(integrand, variable, r); decided {
		if ok {
			return true
		}
	}

	// Many free parameters (five or more, counted over the pair): the symbolic re-verification below
	// instantiates them and differentiates in a field over all of them, which ran for minutes on the
	// nine-parameter answers of (a+b*x)^4*log(e*(f*(a+b*x)^p*(c+d*x)^q)^r) (RUBI 3.2.3, batch 09),
	// although the branch-aware complex-AD certificate decides them in milliseconds. A certificate is
	// equality. A refutation is NOT a verdict here: float64 complex AD cannot evaluate the correct 790 KB
	// rational answer for 1/(((a+b*x)*(c+d*x)*(e+f*x))^3) (RUBI 1.3.1, coefficients like f^47*d^27*c^20
	// cancel to noise), and it refuted an answer the symbolic path had PASSED at the base, so a refutation
	// and an inconclusive check both go on to the symbolic path, which decides as before.
	if rubiManyParameterPair(integrand, r, variable) {
		if ver := verifyHypergeometricAnswerByComplexAD(integrand, r, variable); ver.Certifies() {
			return true
		}
	}
	// Step 3: differentiation-based validation for forms that are cheap enough to verify.
	if rubiVerifiesIfCheap(integrand, r, variable) {
		return true
	}
	return rubiShiChiCall.MatchString(r) && rubiHighPrecisionComplexADEquivalent(integrand, r, variable)
}

// rubiShiChiCall matches a call of Shi or Chi, with the same word boundary as rubiSpecialFunctionCall.
var rubiShiChiCall = regexp.MustCompile(`(^|[^A-Za-z_])(Shi|Chi)\(`)

// rubiHighPrecisionComplexADEquivalent certifies an answer by the 256-bit complex-AD derivative
// alone: at least 5 of the sample points on every parameter set, worst relative error below 1e-8
// with the lifted-value sensitivity included (verifyComplexADAtHighPrecision).
//
// It exists for the Shi/Chi display fold (Ferratica-3i86i). The shifted family prints, as
// RUBI does, cosh(k)*Shi(u) + sinh(k)*Chi(u) with k = a - b*c/d, and at the verifier's parameter
// sets the two terms of its derivative reach 1e13 and cancel to O(1): the float64 certificate is
// off by up to 0.2 on a correct answer, and the symbolic verifier declines when the integrand is a
// power of a hyperbolic function (sinh(a+b*x)^2/(c+d*x)). The 256-bit derivative agrees to 1e-60.
// Only a certificate is evidence; anything less leaves the comparison undecided (false).
func rubiHighPrecisionComplexADEquivalent(integrand, result, variable string) bool {
	ia, errs := parser.Parse(integrand)
	if len(errs) > 0 || ia == nil {
		return false
	}
	ra, errs := parser.Parse(result)
	if len(errs) > 0 || ra == nil {
		return false
	}
	_, sets, ok := hypergeometricFreeParams(variable, ia, ra)
	if !ok {
		return false
	}
	for _, params := range sets {
		v := verifyComplexADAtHighPrecision(ra, ia, variable, params, hypergeometricVerifyPoints)
		if v.checked < 5 || v.worst >= 1e-8 {
			return false
		}
	}
	return true
}

// rubiSpecialFunctionCall matches a CALL of a special function that only the branch-aware complex-AD
// certificate can check (Ferratica-mdz9k). The leading boundary is "start or a character that
// cannot continue an identifier", so the name must be a whole identifier: erf( matches but
// myerf( does not, and arcsin(, Sin( or sinh( are not on the list at all.
var rubiSpecialFunctionCall = regexp.MustCompile(`(^|[^A-Za-z_])(Ci|Si|FresnelC|FresnelS|erfi?|AppellF1|Hypergeometric2F1|HypergeometricPFQ|GammaInc)\(`)

// rubiChapter8Call matches a call of an RUBI chapter 8 function, or of a reciprocal inverse hyperbolic
// function, with the word boundary of rubiSpecialFunctionCall.
var rubiChapter8Call = regexp.MustCompile(`(^|[^A-Za-z_])(Ei|Li|li|Shi|Chi|GAMMA|Gamma|lnGAMMA|Psi|PolyGamma|Zeta|ProductLog|LambertW|asech|acsch|acoth)\(`)

// rubiPolylogEllipticCall matches a call of polylog (RUBI's spelling, or the printer's PolyLog) or of a Legendre
// elliptic integral, with the word boundary of rubiSpecialFunctionCall.
var rubiPolylogEllipticCall = regexp.MustCompile(`(^|[^A-Za-z_])(polylog|PolyLog|elliptic_f|elliptic_e|elliptic_pi)\(`)

func rubiStripDisplayWhitespace(s string) string {
	return strings.Join(strings.Fields(s), "")
}

func rubiExpPolyTrigEquivalent(integrand, variable, result string) (ok bool, decided bool) {
	parsedIntegrand, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsedIntegrand == nil {
		return false, false
	}
	if _, familyOK := tryIntegrateExpPolyTrig(parsedIntegrand, variable); !familyOK {
		return false, false
	}
	parsedResult, errs := parser.Parse(result)
	if len(errs) > 0 || parsedResult == nil {
		return false, true
	}
	return verifyDerivativeNumeric(parsedResult, parsedIntegrand, variable), true
}

// rubiTrigCarrierEquivalent decides a trig + radical integrand numerically; (_, false) means the
// integrand is not in that family or the result is a root sum (left to rubiVerifiesIfCheap).
//
// PARAMETER-FREE rows use the route's finite branch-aware derivative check
// (verifyAntiderivativeNumeric). PARAMETRIC rows (any symbol other than the variable, in the
// integrand or the result) used to be DECIDED "not equal" without evaluating anything, so every
// correct parametric trig/radical answer read DIFFER unseen (Ferratica-pdx05): on RUBI
// 4.2.4.2 all 79 DIFFER rows are correct antiderivatives (the positive-real derivative check passes
// 79/79 and fails 79/79 once the answer is scaled by 1.01). They now go through
// verifyRenderedAnswerNumeric: complex samples with every parameter bound at BOTH signs, and only a
// Match counts. Not positive-only real sampling: a parameter radical has no sign, sqrt(a)*sqrt(u)
// and sqrt(a*u) agree for a > 0 and differ by the locally constant factor exp(2*pi*i*w*K) = -1 on
// part of the u-plane for a < 0 (Corless-Jeffrey 1996, pp.30-31, the unwinding number K), so an
// answer that is right on positive parameters only must not be accepted.
//
// This stays cheap (milliseconds) and never falls through to the symbolic verifier, whose
// re-verification of the trig/radical compositum is what this shortcut exists to avoid. Mismatch
// and Decline are both "not equal", never equality: a row whose far-ring samples are numerically
// ambiguous (float64 trig values at |Im| of several radians, rsClassifySample) stays Decline.
func rubiTrigCarrierEquivalent(integrand, variable, result string) (ok bool, decided bool) {
	parsedIntegrand, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsedIntegrand == nil || !containsTrigCall(parsedIntegrand) {
		return false, false
	}
	if !exprContainsSqrtCall(parsedIntegrand) &&
		!exprContainsFractionalPower(parsedIntegrand) &&
		!exprContainsLogOfTrigCall(parsedIntegrand, variable) {
		return false, false
	}
	// A rendered root sum Σ_{z: P(z)=0} is not parser syntax, so the parse below would DECIDE
	// "not equal" without looking at the answer, and the Σ-aware numeric check in
	// rubiVerifiesIfCheap (verifyRenderedRootSumNumeric, parameters bound at both signs, only a
	// Match counts) would never run. That made every parametric trig/radical row answered by a
	// RootSum log part read DIFFER unseen (Ferratica-s3bey). Decline here instead.
	if answerHasRootSum(result) {
		return false, false
	}
	parsedResult, errs := parser.Parse(result)
	if len(errs) > 0 || parsedResult == nil {
		return false, true
	}
	if exprHasSymbolsOtherThan(parsedIntegrand, variable) ||
		exprHasSymbolsOtherThan(parsedResult, variable) {
		return rubiRenderedOrComplexADEquivalent(integrand, result, variable), true
	}
	// A parameter-free integrand that is complex-valued on the whole real line (sqrt(-1+cos(x)^2) =
	// sqrt(-sin(x)^2), RUBI 4.2.7) has no real samples, so the real check ABSTAINS; that is an
	// inability to sample, not a disagreement. Decide it by the complex sweep instead, where only a
	// Match counts (Ferratica-mdz9k). A decisive real failure stays final.
	switch verifyAntiderivativeNumericVerdict(integrand, result, variable, nil) {
	case numericDerivativePass:
		return true, true
	case numericDerivativeFail:
		// The float64 failure is final unless the 256-bit derivative on the real line contradicts it
		// (rubiRealFailOverruled); the complex sweep must agree as well.
		return rubiRealFailOverruled(integrand, result, variable, nil) &&
			rubiRenderedOrComplexADEquivalent(integrand, result, variable), true
	}
	return rubiRenderedOrComplexADEquivalent(integrand, result, variable), true
}

// rubiRealFailGrid is the real sample grid of rubiRealFailOverruled: 41 points across [-2, 2], the range
// verifyAntiderivativeNumericVerdict samples, at a spacing no rational multiple of pi lands on.
var rubiRealFailGrid = func() []float64 {
	g := make([]float64, 0, 41)
	for k := 0; k <= 40; k++ {
		g = append(g, -1.9731+0.09853*float64(k))
	}
	return g
}()

// rubiRealFailBindings are the positive parameter values rubiRealFailOverruled binds, in the range
// (0.5, 2.5) that verifyAntiderivativeNumericVerdict draws from; parameter k of a binding takes entry
// k modulo the length, so the parameters of one binding are distinct for up to eight parameters.
var rubiRealFailBindings = [][]float64{
	{1.3, 0.7, 2.1, 0.9, 1.7, 0.6, 2.3, 1.1},
	{0.6, 2.2, 0.8, 1.7, 1.2, 2.4, 0.9, 1.9},
	{2.3, 1.4, 0.55, 1.15, 0.75, 1.6, 2.05, 0.65},
}

// rubiRealFailOverruled reports whether a numericDerivativeFail of the float64 real-sample check is
// contradicted by the 256-bit derivative on the real line.
//
// WHY IT EXISTS. verifyAntiderivativeNumericVerdict differentiates the answer by a float64 central
// difference, and reports Fail on the first converged disagreement. A correct answer whose terms cancel
// fails it: the primitive of tanh(8*x)^(1/3) has log(cbrt(tanh(8*x)) - 1), and for x > 1 the argument is
// 1e-12 with three significant digits left, so both difference quotients agree with each other and not
// with the integrand (RUBI 6.3 line 20). The primitive of 1/(x*sqrt(a+b/(c+d*x^2))) fails the same way
// (RUBI 1.3 line 346). The 256-bit evaluator differentiates analytically and has no such cancellation.
//
// THE POLICY. Every refutation by a float64 evaluation needs a confirmation at 256 bits
// (cdTinyConstantsKey, preExactUndefinedConfirmed); this applies that rule to the real-sample Fail. The
// answer is read on the same real domain as the failed check: real points of [-2, 2], positive
// parameters, principal values with the cut taken from above (verifyComplexADAtHighPrecisionRealAxis).
// On each binding:
//   - a sample AGREES when its residual plus the lift sensitivity bound is below 1e-8;
//   - a sample is a CONFIRMED MISMATCH when its residual is above 1e-6 and a hundred times what the
//     lift sensitivity can explain (complexADHighPrecisionSample), and the same holds with the
//     real-axis snap switched off. One of them anywhere keeps the Fail;
//   - anything else (no value, or a residual the sensitivity explains) is inconclusive and counts for
//     neither side.
//
// Why the second reading. Real-axis mode makes a part 1e-13 below |z| exactly zero, on the ground that
// only rounding produces one (cdRealAxisNoise). A saturating function produces one genuinely: at
// x = -1.9 the argument (2*cbrt(tanh(8*x)) - 1)/sqrt(3) of an arctan is i*(1 - 4e-14) + 2e-14, a point
// 1e-13 from the branch point i, and the snap moves it onto the imaginary axis and changes the value by
// O(1). A residual that appears only with the snap depends on reading that part as noise, which at such
// a point it is not, so the sample decides nothing. It is not counted as agreeing either.
//
// The Fail is overruled only with no confirmed mismatch and at least 30 of the 41 samples agreeing on
// every binding. That is denser than the check it overrules (10 samples) and than its Dense form (40),
// so an answer wrong on a real subinterval, the sign-carrier error the real check exists to catch
// (Ferratica-3pgle), is seen here too. The caller still requires the both-sign complex sweep.
func rubiRealFailOverruled(integrand, result, variable string, params []string) bool {
	ia, errs := parser.Parse(integrand)
	if len(errs) > 0 || ia == nil {
		return false
	}
	ra, errs := parser.Parse(result)
	if len(errs) > 0 || ra == nil {
		return false
	}
	ia = rsCubeRootsAsPowers(ia)
	ra = rsCubeRootsAsPowers(ra)
	if len(params) > len(rubiRealFailBindings[0]) {
		return false
	}
	bindings := rubiRealFailBindings
	if len(params) == 0 {
		bindings = bindings[:1]
	}
	for _, values := range bindings {
		binding := map[string]complex128{}
		for k, name := range params {
			binding[name] = complex(values[k], 0)
		}
		agree := 0
		for _, x := range rubiRealFailGrid {
			residual, sensitivity, excluded := complexADHighPrecisionSample(ra, ia, variable, binding, complex(x, 0), true)
			if excluded != "" {
				continue
			}
			switch {
			case residual+sensitivity < 1e-8:
				agree++
			case residual > 1e-6 && residual > 100*sensitivity:
				plain, plainSensitivity, plainExcluded := complexADHighPrecisionSample(ra, ia, variable, binding, complex(x, 0), false)
				if plainExcluded != "" || (plain > 1e-6 && plain > 100*plainSensitivity) {
					return false
				}
			}
		}
		if agree < 30 {
			return false
		}
	}
	return true
}

// rubiRenderedOrComplexADEquivalent is the complex sweep of rubiTrigCarrierEquivalent: a rendered Match is
// equality and a rendered Mismatch is final; when the rendered verifier DECLINES (an answer with complex
// splitting-field constants such as sqrt(-4), which its lift-sensitivity guard cannot settle), the
// branch-aware complex-AD certificate decides, with only a certificate (Valid and not Skipped) counting as
// equality, as for the special-function answers above (RUBI 4.4.2 sqrt(1-cot(x)^2), batch 13).
func rubiRenderedOrComplexADEquivalent(integrand, result, variable string) bool {
	switch verifyRenderedAnswerNumeric(integrand, result, variable) {
	case renderedMatch:
		return true
	case renderedMismatch:
		return false
	}
	return verifyHypergeometricAnswerByComplexAD(integrand, result, variable).Certifies()
}

func rubiVerifiesIfCheap(integrand, result, variable string) (ok bool) {
	if reason := rubiVerificationSkipReason(result); reason != "" {
		// The root-sum/splitting-field decline exists because the SYMBOLIC re-verification blows
		// up, and because parser.Parse cannot read the rendered Σ_{z: P(z)=0} syntax at all — so
		// VerifyByDifferentiation reports "unsupported verification syntax" rather than a verdict.
		// A bounded NUMERICAL derivative check on the rendered form is available for exactly that
		// display family, in the same spirit as the other numeric comparison paths above. A Match is
		// evidence and a Mismatch is final; a Decline of a PARAMETRIC row is decided by
		// rubiParametricDeclineNumericEquivalent, and a parameter-free one keeps the refusal.
		if reason == rootSumDisplayFormSkipReason {
			// Not only Σ answers carry this reason: explicit omega(n,k) roots do too, and the sweep
			// reads them (omegaCallIndices), so it is asked about any rendered answer.
			switch verifyRenderedAnswerNumeric(integrand, result, variable) {
			case renderedMatch:
				return true
			case renderedMismatch:
				return false
			}
			// The sweep DECLINED (an orbit whose roots it cannot recover at every sign binding): that
			// is an inability to sample, not a disagreement, and it used to read DIFFER unseen for a
			// correct parametric answer (RUBI 1.2.1.2 (b*d+2*c*d*x)^(17/2)/(a+b*x+c*x^2)^3). A
			// PARAMETRIC row is decided by rubiParametricDeclineNumericEquivalent instead: a Σ
			// answer has no complex-AD evaluation, so the real-sample derivative check decides it
			// (Ferratica-uuypb); only a pass is evidence.
			return rubiParametricDeclineNumericEquivalent(integrand, result, variable, true)
		}
		// Ferratica-rgft: the complex splitting-field decline has the same shape. It exists
		// because the SYMBOLIC re-verification of a complex-constant answer (sqrt(-2), (-2)^(3/2),
		// ...) blows up, not because such an answer is wrong. The bounded numeric derivative check
		// on the rendered form (branch-aware complex evaluation at off-axis points) is available
		// here as well, so a genuinely complex-constant antiderivative is no longer refused unseen.
		// Only a verified outcome is evidence: a mismatch or an indecisive check keeps the refusal.
		if reason == complexSplittingFieldSkipReason {
			// The radical of a negative constant is tested first, so an answer with BOTH sqrt(-3) and
			// a Σ block lands here, where neither check below can read the Σ: x/((1+x)*(1-x^3)^(1/3))
			// (RUBI Welz) read DIFFER although the both-sign sweep Matches it and its 11/10 copy is a
			// Mismatch. An omega(n,k) answer is in the same position.
			//
			// A Match decides any answer, also one that parses: the 5.7k-character log part of
			// 1/((3-2*x)^(21/2)*(1+x+2*x^2)^10) is off by 0.06 in float64 complex AD and Matches at
			// 256 bits, where its 11/10 copy is a confirmed Mismatch. A Mismatch is final only for an
			// answer the checks below cannot read at all.
			switch verifyRenderedAnswerNumeric(integrand, result, variable) {
			case renderedMatch:
				return true
			case renderedMismatch:
				if answerHasRootSum(result) {
					return false
				}
			}
			if verified, _ := chebyshevResultNumericOutcome(result, integrand, variable); verified {
				return true
			}
			// The branch-aware complex-AD certificate decides when the numeric outcome is not a
			// verification (the complex-log closed form of the pole pair u = +-i over a parametric
			// quadratic, batch 13); only a certificate counts.
			return verifyHypergeometricAnswerByComplexAD(integrand, result, variable).Certifies()
		}
		// Ferratica-mdz9k: every OTHER skip reason was a refusal unseen, too. Each exists
		// because the SYMBOLIC re-verification of that display family blows up, not because the
		// answer is wrong: the length cap ("exceeds secondary-verification complexity limit") is
		// tested before the root-sum reason, so a long Σ answer that verifyRenderedRootSumNumeric
		// would decide never reached it, and the inverse-function and nested-radical display forms
		// had no numeric path at all. On RUBI 4.1.3/4.1.7 seven correct antiderivatives read DIFFER
		// for this reason alone (each Match/pass, each 101/100-tampered copy Mismatch/FAIL).
		return rubiSkipReasonNumericEquivalent(integrand, result, variable)
	}
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	// Costly radical towers (jointly across integrand and result): symbolic verification builds
	// the multi-radical/quotient-radicand compositum and blows up in dense multivariate GCD
	// (observed: RUBI 1.1.1 (1+x)^(5/2)/(1-x)^(11/2) vs a sqrt(1-x²)-form result, ~20min).
	// Decide numerically or not at all — "not cheap" is exactly this helper's decline contract.
	rAST, rerrs := parser.Parse(result)
	iAST, ierrs := parser.Parse(integrand)
	if len(rerrs) == 0 && len(ierrs) == 0 && rAST != nil && iAST != nil &&
		costlyRadicalTowerAcross(variable, rAST, iAST) {
		if exprHasFreeParameters(rAST, variable) {
			// A PARAMETRIC costly tower used to be refused outright, so every explicit
			// parametric radical primitive compared as DIFFER whatever its derivative, while
			// the same answer printed as a Σ RootSum was decided numerically above. Decide it
			// the same way: the real-sample derivative check with positive parameter bindings
			// that the integration routes themselves use to accept such candidates
			// (verifyAntiderivativeNumeric). Only a pass is evidence; an abstention or a
			// decisive failure keeps the refusal (Ferratica-gulq3).
			params := map[string]bool{}
			for _, p := range collectFreeParams(iAST, variable) {
				params[p] = true
			}
			for _, p := range collectFreeParams(rAST, variable) {
				params[p] = true
			}
			names := make([]string, 0, len(params))
			for p := range params {
				names = append(names, p)
			}
			sort.Strings(names)
			switch verifyAntiderivativeNumericVerdict(integrand, result, variable, names) {
			case numericDerivativePass:
				return true
			case numericDerivativeFail:
				// The real samples fail a correct answer whose radical of a parameter expression is
				// imaginary at some positive binding: arctan(sqrt(c+d*x^2)/k)/k with k = sqrt((d-c*a^2)/a^2)
				// is real for every binding (atanh when d < c*a^2) but NaN in real arithmetic (RUBI 5.3.2
				// arctan(a*x)/(c+d*x^2)^(9/2), Ferratica-egnyy). The exact instantiation
				// certificate of the high-power branch below decides it; nothing else overrules the fail.
				if ver, applicable := verifyByParameterInstantiation(integrand, result, variable); applicable && rubiCertifiedOrSampled(ver) {
					return true
				}
				// The real samples are float64, and they also fail a correct high-degree answer whose
				// terms cancel: (d+c^2*d*x^2)^(5/2)*(a+b*asinh(c*x))^2 has x^11 terms (RUBI 7.1.2).
				// The 256-bit derivative settles that. It needs the both-sign rendered Match too,
				// since complex samples alone can miss a sign error on a real subinterval.
				//
				// The same Match with the 256-bit derivative on the REAL line, at positive parameters,
				// contradicts the float64 Fail on its own domain (rubiRealFailOverruled). It decides
				// an answer the complex certificate cannot: one of whose fixed parameter sets is
				// degenerate for the 256-bit evaluator (1/(x*sqrt(a+b/(c+d*x^2))), RUBI 1.3 line 346).
				return verifyRenderedAnswerNumeric(integrand, result, variable) == renderedMatch &&
					(rubiHighPrecisionComplexADEquivalent(integrand, result, variable) ||
						rubiRealFailOverruled(integrand, result, variable, names))
			}
			// Complex constants in the answer of a real integrand defeat the real-sample check; the
			// complex-AD certificate decides those (see the end of this function).
			if astMentionsImaginaryUnit(rAST) && !astMentionsImaginaryUnit(iAST) {
				return verifyHypergeometricAnswerByComplexAD(integrand, result, variable).Certifies()
			}
			// An abstaining real check (a complex integrand such as sec(a+2*log(c*x^(i/2)))^3, RUBI 4.7.5)
			// is decided by the complex sweep, where only a Match or a certificate counts
			// (Ferratica-3pgle).
			return rubiRenderedOrComplexADEquivalent(integrand, result, variable)
		}
		if verified, _ := chebyshevResultNumericOutcome(result, integrand, variable); verified {
			return true
		}
		return rubiRenderedOrComplexADEquivalent(integrand, result, variable)
	}
	// Parametric high-power shapes (e.g. 1/(x*(a+b*x)^7) vs its partial-fraction result):
	// the full symbolic verification spins in multivariate GCD over the parameter field
	// (~54min observed on RUBI 1.1.1 parametric). Check by parameter instantiation (a sampled
	// pass is accepted here by rubiCertifiedOrSampled's policy); an inconclusive instantiation
	// is a decline ("not cheap"), never a fall-through into the blow-up.
	if len(rerrs) == 0 && len(ierrs) == 0 && rAST != nil && iAST != nil &&
		parametricHighPowerShape([]ast.Expr{iAST, rAST}, variable) {
		ver, applicable := verifyByParameterInstantiation(integrand, result, variable)
		if applicable && rubiCertifiedOrSampled(ver) {
			return true
		}
		if applicable && ver.Refuted() {
			return false
		}
		return rubiRenderedOrComplexADEquivalent(integrand, result, variable)
	}
	// Only a certificate is evidence of equivalence. This is a comparison harness: it has no label
	// channel, so a route-recomputation record (the candidate equals the text this package's own route
	// produced, nothing differentiated) would report "equivalent to the expected answer" for an answer
	// that is merely self-consistent. A skip and a pending-review record are not evidence either
	// (Ferratica-m3xp8). The one kind of record that IS accepted here besides a certificate, by an
	// explicit policy, is a sample (rubiCertifiedOrSampled: a numeric finite-difference pass,
	// Ferratica-x3lna, or an instantiation pass, Ferratica-ngb1i).
	ver := rubiVerifyCandidate(integrand, result, variable)
	if rubiCertifiedOrSampled(ver) {
		return true
	}
	// A symbolic SKIP or inconclusive record is not a refutation, and a PARAMETRIC answer used to
	// read DIFFER unseen on it. Decide it by rubiParametricDeclineNumericEquivalent (the both-sign
	// complex-AD certificate; the costly-radical-tower branch above applies the positive-parameter
	// real check to parametric answers instead). A symbolic REFUTATION stays final, and only a
	// certificate or a pass is evidence, so this can only turn a refusal into an acceptance
	// (Ferratica-uuypb).
	if !ver.Refuted() && rAST != nil && iAST != nil &&
		(exprHasFreeParameters(iAST, variable) || exprHasFreeParameters(rAST, variable)) &&
		rubiParametricDeclineNumericEquivalent(integrand, result, variable, false) {
		return true
	}
	// A real integrand with an answer in complex constants (i, sqrt(a - c + i*b): the closed form of the pole
	// pair u = +-i over a parametric quadratic, batch 13) is beyond the symbolic verifier, which does not
	// reduce modulo i^2+1; the branch-aware complex-AD certificate decides it, and only a certificate counts.
	if rAST != nil && iAST != nil && astMentionsImaginaryUnit(rAST) && !astMentionsImaginaryUnit(iAST) {
		return verifyHypergeometricAnswerByComplexAD(integrand, result, variable).Certifies()
	}
	return false
}

// rubiMultiArgumentTrigEquivalent decides, numerically, a trig integrand whose circular functions have
// two or more DISTINCT arguments, or an argument with a logarithm (tan(a+i*log(x))): the symbolic
// verifier builds one hypertangent per argument and declines, so 17 correct antiderivatives in RUBI
// batch 14 (csc(c+b*x)*sin(a+b*x), ...) compared DIFFER unseen (Ferratica-3pgle). It is a family
// shortcut like rubiTrigCarrierEquivalent: a both-sign complex Match, or the branch-aware complex-AD
// certificate when the rendered sweep declines, is equality; anything else is "not equal". (_, false)
// means the integrand is not in the family.
func rubiMultiArgumentTrigEquivalent(integrand, variable, result string) (ok bool, decided bool) {
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return false, false
	}
	args := map[string]bool{}
	logArg := false
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && isCircularTrigName(strings.ToLower(n.Callee.Name)) &&
				containsVariable(n.Args[0], variable) {
				args[strings.TrimSpace(formatExpr(n.Args[0]))] = true
				if strings.Contains(formatExpr(n.Args[0]), "log(") {
					logArg = true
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
	walk(parsed)
	if len(args) < 2 && !logArg {
		return false, false
	}
	return rubiRenderedOrComplexADEquivalent(integrand, result, variable), true
}

// rubiSkipReasonNumericEquivalent decides a result whose symbolic re-verification is skipped by the
// bounded numeric derivative checks the other comparison shortcuts already use, never by the symbolic
// verifier the skip exists to avoid (Ferratica-mdz9k).
//
// The evidence is verifyRenderedAnswerNumeric: complex samples with every parameter bound at BOTH
// signs (a parameter radical has no sign, Corless-Jeffrey 1996 pp.30-31), root sums evaluated per
// root; only a Match counts and a Mismatch is final. When that sweep declines (e.g. a
// floor((x+pi)/(2*pi)) continuity term, which has no complex evaluation), a PARAMETER-FREE row falls
// back to the real-sample finite-difference check that rubiTrigCarrierEquivalent applies to the
// parameter-free trig/radical rows. With parameters a decline is decided by
// rubiParametricDeclineNumericEquivalent: positive real samples alone cannot support a verdict about
// a parametric radical (Ferratica-pdx05), so that check rests on the both-sign complex-AD
// certificate, and only a Σ root-sum answer, which no complex evaluation can see, falls back to the
// real-sample check (Ferratica-uuypb).
func rubiSkipReasonNumericEquivalent(integrand, result, variable string) bool {
	switch verifyRenderedAnswerNumeric(integrand, result, variable) {
	case renderedMatch:
		return true
	case renderedMismatch:
		return false
	}
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 || iAST == nil {
		return false
	}
	if exprHasSymbolsOtherThan(iAST, variable) {
		// A PARAMETRIC row whose both-sign sweep declined stayed "not equal" unseen, so every correct
		// parametric answer longer than serviceVerificationComplexityLimit read DIFFER whatever its
		// derivative (RUBI 1.2.1.2 sqrt(a+b*x+c*x^2)/(d+e*x)^5, ^6 and 1/((d+e*x)^4*sqrt(...)):
		// each is certified by the both-sign complex-AD certificate, and its 101/100-tampered copy
		// is refuted). The sweep is not repeated: it has just declined.
		return rubiParametricDeclineNumericEquivalent(integrand, result, variable, true)
	}
	if !answerHasRootSum(result) {
		rAST, rerrs := parser.Parse(result)
		if len(rerrs) > 0 || rAST == nil || exprHasSymbolsOtherThan(rAST, variable) {
			return false
		}
	}
	return verifyAntiderivativeNumericVerdict(integrand, result, variable, nil) == numericDerivativePass
}

// rubiParametricDeclineNumericEquivalent decides a PARAMETRIC answer that the symbolic route and
// the both-sign rendered sweep could not decide: the record was a SKIP or a Decline, never a
// refutation, and declining is not a proof of non-equivalence (Ferratica-uuypb).
//
// It follows the costly-radical-tower branch of rubiVerifiesIfCheap (Ferratica-gulq3),
// which decides a parametric answer by the real-sample derivative check, but it does NOT let a
// positive-parameter real pass stand alone, because a parameter radical has no sign: sqrt(a)*sqrt(u)
// and sqrt(a*u) agree for a > 0 and differ by the locally constant factor exp(2*pi*i*w*K) on part of
// the u-plane for a < 0 (Corless-Jeffrey 1996, Thm 5(b),(c) p.31 and the clearcut region of §3
// p.30). An answer right only on positive parameters passes the real check and must not read
// PASS (Ferratica-pdx05, pinned by TestRubiSkipReasonNumericParametricDeclineStaysUnequalMdz9k
// and the Pdx05 trig-carrier tests). The evidence, in order:
//
//   - the branch-aware complex-AD certificate (every parameter at both signs, off-axis points):
//     a certificate is equality and a decisive refutation is final;
//   - when the certificate is UNAVAILABLE (inconclusive or skipped), the real-sample check decides
//     only an answer that no complex evaluation can see at all: a Σ root-sum block, whose both-sign
//     sweep has just declined. A PASS there is equality, a FAIL is "not equal" unless exact
//     parameter instantiation certifies it (a correct answer whose radical of a parameter
//     expression is imaginary at some positive binding, RUBI 5.3.2, Ferratica-egnyy), and
//     an abstention is "not equal";
//   - any other answer without a both-sign certificate stays "not equal": its only evidence would be
//     positive-parameter samples. sweepDone says the rendered sweep already declined on this very
//     pair; otherwise it decides first (a Match counts, a Mismatch is final).
//
// Parameter bindings come from the integrand and, when it parses, the answer; a Σ answer does not
// parse, so its symbols are those of the integrand. This is a comparison shortcut, never an
// integration rule, and it only turns a refusal into an acceptance.
func rubiParametricDeclineNumericEquivalent(integrand, result, variable string, sweepDone bool) (ok bool) {
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	iAST, ierrs := parser.Parse(integrand)
	if len(ierrs) > 0 || iAST == nil {
		return false
	}
	params := map[string]bool{}
	for _, p := range collectFreeParams(iAST, variable) {
		params[p] = true
	}
	if rAST, rerrs := parser.Parse(result); len(rerrs) == 0 && rAST != nil {
		for _, p := range collectFreeParams(rAST, variable) {
			params[p] = true
		}
	}
	if len(params) == 0 {
		return false // parameter-free rows have their own checks
	}
	cert := verifyHypergeometricAnswerByComplexAD(integrand, result, variable)
	if cert.Certifies() {
		return true
	}
	if cert.Refuted() {
		return false
	}
	if !sweepDone {
		switch verifyRenderedAnswerNumeric(integrand, result, variable) {
		case renderedMatch:
			return true
		case renderedMismatch:
			return false
		}
	}
	if !answerHasRootSum(result) {
		return false
	}
	names := make([]string, 0, len(params))
	for p := range params {
		names = append(names, p)
	}
	sort.Strings(names)
	switch verifyAntiderivativeNumericVerdict(integrand, result, variable, names) {
	case numericDerivativePass:
		return true
	case numericDerivativeFail:
		ver, applicable := verifyByParameterInstantiation(integrand, result, variable)
		return applicable && rubiCertifiedOrSampled(ver)
	}
	return false
}

// rubiCertifiedOrSampled is the comparison harness's acceptance of a verification record: a
// certificate, or a SAMPLE (VerificationResult.Sampled): the pass at the two fixed parameter tuples of
// verifyByParameterInstantiation (VerdictInstantiated) or a numeric finite-difference pass
// (VerdictNumericallyConsistent). The two samples are accepted alike, by this one policy.
//
// POLICY, NOT A PROOF (Ferratica-ngb1i, Ferratica-x3lna). A sample never Certifies(): an
// error term vanishing at both parameter tuples (any affine form in two or more parameters zero on the
// line through them) passes the first, and the real-axis sampler, which draws x from (-2, 2) at a
// relative tolerance of 1e-4, passes an error below that tolerance or outside that window. RubiResultEquivalent is a corpus
// comparison with no label channel, and its PASS on a parametric high-power row has always rested on the
// instantiation check, and its PASS on every row the symbolic reduction cannot finish but the real-axis
// oracle confirms (the Ferratica-eln7 family: arcsin(x/2), log(abs(x)), ...) on the numeric one,
// so both are kept as evidence of equivalence here, explicitly, and the corpus counts do not change. A
// route-recomputation, a pending-review record and a skip stay declined. Nothing that labels a shipped
// outcome verified may use this helper: Certificate.Verified comes from Certifies() alone.
func rubiCertifiedOrSampled(ver *VerificationResult) bool {
	return ver.Certifies() || ver.Sampled()
}

// rubiVerifyCandidate is VerifyByDifferentiation as the RUBI comparison harness calls it. It is a
// variable, assigned in init (VerifyByDifferentiation reaches routes that reach this harness's
// callers, so a package-level initializer would be an initialization cycle), so that a test can hand
// the harness a route-recomputation, pending-review, skipped or refuted record and watch it decline
// all of them (Ferratica-m3xp8).
var rubiVerifyCandidate func(integrand, result, variable string) *VerificationResult

func init() { rubiVerifyCandidate = rubiVerifyCandidateDefault }

// rubiVerifyCandidateDefault is VerifyByDifferentiation followed by two certificates for answers the
// symbolic verifier cannot decide (Ferratica-egnyy). They live behind the rubiVerifyCandidate
// seam so that a stubbed record still decides alone.
//
//   - An Ei answer over a parametric shift (exp(b*(c+d*x)/d) against exp(b*x)*exp(b*c/d)) can defeat
//     the symbolic comparison, which does not relate exponentials of differently written arguments;
//     the complex-AD certificate (D Ei(z) = exp(z)/z) decides it.
//   - Otherwise (trig of half an inverse-trig angle, x/(cos(arcsin(1+x^2)/2)-sin(arcsin(1+x^2)/2))):
//     BOTH the branch-aware complex-AD certificate and a Match of the both-sign complex sweep. The
//     certificate alone once passed a wrong sign variant whose samples missed a region (batch 14),
//     the sweep alone is a numeric agreement; together they are the evidence the routes accept.
func rubiVerifyCandidateDefault(integrand, result, variable string) *VerificationResult {
	ver := VerifyByDifferentiation(integrand, result, variable)
	if ver.Certifies() {
		return ver
	}
	if strings.Contains(result, "Ei(") {
		if cert := verifyHypergeometricAnswerByComplexAD(integrand, result, variable); cert.Certifies() {
			return cert
		}
		return ver
	}
	if verifyHypergeometricAnswerByComplexAD(integrand, result, variable).Certifies() &&
		verifyRenderedAnswerNumeric(integrand, result, variable) == renderedMatch {
		return newVerified("branch-aware complex-AD certificate and a both-sign complex sweep Match against the integrand")
	}
	// The float64 certificate can fail a correct long answer on conditioning alone: the degree-10 log
	// argument of Trager's primitive of (-8-8*x-...)/((-1+2*x^2)^2*sqrt(1+2*x^2+4*x^3+x^4)) (RUBI Hearn)
	// is off by 3.6e-5 in float64. The same samples at 256 bits decide it.
	if rubiHighPrecisionComplexADEquivalent(integrand, result, variable) &&
		verifyRenderedAnswerNumeric(integrand, result, variable) == renderedMatch {
		return newVerified("256-bit complex-AD certificate and a both-sign complex sweep Match against the integrand")
	}
	return ver
}

func rubiVerificationSkipReason(result string) string {
	if reason := formattedVerificationSkipReason(result); reason != "" {
		return reason
	}
	normalized := strings.ToLower(strings.TrimSpace(result))
	if normalized == "" {
		return ""
	}
	if rubiContainsInverseFunction(normalized) && rubiContainsTrigRadicalTower(normalized) {
		return "inverse-function radical/trig display form"
	}
	if strings.Contains(normalized, "atanh(") && strings.Count(normalized, "sqrt(") >= 2 {
		return "inverse-hyperbolic multi-radical display form"
	}
	return ""
}

func rubiContainsInverseFunction(s string) bool {
	for _, marker := range []string{
		"atanh(", "arctanh(",
		"asinh(", "arcsinh(",
		"acosh(", "arccosh(",
		"atan(", "arctan(",
		"asin(", "arcsin(",
		"acos(", "arccos(",
		"acot(", "arccot(",
	} {
		if strings.Contains(s, marker) {
			return true
		}
	}
	return false
}

// rubiCircularTrigCallNames are the circular-trig callees that make a radical answer a genuine
// "radical over a trig carrier". Hyperbolic names were never part of this rule ("sinh(" does not
// contain "sin("), so they stay out.
var rubiCircularTrigCallNames = map[string]bool{
	"sin": true, "cos": true, "tan": true, "sec": true, "csc": true, "cot": true,
}

// rubiTrigCallFallbackRE is the word-bounded text form of the same test, used only when the
// answer does not parse. The leading boundary is what keeps arcsin(, atan(, acos(, acot( ... out.
var rubiTrigCallFallbackRE = regexp.MustCompile(`(?i)(^|[^a-zA-Z_])(sin|cos|tan|sec|csc|cot)\(`)

// rubiContainsTrigRadicalTower reports whether s contains a sqrt( AND a genuine circular-trig
// CALL (sin, cos, tan, sec, csc or cot: exact callee name, case-insensitive).
//
// Ferratica-o0go: this used to test the substrings "sin(", "cos(", "tan(", ... which are
// contained in the inverse-trig names arcsin(, arccos(, atan(, arctan(, acot( ..., so every answer
// with a sqrt and ANY inverse-trig term was skipped unverified and printed DIFFER. Reproduced by
// the correct antiderivative of sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x), which contains arcsin and atan
// but no trig call. The skip is meant for trig carriers under a radical, such as
// atan(sqrt(cos(x))), whose symbolic re-verification blows up (the Charlwood primitive,
// Ferratica-yzm1, introduced in db30a7493, which this still skips).
func rubiContainsTrigRadicalTower(s string) bool {
	if !strings.Contains(strings.ToLower(s), "sqrt(") {
		return false
	}
	if a, errs := parser.Parse(s); len(errs) == 0 && a != nil {
		return exprContainsCallIn(a, rubiCircularTrigCallNames)
	}
	return rubiTrigCallFallbackRE.MatchString(s)
}

// rubiManyParameterThreshold is the number of free parameters from which the complex-AD certificate is
// consulted before the symbolic re-verification (see RubiResultEquivalent).
const rubiManyParameterThreshold = 5

// rubiManyParameterPair reports whether the integrand and the answer together carry at least
// rubiManyParameterThreshold free parameters (symbols other than the variable, pi, e and i).
func rubiManyParameterPair(integrand, result, variable string) bool {
	ia, errs := parser.Parse(integrand)
	if len(errs) > 0 || ia == nil {
		return false
	}
	seen := map[string]bool{}
	for _, p := range extractSymbolicParams(ia, variable) {
		seen[p] = true
	}
	if !answerHasRootSum(result) {
		if ra, errs := parser.Parse(result); len(errs) == 0 && ra != nil {
			for _, p := range extractSymbolicParams(ra, variable) {
				seen[p] = true
			}
		}
	}
	return len(seen) >= rubiManyParameterThreshold
}
