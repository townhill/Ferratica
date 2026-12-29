package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
)

// tryIntegrateTrigOddCofactorSubstitution is a LAST-RESORT route for integrands that are
// trig expressions of a single common affine argument θ = a + b·x and become ALGEBRAIC
// under u = sin(θ) or u = cos(θ):
//
//	∫ F(sin θ, cos θ) dx  =  (1/b) ∫ F(u, √(1−u²)) / √(1−u²) du   (u = sin θ)
//	                      = −(1/b) ∫ F(√(1−u²), u) / √(1−u²) du   (u = cos θ)
//
// sec/csc/tan/cot are first rewritten in sin/cos so radicals over them are exposed to the
// substitution — e.g. the RUBI-audit decline ∫sec(x)/√(sec⁴x−1) dx (Ferratica-fkuo)
// becomes ∫du/(u·√(2−u²)) under u = sin(x), an elementary algebraic integral, because
// √(sec⁴−1) = √(1−cos⁴)/cos² = sin·√(2−sin²)/cos².
//
// The substitution image uses the branch cos θ = +√(1−u²) (resp. sin θ = +√(1−u²)), so the
// construction is branch-local; the emitted antiderivative must pass the branch-safe numeric
// derivative check before it is returned, and a failure of either mode is an honest decline.
// Placed at the final would-be "Non-elementary integral" point, it never preempts a route
// that already succeeds.
//
// Repository sources: Bronstein/Chapter 5/page_188.png--page_194.png (hypertangent
// reduction and exact integration in the transformed differential field) and
// Trager/images/Appendix/page_286.png--page_292.png (simple radical extensions and
// decomposition into differentially isomorphic simple fields).
func tryIntegrateTrigOddCofactorSubstitution(expr ast.Expr, variable string) (string, bool) {
	return tryIntegrateTrigOddCofactorSubstitutionWithProof(expr, variable, nil)
}

// tryIntegrateFormalNegativeDefiniteTrigCarrier is the pre-core entry point for
// tangent-family radicals whose exact tan pullback lies in
// K(u,sqrt(a*u^2+b*u+c)) with a<0 and discriminant b^2-4ac<0. Such a quadratic has
// no real points, but over the algebraic closure it is still a genus-zero quadratic
// function field and the Bronstein C2/C3 reduction is elementary. Sending it through
// the generic real-oriented tower first is both mathematically unnecessary and prone
// to coefficient swell.
//
// The gate is field-theoretic, not a source-expression pattern: it constructs the
// exact carrier image (including its Jacobian), normalizes odd half-integer powers to
// the basis {1,sqrt(Q)}, and checks the rational quadratic coefficients and
// discriminant exactly. The established carrier integrator then supplies the exact
// substitution and transformed-field differentiation certificate.
func tryIntegrateFormalNegativeDefiniteTrigCarrier(expr ast.Expr, variable string) (string, bool) {
	if !hasFormalNegativeDefiniteTrigCarrier(expr, variable) {
		return "", false
	}
	exactProof := false
	result, ok := tryIntegrateTrigOddCofactorSubstitutionWithProof(expr, variable, &exactProof)
	return result, ok && exactProof
}

func hasFormalNegativeDefiniteTrigCarrier(expr ast.Expr, variable string) bool {
	if expr == nil || variable == "" || exprHasSymbolsOtherThan(expr, variable) ||
		(!exprContainsSqrtCall(expr) && !exprContainsFractionalPower(expr)) ||
		!containsTangentFamilyCall(expr) {
		return false
	}

	working := rewriteTrigToSinCos(cloneExprAST(expr))
	if expanded, changed := expandTrigMultipleAngles(working, variable); changed {
		working = expanded
	}
	theta, ok := commonTrigArgument(working)
	if !ok || !containsVariable(theta, variable) {
		return false
	}
	thetaText := strings.TrimSpace(formatExpr(theta))
	dTheta, err := DifferentiateString(thetaText, variable)
	if err != nil {
		return false
	}
	dAST, err := parseStandaloneExpr(dTheta)
	if err != nil || dAST == nil {
		return false
	}
	b, ok := extractNumericConstant(dAST)
	if !ok || b.Sign() == 0 {
		return false
	}

	uVar := freshVariableName("uFormal", working)
	type image struct {
		text      string
		quadratic string
	}
	images := make([]image, 0, 1)
	if text, ok := substituteTangentCarrier(working, thetaText, uVar, b); ok {
		images = append(images, image{text: text, quadratic: "1+" + uVar + "^2"})
	}

	for _, candidate := range images {
		normalized, _ := normalizeTrigCarrierAlgebraicImage(candidate.text, uVar, candidate.quadratic)
		parsed, err := parseStandaloneExpr(normalized)
		if err != nil || parsed == nil {
			continue
		}
		if half, changed := normalizeOddHalfIntegerPowers(parsed, uVar); changed {
			parsed = half
		}
		_, _, a, qb, c, ok := sqrtQuadraticGeneralDataAnySign(parsed, uVar)
		if !ok || a.Sign() >= 0 {
			continue
		}
		discriminant := new(big.Rat).Sub(
			new(big.Rat).Mul(qb, qb),
			new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)),
		)
		if discriminant.Sign() < 0 {
			return true
		}
	}
	return false
}

// tryIntegrateTrigOddCofactorSubstitutionWithProof reports through exactProof whether
// the accepted primitive was certified exactly in the transformed algebraic field.
// This lets the service layer preserve the substitution/Jacobian certificate instead
// of rebuilding the substantially larger original trigonometric tower merely to repeat
// the same differentiation.
func tryIntegrateTrigOddCofactorSubstitutionWithProof(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	return tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(
		expr, variable, exactProof, newIntegrationRouteWork(),
	)
}

func tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(expr ast.Expr, variable string, exactProof *bool, work *integrationRouteWork) (string, bool) {
	if work == nil || !work.enterCarrier() {
		return "", false
	}
	defer work.leaveCarrier()
	return tryIntegrateTrigOddCofactorSubstitutionWithWork(expr, variable, exactProof, work)
}

// tryIntegrateTrigOddCofactorSubstitutionWithWork is governed only by deterministic
// structural work. The exact carrier substitutions form a finite trial set; elapsed
// time must not decide which algebraically equivalent chart is attempted.
func tryIntegrateTrigOddCofactorSubstitutionWithWork(expr ast.Expr, variable string, exactProof *bool, work *integrationRouteWork) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" {
		return "", false
	}
	// Parameter-free scope (see exprHasSymbolsOtherThan): with free parameters the
	// substituted algebraic sub-integrals walk into expensive parametric machinery.
	if exprHasSymbolsOtherThan(expr, variable) {
		return "", false
	}
	// A BARE log(trig) integrand (the whole integrand is log(...), no cofactor) has no odd
	// trig cofactor for this substitution to rescue — the route targets PRODUCTS like
	// cos(x)*log(sin x)*sinⁿx (6hw7). Running the Weierstrass carrier on a bare log(1±cos x)
	// or log(tan x) instead creates a dense recursive image before
	// declining; those forms are handled earlier by the Clausen / log-trig-identity routes
	// or are genuinely non-elementary. (Ferratica-xakp.)
	if _, isBareLog := bareLogArgument(expr); isBareLog {
		return "", false
	}
	// Radical/log scope: for PURE rational-trig integrands the Risch trig machinery is a
	// complete decision procedure — a non-elementary verdict there is final, and running
	// the substitution on every such integrand doubles unnecessary exact work.
	// This route only rescues integrands OUTSIDE that completeness claim: a radical over
	// the trig tower (a sqrt call OR a fractional power such as (2−5sin²x)^(3/2), the
	// ts9y audit family), or a LOG of a trig call (cos(x)·log(sin x)·sinⁿx — the exact
	// core's log(sin) primitive tower crashes in HermiteReduce's extended diophantine,
	// while the u=sin image uⁿ·log(u) is elementary; Ferratica-6hw7).
	if !exprContainsSqrtCall(expr) && !exprContainsFractionalPower(expr) &&
		!exprContainsLogOfTrigCall(expr, variable) {
		return "", false
	}
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if integrandStr == "" {
		return "", false
	}
	sourceUsesTangentFamily := containsTangentFamilyCall(expr)

	// Reciprocal trig functions must be rewritten BEFORE multiple-angle expansion.  In
	// particular tan(2x) has to become sin(2x)/cos(2x), otherwise the Chebyshev pass sees
	// an opaque tangent call and cannot expose the common base angle.
	expr = rewriteTrigToSinCos(expr)

	// Multiple angles of a common base (cos(2x), sin(5x), ...) are expanded exactly into
	// sin/cos of the base angle by the Chebyshev identities cos(kθ) = T_k(cos θ) and
	// sin(kθ) = sin θ·U_{k−1}(cos θ) before the common-argument requirement — the RUBI
	// trig-radical audit family (Ferratica-ts9y: cos(x)cos(2x)/(2−5sin²x)^{3/2},
	// sin(5x)/(5cos²x+9sin²x)^{5/2}) mixes base and multiple angles.
	if expanded, changed := expandTrigMultipleAngles(expr, variable); changed {
		expr = expanded
	}

	theta, ok := commonTrigArgument(expr)
	if !ok || !containsVariable(theta, variable) {
		return "", false
	}
	// dθ/dx must be a nonzero rational constant so the du-scaling is exact.
	thetaStr := strings.TrimSpace(formatExpr(theta))
	dTheta, derr := DifferentiateString(thetaStr, variable)
	if derr != nil {
		return "", false
	}
	dAST, perr := parseStandaloneExpr(dTheta)
	if perr != nil || dAST == nil {
		return "", false
	}
	b, isRat := extractNumericConstant(dAST)
	if !isRat || b.Sign() == 0 {
		return "", false
	}

	// Mixed-parity numerators cannot be absorbed globally by any single carrier chart
	// (Ferratica-cwlz): in (−2cot²x + sin x)/(1+5tan²x)^(3/2) the cot² term is
	// even-even (tan chart, globally faithful) while the sin term is odd in sin (u = cos
	// chart, globally faithful) — the tan chart writes sin = u/√(1+u²), valid only where
	// cos > 0, so the certified single-shot answer differentiated wrongly on cos < 0.
	// Group the numerator's additive terms by their EXACT symbolic parity over a
	// parity-pure denominator and integrate each group with its own chart; the grouping
	// is a term rearrangement (no CAS), each group is parity-pure so the recursion
	// terminates immediately, and the assembled sum must pass the global numeric gate
	// against the ORIGINAL integrand.
	//
	// The split used to be gated on integrandHasRealSamples. That is the wrong condition: the real
	// samples are needed only to VERIFY the assembled sum, not to justify the split, and an
	// integrand whose radicand is negative for every real x has none. Such integrands were
	// therefore sent down the single-chart path the comment above says is invalid for mixed
	// parity, and shipped a wrong answer -- measured on
	// (-2cos^3(x)(-1+sin x) + cos(2x)sin x)/(sin^2(x)*sqrt(-5+sin^2 x)), where each parity half
	// integrates correctly on its own (relative error 3e-15 and 2e-16 against a numerically
	// integrated path) while the unsplit answer is off by 7e-2. The split now always runs, and the
	// verification picks the gate that can actually decide: the real numeric one where real
	// samples exist, forward-mode complex AD otherwise (Ferratica-qte3).
	splitHasRealSamples := integrandHasRealSamples(expr, variable)
	if parts, okSplit := splitTrigParityTermGroups(expr, thetaStr, variable); okSplit {
		primitives := make([]string, 0, len(parts))
		allOK := true
		// The assembled sum is exact only if every part was proved exact. Propagate it rather
		// than leaving the caller's flag false: the certificate distinguishes an exact
		// substitution from a merely numerically-checked one, and each part goes through this
		// same route, so the parts' proofs are exactly the evidence for the sum.
		partsExact := true
		for _, part := range parts {
			partExact := false
			r, okP := tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(part, variable, &partExact, work)
			if !okP || strings.TrimSpace(r) == "" {
				allOK = false
				break
			}
			if !partExact {
				partsExact = false
			}
			primitives = append(primitives, "("+r+")")
		}
		if allOK {
			out := strings.Join(primitives, " + ")
			verified := false
			if splitHasRealSamples {
				verified = verifyAntiderivativeNumeric(integrandStr, out, variable, nil)
			} else {
				verified = trigParitySplitVerifiesComplex(out, integrandStr, variable)
			}
			if verified {
				if exactProof != nil {
					*exactProof = partsExact
				}
				return out, true
			}
		}
	}

	// Fresh substitution variable.
	uVar := "u"
	for i := 0; containsVariable(expr, uVar) || uVar == variable; i++ {
		uVar = fmt.Sprintf("u%d", i)
	}

	// Try the mode matching the integrand's parity first: an integrand ODD IN SIN
	// (flips under θ → −θ, which flips sin θ and fixes cos θ) wants u = cos θ (the sin
	// factor is absorbed into du), and one ODD IN COS (flips under θ → π−θ) wants
	// u = sin θ. The wrong mode's image keeps radicals everywhere and can exhaust the
	// request's structural work before the right mode runs (sin(5x)/(9−4cos²x)^{5/2}
	// needed u = cos but sin-mode ran first). For θ = c·x + d the reflections in
	// x are x → −x − 2d/c (θ → −θ) and x → (π − 2d)/c − x (θ → π−θ); the earlier fixed
	// x → π−x test was only the c=1, d=0 case and for even c misclassified odd-in-sin
	// integrands as odd-in-cos too, so the reorder never fired (Ferratica-2mpi:
	// sin(10x)/(5cos²(2x)+9sin²(2x))^{5/2} exhausted work while its c=1 twin was compact).
	modes := []string{"sin", "cos", "tan"}
	preferredCarrier := ""
	sinParity := exactTrigCarrierParity(expr, thetaStr, variable, "sin")
	cosParity := exactTrigCarrierParity(expr, thetaStr, variable, "cos")
	if sinParity == trigCarrierParityOdd && cosParity != trigCarrierParityOdd {
		modes = []string{"cos", "sin", "tan"}
		preferredCarrier = "cos"
	} else if cosParity == trigCarrierParityOdd && sinParity != trigCarrierParityOdd {
		preferredCarrier = "sin"
	} else if sinParity == trigCarrierParityEven && cosParity == trigCarrierParityEven {
		// Even under BOTH reflections ⇒ every monomial is s^even·c^even ⇒ the integrand
		// is rational in tan²: the tangent chart is globally faithful and its image is
		// the smallest presentation. Without this rule an even-even integrand spelled in
		// sin/cos (e.g. the even parity component (−2cot²x)/(1+5tan²x)^(3/2) after the
		// sin/cos rewrite) carried no tangent-family hint, so the sin chart's swollen
		// (c²)^(3/2) images ran first and exhausted structural work before the compact
		// tangent image was attempted (Ferratica-cwlz).
		modes = []string{"tan", "sin", "cos"}
		preferredCarrier = "tan"
	}
	scaleF, _ := new(big.Float).SetRat(b).Float64()
	offsetF, offErr := evalNumericExprFloat64(theta, map[string]float64{strings.ToLower(variable): 0})
	if preferredCarrier == "" && offErr == nil && scaleF != 0 && !math.IsNaN(offsetF) && !math.IsInf(offsetF, 0) {
		if oddSin, oddCos, okP := trigParityProbe(expr, variable, scaleF, offsetF); okP {
			if oddSin && !oddCos {
				modes = []string{"cos", "sin", "tan"}
				preferredCarrier = "cos"
			} else if oddCos && !oddSin {
				preferredCarrier = "sin"
			}
		}
	}
	if preferredCarrier == "" && sourceUsesTangentFamily {
		preferredCarrier = "tan"
	}
	type carrierTrial struct {
		mode          string
		modeRank      int
		image         string
		priority      int
		complexity    int
		separated     bool
		standardFirst bool
	}
	trials := make([]carrierTrial, 0, 12)
	modeRank := make(map[string]int, len(modes))
	for rank, mode := range modes {
		modeRank[mode] = rank
	}
	seenTrials := make(map[string]struct{})
	appendTrial := func(mode, image, quadratic string) {
		if strings.TrimSpace(image) == "" {
			return
		}
		canonical, _ := normalizeTrigCarrierAlgebraicImage(image, uVar, quadratic)
		canonicalAST, canonicalParseErr := parseStandaloneExpr(canonical)
		if canonicalParseErr == nil && canonicalAST != nil {
			canonicalAST = rewriteNeutralElements(normalizeExactIntegerPowersOfProducts(canonicalAST))
			canonicalAST = combineExactAdditiveQuotients(canonicalAST)
			canonical = strings.TrimSpace(formatExpr(canonicalAST))
		}
		canonicalSeparated := canonicalParseErr == nil && canonicalAST != nil &&
			len(splitStandaloneAdditiveTerms(canonicalAST)) > 1
		isPreferredCarrier := preferredCarrier == "" || mode == preferredCarrier
		type imageCandidate struct {
			text          string
			priority      int
			standardFirst bool
		}
		halfInNumerator, halfInDenominator := oddHalfPowerPositions(canonical, uVar)
		rawHalfInNumerator, rawHalfInDenominator := oddHalfPowerPositions(image, uVar)
		canonicalPriority := 2
		if halfInDenominator && !halfInNumerator {
			canonicalPriority = 0
		}
		candidates := make([]imageCandidate, 0, 8)
		rawSimplified := ""
		var rawSimplifiedAST ast.Expr
		if !canonicalSeparated && isPreferredCarrier {
			if simplified, err := SimplifyString(image, uVar); err == nil && strings.TrimSpace(simplified) != "" {
				rawSimplified = strings.TrimSpace(simplified)
				rawSimplifiedAST, _ = parseStandaloneExpr(rawSimplified)
			}
		}
		if rawSimplifiedAST != nil {
			// Exact simplification often distributes a common radical factor across
			// an additive denominator.  Recover N/(s*A+s*B)=N/(s*(A+B)) before
			// classifying the algebraic field: otherwise repeated occurrences of the
			// same generator look like a compositum and the complete conic route is
			// skipped.  This is a ring identity, not radical merging.
			factoredAST := factorExactCommonAdditiveDenominator(
				combineExactAdditiveQuotients(rawSimplifiedAST),
			)
			if ast.FormatS(factoredAST) != ast.FormatS(rawSimplifiedAST) {
				if factored := strings.TrimSpace(formatExpr(factoredAST)); factored != "" {
					candidates = append(candidates, imageCandidate{text: factored, priority: -5})
				}
			}
		}
		if isPreferredCarrier && (rawHalfInNumerator || rawHalfInDenominator) && rawSimplifiedAST != nil &&
			!costlyRadicalTowerAcross(uVar, rawSimplifiedAST) {
			// Preserve the exact substitution image for the established algebraic
			// dispatcher before changing its function-field presentation.  In
			// particular, q(u)^(m+1/2) is already a valid presentation of
			// K(u,sqrt(q)); prematurely completing the square can replace a compact
			// primitive by a much larger but equivalent one.  The exact radical-base
			// count on the simplified image excludes genuine composita such as
			// sqrt(u)/sqrt(1-u^2), whose curve has positive genus and must not enter
			// the expensive generic dispatcher merely as a presentation preference.
			candidates = append(candidates, imageCandidate{
				text:          image,
				priority:      -4,
				standardFirst: true,
			})
		}
		candidates = append(candidates, imageCandidate{text: canonical, priority: canonicalPriority})
		// Simplify the raw substitution image as well as its carrier-normalized form.
		// Cancellation can be visible only before the distinguished sqrt(Q) is rewritten
		// as Q^(1/2), especially when a conjugate denominator carries the same cofactor.
		if !canonicalSeparated && isPreferredCarrier {
			if simplified := rawSimplified; simplified != "" && simplified != strings.TrimSpace(canonical) {
				// Preserve the original quadratic carrier before considering a
				// rescaled presentation.  The complete conic solver produces smaller
				// primitives in that model, while both presentations define the same
				// function field.
				candidates = append(candidates, imageCandidate{text: simplified, priority: -2})
				if rawSimplifiedAST != nil {
					if halfIntegerAST, changed := normalizeOddHalfIntegerPowers(rawSimplifiedAST, uVar); changed {
						if normalized := strings.TrimSpace(formatExpr(halfIntegerAST)); normalized != "" {
							// g(u)^((2k+1)/2) and g(u)^k*sqrt(g(u)) generate the same
							// quadratic field. Prefer the latter canonical basis before the raw
							// power presentation: it exposes direct Hermite/partial fractions and
							// prevents an equivalent Euler chart from recursively rationalizing a
							// high-degree pole denominator.
							candidates = append(candidates, imageCandidate{text: normalized, priority: -6})
						}
					}
				}
			}
		}
		if !canonicalSeparated && isPreferredCarrier {
			if simplified, err := SimplifyString(canonical, uVar); err == nil && strings.TrimSpace(simplified) != "" &&
				strings.TrimSpace(simplified) != strings.TrimSpace(canonical) {
				candidates = append(candidates, imageCandidate{text: strings.TrimSpace(simplified), priority: 3})
			}
		}
		// Conjugate rationalization is deferred until a trial is selected. Doing it
		// while enumerating all three equivalent carriers duplicates norm work and
		// can starve the simpler tangent image before ordering has a chance to act.
		if !canonicalSeparated && isPreferredCarrier && canonicalAST != nil {
			if halfIntegerAST, changed := normalizeOddHalfIntegerPowers(canonicalAST, uVar); changed {
				if normalized := strings.TrimSpace(formatExpr(halfIntegerAST)); normalized != "" {
					priority := 3
					if halfInNumerator && !halfInDenominator {
						priority = 0
					}
					candidates = append(candidates, imageCandidate{text: normalized, priority: priority})
				}
			}
		}
		for _, baseCandidate := range append([]imageCandidate(nil), candidates...) {
			if canonicalSeparated {
				break
			}
			if candidateAST, err := parseStandaloneExpr(baseCandidate.text); err == nil && candidateAST != nil {
				if normalizedAST, changed := normalizeSqrtRationalRadicands(candidateAST, uVar); changed {
					if normalized := strings.TrimSpace(formatExpr(normalizedAST)); normalized != "" {
						if reduced, _ := normalizeTrigCarrierAlgebraicImage(normalized, uVar, quadratic); reduced != "" {
							candidates = append(candidates, imageCandidate{text: reduced, priority: 1})
						}
					}
				}
			}
		}
		for _, candidate := range candidates {
			candidate.text = strings.TrimSpace(candidate.text)
			if candidate.text == "" {
				continue
			}
			candidateAST, err := parseStandaloneExpr(candidate.text)
			if err != nil || candidateAST == nil || containsVariable(candidateAST, variable) || containsTrigCall(candidateAST) {
				continue
			}
			key := mode + "\x00" + candidate.text
			if _, exists := seenTrials[key]; exists {
				continue
			}
			seenTrials[key] = struct{}{}
			trials = append(trials, carrierTrial{
				mode:          mode,
				modeRank:      modeRank[mode],
				image:         candidate.text,
				priority:      candidate.priority,
				complexity:    countRadicalOccurrences(candidateAST),
				separated:     len(splitStandaloneAdditiveTerms(candidateAST)) > 1,
				standardFirst: candidate.standardFirst,
			})
		}
	}
	for _, mode := range modes {
		if mode == "tan" {
			if image, okSub := substituteTangentCarrier(expr, thetaStr, uVar, b); okSub {
				appendTrial(mode, image, "1+"+uVar+"^2")
			}
			continue
		}
		image, okSub := substituteTrigPair(expr, thetaStr, mode, uVar)
		if !okSub {
			continue
		}
		// hU = ±image/(b·sqrt(1-u^2)); the sign is -1 for u=cos(theta).
		hU := "(" + image + ")/((" + ratLit(b) + ")*sqrt(1-" + uVar + "^2))"
		if mode == "cos" {
			hU = "-(" + hU + ")"
		}
		appendTrial(mode, hU, "1-"+uVar+"^2")
	}
	// The exact substitutions are equivalent.  Exact symbolic parity chooses the
	// carrier whenever possible; the established mode order is then preserved so a
	// presentation from another field chart cannot consume structural trial work first.
	sort.SliceStable(trials, func(i, j int) bool {
		if preferredCarrier != "" && (trials[i].mode == preferredCarrier) != (trials[j].mode == preferredCarrier) {
			return trials[i].mode == preferredCarrier
		}
		if trials[i].modeRank != trials[j].modeRank {
			return trials[i].modeRank < trials[j].modeRank
		}
		if trials[i].separated != trials[j].separated {
			return trials[i].separated
		}
		if trials[i].priority != trials[j].priority {
			return trials[i].priority < trials[j].priority
		}
		if trials[i].complexity != trials[j].complexity {
			return trials[i].complexity < trials[j].complexity
		}
		return len(trials[i].image) < len(trials[j].image)
	})
	// A decisive branch failure rejects only that reconstructed candidate, not the whole
	// carrier mode. Distinct exact normalizations in one chart can carry different
	// |u|/u factors; therefore failure of one spelling is not a proof that every spelling
	// in the sine, cosine, or tangent chart is obstructed. The finite structural trial
	// ledger bounds the complete candidate orbit without this unsound pruning.
	// complexRefuted records that the complex-AD veto below refuted a candidate. A trial whose every sign
	// variant is wrong (the plain u = tan image of cot(x)*(1+cot(x))^(3/2) is the negative of an
	// antiderivative wherever tan(x) < 0) ends the route: the refutation shows this carrier's normalization
	// lost a sign the variants cannot restore, and the later trials only spend time (14 s -> 87 s) before
	// the routes after this one answer the integrand anyway.
	complexRefuted := false
	tryTrial := func(trial carrierTrial, allowGeneral bool) (string, bool) {
		trialAST, trialErr := parseStandaloneExpr(trial.image)
		if trialErr != nil || trialAST == nil || !work.chargeCarrierTrial(trialAST, allowGeneral) {
			return "", false
		}
		// The complete genus-zero reductions must precede the generic algebraic
		// integrator for every presentation.  Running the raw presentation through
		// IntegrateString during pass one inverted the documented two-pass order and
		// let residue reduction consume the whole recursive allowance before the equivalent
		// conic model was attempted.  The raw generic fallback remains available in
		// pass two for presentations deliberately marked standardFirst.
		if os.Getenv("BL_DEBUG_CARRIER") != "" {
			fmt.Fprintf(os.Stderr, "carrier start mode=%s general=%v priority=%d standard=%v image=%s\n", trial.mode, allowGeneral, trial.priority, trial.standardFirst, trial.image)
		}
		G, okG, algebraicallyCertified := integrateTrigCarrierAlgebraicImage(trial.image, uVar, work, allowGeneral)
		if !okG && allowGeneral && trial.standardFirst {
			G, okG = integrateStringWithStructuralWork(trial.image, uVar, work)
		}
		if !okG {
			if os.Getenv("BL_DEBUG_CARRIER") != "" {
				fmt.Fprintln(os.Stderr, "carrier failed")
			}
			return "", false
		}
		if os.Getenv("BL_DEBUG_CARRIER") != "" {
			fmt.Fprintln(os.Stderr, "carrier integrated")
		}
		// This route is an elementary-integration decision in an algebraic carrier
		// field. A certified 2F1/Elliptic/etc. primitive is valid as a special-
		// function answer, but it is not evidence that the original differential is
		// elementary and must not replace the established non-elementary verdict.
		if containsNamedSpecialFunction(G) {
			return "", false
		}
		// Certify the primitive in the substituted algebraic field before returning to
		// trigonometric syntax.  Together with the explicitly constructed Jacobian above,
		// this is an exact chain-rule certificate and remains valid when the real numeric
		// evaluator cannot sample the chosen branch (for example sqrt(4*sin(x)^2-5)).
		transformedVerified := algebraicallyCertified
		if !transformedVerified {
			// Certifies: the comment above calls this an exact certificate of the image primitive, so a
			// skip or a recomputation of a route's own text (Ferratica-m3xp8) is not one.
			if VerifyByDifferentiation(trial.image, G, uVar).Certifies() {
				transformedVerified = true
			}
		}
		gAST, perr2 := parseStandaloneExpr(G)
		if perr2 != nil || gAST == nil {
			return "", false
		}
		backAST, berr := parseStandaloneExpr(trial.mode + "(" + thetaStr + ")")
		if berr != nil || backAST == nil {
			return "", false
		}
		// Candidate antiderivatives: the plain image, and the SIGN-CARRYING image where
		// each u-dependent sqrt(R) is written sqrt(u²·R)/u (principal value sign(u)·√R).
		// The square-extraction in the radicand normalization silently replaced |u| by u,
		// so the plain image can be off by a sign on the u<0 branches (e.g. sin<0 for
		// ∫sec/√(sec⁴−1): the correct global form needs the odd carrier, exactly like
		// RUBI's cos·cot·√(sec⁴−1) argument). Only the variant that passes the GLOBAL
		// numeric derivative check is returned.
		// Candidate orbit. Every |u| → u replacement made while normalizing the image
		// ((u²)^(k+1/2) → u^(2k+1), sqrt(R/u²) → sqrt(R)/u, …) contributes a sign(u)
		// factor on part of the domain, and their composition corrects the certified G
		// by exactly one element of {+1, −1, +sign(u), −sign(u)} — e.g. the u = cos
		// image of sin x/(1+5tan²x)^(3/2) is −|u|³/(5−4u²)^(3/2), spelled −u³/(…), whose
		// certified primitive needs −sign(u)·G globally. sign(u) is spelled with the
		// standard sqrt(u²)/u carrier (RUBI's x/√(x²) idiom): each orbit element is a
		// genuine antiderivative on every maximal interval where u ≠ 0 (the log|·|
		// convention), and ONLY a gate-passing element ships — the plain spelling is
		// tried first so existing verified results are unchanged
		// (Ferratica-cwlz).
		bases := []ast.Expr{gAST}
		if signCarried, changed := oddSignCarrySqrts(gAST, uVar); changed {
			bases = append(bases, signCarried)
		}
		signCarrierAST := func() ast.Expr {
			return &ast.BinaryExpr{
				Op: ast.BinaryDiv,
				Left: ast.NewCall("sqrt", &ast.BinaryExpr{
					Op:    ast.BinaryPow,
					Left:  &ast.Symbol{Name: uVar},
					Right: ast.NewNumberLiteral(big.NewRat(2, 1)),
				}),
				Right: &ast.Symbol{Name: uVar},
			}
		}
		gCandidates := make([]ast.Expr, 0, 4*len(bases))
		for _, base := range bases {
			gCandidates = append(gCandidates, base)
		}
		for _, base := range bases {
			gCandidates = append(gCandidates, &ast.BinaryExpr{
				Op: ast.BinaryMul, Left: signCarrierAST(), Right: cloneExprAST(base),
			})
		}
		for _, base := range bases {
			gCandidates = append(gCandidates, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(base)})
		}
		for _, base := range bases {
			gCandidates = append(gCandidates, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: &ast.BinaryExpr{
				Op: ast.BinaryMul, Left: signCarrierAST(), Right: cloneExprAST(base),
			}})
		}
		// realLineOnly is the first variant that is right at real x and wrong off the real line. It is
		// returned only when no later variant is right on both: for sqrt(1-cot(x)^2) the radical carried as
		// sqrt(tan(x)^2*(tan(x)^2-1))/tan(x) is the first kind and sqrt(tan(x)^2)/tan(x)*G the second
		// (Ferratica-zm7jq).
		realLineOnly := ""
		for _, gc := range gCandidates {
			out := strings.TrimSpace(formatExpr(substituteSymbolAST(cloneExprAST(gc), uVar, backAST)))
			if out == "" {
				continue
			}
			// The transformed-field certificate proves G′ = image in the carrier chart,
			// but presentations built by sign-branch-local normalizations
			// (normalizeSqrtRationalRadicands) can differ from the ORIGINAL integrand by
			// a global sign the chart proof cannot see (Ferratica-cwlz:
			// sqrt(cot(2x)/cot(x)) shipped exactly negated). The numeric derivative gate
			// therefore always gets the final word whenever it can sample; the exact
			// certificate stands alone only when the gate ABSTAINS — no real samples
			// exist (e.g. formally complex sqrt(4sin²x−5) branches), which is precisely
			// the case the certificate was introduced for. A decisive rejection moves on
			// to the next candidate variant (in particular the odd sign-carried image).
			verdict := verifyAntiderivativeNumericVerdict(integrandStr, out, variable, nil)
			// A Pass from 10 samples is confirmed by the dense check: a sign variant wrong on part of the
			// real domain (cos(x) carried as sqrt(sin(x)^2*cos(x)^2)/sin(x), RUBI 4.7.7 1/(csc(x)-sin(x))^(7/2))
			// passed whenever no sample landed there, and the right variant was never tried
			// (Ferratica-3pgle).
			// The dense check is consulted only when the branch-aware complex-AD certificate does not
			// certify the variant, or the rendered check refutes it: its real samples can sit where a
			// fractional power of a negative radicand has no real value, and it then rejects a correct
			// answer ((1+2*cos(x)^9)^(5/6)*tan(x)). Complex AD alone is not enough, because its sample
			// points can all lie where cos(x) has one sign: (cos(x)*cot(x))^(5/2) passed it with a variant
			// that drops sign(cos(x)) on (pi/2, pi), which the rendered check sees.
			wrongOffRealLine := false
			if verdict == numericDerivativePass {
				offRealLine := verifyHypergeometricAnswerByComplexAD(integrandStr, out, variable)
				wrongOffRealLine = offRealLine.Refuted()
				if (!offRealLine.Certifies() || verifyRenderedAnswerNumeric(integrandStr, out, variable) == renderedMismatch) &&
					verifyAntiderivativeNumericVerdictDense(integrandStr, out, variable, nil) == numericDerivativeFail {
					verdict = numericDerivativeFail
				}
			}
			switch verdict {
			case numericDerivativePass:
				if wrongOffRealLine {
					if realLineOnly == "" {
						realLineOnly = out
					}
					continue
				}
				if transformedVerified && exactProof != nil {
					*exactProof = true
				}
				return out, true
			case numericDerivativeAbstain:
				// The real gate abstains on answers it cannot evaluate in floats (sqrt(-4) from a
				// complex splitting field), and then the chart certificate would stand alone although
				// it cannot see the signs the radicand normalization dropped. The branch-aware complex
				// AD check VETOES a refuted variant, so the next one (the sign-carried image) gets its
				// turn: sqrt(1-cot(x)^2) shipped the u = tan image of sqrt(u^2-1)/u, the negative of an
				// antiderivative wherever tan(x) < 0 (RUBI 4.4.2, batch 13). An inconclusive check does
				// not veto.
				if verifyHypergeometricAnswerByComplexAD(integrandStr, out, variable).Refuted() {
					complexRefuted = true
					continue
				}
				// The complex-AD samples lie off the real axis, and this path is taken exactly when the
				// integrand is not real there: a radicand negative for every real x (sqrt(-1-csc(x)^2))
				// puts the whole real line on a branch cut, where an answer can be the NEGATIVE of an
				// antiderivative although it is right on the open region the samples lie in. The u = tan
				// image sqrt(-(2u^2+1)/u^2)/(1+u^2), normalized to sqrt(-(2u^2+1))/u, shipped such an
				// answer; the service's final real-axis guard then discarded it and reported Undecided,
				// so the routes after this one never ran. The real-axis principal-value check (variables
				// are real, radicals take principal values on the cut) vetoes it here instead.
				if realAxisRefutes(out, integrandStr, variable, radicalTransportBindings(nil)) {
					complexRefuted = true
					continue
				}
				if transformedVerified {
					if exactProof != nil {
						*exactProof = true
					}
					return out, true
				}
			}
		}
		if realLineOnly != "" {
			if transformedVerified && exactProof != nil {
				*exactProof = true
			}
			return realLineOnly, true
		}
		return "", false
	}
	// Pass one exhausts the exact genus-zero reductions before pass two permits the
	// general algebraic integrator. Trial count and transformed-expression size are
	// charged above, so a swollen chart cannot starve an equivalent compact chart and
	// machine contention cannot change the selected primitive.
	for _, allowGeneral := range []bool{false, true} {
		for _, trial := range trials {
			if out, ok := tryTrial(trial, allowGeneral); ok {
				return out, true
			}
			if complexRefuted {
				return "", false
			}
		}
	}
	return "", false
}

// integrandHasRealSamples reports whether the integrand evaluates to a finite real
// value at a couple of probe points. The parity-split path's assembled sum can only be
// accepted through the branch-safe numeric gate, so for a formally-complex integrand
// (e.g. sqrt(−5+sin²x), no real points anywhere) the split is unfulfillable by
// construction — attempting its sub-integrations only consumes structural work ahead of the
// certified single-shot trials that DO handle formally-complex fields
// (Ferratica-cwlz: the certificate-carriage corpus case regressed to a
// timeout exactly this way).
func integrandHasRealSamples(expr ast.Expr, variable string) bool {
	varKey := strings.ToLower(variable)
	finite := 0
	for _, x := range []float64{0.37, 0.83, 1.21, 1.9, -0.6, -1.44, 2.6, -2.2, 0.11, 3.3} {
		v, err := evalNumericExprFloat64(expr, map[string]float64{varKey: x})
		if err == nil && !math.IsNaN(v) && !math.IsInf(v, 0) {
			finite++
			if finite >= 2 {
				return true
			}
		}
	}
	return false
}

// splitTrigParityTermGroups splits an integrand of shape N/D (or a bare additive N)
// whose numerator carries additive terms of DIFFERENT exact parities in
// (sin θ, cos θ) into one sub-integrand per parity class, over the shared
// denominator. The grouping is a pure term rearrangement — an exact ring identity,
// no CAS simplification — so no half-angle or presentation drift can occur. The
// denominator must itself be parity-PURE (definite parity in each generator),
// otherwise the per-class quotients would not be parity-pure and nothing is gained.
// ok=false when there are fewer than two classes (parity-pure input: the caller's
// single-carrier machinery proceeds unchanged, and the recursion on the returned
// groups terminates immediately for the same reason) or when any term's parity is
// not exactly determined.
func splitTrigParityTermGroups(expr ast.Expr, thetaStr, variable string) ([]ast.Expr, bool) {
	var numTerms []ast.Expr
	var den ast.Expr
	switch v := expr.(type) {
	case *ast.BinaryExpr:
		switch v.Op {
		case ast.BinaryDiv:
			numTerms = splitStandaloneAdditiveTerms(v.Left)
			den = v.Right
		case ast.BinaryAdd, ast.BinarySub:
			numTerms = splitStandaloneAdditiveTerms(v)
		}
	}
	if len(numTerms) < 2 {
		return nil, false
	}
	if den != nil {
		if exactTrigCarrierParity(den, thetaStr, variable, "sin") == trigCarrierParityUnknown ||
			exactTrigCarrierParity(den, thetaStr, variable, "cos") == trigCarrierParityUnknown {
			return nil, false
		}
	}
	type parityKey struct{ s, c trigCarrierParity }
	groups := make(map[parityKey][]ast.Expr)
	order := make([]parityKey, 0, 4)
	for _, term := range numTerms {
		ps := exactTrigCarrierParity(term, thetaStr, variable, "sin")
		pc := exactTrigCarrierParity(term, thetaStr, variable, "cos")
		// An UNKNOWN parity in one coordinate is not a reason to abandon the split. It used to
		// be, and that rejected exactly the integrands the split exists for: in
		// (-2cos^3(x)(-1+sin x) + cos(2x)sin x)/(sin^2(x)*sqrt(-5+sin^2 x)) the first term is
		// ODD in cos but has no definite parity in sin, because of the (-1 + sin x) factor. The
		// two terms still differ in their cos parity, so they still belong to different charts,
		// and grouping on the PAIR separates them correctly -- treating unknown as its own key
		// rather than as a veto.
		//
		// This is safe because the split is not trusted on its own: the assembled sum is
		// verified against the ORIGINAL integrand before it is returned, numerically where real
		// samples exist and by complex AD where they do not. A grouping that is wrong for some
		// other integrand therefore fails that gate instead of shipping (Ferratica-qte3).
		k := parityKey{ps, pc}
		if _, seen := groups[k]; !seen {
			order = append(order, k)
		}
		groups[k] = append(groups[k], term)
	}
	if len(groups) < 2 {
		return nil, false
	}
	parts := make([]ast.Expr, 0, len(groups))
	for _, k := range order {
		num := joinStandaloneAdditiveTerms(groups[k])
		if den != nil {
			parts = append(parts, &ast.BinaryExpr{Op: ast.BinaryDiv, Left: num, Right: cloneExprAST(den)})
		} else {
			parts = append(parts, num)
		}
	}
	return parts, true
}

// exprContainsLogOfTrigCall reports whether expr contains log(...) whose argument
// contains a circular-trig call depending on the variable — the log-of-trig carrier
// family the exact core's primitive tower mishandles (Ferratica-6hw7).
func exprContainsLogOfTrigCall(expr ast.Expr, variable string) bool {
	found := false
	var containsTrigOfVar func(ast.Expr) bool
	containsTrigOfVar = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				switch strings.ToLower(n.Callee.Name) {
				case "sin", "cos", "tan", "cot", "sec", "csc":
					if containsVariable(n.Args[0], variable) {
						return true
					}
				}
			}
			for _, a := range n.Args {
				if containsTrigOfVar(a) {
					return true
				}
			}
			return false
		case *ast.UnaryExpr:
			return containsTrigOfVar(n.Expr)
		case *ast.BinaryExpr:
			return containsTrigOfVar(n.Left) || containsTrigOfVar(n.Right)
		default:
			return false
		}
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(n.Callee.Name) == "log" && len(n.Args) == 1 &&
				containsTrigOfVar(n.Args[0]) {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(expr)
	return found
}

func containsTangentFamilyCall(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e != nil && containsTangentFamilyCall(e.Expr)
	case *ast.BinaryExpr:
		return e != nil && (containsTangentFamilyCall(e.Left) || containsTangentFamilyCall(e.Right))
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return false
		}
		switch strings.ToLower(e.Callee.Name) {
		case "tan", "cot", "sec", "csc":
			return true
		}
		for _, arg := range e.Args {
			if containsTangentFamilyCall(arg) {
				return true
			}
		}
	}
	return false
}

func oddHalfPowerPositions(source, variable string) (inNumerator, inDenominator bool) {
	e, err := parseStandaloneExpr(source)
	if err != nil || e == nil {
		return false, false
	}
	var walk func(ast.Expr, bool)
	walk = func(node ast.Expr, denominator bool) {
		switch n := node.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr, denominator)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
				if exponent, ok := evalNumericRationalConstant(n.Right); ok && exponent != nil &&
					exponent.Denom().Cmp(big.NewInt(2)) == 0 && exponent.Num().Bit(0) == 1 {
					if denominator {
						inDenominator = true
					} else {
						inNumerator = true
					}
				}
			}
			if n.Op == ast.BinaryDiv {
				walk(n.Left, denominator)
				walk(n.Right, !denominator)
				return
			}
			walk(n.Left, denominator)
			walk(n.Right, denominator)
		case *ast.CallExpr:
			for _, arg := range n.Args {
				walk(arg, denominator)
			}
		}
	}
	walk(e, false)
	return inNumerator, inDenominator
}

// commonTrigArgument returns the shared argument of every circular-trig call in the
// expression (sin/cos/tan/sec/csc/cot with one argument); ok=false when there are no trig
// calls, arguments differ, or a trig call has an unexpected shape.
func commonTrigArgument(e ast.Expr) (ast.Expr, bool) {
	var arg ast.Expr
	var argStr string
	okAll := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if !okAll || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && isCircularTrigName(strings.ToLower(v.Callee.Name)) {
				if len(v.Args) != 1 {
					okAll = false
					return
				}
				s := strings.TrimSpace(formatExpr(v.Args[0]))
				if arg == nil {
					arg = v.Args[0]
					argStr = s
				} else if s != argStr {
					okAll = false
				}
				return // do not descend into the trig argument
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		}
	}
	walk(e)
	if !okAll || arg == nil {
		return nil, false
	}
	return arg, true
}

func isCircularTrigName(name string) bool {
	switch name {
	case "sin", "cos", "tan", "sec", "csc", "cot":
		return true
	}
	return false
}

// rewriteTrigToSinCos returns a copy of e with tan/sec/csc/cot rewritten in sin/cos.
func rewriteTrigToSinCos(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rewriteTrigToSinCos(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: rewriteTrigToSinCos(n.Left), Right: rewriteTrigToSinCos(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = rewriteTrigToSinCos(a)
		}
		if n.Callee != nil && len(args) == 1 {
			arg := args[0]
			sinCall := func() ast.Expr { return ast.NewCall("sin", cloneExprAST(arg)) }
			cosCall := func() ast.Expr { return ast.NewCall("cos", cloneExprAST(arg)) }
			one := ast.NewNumberLiteral(big.NewRat(1, 1))
			switch strings.ToLower(n.Callee.Name) {
			case "tan":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: sinCall(), Right: cosCall()}
			case "cot":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: cosCall(), Right: sinCall()}
			case "sec":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: one, Right: cosCall()}
			case "csc":
				return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: one, Right: sinCall()}
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return e
	}
}

// substituteTrigPair replaces sin(θ)/cos(θ) calls (argument matching thetaStr) by the
// substitution images: for mode "sin", sin(θ) → u and cos(θ) → √(1−u²); for mode "cos",
// cos(θ) → u and sin(θ) → √(1−u²). ok=false if any other trig call survives.
func substituteTrigPair(e ast.Expr, thetaStr, mode, uVar string) (string, bool) {
	uSym := "(" + uVar + ")"
	comp := "sqrt(1-" + uVar + "^2)"
	var rewrite func(ast.Expr) (string, bool)
	rewrite = func(n ast.Expr) (string, bool) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 {
				name := strings.ToLower(v.Callee.Name)
				if name == "sin" || name == "cos" {
					if strings.TrimSpace(formatExpr(v.Args[0])) != thetaStr {
						return "", false
					}
					if name == mode {
						return uSym, true
					}
					return comp, true
				}
				if isCircularTrigName(name) {
					return "", false
				}
			}
			parts := make([]string, len(v.Args))
			for i, a := range v.Args {
				s, ok := rewrite(a)
				if !ok {
					return "", false
				}
				parts[i] = s
			}
			callee := "?"
			if v.Callee != nil {
				callee = v.Callee.Name
			}
			return callee + "(" + strings.Join(parts, ",") + ")", true
		case *ast.UnaryExpr:
			s, ok := rewrite(v.Expr)
			if !ok {
				return "", false
			}
			if v.Op == ast.UnaryMinus {
				return "(-(" + s + "))", true
			}
			return "(" + s + ")", true
		case *ast.BinaryExpr:
			l, okL := rewrite(v.Left)
			if !okL {
				return "", false
			}
			r, okR := rewrite(v.Right)
			if !okR {
				return "", false
			}
			var op string
			switch v.Op {
			case ast.BinaryAdd:
				op = "+"
			case ast.BinarySub:
				op = "-"
			case ast.BinaryMul:
				op = "*"
			case ast.BinaryDiv:
				op = "/"
			case ast.BinaryPow:
				op = "^"
			default:
				return "", false
			}
			return "(" + l + op + r + ")", true
		default:
			return carrierImageLeafText(n), true
		}
	}
	return rewrite(e)
}

// carrierImageLeafText renders a leaf of a carrier image that substituteTrigPair or
// substituteTangentCarrier assembles as text. Both join operands as "(" + l + op + r + ")",
// which is a faithful spelling only when every operand is a single parse atom. A rational or
// negative number literal is not one: a folded exponent 7/2 printed bare turns cos(x)^(7/2)
// into "(sqrt(1-u^2)^7/2)", which parses as (1-u^2)^(7/2)/2 under the usual precedence, so
// the route integrated a different function. The parser builds 7/2 as a quotient node (whose
// rewrite is parenthesized), but routes that fold exponents, such as the constant-ratio
// reduction, hand this route literal nodes (Ferratica-cgdwb). A symbol is an atom;
// every other leaf is parenthesized.
func carrierImageLeafText(n ast.Expr) string {
	text := strings.TrimSpace(formatExpr(n))
	if _, isSymbol := n.(*ast.Symbol); isSymbol {
		return text
	}
	return "(" + text + ")"
}

// oddSignCarrySqrts rewrites every sqrt(R) whose radicand depends on uVar as
// sqrt(u²·R)/u — an exact elementary identity equal to sign(u)·sqrt(R) in principal
// branches — producing the odd-carrier variant of an antiderivative image.
func oddSignCarrySqrts(e ast.Expr, uVar string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ch := oddSignCarrySqrts(n.Expr, uVar)
		if !ch {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		l, chL := oddSignCarrySqrts(n.Left, uVar)
		r, chR := oddSignCarrySqrts(n.Right, uVar)
		if !chL && !chR {
			return e, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.CallExpr:
		if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 &&
			containsVariable(n.Args[0], uVar) {
			// u^2 POWER spelling (not u*u): the equivalence/normalization machinery
			// downstream (RubiResultEquivalent) recognizes power radicands but ground
			// unboundedly on the product form (Ferratica-cwlz).
			uSq := &ast.BinaryExpr{
				Op:    ast.BinaryPow,
				Left:  &ast.Symbol{Name: uVar},
				Right: ast.NewNumberLiteral(big.NewRat(2, 1)),
			}
			scaled := &ast.BinaryExpr{Op: ast.BinaryMul, Left: uSq, Right: cloneExprAST(n.Args[0])}
			return &ast.BinaryExpr{
				Op:    ast.BinaryDiv,
				Left:  ast.NewCall("sqrt", scaled),
				Right: &ast.Symbol{Name: uVar},
			}, true
		}
		changed := false
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			na, ch := oddSignCarrySqrts(a, uVar)
			args[i] = na
			changed = changed || ch
		}
		if !changed {
			return e, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	default:
		return e, false
	}
}

// uniRational is a dense univariate rational function num/den with *big.Rat coefficients
// (index = degree), used only for exact radicand normalization below.
type uniRational struct {
	num []*big.Rat
	den []*big.Rat
}

func uniTrim(c []*big.Rat) []*big.Rat {
	n := len(c)
	for n > 0 && (c[n-1] == nil || c[n-1].Sign() == 0) {
		n--
	}
	return c[:n]
}

func uniAdd(a, b []*big.Rat) []*big.Rat {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = big.NewRat(0, 1)
		if i < len(a) && a[i] != nil {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) && b[i] != nil {
			out[i].Add(out[i], b[i])
		}
	}
	return uniTrim(out)
}

func uniMul(a, b []*big.Rat) []*big.Rat {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewRat(0, 1)
	}
	for i, ai := range a {
		if ai == nil || ai.Sign() == 0 {
			continue
		}
		for j, bj := range b {
			if bj == nil || bj.Sign() == 0 {
				continue
			}
			t := new(big.Rat).Mul(ai, bj)
			out[i+j].Add(out[i+j], t)
		}
	}
	return uniTrim(out)
}

func uniScale(a []*big.Rat, c *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i, ai := range a {
		out[i] = big.NewRat(0, 1)
		if ai != nil {
			out[i].Mul(ai, c)
		}
	}
	return uniTrim(out)
}

// exprToUniRational converts an AST built from numbers, the variable, + − × ÷ and integer
// powers into an exact univariate rational function; ok=false for any other node.
func exprToUniRational(e ast.Expr, variable string) (uniRational, bool) {
	one := []*big.Rat{big.NewRat(1, 1)}
	zero := uniRational{num: nil, den: one}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return zero, true
		}
		return uniRational{num: uniTrim([]*big.Rat{new(big.Rat).Set(n.Value)}), den: one}, true
	case *ast.Symbol:
		if n.Name == variable {
			return uniRational{num: []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}, den: one}, true
		}
		return uniRational{}, false
	case *ast.UnaryExpr:
		v, ok := exprToUniRational(n.Expr, variable)
		if !ok {
			return uniRational{}, false
		}
		if n.Op == ast.UnaryMinus {
			v.num = uniScale(v.num, big.NewRat(-1, 1))
		}
		return v, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			// sqrt(A)^(2k) is rational in A even though sqrt(A) alone is not.
			if call, isCall := n.Left.(*ast.CallExpr); isCall && call.Callee != nil &&
				strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
				if p, isRat := extractNumericConstant(n.Right); isRat && p.IsInt() && p.Num().IsInt64() && p.Num().Int64()%2 == 0 {
					half := new(big.Rat).Quo(p, big.NewRat(2, 1))
					return exprToUniRational(&ast.BinaryExpr{
						Op:    ast.BinaryPow,
						Left:  call.Args[0],
						Right: ast.NewNumberLiteral(half),
					}, variable)
				}
			}
		}
		l, okL := exprToUniRational(n.Left, variable)
		if !okL {
			return uniRational{}, false
		}
		switch n.Op {
		case ast.BinaryPow:
			p, isRat := extractNumericConstant(n.Right)
			if !isRat || !p.IsInt() || !p.Num().IsInt64() {
				return uniRational{}, false
			}
			k := p.Num().Int64()
			negPow := k < 0
			if negPow {
				k = -k
			}
			resNum := []*big.Rat{big.NewRat(1, 1)}
			resDen := []*big.Rat{big.NewRat(1, 1)}
			for i := int64(0); i < k; i++ {
				resNum = uniMul(resNum, l.num)
				resDen = uniMul(resDen, l.den)
			}
			if negPow {
				resNum, resDen = resDen, resNum
			}
			if len(resDen) == 0 {
				return uniRational{}, false
			}
			return uniRational{num: resNum, den: resDen}, true
		}
		r, okR := exprToUniRational(n.Right, variable)
		if !okR {
			return uniRational{}, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return uniRational{num: uniAdd(uniMul(l.num, r.den), uniMul(r.num, l.den)), den: uniMul(l.den, r.den)}, true
		case ast.BinarySub:
			return uniRational{num: uniAdd(uniMul(l.num, r.den), uniScale(uniMul(r.num, l.den), big.NewRat(-1, 1))), den: uniMul(l.den, r.den)}, true
		case ast.BinaryMul:
			return uniRational{num: uniMul(l.num, r.num), den: uniMul(l.den, r.den)}, true
		case ast.BinaryDiv:
			if len(r.num) == 0 {
				return uniRational{}, false
			}
			return uniRational{num: uniMul(l.num, r.den), den: uniMul(l.den, r.num)}, true
		}
		return uniRational{}, false
	default:
		return uniRational{}, false
	}
}

func uniCoeffsToPolyOverField(variable string, c []*big.Rat) *PolyOverField {
	out := NewPolyOverFieldConst(NewRationalZero())
	for i, ci := range c {
		if ci == nil || ci.Sign() == 0 {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(variable, NewRationalConst(new(big.Rat).Set(ci)), i))
	}
	return out
}

// normalizeSqrtRationalRadicands rewrites every sqrt(radicand) whose radicand is an exact
// univariate rational function N/D of the variable into the square-extracted form
//
//	sqrt(N/D) = sqrt(N·D)/D = (S/D)·sqrt(R),   N·D = S²·R  (squarefree decomposition)
//
// so nested/quotient radicands like sqrt(−1 + 1/(1−u²)²) become u·sqrt(2−u²)/(1−u²). Signs
// of S and D are branch-local (the caller's numeric derivative gate decides); the identity
// is exact up to those signs. Returns changed=false when nothing matched.
func normalizeSqrtRationalRadicands(e ast.Expr, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ch := normalizeSqrtRationalRadicands(n.Expr, variable)
		if !ch {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		l, chL := normalizeSqrtRationalRadicands(n.Left, variable)
		r, chR := normalizeSqrtRationalRadicands(n.Right, variable)
		if !chL && !chR {
			return e, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.CallExpr:
		if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
			rat, ok := exprToUniRational(n.Args[0], variable)
			// Only rewrite when there is something to gain: a non-constant denominator or a
			// square factor to extract.
			if ok && len(rat.num) > 0 && len(rat.den) > 0 && (len(rat.den) > 1 || hasSquareFactor(variable, uniMul(rat.num, rat.den))) {
				prod := uniMul(rat.num, rat.den)
				P := uniCoeffsToPolyOverField(variable, prod)
				D := uniCoeffsToPolyOverField(variable, rat.den)
				if sq, err := Squarefree(P); err == nil && len(sq) > 0 {
					S := NewPolyOverFieldConst(NewRationalOne())
					R := NewPolyOverFieldConst(NewRationalOne())
					for i := 1; i < len(sq); i++ {
						f := sq[i]
						if f == nil || f.Degree() < 1 {
							continue
						}
						for k := 0; k < i/2; k++ {
							S = S.Mul(f)
						}
						if i%2 == 1 {
							R = R.Mul(f)
						}
					}
					prefactor := "((" + S.String() + ")/(" + D.String() + "))"
					// When S/D is an exact rational CONSTANT the prefactor's sign is fully
					// determined: on the real branch both sqrt(N/D) and sqrt(c·R) are
					// nonnegative, so the constant must be |k|. The squarefree assembly
					// fixes S's sign only up to the content's orientation, and the
					// certified trig-carrier path has no later sign correction
					// (Ferratica-cwlz: sqrt(cot(2x)/cot(x)) shipped globally
					// negated because S/D ≡ −1/2 was emitted verbatim). Non-constant
					// ratios stay as-is: their sign is genuinely branch-local and the
					// caller's numeric gate / odd sign-carry variant decides.
					if q, rem, qerr := PolyDivide(S, D); qerr == nil && q != nil && rem != nil &&
						rem.IsZero() && q.Degree() == 0 {
						if k, kok := new(big.Rat).SetString(strings.TrimSpace(q.String())); kok {
							prefactor = "(" + new(big.Rat).Abs(k).RatString() + ")"
						}
					}
					newStr := prefactor + "*sqrt((" + polyQuotientConstString(P, S, R) + ")*(" + R.String() + "))"
					if repl, perr := parseStandaloneExpr(newStr); perr == nil && repl != nil {
						return repl, true
					}
				}
			}
			inner, ch := normalizeSqrtRationalRadicands(n.Args[0], variable)
			if !ch {
				return e, false
			}
			return ast.NewCall("sqrt", inner), true
		}
		changed := false
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			na, ch := normalizeSqrtRationalRadicands(a, variable)
			args[i] = na
			changed = changed || ch
		}
		if !changed {
			return e, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	default:
		return e, false
	}
}

func hasSquareFactor(variable string, prod []*big.Rat) bool {
	P := uniCoeffsToPolyOverField(variable, prod)
	sq, err := Squarefree(P)
	if err != nil {
		return false
	}
	for i := 2; i < len(sq); i++ {
		if sq[i] != nil && sq[i].Degree() >= 1 {
			return true
		}
	}
	return false
}

// polyQuotientConstString returns the rational constant c = P/(S²·R) as a string (P, S, R
// as in the squarefree extraction above; c is the content the monic-ish decomposition
// leaves over). Falls back to "1" if the exact division fails.
func polyQuotientConstString(P, S, R *PolyOverField) string {
	SSR := S.Mul(S).Mul(R)
	if SSR == nil || SSR.IsZero() {
		return "1"
	}
	q, rem, err := PolyDivide(P, SSR)
	if err != nil || q == nil || rem == nil || !rem.IsZero() || q.Degree() != 0 {
		return "1"
	}
	return "(" + q.String() + ")"
}

// expandTrigMultipleAngles rewrites sin/cos of integer multiples of a common base angle
// into sin/cos polynomials of the base via the exact Chebyshev recurrences. The base is
// the rational-gcd of the argument coefficients (all arguments must be rational multiples
// k·θ with integer k ≥ 1 of that base); changed=false leaves the expression untouched.
func expandTrigMultipleAngles(expr ast.Expr, variable string) (ast.Expr, bool) {
	return expandChebyshevMultipleAngles(expr, variable, "sin", "cos", isCircularTrigName, 12)
}

// The same Chebyshev identities hold for sinh/cosh. Hyperbolic expansion has
// no degree cutoff: the largest input multiple determines the recurrence length.
func expandHyperbolicMultipleAngles(expr ast.Expr, variable string) (ast.Expr, bool) {
	return expandChebyshevMultipleAngles(expr, variable, "sinh", "cosh", func(name string) bool {
		return name == "sinh" || name == "cosh"
	}, 0)
}

func expandChebyshevMultipleAngles(expr ast.Expr, variable, sinName, cosName string, accepts func(string) bool, limit int64) (ast.Expr, bool) {
	coefficient := func(arg ast.Expr) (*big.Rat, bool) {
		// Recognize the rational function, not just its input spelling: 2*(x/2)
		// and 2*(-x) must have the same status as x and -2*x.
		r, ok := exprToUniRational(arg, variable)
		if !ok || len(r.den) != 1 || len(r.num) != 2 || r.num[0].Sign() != 0 || r.den[0].Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Quo(r.num[1], r.den[0]), true
	}
	// Collect the coefficients of every circular-trig argument.
	var coeffs []*big.Rat
	okAll := true
	var collect func(ast.Expr)
	collect = func(n ast.Expr) {
		if !okAll || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && accepts(strings.ToLower(v.Callee.Name)) {
				if len(v.Args) != 1 {
					okAll = false
					return
				}
				c, okC := coefficient(v.Args[0])
				if !okC || c.Sign() == 0 {
					okAll = false
					return
				}
				coeffs = append(coeffs, new(big.Rat).Abs(c))
				return
			}
			for _, a := range v.Args {
				collect(a)
			}
		case *ast.UnaryExpr:
			collect(v.Expr)
		case *ast.BinaryExpr:
			collect(v.Left)
			collect(v.Right)
		}
	}
	collect(expr)
	if !okAll || len(coeffs) < 2 {
		return expr, false
	}
	// base = gcd of the rationals: gcd(numerators)/lcm(denominators).
	gnum := new(big.Int).Set(coeffs[0].Num())
	lden := new(big.Int).Set(coeffs[0].Denom())
	for _, c := range coeffs[1:] {
		gnum.GCD(nil, nil, gnum, c.Num())
		g := new(big.Int).GCD(nil, nil, lden, c.Denom())
		lden.Div(new(big.Int).Mul(lden, c.Denom()), g)
	}
	base := new(big.Rat).SetFrac(gnum, lden)
	if base.Sign() <= 0 {
		return expr, false
	}
	allOne := true
	maxMultiple := int64(1)
	for _, c := range coeffs {
		k := new(big.Rat).Quo(c, base)
		if !k.IsInt() || !k.Num().IsInt64() || (limit > 0 && k.Num().Int64() > limit) {
			return expr, false // non-integer multiple or too deep an expansion
		}
		if k.Num().Int64() > maxMultiple {
			maxMultiple = k.Num().Int64()
		}
		if k.Num().Int64() != 1 {
			allOne = false
		}
	}
	if allOne {
		return expr, false // nothing to expand
	}

	baseArg := ast.Expr(&ast.Symbol{Name: variable})
	if base.Cmp(big.NewRat(1, 1)) != 0 {
		baseArg = &ast.BinaryExpr{Op: ast.BinaryMul, Left: ast.NewNumberLiteral(base), Right: baseArg}
	}

	// Chebyshev coefficient tables in c = cos θ: cos(kθ) = T_k(c), sin(kθ) = sin θ·U_{k−1}(c).
	chebPolyAST := func(coeffsT []*big.Rat) ast.Expr {
		var out ast.Expr
		for e, cf := range coeffsT {
			if cf == nil || cf.Sign() == 0 {
				continue
			}
			var term ast.Expr = ast.NewNumberLiteral(cf)
			if e >= 1 {
				cosPow := ast.Expr(ast.NewCall(cosName, cloneExprAST(baseArg)))
				if e > 1 {
					cosPow = &ast.BinaryExpr{Op: ast.BinaryPow, Left: cosPow, Right: ast.NewNumberLiteral(big.NewRat(int64(e), 1))}
				}
				term = &ast.BinaryExpr{Op: ast.BinaryMul, Left: term, Right: cosPow}
			}
			if out == nil {
				out = term
			} else {
				out = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: out, Right: term}
			}
		}
		if out == nil {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		return out
	}
	// T_k and U_k by recurrence P_{k} = 2c·P_{k−1} − P_{k−2}.
	nextCheb := func(pk1, pk2 []*big.Rat) []*big.Rat {
		out := make([]*big.Rat, len(pk1)+1)
		for i := range out {
			out[i] = big.NewRat(0, 1)
		}
		for i, v := range pk1 {
			out[i+1].Add(out[i+1], new(big.Rat).Mul(big.NewRat(2, 1), v))
		}
		for i, v := range pk2 {
			out[i].Sub(out[i], v)
		}
		return out
	}
	tPolys := [][]*big.Rat{{big.NewRat(1, 1)}, {big.NewRat(0, 1), big.NewRat(1, 1)}}
	uPolys := [][]*big.Rat{{big.NewRat(1, 1)}, {big.NewRat(0, 1), big.NewRat(2, 1)}}
	for k := int64(2); k <= maxMultiple; k++ {
		tPolys = append(tPolys, nextCheb(tPolys[k-1], tPolys[k-2]))
		uPolys = append(uPolys, nextCheb(uPolys[k-1], uPolys[k-2]))
	}

	changed := false
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && accepts(strings.ToLower(v.Callee.Name)) && len(v.Args) == 1 {
				name := strings.ToLower(v.Callee.Name)
				c, _ := coefficient(v.Args[0])
				if c == nil {
					return n
				}
				neg := c.Sign() < 0
				kRat := new(big.Rat).Quo(new(big.Rat).Abs(c), base)
				k := int(kRat.Num().Int64())
				if k == 1 {
					// Rewrite to the canonical base argument (sign folded exactly).
					switch name {
					case sinName:
						out := ast.Expr(ast.NewCall(sinName, cloneExprAST(baseArg)))
						if neg {
							out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
						}
						changed = true
						return out
					case cosName:
						changed = true
						return ast.NewCall(cosName, cloneExprAST(baseArg))
					default:
						return n // tan/sec/csc/cot at base angle: rewritten later by sin/cos normalization
					}
				}
				switch name {
				case cosName:
					changed = true
					return chebPolyAST(tPolys[k])
				case sinName:
					out := ast.Expr(&ast.BinaryExpr{
						Op:    ast.BinaryMul,
						Left:  ast.NewCall(sinName, cloneExprAST(baseArg)),
						Right: chebPolyAST(uPolys[k-1]),
					})
					if neg {
						out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
					}
					changed = true
					return out
				default:
					return n // tan/sec/csc/cot multiples stay; the caller declines those shapes
				}
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: rewrite(v.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: rewrite(v.Left), Right: rewrite(v.Right)}
		default:
			return n
		}
	}
	out := rewrite(expr)
	return out, changed
}

// exprContainsFractionalPower reports whether any power node has a non-integer rational
// exponent (a radical written in exponent form).
func exprContainsFractionalPower(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if q, ok := extractNumericConstant(n.Right); ok && !q.IsInt() {
				return true
			}
		}
		return exprContainsFractionalPower(n.Left) || exprContainsFractionalPower(n.Right)
	case *ast.UnaryExpr:
		return exprContainsFractionalPower(n.Expr)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if exprContainsFractionalPower(a) {
				return true
			}
		}
	}
	return false
}

type trigCarrierParity uint8

const (
	trigCarrierParityUnknown trigCarrierParity = iota
	trigCarrierParityEven
	trigCarrierParityOdd
)

// exactTrigCarrierParity determines invariance under changing the sign of one
// trig generator while fixing the other.  It operates after multiple-angle and
// reciprocal-trig rewriting, so it is parity arithmetic in the exact field
// Q(sin(theta),cos(theta),radicals), not a numerical branch probe.  Unknown is
// returned whenever a variable occurs outside the selected trig generators or
// a noninteger power is applied to an odd expression.
func exactTrigCarrierParity(expr ast.Expr, theta, variable, target string) trigCarrierParity {
	theta = strings.TrimSpace(theta)
	target = strings.ToLower(strings.TrimSpace(target))
	var parity func(ast.Expr) trigCarrierParity
	parity = func(node ast.Expr) trigCarrierParity {
		switch n := node.(type) {
		case *ast.NumberLiteral:
			return trigCarrierParityEven
		case *ast.Symbol:
			if n != nil && strings.EqualFold(strings.TrimSpace(n.Name), strings.TrimSpace(variable)) {
				return trigCarrierParityUnknown
			}
			return trigCarrierParityEven
		case *ast.UnaryExpr:
			if n == nil {
				return trigCarrierParityUnknown
			}
			return parity(n.Expr)
		case *ast.BinaryExpr:
			if n == nil {
				return trigCarrierParityUnknown
			}
			left := parity(n.Left)
			right := parity(n.Right)
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub:
				if left == right {
					return left
				}
				return trigCarrierParityUnknown
			case ast.BinaryMul, ast.BinaryDiv:
				if left == trigCarrierParityUnknown || right == trigCarrierParityUnknown {
					return trigCarrierParityUnknown
				}
				if left == right {
					return trigCarrierParityEven
				}
				return trigCarrierParityOdd
			case ast.BinaryPow:
				exponent, ok := extractNumericConstant(n.Right)
				if !ok || exponent == nil {
					return trigCarrierParityUnknown
				}
				if exponent.IsInt() {
					if exponent.Num().Bit(0) == 0 {
						return trigCarrierParityEven
					}
					return left
				}
				if left == trigCarrierParityEven {
					return trigCarrierParityEven
				}
				return trigCarrierParityUnknown
			}
			return trigCarrierParityUnknown
		case *ast.CallExpr:
			if n == nil || n.Callee == nil {
				return trigCarrierParityUnknown
			}
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			if isCircularTrigName(name) {
				if len(n.Args) != 1 || strings.TrimSpace(formatExpr(n.Args[0])) != theta {
					return trigCarrierParityUnknown
				}
				odd := false
				switch target {
				case "sin":
					odd = name == "sin" || name == "csc" || name == "tan" || name == "cot"
				case "cos":
					odd = name == "cos" || name == "sec" || name == "tan" || name == "cot"
				default:
					return trigCarrierParityUnknown
				}
				if odd {
					return trigCarrierParityOdd
				}
				return trigCarrierParityEven
			}
			for _, arg := range n.Args {
				if parity(arg) != trigCarrierParityEven {
					return trigCarrierParityUnknown
				}
			}
			return trigCarrierParityEven
		}
		return trigCarrierParityUnknown
	}
	return parity(expr)
}

// trigParityProbe numerically classifies the integrand's parity in the base angle
// θ = scale·x + offset: oddSin means f flips under θ → −θ (sin flip), oddCos under
// θ → π−θ (cos flip), each realized by the exact x-space reflection for the given
// affine θ. Probes are advisory (mode ORDERING only — both modes are still attempted),
// so numeric classification is safe.
func trigParityProbe(expr ast.Expr, variable string, scale, offset float64) (oddSin, oddCos, ok bool) {
	if scale == 0 || math.IsNaN(scale) || math.IsInf(scale, 0) ||
		math.IsNaN(offset) || math.IsInf(offset, 0) {
		return false, false, false
	}
	varKey := strings.ToLower(variable)
	eval := func(x float64) (float64, bool) {
		v, err := evalNumericExprFloat64(expr, map[string]float64{varKey: x})
		if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
			return 0, false
		}
		return v, true
	}
	// For the base angle θ = scale·x + offset, θ → −θ is x → −x − 2·offset/scale
	// (flips sin θ, fixes cos θ) and θ → π−θ is x → (π − 2·offset)/scale − x
	// (flips cos θ, fixes sin θ).
	sinFlip := func(x float64) float64 { return -x - 2*offset/scale }
	cosFlip := func(x float64) float64 { return (math.Pi-2*offset)/scale - x }
	samples := []float64{0.37, 0.83, 1.21}
	sinOdd, cosOdd := true, true
	seen := 0
	for _, x := range samples {
		f1, ok1 := eval(x)
		f2, ok2 := eval(sinFlip(x))
		f3, ok3 := eval(cosFlip(x))
		if !ok1 || !ok2 || !ok3 || math.Abs(f1) < 1e-9 {
			continue
		}
		seen++
		if math.Abs(f2+f1) > 1e-6*(1+math.Abs(f1)) {
			sinOdd = false
		}
		if math.Abs(f3+f1) > 1e-6*(1+math.Abs(f1)) {
			cosOdd = false
		}
	}
	if seen < 2 {
		return false, false, false
	}
	return sinOdd, cosOdd, true
}

// trigParitySplitComplexSamples are the points at which a parity-split primitive is checked when
// the integrand has no real domain. The imaginary part is load-bearing: on the real axis an inner
// square root can sit exactly on its branch cut, where the principal value is discontinuous and the
// side is decided by a rounding-level imaginary part, which makes a correct answer look as though
// it differentiates to -f on half the line (Ferratica-qte3).
var trigParitySplitComplexSamples = []complex128{
	complex(0.3, 0.1), complex(-0.4, 0.1), complex(0.7, 0.1), complex(-0.9, 0.1),
	complex(1.1, 0.1), complex(0.55, 0.1),
}

// trigParitySplitVerifiesComplex is the no-real-domain counterpart of verifyAntiderivativeNumeric:
// it differentiates the assembled primitive with forward-mode complex AD and compares against the
// original integrand. It requires at least half the samples to be usable, so an answer cannot pass
// by being undefined everywhere -- an unsupported function or a pole at every sample would
// otherwise report a worst error of zero over zero comparisons.
func trigParitySplitVerifiesComplex(primitive, integrand, variable string) bool {
	if strings.TrimSpace(primitive) == "" || strings.TrimSpace(integrand) == "" {
		return false
	}
	verdict, err := verifyByComplexADAt(primitive, integrand, variable, nil, trigParitySplitComplexSamples)
	if err != nil {
		return false
	}
	if verdict.checked*2 < len(trigParitySplitComplexSamples) {
		return false
	}
	return verdict.worst <= 1e-9
}
