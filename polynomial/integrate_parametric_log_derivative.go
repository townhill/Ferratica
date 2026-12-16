package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateParametricLogDerivative integrates quotients f = N/D whose numerator is an
// exact constant multiple of the denominator's derivative:
//
//	N = kappa * D',   kappa free of the integration variable (free parameters allowed)
//	    ==>   integral of N/D dx = kappa * log(D)
//
// This is the elementary logarithmic-derivative rule (the base case of the
// Rothstein-Trager/Hermite log part before any nontrivial root-sum construction is
// needed): D(kappa*log(D)) = kappa*D'/D = N/D exactly when kappa = N/D' is x-free. kappa
// is computed exactly by SimplifyString("N/D'", x); when that leaves an unexpanded product
// (the CAS pass can distribute-but-not-collect an x-dependent factor), the ratio is pushed
// through expand -> re-simplify before the x-freeness test, mirroring the
// simplify/expand/simplify pipeline in rewriteImaginaryEulerLogTerm (see
// canonicalize_parametric_imaginary_euler_log.go).
//
// The route is restricted to quotients whose denominator carries both the integration
// variable and a transcendental call (sin/cos/tan/sinh/cosh/tanh/exp/log/...): plain
// rational integrands are already completely decided by the core Hermite/
// Rothstein-Trager machinery, so this guard keeps the heuristic off the rational-function
// fast path it would otherwise shadow.
//
// Flagship family (Ferratica-o7p7): sin(2x)/(a^2 +/- b^2*sin(x)^2) and its cos^2
// twin. D = a^2 +/- b^2*sin(x)^2 has D' = +/-2*b^2*sin(x)*cos(x) = +/-b^2*sin(2x), so
// kappa = sin(2x)/D' = +/-1/b^2 is exactly x-free and the primitive is
// (+/-1/b^2)*log(a^2 +/- b^2*sin(x)^2).
//
// The candidate is never returned unverified: verifyAntiderivativeNumeric (branch-safe
// numeric derivative check, positive parameter bindings) is the mandatory final gate.
func tryIntegrateParametricLogDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	// PARAMETRIC scope only (Ferratica-o7p7): this route exists for the
	// a^2 +/- b^2*trig^2 family the exact core cannot reduce. A concrete N/D log-derivative
	// (no free parameters) is already integrated by the residue/substitution routes in
	// their canonical SUM form — preempting them here both changed
	// (log(x)+1)/(x*log(x)) from log(x)+log(log(x)) to log(x*log(x)) and, worse, ran the
	// harmonic rewrite below on non-target inputs like sin(129*x)/sin(129*x+3), expanding
	// a 129th-order Chebyshev polynomial before the size guard could fire (a 40s timeout).
	// The requirement is exact, not a heuristic: without a free parameter kappa = N/D' is a
	// rational NUMBER, which is precisely the concrete case the other routes own.
	if len(collectFreeParams(expr, variable)) == 0 {
		return "", false
	}
	// Unify commensurate trig arguments before splitting: sin(2*x) and D = a^2+b^2*sin(x)^2
	// otherwise land in different Weierstrass extensions (generators for arg 2x vs arg x),
	// so a purely rational-function SimplifyString division never cancels even though the
	// quotient is exactly x-free. rewriteIntegerHarmonicTrigCalls applies the exact
	// multiple-angle identities sin(n*x), cos(n*x) in Q[sin(x),cos(x)] (already used by the
	// Weierstrass integration path for the same reason), which is variable-general and not
	// a case-specific patch. The original expr (not this working copy) is still what gets
	// verified and returned to the caller.
	working := expr
	if rewritten, changed := rewriteIntegerHarmonicTrigCalls(expr, variable); changed {
		working = rewritten
	}
	nums, dens, sign := collectMulFactors(working)
	if len(dens) == 0 {
		return "", false // require an actual quotient; plain products are out of scope
	}

	numStr := parametricLogDerivativeProductString(nums, sign)
	denStr := parametricLogDerivativeProductString(dens, 1)

	denAST, dErrs := parser.Parse(denStr)
	if len(dErrs) > 0 || denAST == nil {
		return "", false
	}
	if !containsVariable(denAST, variable) || !containsTranscendentalCall(denAST) {
		return "", false
	}
	// Radical-carrying denominators are out of scope: D′ of a fractional-power tower
	// re-introduces the radical, so N = κ·D′ candidates in that shape belong to the
	// radical routes — and merely ATTEMPTING the DifferentiateString+SimplifyString
	// κ-check on the trig-carrier images (all radical-laden, one per nested
	// sub-integral) exhausted the odd-cofactor route's 90s budget on the
	// quartic-root-sine-field corpus case. The log-derivative family (a²±b²·trig²)
	// never carries radicals.
	if exprContainsSqrtCall(denAST) || exprContainsFractionalPower(denAST) {
		return "", false
	}

	dD, dErr := DifferentiateString(denStr, variable)
	if dErr != nil || strings.TrimSpace(dD) == "" {
		return "", false
	}
	// Structural size guard (Ferratica-o7p7 follow-up): denominators built from
	// nested fractional powers of a transcendental (e.g. (1-3*sec(x)^2)^(5/6) composed
	// with a further sqrt of the same radicand) differentiate to a Weierstrass-expanded
	// rational function tens of thousands of characters long; SimplifyString's GCD pass
	// on a quotient that size is unboundedly expensive (minutes for a SINGLE call,
	// confirmed by measurement: DifferentiateString itself is fast, the division is what
	// blows up). This route's target family (flagship: sin(2x)/(a^2+/-b^2*sin(x)^2) and
	// its cos^2 twin) differentiates to well under a thousand characters, so a generous
	// size cap declines the heuristic (never a wrong answer -- the pipeline's exact tower
	// search still covers the case) instead of paying an unbounded CAS cost. This is a
	// SIZE cap, not a wall-clock timeout: it depends only on the (already computed,
	// deterministic) expression size, never on machine load.
	const parametricLogDerivativeMaxExprLen = 4000
	if len(numStr) > parametricLogDerivativeMaxExprLen || len(dD) > parametricLogDerivativeMaxExprLen {
		return "", false
	}

	ratio, rErr := SimplifyString("("+numStr+")/("+dD+")", variable)
	if rErr != nil || strings.TrimSpace(ratio) == "" {
		return "", false
	}
	ratio = normalizeParametricLogDerivativeRatio(ratio, variable)
	if strings.TrimSpace(ratio) == "" {
		return "", false
	}

	ratioAST, rpErrs := parser.Parse(ratio)
	if len(rpErrs) > 0 || ratioAST == nil || containsVariable(ratioAST, variable) {
		return "", false // kappa must be free of the integration variable
	}

	candidate := "(" + ratio + ")*log(" + denStr + ")"
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if !verifyAntiderivativeNumeric(integrandStr, candidate, variable, collectFreeParams(expr, variable)) {
		return "", false
	}
	return candidate, true
}

// parametricLogDerivativeProductString renders factors gathered by collectMulFactors
// into a single product string, folding a negative overall sign in as a leading -1
// factor.
func parametricLogDerivativeProductString(factors []ast.Expr, sign int) string {
	parts := make([]string, 0, len(factors)+1)
	if sign < 0 {
		parts = append(parts, "-1")
	}
	for _, f := range factors {
		parts = append(parts, "("+strings.TrimSpace(formatExpr(f))+")")
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, "*")
}

// normalizeParametricLogDerivativeRatio drives a simplified ratio to a canonical
// x-free-or-not fixed point in three stages, each a fallback for the previous:
//
//  1. Direct resimplify loop. A single SimplifyString pass on a quotient assembled from
//     two independently-simplified sub-expressions (N and D') can leave the
//     field-conversion step (e.g. sin/cos -> tan(x/2), needed to bring N and D' into the
//     same Weierstrass generator) done but the resulting rational-function GCD
//     cancellation undone; a second direct resimplify of that OUTPUT reliably finishes
//     the cancellation once numerator and denominator are already expressed in the same
//     generator. Bounded, and stops as soon as the CAS pass reaches a fixed point.
//  2. Sign-flip retry. SimplifyString's rational-function GCD pass has a confirmed gap:
//     a numerator that is the exact term-wise NEGATION of a denominator factor (P(t) vs
//     -P(t)) is not recognized as an associate and is left uncancelled. If -ratio
//     collapses to an x-free value under the same resimplify loop, the original ratio is
//     its negation.
//  3. Expand -> simplify. Last resort: the CAS pass can leave a distributed-in-x product
//     unopened; expand and re-simplify to a canonical additive form, mirroring
//     rewriteImaginaryEulerLogTerm (canonicalize_parametric_imaginary_euler_log.go).
func normalizeParametricLogDerivativeRatio(ratio, variable string) string {
	// Same structural size cap as the caller's pre-division guard (see
	// tryIntegrateParametricLogDerivative): if a resimplify pass ever grows the
	// expression past this bound, stop retrying rather than pay unbounded CAS cost on an
	// ever-larger string.
	const maxLen = 4000
	simplifyToFixedPoint := func(s string) string {
		current := strings.TrimSpace(s)
		if len(current) > maxLen {
			return current
		}
		for i := 0; i < 4; i++ {
			next, err := SimplifyString(current, variable)
			if err != nil || strings.TrimSpace(next) == "" {
				return current
			}
			next = strings.TrimSpace(next)
			if next == current {
				return current
			}
			current = next
			if len(current) > maxLen {
				return current
			}
		}
		return current
	}
	isXFree := func(s string) bool {
		parsed, errs := parser.Parse(s)
		return len(errs) == 0 && parsed != nil && !containsVariable(parsed, variable)
	}

	current := simplifyToFixedPoint(ratio)

	if !isXFree(current) {
		if negSimplified := simplifyToFixedPoint("(-1)*(" + current + ")"); isXFree(negSimplified) {
			current = "-(" + negSimplified + ")"
		}
	}

	if !isXFree(current) && len(current) <= maxLen {
		if parsed, errs := parser.Parse(current); len(errs) == 0 && parsed != nil {
			if expanded, xerr := expandStandaloneExprAST(parsed); xerr == nil && expanded != nil {
				if again, aerr := SimplifyString(strings.TrimSpace(formatExpr(expanded)), variable); aerr == nil && strings.TrimSpace(again) != "" {
					current = strings.TrimSpace(again)
				}
			}
		}
	}

	return current
}
