package polynomial

import (
	"strings"
	"testing"
)

// Regression for Ferratica-gieg: the parametric inverse-cotangent family
// acot(a*x)/(c+d*x^2)^(3/2) drove the algebraic-RDE / limited-primitive path through
// RdeNormalDenominator, where converting the transformed polynomials back to a single
// RationalFunc used PolyOverField.ToPolyMV. In a parametric tower the coefficient field
// is itself a rational-function field (k = Q(a,c,d)), so those polynomials in the tower
// variable legitimately carry rational-function coefficients with parameter denominators
// (e.g. ((d^2+2d)*c)/d^2). ToPolyMV assumes polynomial coefficients and panicked.
//
// The fix converts via polyOverFieldToRationalFuncMultivariate (which clears coefficient
// denominators) and propagates a normal error, so these integrands resolve to a controlled
// result (an honest "Non-elementary integral" report, or a verified primitive) rather than
// crashing the engine.
func TestInverseCotParametricRDE_NoPanicControlledResult(t *testing.T) {
	// The half-integer power (c+d*x^2)^(3/2) introduces the square-root algebraic
	// extension that drives the integration through the algebraic-RDE / limited-primitive
	// path (the one that panicked). These radical cases are the meaningful regression
	// coverage; the set is intentionally kept small because each full parametric
	// integration is comparatively expensive.
	cases := []string{
		"acot(a*x)/(c+d*x^2)^(3/2)", // the originally reported integrand
		"atan(a*x)/(c+d*x^2)^(3/2)", // sibling inverse-trig numerator, same path
	}

	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			// A panic in IntegrateString would fail the test (and the subtest) here.
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				// A controlled error is acceptable; a panic is not.
				return
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("empty result for %q", expr)
			}
			// Accept an honest non-elementary report, otherwise the returned primitive
			// must differentiate back to the integrand.
			if IsNoElementaryAnswerOutput(got) {
				return
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("engine returned an unverified primitive for %q: got=%q ver=%+v", expr, got, ver)
			}
		})
	}
}
