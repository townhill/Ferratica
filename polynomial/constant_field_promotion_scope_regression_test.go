package polynomial

import (
	"strings"
	"testing"
	"time"
)

// TestConstantFieldPromotionKeepsTrigQuotientsFast is the end-to-end regression for the
// reported stall on int(1/(cos(x)+sin(x))).
//
// Root cause: representing sqrt(d) of an exact rational in the algebraic CONSTANT field is
// required for Trager norms over an algebraic function extension (the coefficient field K in
// Ch. 5 formula (7) may contain algebraic numbers), but it was applied to every numeric
// radical. These integrands have no function extension, and the Weierstrass log part
// legitimately produces sqrt(2) from t^2-2t-1. Promoting it there put every subsequent
// CertifyZeroInField through a power-basis canonicalization whose denominator inversion is a
// multiplication-matrix Bareiss solve over Q(sqrt(2))(tan(x/2)) — which does not terminate in
// practice.
//
// Two independent invariants are pinned here: promotion must not fire without a
// variable-dependent radical, and the general reduction path must not canonicalize.
func TestConstantFieldPromotionKeepsTrigQuotientsFast(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		points []float64
		// Every case is now verified numerically. Two of them used to be exempt, because the
		// half-angle log they emitted was negative on part of the real line; that is
		// Ferratica-pi8b, now fixed by the rectified atanh primitive
		// (integrate_reciprocal_pure_sincos.go), so the exemption is gone.
		//
		// THE SAMPLE POINTS MATTER MORE THAN THE FLAG. The two cases that were believed
		// correct were sampled only at x = 0.3, 0.7, 1.1, 2.0 — every one of which happens to
		// lie on the MIDDLE branch, between the integrand's two poles, which is the one
		// stretch where the old form's log argument was positive. They were just as broken
		// outside it. Each case below therefore samples BOTH sides of a pole.
		verifyNumerically bool
	}{
		{
			// poles at x = -0.785 and 2.356; 2.8 and -1.5 are on the outer branches.
			name:              "reported-cos-plus-sin",
			expr:              "1/(cos(x)+sin(x))",
			points:            []float64{0.3, 0.7, 1.1, 2.0, 2.8, -1.5},
			verifyNumerically: true,
		},
		{
			// poles at x = -1.107 and 2.034; 2.5 and -2.0 are on the outer branches.
			name:              "scaled-sin-plus-cos",
			expr:              "1/(2*cos(x)+sin(x))",
			points:            []float64{0.3, 0.7, 1.1, 2.0, 2.5, -2.0},
			verifyNumerically: true,
		},
		{
			// poles at x = 0.785 and -2.356; 1.5 and 2.3 are on an outer branch. These are
			// the points the old half-angle form returned NaN at.
			name:              "cos-minus-sin",
			expr:              "1/(cos(x)-sin(x))",
			points:            []float64{-1.0, 0.3, 1.5, 2.3},
			verifyNumerically: true,
		},
		{
			// poles at x = -1.249 and 1.893; 2.5 and -2.0 are on the outer branches.
			name:              "sin-plus-three-cos",
			expr:              "1/(sin(x)+3*cos(x))",
			points:            []float64{0.3, 1.1, 2.5, -2.0},
			verifyNumerically: true,
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", 10*time.Second)
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want an elementary primitive", tc.expr, got)
			}
			if containsExposedInternalVar(got, "x") || strings.Contains(got, "∫") ||
				strings.Contains(got, "Integral") {
				t.Fatalf("primitive for %q is unresolved/internal: %q", tc.expr, got)
			}
			if !strings.Contains(got, "log") && !strings.Contains(got, "atanh") {
				t.Fatalf("primitive for %q should carry the Weierstrass log part: %q", tc.expr, got)
			}
			if tc.verifyNumerically && !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically: %q", tc.expr, got)
			}
		})
	}
}
