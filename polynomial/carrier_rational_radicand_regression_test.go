package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for Ferratica-d16i (and the 8o58 cases it also fixes).
//
// integrateSeparatedQuadraticCarrierTerms reached normalizeSqrtRationalRadicands only from
// INSIDE the `if combined, changed := combineCarrierSqrtQuotient(term); changed {` branch, so
// a term needing only the sqrt(N/D) → polynomial-radicand rewrite (and not the sqrt(A)/sqrt(B)
// combine) never got normalized. A rational radicand is exactly what the quadratic-field
// routes cannot model, so every one of them declined and the term fell through to the generic
// last-resort re-entry, which ground in the algebraic parameterization for >10 minutes.
//
// Mechanism, on the u=tan chart of the reported integrand: the carrier builds terms over
// sqrt(4 − 1/u²). Unnormalized it is non-elementary to this pipeline; normalized to
// sqrt(4u⁴ − u²) the very same term integrates immediately.
func TestCarrierRationalRadicandNormalization(t *testing.T) {
	// The mechanism itself: a rational radicand must be rewritten to a polynomial one, and
	// the rewritten form must be integrable while the raw form is what blocks the routes.
	t.Run("mechanism", func(t *testing.T) {
		raw, err := parseStandaloneExpr("(-2-4*u^2)/sqrt(4-1/u^2)")
		if err != nil || raw == nil {
			t.Fatalf("parse: %v", err)
		}
		normalized, changed := normalizeSqrtRationalRadicands(raw, "u")
		if !changed || normalized == nil {
			t.Fatal("normalizeSqrtRationalRadicands declined a rational radicand sqrt(4-1/u^2)")
		}
		got, intErr := IntegrateString(formatExpr(normalized), "u", NoOpTracer{})
		if intErr != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
			t.Fatalf("normalized form did not integrate: %s (err=%v got=%q)", formatExpr(normalized), intErr, got)
		}
		if !verifyAntiderivativeNumeric(formatExpr(normalized), got, "u", nil) {
			t.Fatalf("normalized-form primitive failed the numeric derivative check: %s", got)
		}
	})

	// End-to-end: each of these was a >10-minute hang or a wrong "Non-elementary" verdict
	// before the gating fix. They must now integrate promptly to a numerically verified
	// elementary primitive.
	//
	// Ferratica-23vv (final round, item 5b): the two 8o58 rows are pinned to "no refuted answer
	// ships" (noRefutedAnswerShips23vv) with follow-up bead hk1hu. Their answer came from the exact core
	// (exact-trig-carrier-algebraic-substitution) and is wrong on the real axis (the refuter, confirmed
	// at 256 bits, flags it at x = -6.3+0.1i); the acceptance gate and the final veto now withhold it, and
	// no correct elementary answer is available until hk1hu (the core's branch error on
	// sqrt(cos(x)^3*sin(x)), shared with 6iej7) is fixed. The same radical's other forms, in
	// TestTrigRadicalMultipleAngleFamily and TestFractionalTrigTangent_*, are pinned the same way.
	cases := []struct {
		name      string
		integrand string
		pending   string // non-empty: the follow-up bead; the pin is "no refuted answer ships"
	}{
		{"d16i-cotangent-radical-rational", "(-3+cos(2*x))/(cos(x)^4*sqrt(4-cot(x)^2))", ""},
		{"8o58-cos-variant", "(cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", "hk1hu"},
		{"8o58-sin-variant", "(sin(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", "hk1hu"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if tc.pending != "" {
				noRefutedAnswerShips23vv(t, tc.integrand, nil, numericCheck23vv(tc.integrand, nil))
				return
			}
			got := integrateWithin(t, tc.integrand, 60*time.Second)
			if isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary primitive, got %q", tc.integrand, got)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
				t.Fatalf("%s: primitive failed the numeric derivative check: %.200s", tc.integrand, got)
			}
		})
	}
}
