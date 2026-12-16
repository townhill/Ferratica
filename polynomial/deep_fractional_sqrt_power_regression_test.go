package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-9gvn, RUBI Hearn): ∫x/sqrt(1−x²)^(9/4) dx declined even
// though the equivalent ∫x·(1−x²)^(−9/8) dx integrates by the power-rule substitution in
// milliseconds — nothing normalized the nested power sqrt(A)^(p/q) to A^(p/(2q)).
// rewriteDeepFractionalSqrtPower performs that exact rewrite for q > 2 (half-integer
// results stay in sqrt form so the sqrt-shaped handlers keep their routings).
var deepFractionalSqrtPowerCases = []struct {
	integrand string
	want      string
}{
	{"x/sqrt(1-x^2)^(9/4)", "(1 - x^2)^(-1/8)"},  // RUBI audit (Hearn): 4/(1-x^2)^(1/8)
	{"x*sqrt(1-x^2)^(3/4)", "(1 - x^2)^(11/8)"},  // positive nested power
	{"x^2*sqrt(1-x^3)^(4/5)", "(1 - x^3)^(7/5)"}, // cubic radicand, fifth roots
	{"x/sqrt(2+x^2)^(7/3)", "(2 + x^2)^(-1/6)"},  // plus-sign radicand
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range deepFractionalSqrtPowerCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("deep-fractional-sqrt-power", tc.integrand), func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected a power-rule primitive for %q, got %q", tc.integrand, got)
			}
			if !strings.Contains(got, tc.want) {
				t.Fatalf("primitive for %q = %q missing expected power %q", tc.integrand, got, tc.want)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
				t.Fatalf("primitive for %q = %q failed numeric derivative check", tc.integrand, got)
			}
		})
	}
}

func TestDeepFractionalSqrtPowerFamily(t *testing.T) {
	for _, tc := range deepFractionalSqrtPowerCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("deep-fractional-sqrt-power", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
