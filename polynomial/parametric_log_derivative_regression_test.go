package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-o7p7): sin(2x)/(a^2 +/- b^2*sin(x)^2) and its cos^2 twin
// are quotients whose numerator is an exact constant multiple of the denominator's
// derivative -- D = a^2 +/- b^2*sin(x)^2 has D' = +/-b^2*sin(2x) (D = a^2 +/- b^2*cos(x)^2
// has D' = -/+b^2*sin(2x)) -- so kappa = N/D' is exactly x-free and the elementary
// logarithmic-derivative rule gives the closed form kappa*log(D) directly, without going
// through the heavier Weierstrass/algebraic tower search.
// tryIntegrateParametricLogDerivative detects this exactly (kappa computed by exact
// simplification, never approximated) and gates the emission on
// verifyAntiderivativeNumeric before returning.
var parametricLogDerivativeCases = []struct {
	integrand string
	params    []string
}{
	{"sin(2*x)/(a^2+b^2*sin(x)^2)", []string{"a", "b"}},
	{"sin(2*x)/(a^2-b^2*sin(x)^2)", []string{"a", "b"}},
	{"sin(2*x)/(a^2+b^2*cos(x)^2)", []string{"a", "b"}},
	{"sin(2*x)/(a^2-b^2*cos(x)^2)", []string{"a", "b"}},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range parametricLogDerivativeCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("parametric-log-derivative", tc.integrand), func(t *testing.T) {
			r, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) returned error: %v", tc.integrand, err)
			}
			if strings.TrimSpace(r) == "" {
				t.Fatalf("IntegrateStringWithParams(%q) returned empty result", tc.integrand)
			}
			if IsNoElementaryAnswerOutput(r) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, r)
			}
			if !strings.Contains(r, "log(") {
				t.Fatalf("expected a logarithmic primitive for %q, got %q", tc.integrand, r)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, r, "x", tc.params) {
				t.Fatalf("numeric verification failed for %q -> %q", tc.integrand, r)
			}
		})
	}
}

func TestParametricLogDerivative(t *testing.T) {
	for _, tc := range parametricLogDerivativeCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("parametric-log-derivative", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
