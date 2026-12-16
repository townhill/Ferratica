package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-r6oj): the classical Si/Ci family — trig powers of a
// rational multiple of x over a monomial power — returned bare non-elementary verdicts
// even though the n=1 emitters (Si(x) for sin(x)/x, Ci(x) for cos(x)/x) exist.
// tryIntegrateTrigOverPowerSiCi linearizes the trig product exactly (product-to-sum with
// rational coefficients) and applies the exact IBP recursion down to Si/Ci; each result
// must pass the symbolic derivative verification (the differentiator knows
// d/dx Si(u) = sin(u)·u'/u exactly). RUBI-audit cases: sin(x)/x^2 (Hearn:
// Ci(x)−sin(x)/x) and sin(x)^2/x (Hearn: −1/2·Ci(2x)+1/2·log(x)).
var trigOverPowerSiCiCases = []struct {
	integrand string
	wantSub   []string // substrings the emitted primitive must contain
}{
	{"sin(x)/x^2", []string{"Ci(x)", "sin(x)"}},           // RUBI audit (Hearn)
	{"sin(x)^2/x", []string{"Ci(2*x)", "log(x)"}},         // RUBI audit (Hearn)
	{"cos(x)/x^3", []string{"Ci(x)", "sin(x)", "cos(x)"}}, // family: deeper recursion
	{"sin(2*x)/x^2", []string{"Ci(2*x)", "sin(2*x)"}},     // family: scaled frequency
	{"sin(x)*cos(x)/x", []string{"Si(2*x)"}},              // family: product linearization
	{"cos(x)^2/x^2", []string{"Si(2*x)", "cos(2*x)"}},     // family: even power over x^2
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range trigOverPowerSiCiCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("trig-over-power-sici", tc.integrand), func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected a Si/Ci primitive for %q, got %q", tc.integrand, got)
			}
			for _, sub := range tc.wantSub {
				if !strings.Contains(got, sub) {
					t.Fatalf("primitive for %q = %q missing expected component %q", tc.integrand, got, sub)
				}
			}
			// The handler verifies by differentiation before returning; re-verify here
			// so the regression also guards the verifier contract.
			if ver := VerifyByDifferentiation(tc.integrand, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("primitive for %q = %q failed derivative verification", tc.integrand, got)
			}
		})
	}
}

func TestTrigOverPowerSiCiFamily(t *testing.T) {
	for _, tc := range trigOverPowerSiCiCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("trig-over-power-sici", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
