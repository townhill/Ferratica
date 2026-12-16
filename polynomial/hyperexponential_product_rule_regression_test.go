package polynomial

import (
	"strings"
	"testing"
	"time"
)

var hyperexponentialProductRuleCases = []struct {
	name      string
	expr      string
	wantToken string
}{
	{
		name:      "ReportedLogDenominatorArgument",
		expr:      "exp(x+1/log(x))*(-1+(1+x)*log(x)^2)/log(x)^2",
		wantToken: "exp(1/log(x))",
	},
	{
		name:      "PolynomialMultiplierVariation",
		expr:      "exp(x+1/log(x))*(2*x+x^2-x/log(x)^2)",
		wantToken: "exp(1/log(x))*exp(x)",
	},
	{
		name:      "LogMultiplierVariation",
		expr:      "exp(x^2)*(1/x+2*x*log(x))",
		wantToken: "log(x)*exp(x^2)",
	},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range hyperexponentialProductRuleCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("hyperexponential-product-rule", tc.name), func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary hyperexponential product-rule primitive", tc.expr, got)
			}
			compactGot := strings.ReplaceAll(got, " ", "")
			compactWant := strings.ReplaceAll(tc.wantToken, " ", "")
			if !strings.Contains(compactGot, compactWant) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, got, tc.wantToken)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", tc.expr, got, ver)
			}
		})
	}
}

func TestHyperexponentialProductRuleRDEPreExact(t *testing.T) {
	for _, tc := range hyperexponentialProductRuleCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("hyperexponential-product-rule", tc.name),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
