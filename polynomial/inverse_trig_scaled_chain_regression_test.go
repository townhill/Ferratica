package polynomial

import (
	"strings"
	"testing"
	"time"
)

var inverseTrigScaledChainCases = []struct {
	name string
	expr string
	want []string
}{
	{
		name: "reported cos squared radius three",
		expr: "sin(2*x)/sqrt(9-cos(x)^4)",
		want: []string{"arcsin(", "cos(x)^2/3"},
	},
	{
		name: "sin squared radius two",
		expr: "sin(2*x)/sqrt(4-sin(x)^4)",
		want: []string{"arcsin(", "sin(x)^2/2"},
	},
	{
		name: "polynomial inner radius two",
		expr: "(2*x+1)/sqrt(4-(x^2+x)^2)",
		want: []string{"arcsin(", "(x^2 + x)/2"},
	},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range inverseTrigScaledChainCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("inverse-trig-scaled-chain", tc.name), func(t *testing.T) {
			out, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			compact := strings.ReplaceAll(out, " ", "")
			for _, want := range tc.want {
				if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
					t.Fatalf("IntegrateString(%q) = %q, missing %q", tc.expr, out, want)
				}
			}
		})
	}
}

func TestInverseTrigScaledChainSin2CosSquared(t *testing.T) {
	for _, tc := range inverseTrigScaledChainCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("inverse-trig-scaled-chain", tc.name),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
