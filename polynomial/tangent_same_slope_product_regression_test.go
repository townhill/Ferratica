package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for Ferratica-hsve.  Same-slope affine tangent arguments
// differ by a differential constant, so they belong to one tangent extension.
// Building two generators (plus tan of the phase constant) used to send the
// generic Risch path into an effective hang.
var sameSlopeTangentProductCases = []struct {
	name   string
	expr   string
	params []string
}{
	{name: "reported symbolic shift", expr: "tan(x)*tan(-a+x)", params: []string{"a"}},
	{name: "reversed factors", expr: "tan(-a+x)*tan(x)", params: []string{"a"}},
	{name: "general rational slope", expr: "tan(2*x+b)*tan(2*x+c)", params: []string{"b", "c"}},
	{name: "negative rational slope", expr: "tan(1-3*x)*tan(2-3*x)"},
	{name: "coincident phase", expr: "tan(3*x+b)*tan(3*x+b)", params: []string{"b"}},
	{name: "periodic phase", expr: "tan(x+pi)*tan(x)"},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
// The WHOLE subtest is registered, not just the integration: the direct-reducer check shares the
// case's identity, and only PASS/FAIL crosses the boundary anyway.
func init() {
	for _, tc := range sameSlopeTangentProductCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("same-slope-tangent-product", tc.name), func(t *testing.T) {
			parsed, parseErrs := parser.Parse(tc.expr)
			if len(parseErrs) != 0 || parsed == nil {
				t.Fatalf("parser.Parse(%q) failed: %v", tc.expr, parseErrs)
			}
			direct, ok := tryIntegrateSameSlopeTangentProduct(parsed, "x")
			if !ok {
				t.Fatalf("same-slope tangent reducer did not recognize %q", tc.expr)
			}
			if !numericVerifyDerivative(t, tc.expr, direct, "x") {
				t.Fatalf("direct reducer returned a wrong primitive for %q: %q", tc.expr, direct)
			}

			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.expr, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateStringWithParams(%q) = %q, want an elementary primitive", tc.expr, got)
			}
			if !numericVerifyDerivative(t, tc.expr, got, "x") {
				t.Fatalf("primitive does not differentiate back to %q: %q", tc.expr, got)
			}
		})
	}
}

func TestIntegrateSameSlopeTangentProduct_NoHangExactPrimitive(t *testing.T) {
	for _, tc := range sameSlopeTangentProductCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("same-slope-tangent-product", tc.name),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
