package polynomial

import (
	"strings"
	"testing"
	"time"
)

var c837ElementaryFamilyCases = []struct {
	expr      string
	wantToken string
}{
	{"sqrt(1-x^2)*arcsin(x)", "arcsin(x)^2"},
	{"sinh(x)^5", "cosh(x)^5"},
	{"cosh(x)^5", "sinh(x)^5"},
	{"sinh(x)^2*cosh(x)^2*sinh(2*x)", "cosh(x)^6"},
	{"1/sinh(x)^3", "sinh(x)^2"},
	{"x/sqrt(sqrt(x)+1)", "sqrt(1 + sqrt(x))^7"},
	{"sqrt(x+sqrt(x+1))", "sqrt(x+sqrt(x+1))"},
	{"1/sqrt(x+sqrt(x+1))", "log(2*sqrt"},
	{"x/sqrt(x+sqrt(x+1))", "sqrt(x+sqrt(x+1))"},
	{"x/sqrt(x^2+sqrt(x^2+1))", "sqrt(x^2 + sqrt(x^2 + 1))"},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range c837ElementaryFamilyCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("round10-probe-c837", tc.expr), func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary result for %q, got %q", tc.expr, got)
			}
			if !strings.Contains(got, tc.wantToken) {
				t.Fatalf("expected %q to contain %q, got %q", tc.expr, tc.wantToken, got)
			}
			if ver := VerifyByDifferentiation(tc.expr, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %#v", tc.expr, got, ver)
			}
		})
	}
}

func TestIntegrateString_C837_ElementaryFamilies(t *testing.T) {
	for _, tc := range c837ElementaryFamilyCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("round10-probe-c837", tc.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestIntegrateString_C837_SqrtXArcsinRemainsNonElementary(t *testing.T) {
	got, err := IntegrateString("sqrt(x)*arcsin(x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	// The core declines (undecided); since RUBI batch 24 the arcsin by-parts routes return the certified
	// special-function answer (2/3) x^(3/2) arcsin(x) - (4/15) x^(5/2) 2F1(1/2, 5/4; 9/4; x^2), which is no
	// elementary claim either.
	if !noElementaryClaim("sqrt(x)*arcsin(x)", got) {
		t.Fatalf("expected no elementary antiderivative (a decline or a certified special-function answer), got %q", got)
	}
}
