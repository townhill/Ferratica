package polynomial

import (
	"testing"
	"time"
)

// Regression for Ferratica-6d1q: deeply nested exponential towers written
// with the Euler-base power form e^(e^(...e^x...)) used to fall through the fast
// non-elementary tower classifier (which only recognised the exp(...) call form) into
// the hyperexponential AZ exact-core solver, which has no fast rejection for such
// towers and hung on runaway coefficient arithmetic. The classifier now treats e^(g)
// and exp(g) as the same exponential layer (Bronstein Def. 5.1.3), so both forms are
// recognised as non-elementary immediately.
// nestedExpTowerNonElementary is shared by the registration below and the test, so a row cannot
// drift between the two.
var nestedExpTowerNonElementary = []string{
	"e^(e^(e^(e^x)))",       // the reported hang (depth 4, power form)
	"e^(e^(e^x))",           // depth 3, power form
	"e^(e^x)",               // depth 2, power form
	"exp(exp(exp(exp(x))))", // call form, depth 4
	"exp(exp(x))",           // call form, depth 2
	"e^(e^(2*x+1))",         // affine innermost argument
	"3*e^(e^(e^x))",         // with a constant factor
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and the parent subtest becomes a single bounded call. The bound is a LAST-RESORT HANG
// BOUND, not a performance assertion.
func init() {
	for _, expr := range nestedExpTowerNonElementary {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("nested-exp-tower", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if !IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected non-elementary for %q, got %q", expr, got)
			}
		})
	}
}

func TestNestedExpTower_NoHangBothForms(t *testing.T) {
	for _, expr := range nestedExpTowerNonElementary {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("nested-exp-tower", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}

// TestNestedExpTower_DoesNotOverfire guards that the broadened layer matcher does not
// misclassify genuinely elementary exponential integrands as non-elementary.
func TestNestedExpTower_DoesNotOverfire(t *testing.T) {
	cases := []struct {
		integrand string
		variable  string
	}{
		{"e^(e^x)*e^x", "x"},   // ∫ = e^(e^x) (substitution u=e^x): elementary
		{"e^(e^x+x)", "x"},     // same integrand in combined Euler-power exponent form
		{"e^(x+e^x)", "x"},     // additive exponent order should not matter
		{"exp(exp(x)+x)", "x"}, // call-form control for the same chain rule
		{"e^x", "x"},           // simple exponential
		{"e^(2*x)", "x"},       // affine exponent
		{"exp(x)*x", "x"},      // exp times polynomial
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, tc.variable, NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("elementary integrand %q wrongly classified non-elementary", tc.integrand)
			}
			ver := VerifyByDifferentiation(tc.integrand, got, tc.variable)
			if ver == nil || !ver.Valid {
				t.Fatalf("primitive failed verification: %q -> %q ver=%+v", tc.integrand, got, ver)
			}
		})
	}
}
