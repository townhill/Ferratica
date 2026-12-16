package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression (Ferratica-pxxv): ∫x⁴·exp(x/2+x·z)·sin(πz)⁴ dz (RUBI Hearn) declined
// non-elementary. The single-trig closed form exp(E)·cos(m·v) already worked for symbolic
// rates and π-multiple frequencies; tryIntegrateExpTrigProductLinearize adds the missing
// exact linearization of trig POWERS/products (product-to-sum with rational coefficients
// over a common frequency base) and applies the complete constant-coefficient
// exp(a*z)*{sin,cos}(b*z) formulas to each Fourier mode. Results are
// derivative-verified (symbolic, then numeric with parameters bound) before returning.
var expTrigProductLinearizeCases = []struct {
	integrand string
	params    []string
	wantSub   string // historical linearised spelling; documentation only, no longer asserted
}{
	{"x^4*exp(1/2*x+x*z)*sin(pi*z)^4", []string{"x"}, "cos(4*pi*z)"}, // RUBI audit (Hearn)
	{"exp(x*z)*sin(pi*z)^2", []string{"x"}, "cos(2*pi*z)"},
	{"exp(z)*sin(pi*z)^2", nil, "cos(2*pi*z)"},
	{"exp(a*z)*sin(pi*z)^2*cos(pi*z)", []string{"a"}, "sin(3*pi*z)"},
	{"exp(2*z)*cos(3*pi*z)^2", nil, "cos(6*pi*z)"},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range expTrigProductLinearizeCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("exp-trig-product-linearize", tc.integrand), func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "z", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary closed form for %q, got %q", tc.integrand, got)
			}
			// SEMANTIC verification, not a spelling. This case previously asserted that the
			// rendered answer contained a literal linearised component such as "cos(2*pi*z)".
			// That was a proxy for "the linearisation route fired" -- an implementation detail,
			// not an output contract: the repository has no consumer of that spelling and no
			// documented canonical-form rule, and this test's own contract (see the header) is
			// an elementary, derivative-verified result. When the integrator legitimately
			// reaches an equivalent Weierstrass tangent-half-angle form the substring check
			// fails on a CORRECT answer, and because it ran first it pre-empted the derivative
			// check below entirely. Coverage of the linearisation machinery itself lives in
			// TestExpTrigProductLinearizeHelperDirect, which calls the helper directly, so
			// dropping the spelling here does not let that route rot unnoticed.
			if strings.Contains(got, "%!") || strings.Contains(got, "<nil>") ||
				strings.Contains(got, "Σ_{") && strings.Contains(got, "%s") {
				t.Fatalf("closed form for %q carries an unresolved placeholder: %q", tc.integrand, got)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "z", tc.params) {
				t.Fatalf("closed form for %q = %q failed numeric derivative check", tc.integrand, got)
			}
		})
	}
}

func TestExpTrigProductLinearizeFamily(t *testing.T) {
	for _, tc := range expTrigProductLinearizeCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("exp-trig-product-linearize", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestExpTrigProductLinearizeHelperDirect(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"exp(z)*sin(pi*z)^2", nil},
		{"exp(x*z)*sin(pi*z)^2", []string{"x"}},
		{"exp(2*z)*cos(3*pi*z)^2", nil},
		{"exp(a*z)*sin(pi*z)^2*cos(pi*z)", []string{"a"}},
		{"x^4*exp(1/2*x+x*z)*sin(pi*z)^4", []string{"x"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", tc.integrand, errs)
			}
			got, ok := tryIntegrateExpTrigProductLinearize(parsed, "z")
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("the linearisation helper declined %q (ok=%v, out=%q); the product-to-sum "+
					"route has stopped working", tc.integrand, ok, got)
			}
			// The helper's whole purpose is to integrate each Fourier mode of the LINEARISED
			// product, so its own output is expected to carry linearised trig components. Asserting
			// that here is legitimate: this is the helper's contract, not the integrator's.
			if !strings.Contains(got, "cos(") && !strings.Contains(got, "sin(") {
				t.Errorf("helper output for %q carries no trigonometric component: %q", tc.integrand, got)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "z", tc.params) {
				t.Fatalf("helper output for %q failed numeric derivative verification: %q", tc.integrand, got)
			}
			t.Logf("%s => %s", tc.integrand, got)
		})
	}
}
