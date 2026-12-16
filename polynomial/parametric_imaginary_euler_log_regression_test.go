package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-s8ki, follow-up to awce): the symbolic Euler route emitted
// K·log(M²) terms whose coefficient K = c/√(neg) is pure imaginary under the repo's
// positive-parameter convention (e.g. √(−2k) for the RUBI/Hearn family), leaving a
// complex-spelled primitive where RUBI expects the real arctan.
// canonicalizeParametricImaginaryEulerLog splits M = A + √(neg)·B by exact structural
// arithmetic in R[J]/(J²−neg), requires the Euler norm |M|² = A²−neg·B² to be free of the
// integration variable (so the dropped imaginary log part is a constant), and rewrites the
// term to (2c/s)·arctan(s·B/A) with s = √(−neg); adoption is gated by the route's own
// verification. Structural mismatches keep the verified splitting-field form.
var parametricImaginaryEulerLogCases = []struct {
	integrand string
	variable  string
	params    []string
	// wantReal: the primitive must be arctan-form with no manifestly negative radicand
	wantReal bool
}{
	{"r/sqrt(-alpha^2+2*e*r^2-2*k*r^4)", "r", []string{"alpha", "k"}, true},      // RUBI Hearn (Euler-e coefficient)
	{"r/sqrt(-alpha^2+2*b*r^2-2*k*r^4)", "r", []string{"alpha", "b", "k"}, true}, // symbolic twin
	{"x/sqrt(a+b*x^2+c*x^4)", "x", []string{"a", "b", "c"}, false},               // real sqrt(c): untouched control
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range parametricImaginaryEulerLogCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("parametric-imaginary-euler-log", tc.integrand), func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, tc.variable, tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.integrand, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			hasImaginary := strings.Contains(got, "sqrt((-") || strings.Contains(got, "sqrt(-2*") ||
				strings.Contains(got, "sqrt(-(2")
			if tc.wantReal {
				if hasImaginary || !strings.Contains(got, "arctan") {
					t.Fatalf("expected a real arctan primitive for %q, got %q", tc.integrand, got)
				}
			} else if strings.Contains(got, "arctan") && !strings.Contains(got, "log") {
				t.Fatalf("real-radical control %q unexpectedly rewritten: %q", tc.integrand, got)
			}
		})
	}
}

func TestParametricImaginaryEulerLogCanonicalization(t *testing.T) {
	for _, tc := range parametricImaginaryEulerLogCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("parametric-imaginary-euler-log", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
