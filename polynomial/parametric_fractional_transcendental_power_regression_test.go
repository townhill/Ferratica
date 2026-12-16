package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica): ∫ scale·f'(x)·f(x)^r dx where f is a transcendental with a
// SYMBOLIC parameter and r is a non-integer rational — e.g. ∫(a²−4cos²x)^(3/4)·sin(2x) dx.
// The chain-rule handler builds the exact candidate scale/(r+1)·f^(r+1), but candidate
// verification hung: both tryIntegrateRationalPowerDerivative's own check and the structured
// pre-exact preExactCandidateVerify fell through to symbolic VerifyByDifferentiation, which
// builds the a-parameterized radical field and swells without bound in the nil-context dense
// conversion. Fix: verify these parametric fractional-transcendental-power candidates with the
// PARAMETER-AWARE numeric derivative check (the existing chebyshev numeric gate binds no free
// parameters), with a structurally bounded symbolic fallback for complex branches.
var parametricFractionalTranscendentalPowerCases = []struct {
	integrand string
	params    []string
	wantSub   string
}{
	{"(a^2-4*cos(x)^2)^(3/4)*sin(2*x)", []string{"a"}, "(a^2 - 4*cos(x)^2)^(7/4)"}, // reported hang
	{"(a^2-9*sin(x)^2)^(2/5)*sin(2*x)", []string{"a"}, "(a^2 - 9*sin(x)^2)^(7/5)"},
	{"(b+3*cos(x)^2)^(5/3)*sin(2*x)", []string{"b"}, ""},
	{"(1-x^2)^(3/4)*x", nil, "(1 - x^2)^(7/4)"}, // concrete control (no parameter)
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range parametricFractionalTranscendentalPowerCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("parametric-fractional-transcendental-power", tc.integrand), func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.integrand, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			if tc.wantSub != "" && !strings.Contains(got, tc.wantSub) {
				t.Fatalf("primitive for %q = %q missing expected component %q", tc.integrand, got, tc.wantSub)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "x", tc.params) {
				t.Fatalf("primitive for %q = %q failed numeric derivative check", tc.integrand, got)
			}
		})
	}
}

func TestParametricFractionalTranscendentalPower(t *testing.T) {
	for _, tc := range parametricFractionalTranscendentalPowerCases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("parametric-fractional-transcendental-power", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
