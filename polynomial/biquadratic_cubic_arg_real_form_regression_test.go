package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-awce): quartic residues z⁴+Bz²+C with two conjugate pairs
// were only folded into real arctan/log forms when the Rothstein–Trager log argument had
// z-degree ≤ 2. The natural argument for a quartic residue is CUBIC in z (deg v < deg P),
// so e.g. ∫sqrt(2+2t+t²)/(1+t²) dt (residue 256z⁴+32z²+5, argument cubic) fell through to
// the complex splitting-field expansion with nested sqrt(-1/16) constants — and the
// downstream tan-level flagship ∫sqrt(2+2tan x+tan²x) dx either displayed those complex
// radicals or hung in the symbolic verifier on the enlarged tower.
//
// Fixes: (1) tryFormatBiquadraticResidueRealForm accepts cubic arguments via the exact
// root powers z³ = −p(B+√C) + i·q(√C−B) at z=p+iq, keeping the degree-≤2 construction
// byte-identical; the CAS re-simplification pass is skipped on the cubic branch (it
// rewrote tidy nested constants into sqrt(1280)-style junk and burned >1min).
// (2) resultHasFractionalTranscendentalPower also recognizes sqrt/cbrt CALLS over
// transcendental bases, so the real conjugate-pair primitive verifies numerically instead
// of entering the symbolic transcendental+radical tower.
var biquadraticCubicArgCases = []struct {
	integrand string
	variable  string
}{
	{"sqrt(2+2*t+t^2)/(1+t^2)", "t"},   // inner Euler image: quartic residue, cubic argument
	{"sqrt(2+2*tan(x)+tan(x)^2)", "x"}, // RUBI Charlwood #7 flagship (tangent level)
	{"sqrt(5+2*t+t^2)/(1+t^2)", "t"},   // family: different completed square
}

// Ferratica-2hdo: process isolation replaces an unjoined goroutine raced against
// time.After. IntegrateString cannot be interrupted mid-operation, so a timed-out worker used
// to keep running beside every later subtest.
func init() {
	for _, tc := range biquadraticCubicArgCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("biquadratic-cubic-arg", tc.integrand), func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, tc.variable)
			if err != nil {
				got = "ERR:" + err.Error()
			}
			if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" ||
				IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			if strings.Contains(got, "sqrt(-") {
				t.Fatalf("primitive for %q still carries complex splitting-field radicals: %.200s", tc.integrand, got)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, tc.variable, nil) {
				t.Fatalf("real conjugate-pair primitive for %q failed the numeric derivative check", tc.integrand)
			}
		})
	}
}

func TestBiquadraticCubicArgRealForm(t *testing.T) {
	for _, tc := range biquadraticCubicArgCases {
		t.Run(tc.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("biquadratic-cubic-arg", tc.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
