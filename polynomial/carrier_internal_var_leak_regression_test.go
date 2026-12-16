package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for Ferratica-f4yx: a SILENT WRONG ANSWER.
//
// integrateSeparatedQuadraticCarrierTerms integrates each additive carrier term through a
// chain of eight routes and assembled whatever the first successful one returned. None of them
// checked whether the returned primitive still mentioned an INTERNAL tower generator (y1, t2,
// ...). Those symbols exist only inside the field builder, so a primitive carrying one cannot
// be evaluated, differentiated or verified by any caller.
//
// On ∫-cos(3x)·√(4cos²x−1)/(4cos²x) dx one term's primitive came back as
//
//	sqrt(9/4)*(((-1/2)*sin(x))/sqrt(3/4)*y1 + (-1/2)*arcsin(sin(x)/sqrt(3/4)))
//
// The leak was assembled into the final sum, and the carrier route then self-certified the
// result (Verified: true, not skipped) because its certificate attests only that the carrier
// SUBSTITUTION is exact — never that the assembled primitive differentiates back. So
// IntegrateString returned a wrong answer that its own verification accepted, which the RUBI
// suite only caught with an external numeric check.
//
// The fix treats a leaking primitive as a route failure so the next route (ultimately the
// self-verifying re-entry) gets its turn.
func TestCarrierPrimitiveNeverLeaksInternalVariable(t *testing.T) {
	cases := []struct{ name, integrand string }{
		{"reported-timofeev", "cos(3*x)/(-sqrt(-1+8*cos(x)^2)+sqrt(3*cos(x)^2-sin(x)^2))"},
		{"conjugate-term", "(-cos(3*x)*sqrt(4*cos(x)^2-1))/(4*cos(x)^2)"},
		{"conjugate-term-other-radical", "(-cos(3*x)*sqrt(8*cos(x)^2-1))/(4*cos(x)^2)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateWithin(t, tc.integrand, 90*time.Second)
			if strings.TrimSpace(got) == "" {
				t.Fatalf("%s: empty result", tc.integrand)
			}
			// The defect: an internal generator leaking into user-visible output.
			if containsExposedInternalVar(got, "x") {
				t.Fatalf("%s: primitive leaks an internal tower variable: %s", tc.integrand, got)
			}
			// The consequence: such an answer is not a real antiderivative. Anything the
			// pipeline reports as elementary here must differentiate back.
			if !isNonElementaryOutputString(got) && !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
				t.Fatalf("%s: returned primitive failed the numeric derivative check: %.220s", tc.integrand, got)
			}
		})
	}
}
