package polynomial

// Regression tests for Ferratica-3ch1w: the plain imaginary-unit conjugate split called
// inverseTrigSubstitutionCheck, ignored its verdict, and replaced a missing or uncertified record by
// "both-sign complex numeric Match", so an answer whose check FAILED (a rendered mismatch, or a
// special-function answer the complex-AD certificate does not certify) shipped with Verified=true.
// Every mode of the split now declines unless the check accepts the answer against the original
// integrand.

import (
	"os"
	"testing"
)

// conjugateSplitFixedAnswerMode is mode with its answer function replaced by a constant, so the route's
// acceptance step can be fed a genuine answer and tampered copies of it.
func conjugateSplitFixedAnswerMode(mode conjugateSplitMode, answer, line string) conjugateSplitMode {
	fixed := mode
	fixed.answer = func(string, string, []string, *IntegrateOptions) (string, string, bool) { return answer, line, true }
	return fixed
}

// TestConjugateSplitDeclinesAnswerThatFailsItsCheck: for members of the families the split answers
// (a + i*a*sinh(u) with either sign of i, an answer in Chi/Shi, a + i*a*tan(u), and the RUBI 5.3.4
// theta-image of the unit-modulus mode), the genuine answer is accepted with a certifying record, and
// copies tampered three ways are declined: scaled by 11/10 and shifted by x (rendered mismatch), and
// shifted by erf(x) (a special-function answer complex AD does not certify).
func TestConjugateSplitDeclinesAnswerThatFailsItsCheck(t *testing.T) {
	cases := []struct {
		name, integrand, variable string
		mode                      conjugateSplitMode
		slow                      bool
	}{
		{"plain, x*sinh", "x*sinh(x)/(1+i*sinh(x))", "x", conjugateSplitPlainMode, false},
		{"plain, minus i", "(x+2)*cosh(x)^3/(2-2*i*sinh(x))", "x", conjugateSplitPlainMode, false},
		{"plain, Chi/Shi answer", "cosh(2*x)^2/((1+x)*(3-3*i*sinh(2*x)))", "x", conjugateSplitPlainMode, false},
		{"plain, tangent", "x/(1+i*tan(x))", "x", conjugateSplitPlainMode, false},
		{"unit modulus, 5.3.4 theta-image", "(c^3*(a + b*t))/((sin(t)^4/cos(t)^4*i + sin(t)^3/cos(t)^3)*d)*(1/cos(t)^2)/c",
			"t", conjugateSplitUnitModulusMode, false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if tc.slow && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("slow row; set BL_SLOW_TESTS=1")
			}
			params := extractSymbolicParams(mustParseOrNil(tc.integrand), tc.variable)
			answer, line, ok := tc.mode.answer(tc.integrand, tc.variable, params, nil)
			if !ok {
				t.Fatalf("%s: the split declined %s", tc.mode.method, tc.integrand)
			}
			genuine, ok := conjugateSplitFallbackOutcome(tc.integrand, tc.variable, nil, nil, nil,
				conjugateSplitFixedAnswerMode(tc.mode, answer, line))
			if !ok || genuine == nil || genuine.Certificate == nil {
				t.Fatalf("genuine answer declined: %s", answer)
			}
			if !genuine.Certificate.Verified || !genuine.Certificate.Verification.Certifies() {
				t.Fatalf("genuine answer accepted without a certifying record: %+v", genuine.Certificate.Verification)
			}
			v := tc.variable
			for _, bad := range []string{"(" + answer + ")*11/10", "(" + answer + ")+" + v, "(" + answer + ")+erf(" + v + ")"} {
				if out, accepted := conjugateSplitFallbackOutcome(tc.integrand, v, nil, nil, nil,
					conjugateSplitFixedAnswerMode(tc.mode, bad, line)); accepted {
					verified := out != nil && out.Certificate != nil && out.Certificate.Verified
					t.Errorf("tampered answer accepted (Verified=%v): %s", verified, bad)
				}
			}
		})
	}
}
