package polynomial

// Regression for Ferratica-eln7: VerifyByDifferentiation produced FALSE NEGATIVES
// on mathematically correct primitives whose form its symbolic field reduction cannot
// reconcile — a rationally scaled arcsin, log(abs(...)), and arccos of a sqrt-rational.
// Callers treat !Valid as a rejection, so correct answers were being discarded. A numeric
// finite-difference oracle now rescues these, under a strict soundness contract: it may
// only CONFIRM or REFUTE, never upgrade an inconclusive sample to "verified".

import (
	"strings"
	"testing"
)

// TestVerifyNumericRescue_FalseNegatives pins the correct primitives that the symbolic
// reduction rejects and the numeric oracle confirms.
func TestVerifyNumericRescue_FalseNegatives(t *testing.T) {
	cases := []struct{ integrand, integral, note string }{
		{"1/sqrt(2-x^2)", "arcsin(x/sqrt(2))", "baseline: symbolically verifiable"},
		{"1/sqrt(2-x^2)", "arcsin(2*x/sqrt(8))", "same value, rational scale defeats the reduction"},
		{"1/sqrt(4-x^2)", "arcsin(x/2)", "correct arcsin the reduction rejected"},
		{"1/x", "log(abs(x))", "abs was an unsupported function"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand+" = "+tc.integral, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if ver == nil || !ver.Valid {
				det := "<nil>"
				if ver != nil {
					det = ver.Details
				}
				t.Fatalf("correct primitive rejected (%s): ∫%s = %s -> %s", tc.note, tc.integrand, tc.integral, det)
			}
		})
	}
}

// TestVerifyNumericRescue_StillRejectsWrong is the soundness half: the rescue must never
// turn a WRONG answer into a verified one. Each of these is a decisive smooth mismatch, so
// the numeric oracle refutes rather than abstains.
func TestVerifyNumericRescue_StillRejectsWrong(t *testing.T) {
	cases := []struct{ integrand, integral string }{
		{"1/sqrt(4-x^2)", "arcsin(x/3)"},   // wrong scale
		{"1/sqrt(4-x^2)", "2*arcsin(x/2)"}, // wrong constant multiple
		{"1/x", "log(abs(x))+x"},           // extra term
		{"x", "x^2"},                       // missing 1/2
		{"sin(x)", "cos(x)"},               // sign error
		{"1/(1+x^2)", "arctan(2*x)"},       // wrong inner scale
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand+" = "+tc.integral, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if ver != nil && ver.Valid {
				t.Fatalf("WRONG primitive accepted: ∫%s = %s -> %s", tc.integrand, tc.integral, ver.Details)
			}
		})
	}
}

// TestVerifyNumericRescue_AbstainKeepsSymbolicVerdict pins the conservative half of the
// contract: when the numeric oracle cannot evaluate the form (Ei is outside the numeric
// evaluator), the original symbolic verdict stands rather than being upgraded, and the
// abstaining oracle does not author the verdict.
func TestVerifyNumericRescue_AbstainKeepsSymbolicVerdict(t *testing.T) {
	ver := VerifyByDifferentiation("1/x", "Ei(x)", "x")
	if ver == nil {
		t.Fatal("nil verification result")
	}
	if ver.Valid {
		t.Fatalf("unevaluable-form verdict was upgraded to valid: %s", ver.Details)
	}
	if strings.Contains(ver.Details, "numeric finite difference") {
		t.Fatalf("abstaining oracle must not author the verdict, got: %s", ver.Details)
	}
}
