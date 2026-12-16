package polynomial

import "testing"

// Regression for Ferratica-o0go: rubiVerificationSkipReason classified every answer
// containing sqrt( and ANY inverse-trig term as a "radical over a trig carrier" because the trig
// markers "sin(", "cos(", "tan(", "cot(" are substrings of "arcsin(", "arccos(", "atan(",
// "acot(" ... The skip is meant only for genuine circular-trig calls under a radical
// (atan(sqrt(cos(x))), sqrt(sin(x))*...), whose symbolic re-verification blows up.

// o0goIntegrand/o0goAnswer is the reproduction: a CORRECT antiderivative (verified by complex AD
// at 8 off-axis points to 2e-15 and by VerifyByDifferentiation) that was skipped and so printed
// DIFFER in the RUBI harness.
const (
	o0goIntegrand = "sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x)"
	o0goAnswer    = "1/3*sqrt(1 - 2*x)*sqrt(3 + 5*x) + 37/18*1/sqrt(10)*arcsin((20*x + 1)/sqrt(121)) + (-7)/27*1/sqrt(7/9)*atan((37/3*(x - (-2)/3) + (-14)/9)/(2*sqrt(7/9)*sqrt(1 - 2*x)*sqrt(3 + 5*x)))"
	// Differs from o0goAnswer by an additive constant, so equality must come from
	// verification rather than from display matching.
	o0goExpected = "2/9*arctan(sqrt(1-2*x)/(sqrt(7)*sqrt(3+5*x)))*sqrt(7)+37/9*arcsin(sqrt(2/11)*sqrt(3+5*x))/sqrt(10)+1/3*sqrt(1-2*x)*sqrt(3+5*x)"
	// o0goAnswer with 37/18 replaced by 37/17: a wrong antiderivative.
	o0goWrongAnswer = "1/3*sqrt(1 - 2*x)*sqrt(3 + 5*x) + 37/17*1/sqrt(10)*arcsin((20*x + 1)/sqrt(121)) + (-7)/27*1/sqrt(7/9)*atan((37/3*(x - (-2)/3) + (-14)/9)/(2*sqrt(7/9)*sqrt(1 - 2*x)*sqrt(3 + 5*x)))"
)

const (
	rubiInverseTrigRadicalReason   = "inverse-function radical/trig display form"
	rubiInverseHyperMultiRadReason = "inverse-hyperbolic multi-radical display form"
)

func TestRubiVerificationSkipReason_InverseTrigIsNotATrigCarrier(t *testing.T) {
	cases := []struct {
		name   string
		result string
		want   string
	}{
		// Inverse-trig names contain the circular-trig names as substrings; none of these has a
		// genuine sin/cos/tan/sec/csc/cot call, so none may be skipped.
		{"reproduction", o0goAnswer, ""},
		{"arcsin-times-radical", "arcsin(x)*sqrt(1-x^2)", ""},
		{"atan-of-radical", "atan(sqrt(x))/sqrt(x+1)", ""},
		{"acos-plus-radical", "acos(x)+sqrt(x)", ""},
		{"arccos-radical", "arccos(x)*sqrt(1-x)", ""},
		{"acot-radical", "acot(sqrt(x))*sqrt(x)", ""},
		{"arccot-radical", "arccot(x)+sqrt(x^2+1)", ""},
		{"arctan-radical", "arctan(x)/sqrt(1+x^2)", ""},
		{"no-radical-inverse-trig", "atan(x)*x", ""},
		// Genuine circular-trig calls under a radical with an inverse function: still skipped.
		{"atan-of-sqrt-cos", "atan(sqrt(cos(x)))", rubiInverseTrigRadicalReason},
		{"sqrt-sin-times-arcsin", "sqrt(sin(x))*arcsin(x)", rubiInverseTrigRadicalReason},
		{"asin-sqrt-tan", "asin(x)*sqrt(tan(x))", rubiInverseTrigRadicalReason},
		{"acos-sqrt-sec", "acos(x)+sqrt(sec(x))", rubiInverseTrigRadicalReason},
		{"arccot-sqrt-csc", "arccot(x)+sqrt(csc(x))", rubiInverseTrigRadicalReason},
		{"atan-sqrt-cot", "atan(x)+sqrt(cot(x))", rubiInverseTrigRadicalReason},
		{"callee-case-insensitive", "ATAN(x)+sqrt(Sin(x))", rubiInverseTrigRadicalReason},
		// The Charlwood primitive that introduced the rule (inverse hyperbolic + sqrt + sin/cos).
		{"charlwood", "1/2*atanh(1/2*cos(x)*(1+sin(x)^2)*sqrt(3)/sqrt(1-sin(x)^6))/sqrt(3)", rubiInverseTrigRadicalReason},
		// Hyperbolic trig names were never matched ("sinh(" does not contain "sin("), so the
		// circular-only reading of the original rule is preserved.
		{"hyperbolic-not-circular", "atan(x)+sqrt(sinh(x))", ""},
		// The inverse-hyperbolic multi-radical rule is unchanged.
		{"atanh-two-radicals", "atanh(sqrt(x))*sqrt(x+1)", rubiInverseHyperMultiRadReason},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := rubiVerificationSkipReason(tc.result); got != tc.want {
				t.Errorf("rubiVerificationSkipReason(%q) = %q, want %q", tc.result, got, tc.want)
			}
		})
	}
}

// The unparsable-input fallback must be word-bounded, never the bare substring.
func TestRubiContainsTrigRadicalTower_ExactCallNames(t *testing.T) {
	cases := []struct {
		s    string
		want bool
	}{
		{"sqrt(sin(x))", true},
		{"sqrt(x)*cos(x)", true},
		{"sqrt(x)*tan(x)+sec(x)+csc(x)+cot(x)", true},
		{"sqrt(x)*Sin(x)", true},
		{"arcsin(x)*sqrt(x)", false},
		{"atan(x)*sqrt(x)", false},
		{"acos(x)*sqrt(x)", false},
		{"arccos(x)*sqrt(x)", false},
		{"acot(x)*sqrt(x)", false},
		{"arctan(x)*sqrt(x)", false},
		{"arccot(x)*sqrt(x)", false},
		{"asec(x)*sqrt(x)", false},
		{"acsc(x)*sqrt(x)", false},
		{"sinh(x)*sqrt(x)", false},
		{"cos(x)", false}, // no radical
		// Unparsable input exercises the regexp fallback.
		{"sqrt(sin(x)) + ", true},
		{"arcsin(x)*sqrt(x) + ", false},
		{"atan(x)*sqrt(x) )(", false},
		{"sqrt(x)*cos(x) )(", true},
	}
	for _, tc := range cases {
		if got := rubiContainsTrigRadicalTower(tc.s); got != tc.want {
			t.Errorf("rubiContainsTrigRadicalTower(%q) = %v, want %v", tc.s, got, tc.want)
		}
	}
}

// The verdict must come from verification: the correct answer is accepted although it differs
// from the reference by a constant, and a wrong answer is rejected (not skipped into agreement).
func TestRubiResultEquivalent_InverseTrigRadicalAnswerIsVerified(t *testing.T) {
	if !RubiResultEquivalent(o0goIntegrand, "x", o0goAnswer, o0goExpected) {
		t.Errorf("RubiResultEquivalent rejected the correct antiderivative of %s:\n  result   = %s\n  expected = %s",
			o0goIntegrand, o0goAnswer, o0goExpected)
	}
	if RubiResultEquivalent(o0goIntegrand, "x", o0goWrongAnswer, o0goExpected) {
		t.Errorf("RubiResultEquivalent accepted a WRONG antiderivative of %s:\n  result = %s", o0goIntegrand, o0goWrongAnswer)
	}
}
