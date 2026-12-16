package polynomial

import "testing"

const rubiTanhCubeRootAnswer = "(-1/16)*log(cbrt(tanh(8*x)) - 1) + (-1/16)*log(1 + cbrt(tanh(8*x))) + (1/32)*log(3*cbrt(tanh(8*x))^2 + 3*cbrt(tanh(8*x)) + 3) + (1/16)*sqrt(3)*arctan(((2/3)*cbrt(tanh(8*x)) + 1/3)*sqrt(3)) + (1/32)*log((3/256)*cbrt(tanh(8*x))^2 + (-3/256)*cbrt(tanh(8*x)) + 3/256) + (-1/16)*sqrt(3)*arctan(((2/3)*cbrt(tanh(8*x)) - (1/3))*sqrt(3))"

const rubiRecipQuadraticRadicalAnswer = "(1/2)*((-1)/(2*c*a + 2*b)*sqrt(c^2*a + c*b)*log((d*x^2 + c)*sqrt(a + b/(c + d*x^2)) + ((2*d*c*a + d*b)*x^2 + 2*c^2*a + 2*c*b)/(2*c^2*a + 2*c*b)*sqrt(c^2*a + c*b)) - (-1)/(2*c*a + 2*b)*sqrt(c^2*a + c*b)*log((d*x^2 + c)*sqrt(a + b/(c + d*x^2)) - ((2*d*c*a + d*b)*x^2 + 2*c^2*a + 2*c*b)/(2*c^2*a + 2*c*b)*sqrt(c^2*a + c*b)) + 1/sqrt(a)*log(2*d*a*x^2 + 2*c*a + b + 2*(d*x^2 + c)*sqrt(a + b/(c + d*x^2))*sqrt(a)))"

// A float64 real-sample Fail that the 256-bit derivative on the real line contradicts is not a
// refutation (rubiRealFailOverruled). RUBI 6.3 line 20 and 1.3 line 346 read DIFFER on correct answers
// for this reason alone. The premise of each row is asserted: the float64 check really reports Fail.
func TestRubiRealFailOverruledByHighPrecision(t *testing.T) {
	cases := []struct {
		name, integrand, answer string
		params                  []string
	}{
		{"tanh cube root", "tanh(8*x)^(1/3)", rubiTanhCubeRootAnswer, nil},
		{"reciprocal quadratic radical", "1/(x*sqrt(a+b/(c+d*x^2)))", rubiRecipQuadraticRadicalAnswer, []string{"a", "b", "c", "d"}},
	}
	for _, c := range cases {
		if got := verifyAntiderivativeNumericVerdict(c.integrand, c.answer, "x", c.params); got != numericDerivativeFail {
			t.Errorf("%s: float64 real check = %v, want Fail (the premise of this test)", c.name, got)
		}
		if !rubiRealFailOverruled(c.integrand, c.answer, "x", c.params) {
			t.Errorf("%s: the 256-bit real-axis sweep did not overrule the float64 Fail", c.name)
		}
		if !RubiResultEquivalent(c.integrand, "x", c.answer, "\x00no-string-match") {
			t.Errorf("%s: RubiResultEquivalent = false, want true", c.name)
		}
	}
}

// A wrong answer stays wrong: scaled, shifted by a term with a nonzero derivative, and wrong on a real
// subinterval only (the sign-carrier error sqrt(x^2) - x, zero for x > 0), which a complex sweep alone
// can miss.
func TestRubiRealFailNotOverruledForWrongAnswers(t *testing.T) {
	tampered := []struct{ integrand, answer string }{
		{"tanh(8*x)^(1/3)", "(" + rubiTanhCubeRootAnswer + ")*101/100"},
		{"tanh(8*x)^(1/3)", rubiTanhCubeRootAnswer + " + x/1000"},
		{"tanh(8*x)^(1/3)", rubiTanhCubeRootAnswer + " + sqrt(x^2)/1000 - x/1000"},
		{"1/(x*sqrt(a+b/(c+d*x^2)))", "(" + rubiRecipQuadraticRadicalAnswer + ")*101/100"},
		{"1/(x*sqrt(a+b/(c+d*x^2)))", rubiRecipQuadraticRadicalAnswer + " + sqrt(x^2)/1000 - x/1000"},
	}
	for _, c := range tampered {
		params := []string(nil)
		if c.integrand != "tanh(8*x)^(1/3)" {
			params = []string{"a", "b", "c", "d"}
		}
		if rubiRealFailOverruled(c.integrand, c.answer, "x", params) {
			t.Errorf("rubiRealFailOverruled accepted a wrong answer to %s: %s", c.integrand, c.answer[len(c.answer)-40:])
		}
		if RubiResultEquivalent(c.integrand, "x", c.answer, "\x00no-string-match") {
			t.Errorf("RubiResultEquivalent accepted a wrong answer to %s: %s", c.integrand, c.answer[len(c.answer)-40:])
		}
	}
}
