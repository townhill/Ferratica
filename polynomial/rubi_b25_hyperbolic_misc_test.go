package polynomial

import "testing"

// RUBI batch 25, 6.3 / 6.5 / 6.6 / 6.7 miscellaneous hyperbolic families: each family from the corpus plus a
// variation outside it, certified end to end (b25EndToEnd), and a tampered answer refuted.

func TestB25HyperbolicRadicalByParts(t *testing.T) {
	for _, c := range []struct{ integrand, want string }{
		{"x*sinh(a+b*x)*sqrt(cosh(a+b*x))", "elliptic_f"},
		{"x*sinh(a+b*x)/cosh(a+b*x)^(5/2)", "elliptic_e"},
		{"x*cosh(a+b*x)*sinh(a+b*x)^(3/2)", "elliptic_e"},
		{"x*cosh(a+b*x)*csch(a+b*x)^(7/2)", "elliptic_f"},
		{"x*sinh(a+b*x)*sech(a+b*x)^(3/2)", "elliptic_f"},
		// outside the corpus: a scaled argument, a coefficient, a higher half-integer
		{"c*x*sinh(2*x+a)*cosh(2*x+a)^(7/2)", "elliptic_"},
		{"x*cosh(b*x)/sinh(b*x)^(11/2)", "elliptic_"},
	} {
		c := c
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, []string{"a", "b", "c"}, c.want) })
	}
}

func TestB25HyperbolicPhaseShiftedPowers(t *testing.T) {
	for _, c := range []struct{ integrand, want string }{
		{"(a*cosh(x)+b*sinh(x))^(3/2)", "elliptic_f"},
		{"1/(a*cosh(x)+b*sinh(x))^(3/2)", "elliptic_e"},
		{"(a+b*cosh(x)+c*sinh(x))^(1/2)", "elliptic_e"},
		{"1/(a+b*cosh(x)+c*sinh(x))^(5/2)", "elliptic_e"},
		{"(a+b*cosh(c+d*x)*sinh(c+d*x))^(3/2)", "elliptic_e"},
		{"1/(a+b*cosh(c+d*x)*sinh(c+d*x))^(1/2)", "elliptic_f"},
		// outside the corpus: a scaled argument and a seventh half-power
		{"(a*cosh(2*x)+b*sinh(2*x))^(7/2)", "elliptic_"},
	} {
		c := c
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, []string{"a", "b", "c", "d"}, c.want) })
	}
}

func TestB25HyperbolicExponentialPowers(t *testing.T) {
	for _, c := range []struct {
		integrand string
		want      string
	}{
		{"e^(a+b*x)*sech(c+d*x)", "hypergeometric2f1"},
		{"e^(a+b*x)*csch(c+d*x)^2", "hypergeometric2f1"},
		{"sinh(a+b*x)*tanh(c+d*x)", "hypergeometric2f1"},
		{"e^(c+d*x)*cosh(a+b*x)^2*csch(a+b*x)^2", "exp("},
		// outside the corpus: a different exponential base and a cube
		{"e^(b*x)*sech(c+d*x)^2", "hypergeometric2f1"},
		// f + i*f*sinh(u) = f*(s + i)^2/(2*s): the square over Q(i) (6.7 lines 894-895)
		{"F^(c*(a+b*x))/(a+i*a*sinh(d+e*x))", "hypergeometric2f1"},
	} {
		c := c
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, []string{"a", "b", "c", "d", "e", "F"}, c.want) })
	}
}

func TestB25SymbolicPowerArgument(t *testing.T) {
	for _, c := range []struct{ integrand, want string }{
		{"(e*x)^(-1+2*n)*(a+b*sech(c+d*x^n))", "polylog"},
		{"(e*x)^(-1+3*n)*(a+b*csch(c+d*x^n))^2", "polylog"},
		{"(e*x)^(-1+2*n)/(a+b*sech(c+d*x^n))", "polylog"},
		// outside the corpus: a plain x^(k n - 1)
		{"x^(-1+2*n)*(a+b*sech(c+d*x^n))", "polylog"},
	} {
		c := c
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, []string{"a", "b", "c", "d", "e", "n"}, c.want) })
	}
}

// A wrong answer for each family is refuted: the elliptic parameter, the constant in the by-parts term, the shift in
// the exponential power.
func TestB25HyperbolicMiscTamperedAnswersRefuted(t *testing.T) {
	for _, c := range []struct{ integrand, answer string }{
		{"x*sinh(a+b*x)*sqrt(cosh(a+b*x))",
			"2/3*x*cosh(a+b*x)^(3/2)/b-4/9*sinh(a+b*x)*sqrt(cosh(a+b*x))/b^2+4/9*i*elliptic_f(1/2*i*(a+b*x),3)/b^2"},
		{"(a*cosh(x)+b*sinh(x))^(1/2)", "sqrt(a*cosh(x)+b*sinh(x))*sinh(x)"},
		{"e^(a+b*x)*sech(c+d*x)", "2*exp(a+c+b*x+d*x)*Hypergeometric2F1(1,(b+d)/(2*d),(3+b/d)/2,-exp(2*(c+d*x)))/(b+d+1)"},
	} {
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, c.answer, "x"); ver.Certifies() {
			t.Errorf("%s: a wrong answer was certified: %s", c.integrand, c.answer)
		}
	}
}

// RUBI 6.4 (b*coth(c+d*x)^m)^p: t = coth(u), one 2F1 (integrate_hyperbolic_symbolic_power_2f1.go), the corpus shapes
// and variations outside it (tanh, an integer power of the call beside the radical, a symbolic p, a scaled argument).
func TestB25HyperbolicSymbolicPower2F1(t *testing.T) {
	for _, integrand := range []string{
		"(b*coth(c+d*x)^m)^(3/2)",
		"1/(b*coth(c+d*x)^m)^(2/3)",
		"(b*coth(c+d*x)^m)^(1/3)",
		"(b*tanh(c+d*x)^m)^(5/2)",
		"coth(c+d*x)^2*(b*coth(c+d*x)^m)^(1/2)",
		"(b*coth(2*x)^m)^p",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			b25EndToEnd(t, integrand, []string{"b", "c", "d", "m", "p"}, "hypergeometric2f1")
		})
	}
	integrand := "(b*coth(c+d*x)^m)^(3/2)"
	answer, ok := hyperbolicSymbolicPower2F1Answer(integrand, "x")
	if !ok {
		t.Fatalf("%s: no answer", integrand)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x"); ver.Certifies() {
		t.Errorf("%s: a scaled answer was certified", integrand)
	}
	// A rational total exponent is an elementary integral, left to the core.
	for _, elementary := range []string{"(b*coth(c+d*x)^2)^(1/2)", "tanh(c+d*x)^(3/2)", "(b*coth(c+d*x)^3)^(1/2)"} {
		if _, ok := hyperbolicSymbolicPower2F1Answer(elementary, "x"); ok {
			t.Errorf("%s (rational s) was answered by the 2F1 route", elementary)
		}
	}
}
