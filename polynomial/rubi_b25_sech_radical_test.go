package polynomial

import "testing"

// RUBI 6.5.2 special parametric rows: powers of a + b*sech(c+d*x) times a rational function of tanh^2,
// elliptic through t = sech u (cubic y^2 = (a+b t)(1-t^2)), reached by the circular rotation and
// integrate_trig_elliptic_mobius.go. Variations: the circular sec/csc analogues, a scaled argument, other tanh powers.
func TestB25SechRadicalEndToEnd(t *testing.T) {
	abcd := []string{"a", "b", "c", "d"}
	cases := []struct {
		integrand string
		params    []string
	}{
		{"1/sqrt(a+b*sech(c+d*x))", abcd},
		{"sqrt(a+b*sech(c+d*x))", abcd},
		{"sqrt(a+b*sech(c+d*x))*tanh(c+d*x)^2", abcd},
		{"coth(c+d*x)^2*sqrt(a+b*sech(c+d*x))", abcd},
		{"tanh(c+d*x)^4/sqrt(a+b*sech(c+d*x))", abcd},
		{"tanh(c+d*x)^2/sqrt(a+b*sech(c+d*x))", abcd},
		{"coth(c+d*x)^2/sqrt(a+b*sech(c+d*x))", abcd},
		{"1/(a+b*sech(c+d*x))^(3/2)", abcd},
		{"tanh(c+d*x)^2/(a+b*sech(c+d*x))^(3/2)", abcd},
		{"tanh(c+d*x)^4/(a+b*sech(c+d*x))^(3/2)", abcd},
		{"coth(c+d*x)^2/(a+b*sech(c+d*x))^(3/2)", abcd},
		// variations
		{"sqrt(a+b*sec(c+d*x))", abcd},
		{"sqrt(a+b*csc(c+d*x))", abcd},
		{"tan(c+d*x)^2/sqrt(a+b*sec(c+d*x))", abcd},
		{"sqrt(2+3*sech(2*x+1))*tanh(2*x+1)^2", nil},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, c.params, "elliptic_") })
	}
}

func TestB25SechRadicalTamperedAnswerRejected(t *testing.T) {
	for _, integrand := range []string{"sqrt(a+b*sech(c+d*x))", "sqrt(a+b*sec(c+d*x))"} {
		ans, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d"})
		if err != nil {
			t.Fatal(err)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+ans+")", "x"); v.Certifies() {
			t.Fatalf("%s: an 11/10 copy was certified", integrand)
		}
	}
}

// The pre-core gate claims only an even total exponent of sinh, tanh, coth, csch: an odd one cancels sqrt(1 - t^2)
// in t = sech U and the integral is elementary (sech*tanh*sqrt(a+b*sech) is an exact derivative).
func TestB25SechRadicalPreCoreGateParity(t *testing.T) {
	for _, c := range []struct {
		integrand string
		claimed   bool
	}{
		{"tanh(c+d*x)^2*sqrt(a+b*sech(c+d*x))", true},
		{"coth(c+d*x)^2/(a+b*sech(c+d*x))^(3/2)", true},
		{"sqrt(a+b*sech(c+d*x))", true},
		{"sech(c+d*x)*tanh(c+d*x)*sqrt(a+b*sech(c+d*x))", false},
		{"tanh(c+d*x)/sqrt(a+b*sech(c+d*x))", false},
		{"sinh(c+d*x)*tanh(c+d*x)^2*sqrt(a+b*sech(c+d*x))", false},
	} {
		parsed := bppfTestParse(t, c.integrand)
		if got := hyperbolicMobiusShape(parsed, "x"); got != c.claimed {
			t.Errorf("%s: claimed %v, want %v", c.integrand, got, c.claimed)
		}
	}
}
