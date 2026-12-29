package polynomial

import (
	"strings"
	"testing"
)

// RUBI batch 25, hyperbolic "Special" tables 6.1-6.6: elliptic and hypergeometric answers reached through
// the circular rotation sinh z = -i sin(iz), cosh z = cos(iz) (integrate_hyperbolic_circular_rotation.go), its
// logarithmic chart (integrate_hyperbolic_rotation_log_chart.go) and the exponential-carrier binomial image
// (integrate_hyperbolic_exp_carrier_binomial.go). Every case is certified end to end against the original integrand.

func TestHyperbolicCircularRotationEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		// RUBI corpus families.
		{"sinh(a+b*x)^(5/2)", []string{"a", "b"}, "elliptic_e"},
		{"1/sinh(a+b*x)^(3/2)", []string{"a", "b"}, "elliptic_"},
		{"(b*sinh(c+d*x))^(1/2)", []string{"b", "c", "d"}, "elliptic_e"},
		{"(i*sinh(c+d*x))^(3/2)", []string{"c", "d"}, "elliptic_f"},
		{"(b*sinh(c+d*x))^(1/3)", []string{"b", "c", "d"}, "Hypergeometric2F1"}, // one 2F1, as RUBI has it (Ferratica-2j83o)
		{"(b*sinh(c+d*x))^n", []string{"b", "c", "d", "n"}, ""},
		{"(a+b*sinh(x))^(1/2)", []string{"a", "b"}, "elliptic_"},
		{"sqrt(a+b*sinh(e+f*x)^2)", []string{"a", "b", "e", "f"}, "elliptic_e"},
		// Variations outside the corpus.
		{"sinh(3*x+1)^(7/2)", nil, "elliptic_"},
		{"1/sqrt(2+sinh(x))", nil, "elliptic_f"},
		{"sinh(2*x)^(7/2)", nil, "elliptic_f"},
		{"1/sqrt(1+3*sinh(x)^2)", nil, "elliptic_f"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			if c.want == "" {
				bppfTestEndToEnd(t, c.integrand, c.params)
				return
			}
			bppfTestEndToEnd(t, c.integrand, c.params, c.want)
		})
	}
}

func TestHyperbolicRotationLogChartEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"1/(x*sqrt(sinh(a+b*log(c*x^n))))", []string{"a", "b", "c", "n"}, "elliptic_f"},
		{"sinh(2+3*log(x))^(3/2)/x", nil, "elliptic_"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			bppfTestEndToEnd(t, c.integrand, c.params, c.want)
		})
	}
}

func TestHyperbolicExpCarrierBinomialEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"F^(c*(a+b*x))*csch(d+e*x)^2", []string{"F", "a", "b", "c", "d", "e"}},
		{"F^(c*(a+b*x))*sech(d+e*x)", []string{"F", "a", "b", "c", "d", "e"}},
		{"e^(c*(a+b*x))*tanh(d+e*x)^2", []string{"a", "b", "c", "d", "e"}},
		// Variations outside the corpus.
		{"F^(a*x)*coth(2*x)", []string{"F", "a"}},
		{"exp(a*x)*sech(x)^3", []string{"a"}},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			bppfTestEndToEnd(t, c.integrand, c.params, "Hypergeometric2F1")
		})
	}
}

// x^M times hyperbolic powers of an affine function of log(c*x^n): the chart w = log(c*x^n) into the
// exponential-carrier image.
func TestHyperbolicLogPowerChartEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"x^3*tanh(d*(a+b*log(c*x^n)))", []string{"a", "b", "c", "d", "n"}},
		{"(e*x)^m*tanh(a+2*log(x))^2", []string{"a", "e", "m"}},
		// Variations outside the corpus.
		{"x^m*sech(1+3*log(2*x))", []string{"m"}},
		{"coth(a+b*log(x))^2/x^3", []string{"a", "b"}},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			bppfTestEndToEnd(t, c.integrand, c.params, "Hypergeometric2F1")
		})
	}
}

// The elliptic parts of x^2/sinh^(3/2) - x^2*sqrt(sinh) cancel exactly as sin^(-3/2) + sin^(1/2) does,
// because the unit of each half-integer power is reduced by (-i)^2 = -1 before the trigonometric engines run.
func TestHyperbolicRotationHalfPowerUnitsCancel(t *testing.T) {
	for _, integrand := range []string{
		"x^2/sinh(x)^(3/2)-x^2*sqrt(sinh(x))",
		"x^2/sinh(2*x)^(3/2)-x^2*sqrt(sinh(2*x))",
	} {
		t.Run(integrand, func(t *testing.T) {
			bppfTestEndToEnd(t, integrand, nil)
		})
	}
}

// A tampered answer is refuted by the same check that certifies the true one.
func TestHyperbolicRotationRefutesTamperedAnswer(t *testing.T) {
	const integrand = "sqrt(sinh(a+b*x))"
	answer := bppfTestEndToEnd(t, integrand, []string{"a", "b"}, "elliptic_e")
	for name, bad := range map[string]string{
		"swapped integral": strings.Replace(answer, "elliptic_e", "elliptic_f", 1),
		"scaled":           "2*(" + answer + ")",
		"wrong modulus":    strings.Replace(answer, ", 2)", ", 3)", 1),
	} {
		if bad == answer {
			t.Fatalf("%s: tampering did not change the answer %s", name, answer)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(integrand, bad, "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer %s was certified", name, bad)
		}
	}
}

// RUBI 6.5.2 lines 195-200 and 6.6.2 lines 169-174: H(a+b*log(c*x^n))^(k/2)/x with H = sech, csch runs the rotation's
// log chart before the core (integrate_hyperbolic_circular_rotation.go); variations outside the corpus: a plain
// log(x), a sinh, a seventh half-power.
func TestB25HyperbolicLogChartBeforeTheCore(t *testing.T) {
	for _, integrand := range []string{
		"sech(a+b*log(c*x^n))^(5/2)/x",
		"1/(x*sqrt(csch(a+b*log(c*x^n))))",
		"csch(a+b*log(x))^(3/2)/x",
		"1/(x*sinh(a+b*log(c*x^n))^(3/2))",
		"sech(a+b*log(c*x^n))^(7/2)/x",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { b25EndToEnd(t, integrand, []string{"a", "b", "c", "n"}, "elliptic_") })
	}
	if hyperbolicBareHalfPowerTimesConstant(bppfTestParse(t, "sech(w)^(5/2)*sech(w)"), "w") {
		t.Errorf("a product of two calls read as a bare power")
	}
}
