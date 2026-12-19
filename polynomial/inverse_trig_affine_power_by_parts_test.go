package polynomial

import (
	"strings"
	"testing"
)

// TestInverseTrigAffinePowerByParts: arctan(a+b*x^n) (casbench bench H rubi_5_3_7_r1) was undecided; by parts, the
// remainder x^(Q+k)/(1+(a+c*x^k)^2) splits over g = +-i into two Gauss 2F1 (inverse_trig_affine_power_by_parts.go).
// Variations: a power prefactor (integer, symbolic, scaled), arccot, arctanh and arccoth, and other k. A rational k
// leaves an algebraic integrand, which the core answers elementarily.
func TestInverseTrigAffinePowerByParts(t *testing.T) {
	set1 := map[string]float64{"a": 1.7, "b": 0.6, "m": 2.5, "n": 1.5, "par_e": 0.7}
	set2 := map[string]float64{"a": 0.6, "b": 1.7, "m": 0.6, "n": 1.5, "par_e": 2.3}
	for _, integrand := range []string{
		"arctan(a+b*x^n)",
		"x^m*arctan(a+b*x^n)",
		"(par_e*x)^m*(a+b*arctan(a+b*x^n))",
		"arccot(a+b*x^n)",
		"x^2*arctan(a+b*x^n)",
	} {
		answer := benchStyleVerified(t, integrand, set1, set2)
		if !strings.Contains(answer, "Hypergeometric2F1") {
			t.Errorf("%s: want a 2F1 answer, got %s", integrand, answer)
		}
	}
	// arctanh on |a+b*x^n| < 1 and arccoth on |a+b*x^n| > 1 over the sample points.
	small1 := map[string]float64{"a": 0.1, "b": 0.3, "n": 1.5}
	small2 := map[string]float64{"a": -0.2, "b": 0.5, "n": 2.5}
	benchStyleVerified(t, "arctanh(a+b*x^n)", small1, small2)
	large1 := map[string]float64{"a": 1.7, "b": 0.6, "n": 1.5}
	large2 := map[string]float64{"a": 2.5, "b": 1.1, "n": 0.5}
	benchStyleVerified(t, "arccoth(a+b*x^n)", large1, large2)
}

// TestInverseTrigAffinePowerByPartsDeclines: outside the class, or where the closed form is undefined.
func TestInverseTrigAffinePowerByPartsDeclines(t *testing.T) {
	for _, integrand := range []string{
		"arctan(a+b*x^n)/x",         // Q + 1 = 0: the logarithmic case
		"arctan(a+b*x^n+x)",         // two x-dependent terms in the argument
		"arctan(a+b*exp(x))",        // not a power of x
		"arcsin(a+b*x^n)",           // w' is not rational in g
		"arctan(a+b*x^n)*log(x)",    // a cofactor that is not a power of x
		"arctanh(1+b*x^n)",          // the root rho = 1 is a: b = a - rho = 0
		"arctan(i+b*x^n)",           // i is a name here
		"arctan(a+b*x^n)+arctan(x)", // two different inverse calls
	} {
		if answer, ok := itapAnswer(mustParseExpr(t, integrand), "x"); ok {
			t.Errorf("%s: answered %s, want a decline", integrand, answer)
		}
	}
}
