package polynomial

import (
	"testing"

	"ferratica/parser"
)

// The 256-bit recheck reads elliptic_f and elliptic_e (special_function_elliptic_big.go): their defining
// integrands, with a real and a complex parameter and the amplitude an affine function of x, certify at 256
// bits, and an answer scaled by 11/10 does not.
func TestEllipticBigDerivativesAgainstTheirIntegrands(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		m                 complex128
	}{
		{"2/sqrt(1-m*sin(2*x+1/3)^2)", "elliptic_f(2*x+1/3, m)", 0.3},
		{"2*sqrt(1-m*sin(2*x+1/3)^2)", "elliptic_e(2*x+1/3, m)", 0.3},
		{"1/sqrt(1-m*sin(x)^2)", "elliptic_f(x, m)", complex(0.4, 0.2)},
		{"i/sqrt(1-m*sin(i*x)^2)", "elliptic_f(i*x, m)", 1.7},
	} {
		ia, errs := parser.Parse(c.integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", c.integrand, errs)
		}
		params := map[string]complex128{"m": c.m}
		for _, scale := range []string{"", "(11/10)*"} {
			aa, errs := parser.Parse(scale + "(" + c.answer + ")")
			if len(errs) > 0 {
				t.Fatalf("%s: %v", c.answer, errs)
			}
			v := verifyComplexADAtHighPrecision(aa, ia, "x", params, hypergeometricVerifyPoints)
			if scale == "" && (v.checked < 5 || v.worst >= 1e-12) {
				t.Errorf("%s at m=%v: %d checked, worst %.3g, excluded %v", c.answer, c.m, v.checked, v.worst, v.excluded)
			}
			if scale != "" && v.checked > 0 && v.worst < 1e-3 {
				t.Errorf("%s%s at m=%v: a scaled answer passed (worst %.3g)", scale, c.answer, c.m, v.worst)
			}
		}
	}
}

// RUBI 6.1.4 rows declaring the parameter e: the answer certified on the alias ee is rechecked with e read as
// Euler's number, where its float64 residual is about 5e-8; the 256-bit elliptic recheck resolves it.
func TestB25EllipticAnswersWithParameterE(t *testing.T) {
	for _, integrand := range []string{
		"csch(e+f*x)^4/sqrt(a+b*sinh(e+f*x)^2)",
		"1/(a+b*sinh(e+f*x)^2)^(5/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { b25EndToEnd(t, integrand, []string{"a", "b", "e", "f"}, "elliptic_") })
	}
}

// elliptic_pi(nu, phi, m) at 256 bits (evalEllipticPi): the defining integrand with a real and a complex
// characteristic and parameter certifies, an answer scaled by 11/10 and one with the characteristic perturbed do
// not.
func TestEllipticBigPiDerivativeAgainstItsIntegrand(t *testing.T) {
	for _, c := range []struct{ nu, m complex128 }{{0.4, 0.3}, {complex(0.3, 0.2), 0.5}, {-1.7, complex(0.4, 0.1)}} {
		ia, errs := parser.Parse("2/((1-nu*sin(2*x+1/3)^2)*sqrt(1-m*sin(2*x+1/3)^2))")
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		params := map[string]complex128{"nu": c.nu, "m": c.m}
		for name, answer := range map[string]string{
			"exact":    "elliptic_pi(nu, 2*x+1/3, m)",
			"scaled":   "(11/10)*elliptic_pi(nu, 2*x+1/3, m)",
			"wrong-nu": "elliptic_pi(nu+1/10, 2*x+1/3, m)",
		} {
			aa, errs := parser.Parse(answer)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			v := verifyComplexADAtHighPrecision(aa, ia, "x", params, hypergeometricVerifyPoints)
			switch {
			case name == "exact" && (v.checked < 5 || v.worst >= 1e-12):
				t.Errorf("nu=%v m=%v: %d checked, worst %.3g, excluded %v", c.nu, c.m, v.checked, v.worst, v.excluded)
			case name != "exact" && v.checked > 0 && v.worst < 1e-3:
				t.Errorf("%s at nu=%v m=%v passed (worst %.3g)", name, c.nu, c.m, v.worst)
			}
		}
	}
}
