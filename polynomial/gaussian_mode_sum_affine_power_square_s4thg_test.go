package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-s4thg: RUBI 6.2.3 / 6.1.4 rows (d+e*x)^m*cosh(a+b*x+c*x^2)^2 and their sinh twins. They were
// Undecided until the linear-term reduction of Ferratica-3y4a2 (integrate_gaussian_mode_sum_linear.go):
// the square gives the modes exp(+-2*Q) and a constant (NIST Handbook 4.28.1-4.28.2), the affine power multiplies
// each by x^j with symbolic coefficients, and every x^j*exp(+-2*Q), j >= 1, with b != 0 needs
// I_(j+1) = (x^j*E - j*I_(j-1) - B*I_j)/(2A). These tests pin the combination, which no earlier test covered.

func TestGaussianModeSumAffinePowerTimesSquaredHyperbolicS4thg(t *testing.T) {
	abc, abcde := []string{"a", "b", "c"}, []string{"a", "b", "c", "d", "e"}
	cases := []struct {
		integrand string
		params    []string
	}{
		// The reported row and its corpus siblings, e declared as a parameter as the corpus declares it.
		{"(d+e*x)^2*cosh(a+b*x+c*x^2)^2", abcde},
		{"(d+e*x)*cosh(a+b*x+c*x^2)^2", abcde},
		{"cosh(a+b*x+c*x^2)^2", abc},
		{"(d+e*x)^2*sinh(a+b*x+c*x^2)^2", abcde},
		{"(d+e*x)*sinh(a+b*x+c*x^2)^2", abcde},
		// Other powers, the opposite sign of the quadratic term, no linear term, a cube.
		{"(d+e*x)^3*cosh(a+b*x+c*x^2)^2", abcde},
		{"(d+e*x)^2*cosh(a+b*x-c*x^2)^2", abcde},
		{"(d+e*x)^2*sinh(a+c*x^2)^2", []string{"a", "c", "d", "e"}},
		{"(d+e*x)^2*cosh(a+b*x+c*x^2)^3", abcde},
		{"(d+g*x)^2*sinh(a+b*x+c*x^2)*cosh(a+b*x+c*x^2)", []string{"a", "b", "c", "d", "g"}},
		// Numeric coefficients, mixed with parameters and alone.
		{"(1+2*x)^2*cosh(1+3*x+x^2)^2", nil},
		{"(3-x)^2*sinh(1/4+x-2*x^2)^2", nil},
		{"(2+3*x)^2*cosh(a+b*x+c*x^2)^2", abc},
		{"(d+e*x)^2*cosh(1+3*x+x^2)^2", []string{"d", "e"}},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("no answer: %v", err)
			}
			if !strings.Contains(got, "erf") {
				t.Fatalf("expected an erf/erfi answer, got %s", got)
			}
			if !CertifiesSpecialFunctionAntiderivative(tc.integrand, got, "x") {
				t.Fatalf("answer not certified: %s", got)
			}
			if CertifiesSpecialFunctionAntiderivative(tc.integrand, "(11/10)*("+got+")", "x") {
				t.Fatalf("the certificate accepted an 11/10-scaled answer")
			}
		})
	}
}

// RUBI's answer for the reported row (the slope written g, so that no e is read as Euler's number) is certified;
// with one erf argument or one coefficient changed it is not, and neither is it for the sinh^2 twin.
func TestGaussianModeSumAffinePowerSquaredCoshReferenceAndTamperS4thg(t *testing.T) {
	const integrand = "(d+g*x)^2*cosh(a+b*x+c*x^2)^2"
	ref := func(erfLinear, sinhCoeff string) string {
		arg := "(b+2*c*x)/(sqrt(2)*sqrt(c))"
		return "1/6*(d+g*x)^3/g+1/16*g*(2*c*d-b*g)*sinh(2*a+2*b*x+2*c*x^2)/c^2" +
			"+" + sinhCoeff + "*g*(d+g*x)*sinh(2*a+2*b*x+2*c*x^2)/c" +
			"+1/32*exp(-2*a+1/2*b^2/c)*g^2*erf((" + erfLinear + "+2*c*x)/(sqrt(2)*sqrt(c)))*sqrt(1/2*pi)/c^(3/2)" +
			"+1/32*exp(-2*a+1/2*b^2/c)*(2*c*d-b*g)^2*erf(" + arg + ")*sqrt(1/2*pi)/c^(5/2)" +
			"-1/32*exp(2*a-1/2*b^2/c)*g^2*erfi(" + arg + ")*sqrt(1/2*pi)/c^(3/2)" +
			"+1/32*exp(2*a-1/2*b^2/c)*(2*c*d-b*g)^2*erfi(" + arg + ")*sqrt(1/2*pi)/c^(5/2)"
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("b", "1/8"), "x"); !v.Certifies() {
		t.Fatalf("the reference answer is not certified: %s", v.Details)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("2*b", "1/8"), "x"); v.Certifies() {
		t.Fatal("a tampered erf argument was certified")
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("b", "1/4"), "x"); v.Certifies() {
		t.Fatal("a tampered sinh coefficient was certified")
	}
	if v := verifyHypergeometricAnswerByComplexAD("(d+g*x)^2*sinh(a+b*x+c*x^2)^2", ref("b", "1/8"), "x"); v.Certifies() {
		t.Fatal("the cosh^2 answer was certified for the sinh^2 integrand")
	}
}

// A negative power of the prefactor stays declined by the route unless the I_(-1) coefficients cancel: the square
// leaves a bare exp(+-2*Q)/x. A decline is not a proof (RUBI's own answer for these rows is Unintegrable).
func TestGaussianModeSumSquaredHyperbolicOverMonomialDeclinesS4thg(t *testing.T) {
	for _, integrand := range []string{"cosh(a+b*x+c*x^2)^2/x", "sinh(a+b*x+c*x^2)^2/x", "cosh(1/4+x+x^2)^2/x"} {
		if ans, ok := gaussianModeSumAnswer(mustParseOrNil(integrand), "x"); ok {
			t.Errorf("%s: route answered %s", integrand, ans)
		}
	}
}
