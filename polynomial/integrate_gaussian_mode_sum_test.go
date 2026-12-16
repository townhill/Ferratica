package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// gmsCertified builds the candidate for expr in x and requires the complex-AD certificate, and that an
// 11/10-scaled copy is not certified.
func gmsCertified(t *testing.T, expr string) string {
	t.Helper()
	answer, ok := gaussianModeSumAnswer(mustParseOrNil(expr), "x")
	if !ok {
		t.Fatalf("%s: not read as a sum of Gaussian modes", expr)
	}
	if v := verifyHypergeometricAnswerByComplexAD(expr, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: candidate not certified (%s): %s", expr, v.Details, answer)
	}
	if v := verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+answer+")", "x"); v.Certifies() {
		t.Fatalf("%s: an 11/10-scaled candidate was certified", expr)
	}
	return answer
}

// The two recurrences for I_n = int x^n*exp(A*x^2 + C) dx with symbolic A and C: every n >= 0 and every even
// n < 0. An odd n < 0 ends at int exp(A*x^2)/x dx and is declined.
func TestGaussianModeSumMonomialReduction(t *testing.T) {
	for _, n := range []string{"1", "2", "3", "4", "7", "8", "(-2)", "(-4)", "(-8)"} {
		gmsCertified(t, "x^"+n+"*exp(a*x^2+c)")
	}
	for _, expr := range []string{"exp(a*x^2+c)/x", "x^(-3)*exp(a*x^2+c)", "exp(a*x^2)/x^5"} {
		if answer, ok := gaussianModeSumAnswer(mustParseOrNil(expr), "x"); ok {
			t.Errorf("%s: expected a decline, got %s", expr, answer)
		}
	}
	for n := -8; n <= 9; n++ {
		terms, gauss, ok := gmsReduce(n)
		switch {
		case n < 0 && n%2 != 0:
			if ok {
				t.Errorf("n=%d: odd negative power was reduced", n)
			}
		case !ok:
			t.Errorf("n=%d: declined", n)
		case n > 0 && n%2 == 1 && gauss != nil:
			t.Errorf("n=%d: an odd positive power left a Gaussian remainder", n)
		case n%2 == 0 && gauss == nil:
			t.Errorf("n=%d: an even power left no Gaussian remainder", n)
		case n == 0 && len(terms) != 0:
			t.Errorf("n=0: unexpected elementary terms")
		}
	}
}

// The wide readings: sinh and cosh of a quadratic, constant-base powers, Euler's e as a base, products and powers
// of them, and division by a monomial. The RUBI 6.1.5 rows are of these shapes.
func TestGaussianModeSumReadings(t *testing.T) {
	for _, expr := range []string{
		"e^x*sinh(a+c*x^2)",
		"e^x*sinh(a+b*x+c*x^2)",
		"e^(x^2)*sinh(a+b*x)",
		"e^(x^2)*sinh(a+c*x^2)",
		"e^(x^2)*cosh(a+b*x+c*x^2)",
		"f^(a+b*x)*sinh(d+f*x^2)",
		"f^(a+b*x)*sinh(d+f*x^2)^2", // the middle mode is exp(linear): elementary term
		"f^(a+b*x)*sinh(d+g*x+f*x^2)^3",
		"f^(a+c*x^2)*sinh(d+g*x)^3",
		"f^(a+c*x^2)*sinh(d+f*x^2)^2",
		"f^(a+b*x+c*x^2)*sinh(d+g*x+f*x^2)^2",
		"2^(x^2)*cosh(3*x)",
		"exp(-x^2)*sinh(x)*cosh(2*x)",
		"cosh(a+b*x^2)^2",
		"x^2*cosh(a+b*x^2)",
		"cosh(a+b*(x^2-c)/d)^2/x*(2*x)/d", // the s-image of cosh(a+b*x)^2/sqrt(c+d*x)
		"cosh(a+b*x^2)^3/x^2",
		"exp(x^2)*cos(x)", // the trig reading of integrate_gaussian_trig_image.go, now a route
		"exp(-x^2)*sin(2*x)",
	} {
		t.Run(expr, func(t *testing.T) { gmsCertified(t, expr) })
	}
}

// A sum whose Gaussian parts cancel is elementary, and the candidate then carries no error function.
func TestGaussianModeSumElementaryMembersCarryNoErf(t *testing.T) {
	for _, expr := range []string{"x*exp(a*x^2)", "x^3*cosh(a+b*x^2)", "x*f^(a+c*x^2)*sinh(d+f*x^2)"} {
		answer := gmsCertified(t, expr)
		if strings.Contains(answer, "erf") {
			t.Errorf("%s: an error function in an elementary answer: %s", expr, answer)
		}
	}
}

// Outside the class the route declines: no Gaussian mode at all (the exact core's ground), a cubic exponent, a
// non-monomial denominator, a base depending on the variable, another hyperbolic function, a zero base.
func TestGaussianModeSumDeclines(t *testing.T) {
	for _, expr := range []string{
		"exp(x)*sinh(a+b*x)",
		"x^2*cosh(a+b*x)",
		"exp(x^3)*sinh(x)",
		"sinh(a+b*x^2)/(1+x)",
		"x^(x^2)*sinh(x)",
		"tanh(a+b*x^2)",
		"0^(x^2)*sinh(x)",
	} {
		if answer, ok := gaussianModeSumAnswer(mustParseOrNil(expr), "x"); ok {
			t.Errorf("%s: expected a decline, got %s", expr, answer)
		}
	}
}

// End to end: the full pipeline returns a certified erf answer for rows of both RUBI families, with e declared as
// a parameter as the corpus declares it, and through the radical substitution for the half-integer powers.
func TestGaussianModeSumEndToEnd(t *testing.T) {
	for _, r := range []struct {
		expr   string
		params []string
	}{
		{"e^x*sinh(a+c*x^2)", []string{"a", "c", "e"}},
		{"f^(a+b*x+c*x^2)*sinh(d+e*x+f*x^2)", []string{"a", "b", "c", "d", "e", "f"}},
		{"f^(a+b*x+c*x^2)*sinh(d+e*x)^3", []string{"a", "b", "c", "d", "e", "f"}},
		{"cosh(a+b*x)^2/sqrt(c+d*x)", []string{"a", "b", "c", "d"}},
		{"(c+d*x)^(5/2)*cosh(a+b*x)^2", []string{"a", "b", "c", "d"}},
		{"cosh(a+b*x)^3/(c+d*x)^(7/2)", []string{"a", "b", "c", "d"}},
		{"sinh(a+b*x)^2/(c+d*x)^(3/2)", []string{"a", "b", "c", "d"}},
		{"exp(x^2)*cos(x)", nil},
	} {
		t.Run(r.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(r.expr, "x", r.params)
			if err != nil {
				t.Fatalf("%s: %v", r.expr, err)
			}
			if !strings.Contains(got, "erf") {
				t.Fatalf("%s: expected an erf/erfi answer, got %s", r.expr, got)
			}
			if !CertifiesSpecialFunctionAntiderivative(r.expr, got, "x") {
				t.Fatalf("%s: answer not certified: %s", r.expr, got)
			}
			if CertifiesSpecialFunctionAntiderivative(r.expr, "(11/10)*("+got+")", "x") {
				t.Fatalf("%s: the certificate accepted an 11/10-scaled answer", r.expr)
			}
		})
	}
}

// RUBI's own answer for a 6.1.5 row is certified, and with one erf argument changed it is not.
func TestGaussianModeSumReferenceAndTamper(t *testing.T) {
	const integrand = "exp(x)*sinh(a+c*x^2)"
	ref := func(shift string) string {
		return "1/4*exp(-a+1/(4*c))*erf(1/2*(" + shift + "-2*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)+1/4*exp(a-1/(4*c))*erfi(1/2*(1+2*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)"
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("1"), "x"); !v.Certifies() {
		t.Fatalf("the reference answer is not certified: %s", v.Details)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("2"), "x"); v.Certifies() {
		t.Fatal("a tampered erf argument was certified")
	}
}

// erf between the old bound |z| = 6 and the float64 limit: the derivative 2/sqrt(pi)*exp(-z^2) (DLMF 7.2.1) by a
// central difference, in directions where erf is of order 1 and where it is of order e^(|z|^2), the reflection
// erf(-z) = -erf(z), and a typed decline beyond the bound.
func TestCmplxErfBeyondSix(t *testing.T) {
	for _, z := range []complex128{7, 9i, 6.5 + 6.5i, -8 + 3i, 3 - 12i, 15i, 2 + 20i, 25.9i, 18, -11 - 11i} {
		h := complex(1e-5, 0)
		up, ok1 := cmplxErf(z + h)
		dn, ok2 := cmplxErf(z - h)
		neg, ok3 := cmplxErf(-z)
		at, ok4 := cmplxErf(z)
		if !ok1 || !ok2 || !ok3 || !ok4 {
			t.Fatalf("z=%v: declined inside the range", z)
		}
		if cmplx.Abs(at+neg) > 1e-13*cmplx.Abs(at) {
			t.Errorf("z=%v: erf(-z) != -erf(z)", z)
		}
		want := erfDerivative(z)
		got := (up - dn) / (2 * h)
		// where |erf'| is far below 1 the difference of two values near 1 has no digits: an absolute floor
		if d := cmplx.Abs(got - want); d > 1e-5*cmplx.Abs(want)+1e-9 {
			t.Errorf("z=%v: difference quotient %v, derivative %v", z, got, want)
		}
		if cmplx.IsInf(at) || cmplx.IsNaN(at) {
			t.Errorf("z=%v: non-finite value", z)
		}
	}
	if got, ok := cmplxErf(18); !ok || math.Abs(real(got)-1) > 1e-15 {
		t.Errorf("erf(18) = %v", got)
	}
	for _, z := range []complex128{26.5, 27i, 20 + 20i} {
		if _, ok := cmplxErf(z); ok {
			t.Errorf("z=%v: evaluated beyond the bound", z)
		}
	}
}
