package polynomial

// Tests for the upper incomplete gamma function in the complex-AD evaluator (GammaInc, Ferratica-mdz9k).
//
// Reference values are computed here by numerical quadrature of the DEFINING integrals, not recalled:
// NIST Handbook 8.2.2 Gamma(a, z) = integral_z^inf t^(a-1) e^(-t) dt for real z > 0, and the ray
// integral gamma(a, z) = integral_0^1 (z t)^(a-1) e^(-z t) z dt (8.2.1 along the straight path, which
// does not cross the negative real axis for the z used) for complex z.

import (
	"math"
	"math/cmplx"
	"testing"
)

// simpsonReal integrates f over [a, b] with composite Simpson on n (even) panels.
func simpsonReal(f func(float64) float64, a, b float64, n int) float64 {
	h := (b - a) / float64(n)
	sum := f(a) + f(b)
	for i := 1; i < n; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4.0
		}
		sum += w * f(a+float64(i)*h)
	}
	return sum * h / 3
}

func gammaUpperByQuadrature(a, z float64) float64 {
	return simpsonReal(func(t float64) float64 { return math.Pow(t, a-1) * math.Exp(-t) }, z, z+90, 400000)
}

func TestComplexADGammaUpperAgainstQuadrature(t *testing.T) {
	cases := []struct{ s, z float64 }{
		{1.0 / 3, 2}, {4.0 / 3, 0.5}, {-0.75, 1.5}, {0.25, 3.5}, {2.0 / 3, 5.9},
		{1.0 / 3, 6.5}, {-0.75, 9}, {0.25, 14}, {4.0 / 3, 22}, {1.0 / 3, 29},
	}
	for _, c := range cases {
		got, ok := cmplxGammaUpper(c.s, complex(c.z, 0))
		if !ok {
			t.Fatalf("Gamma(%v, %v) declined", c.s, c.z)
		}
		want := gammaUpperByQuadrature(c.s, c.z)
		if math.Abs(imag(got)) > 1e-14*math.Abs(want)+1e-300 {
			t.Errorf("Gamma(%v, %v): spurious imaginary part %v", c.s, c.z, imag(got))
		}
		if e := math.Abs(real(got)-want) / math.Abs(want); e > 1e-9 {
			t.Errorf("Gamma(%v, %v) = %.15g, quadrature %.15g (rel %.3g)", c.s, c.z, real(got), want, e)
		}
	}
	// The named reference of the brief: Gamma(1/3, 2). The brief quoted 0.07012; the integral is 0.0681364...
	got, _ := cmplxGammaUpper(1.0/3, 2)
	want := gammaUpperByQuadrature(1.0/3, 2)
	t.Logf("Gamma(1/3, 2) = %.15g (quadrature %.15g)", real(got), want)
	if math.Abs(want-0.0681364144414) > 1e-9 {
		t.Errorf("quadrature reference moved: %.12g", want)
	}
}

// lowerByRay computes gamma(s, z) = integral_0^1 (z t)^(s-1) e^(-z t) z dt along the straight ray, for
// s > 0 (the integrand has an integrable singularity t^(s-1) at 0, removed by t = r^(1/s)).
func lowerByRay(s float64, z complex128) complex128 {
	// t = r^(1/s): dt = (1/s) r^(1/s - 1) dr, (z t)^(s-1) = z^(s-1) r^((s-1)/s) -> integrand regular in r:
	// gamma = z^s / s * integral_0^1 exp(-z r^(1/s)) dr.
	n := 200000
	h := 1.0 / float64(n)
	f := func(r float64) complex128 { return cmplx.Exp(-z * complex(math.Pow(r, 1/s), 0)) }
	sum := f(0) + f(1)
	for i := 1; i < n; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4.0
		}
		sum += complex(w, 0) * f(float64(i)*h)
	}
	return cmplx.Pow(z, complex(s, 0)) / complex(s, 0) * sum * complex(h/3, 0)
}

func TestComplexADGammaUpperComplexAgainstRay(t *testing.T) {
	cases := []struct {
		s float64
		z complex128
	}{
		{1.0 / 3, complex(2, 1)}, {4.0 / 3, complex(-1.5, 0.7)}, {0.75, complex(-3, -2)}, {0.5 + 1.0/6, complex(0.3, 4)},
		{1.0 / 3, complex(8, 3)}, // continued-fraction branch (Re z > 6)
		{2.0 / 3, complex(10, -5)},
	}
	for _, c := range cases {
		got, ok := cmplxGammaUpper(c.s, c.z)
		if !ok {
			t.Fatalf("Gamma(%v, %v) declined", c.s, c.z)
		}
		// Gamma = Gamma(s) - gamma(s, z)  (NIST 8.2.3)
		want := complex(math.Gamma(c.s), 0) - lowerByRay(c.s, c.z)
		if e := cmplx.Abs(got-want) / (cmplx.Abs(want) + 1e-3); e > 1e-6 {
			t.Errorf("Gamma(%v, %v) = %v, ray quadrature %v (err %.3g)", c.s, c.z, got, want, e)
		}
	}
}

// TestComplexADGammaUpperSeriesAndContinuedFractionAgree: in the overlap Re z in [6, 12] both
// evaluators (series 8.7.3 and continued fraction 8.9.2) are valid and must agree.
func TestComplexADGammaUpperSeriesAndContinuedFractionAgree(t *testing.T) {
	for _, s := range []float64{1.0 / 3, 4.0 / 3, -0.75, 0.25, 2.5} {
		for _, z := range []complex128{complex(7, 0), complex(7, 2), complex(9, -4), complex(11, 6), complex(12, -1)} {
			cf, ok := cmplxGammaCF(s, z)
			if !ok {
				t.Fatalf("continued fraction did not converge for s=%v z=%v", s, z)
			}
			series := complex(math.Gamma(s), 0) - cmplxGammaSeriesLower(s, z)
			// the series suffers the e^(Re z) cancellation, so compare against the size of Gamma(s)
			if e := cmplx.Abs(cf-series) / math.Abs(math.Gamma(s)); e > 1e-12 {
				t.Errorf("s=%v z=%v: CF %v vs series %v (err/Gamma(s) %.3g)", s, z, cf, series, e)
			}
		}
	}
}

func TestComplexADGammaIdentityAndRecurrence(t *testing.T) {
	// 8.2.3  Gamma(a, z) + gamma(a, z) = Gamma(a)
	for _, s := range []float64{1.0 / 3, -0.75, 2.5, 0.1} {
		for _, z := range []complex128{complex(1, 1), complex(-2, 0.5), complex(0.3, -4), complex(3, 3)} {
			up, ok := cmplxGammaUpper(s, z)
			if !ok {
				t.Fatalf("declined at s=%v z=%v", s, z)
			}
			low := cmplxGammaSeriesLower(s, z)
			if e := cmplx.Abs(up + low - complex(math.Gamma(s), 0)); e > 1e-13*(1+math.Abs(math.Gamma(s))) {
				t.Errorf("Gamma+gamma != Gamma(s) at s=%v z=%v: residual %.3g", s, z, e)
			}
			// 8.8.2  Gamma(a+1, z) = a Gamma(a, z) + z^a e^(-z)
			up1, ok := cmplxGammaUpper(s+1, z)
			if !ok {
				t.Fatalf("declined at s+1=%v z=%v", s+1, z)
			}
			rhs := complex(s, 0)*up + cmplx.Pow(z, complex(s, 0))*cmplx.Exp(-z)
			if e := cmplx.Abs(up1-rhs) / (1 + cmplx.Abs(up1)); e > 1e-12 {
				t.Errorf("recurrence 8.8.2 fails at s=%v z=%v: %.3g", s, z, e)
			}
		}
	}
}

func TestComplexADGammaUpperDerivative(t *testing.T) {
	const h = 1e-6
	for _, s := range []float64{1.0 / 3, -0.75, 4.0 / 3, 0.25} {
		for _, z := range []complex128{complex(0.5, 0.5), complex(-1.2, 0.8), complex(2, -3), complex(7.5, 2), complex(-6, -5)} {
			fp, ok1 := cmplxGammaUpper(s, z+h)
			fm, ok2 := cmplxGammaUpper(s, z-h)
			if !ok1 || !ok2 {
				t.Fatalf("declined near s=%v z=%v", s, z)
			}
			fd := (fp - fm) / complex(2*h, 0)
			exact := -cmplx.Pow(z, complex(s-1, 0)) * cmplx.Exp(-z) // 8.8.13
			if e := relErrC(fd, exact); e > 1e-6 {
				t.Errorf("D Gamma(%v, .) at %v: finite difference %v, exact %v (rel %.3g)", s, z, fd, exact, e)
			}
		}
	}
}

func TestComplexADGammaRange(t *testing.T) {
	if _, ok := cmplxGammaUpper(1.0/3, complex(31, 0)); ok {
		t.Error("|z| > 30 must be out of range")
	}
	if _, ok := cmplxGammaUpper(1.0/3, 0); ok {
		t.Error("z = 0 must be out of range")
	}
	for _, s := range []float64{0, -1, -2, -7} {
		if _, ok := cmplxGammaUpper(s, complex(1, 1)); ok {
			t.Errorf("order %v (a nonpositive integer) must be out of range", s)
		}
	}
}

func TestComplexADGammaVerifiesAnswers(t *testing.T) {
	// D[-Gamma(s, x)] = x^(s-1) e^(-x)
	good := verifyHypergeometricAnswerByComplexAD("x^(-2/3)*exp(-x)", "-GammaInc(1/3, x)", "x")
	if !good.Certifies() {
		t.Fatalf("-GammaInc(1/3, x) should certify x^(-2/3) e^(-x): %+v", good)
	}
	bad := verifyHypergeometricAnswerByComplexAD("x^(-2/3)*exp(-x)", "-1.01*GammaInc(1/3, x)", "x")
	if bad.Certifies() || !bad.Refuted() {
		t.Fatalf("1.01-scaled answer must be refuted, got %+v", bad)
	}
	// complex argument, chain rule: D[Gamma(s, -i b x)]
	if v := verifyHypergeometricAnswerByComplexAD("-(-i*b*x)^(-2/3)*exp(i*b*x)*(-i*b)", "GammaInc(1/3, -i*b*x)", "x"); !v.Certifies() {
		t.Errorf("chain rule through -i*b*x should certify: %+v", v)
	}
	// the free order argument must be a real constant
	if v := verifyHypergeometricAnswerByComplexAD("x^(-2/3)*exp(-x)", "-GammaInc(x, x)", "x"); v.Certifies() {
		t.Error("GammaInc with a variable order must not certify")
	}
}

func TestComplexADGammaRubiTrigger(t *testing.T) {
	for _, r := range []string{"GammaInc(1/3, x)", "2*GammaInc(4/3, -i*x)", "(x*GammaInc(1/3, x))"} {
		if !rubiSpecialFunctionCall.MatchString(r) {
			t.Errorf("%q must trigger the special-function certificate", r)
		}
	}
	for _, r := range []string{"xGammaInc(1/3, x)", "GammaIncomplete", "gamma(x)"} {
		if rubiSpecialFunctionCall.MatchString(r) {
			t.Errorf("%q must not trigger the special-function certificate", r)
		}
	}
	if !RubiResultEquivalent("x^(-2/3)*exp(-x)", "x", "-GammaInc(1/3, x)", "unrelated-reference") {
		t.Error("a GammaInc answer should be certified equivalent")
	}
	if RubiResultEquivalent("x^(-2/3)*exp(-x)", "x", "-1.01*GammaInc(1/3, x)", "unrelated-reference") {
		t.Error("a 1.01-scaled GammaInc answer must not be equivalent")
	}
}
