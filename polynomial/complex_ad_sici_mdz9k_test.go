package polynomial

// Tests for the sine and cosine integrals in the complex-AD evaluator (Part A) and for the RUBI
// comparison routing of special-function answers (Part B), Ferratica-mdz9k.
//
// Reference values: NIST Handbook of Mathematical Functions, Chapter 6 (Si 6.2.9, Ci 6.2.11, series
// 6.6.5, 6.6.6, asymptotics 6.12.3-6.12.6 for the independent large-|z| check).

import (
	"math"
	"math/cmplx"
	"testing"
)

func relErrC(got, want complex128) float64 {
	den := cmplx.Abs(want)
	if den < 1e-300 {
		den = 1
	}
	return cmplx.Abs(got-want) / den
}

func TestComplexADSiCiReferenceValues(t *testing.T) {
	cases := []struct {
		name string
		f    func(complex128) (complex128, bool)
		x    float64
		want float64
	}{
		{"Si(1)", cmplxSi, 1, 0.946083070367183},
		{"Ci(1)", cmplxCi, 1, 0.337403922900968},
		{"Si(2.5)", cmplxSi, 2.5, 1.778520173443827},
		// The brief quoted 0.286506523000075 for Ci(2.5); the true value is 0.28587119636538
		// (hand series: gamma + ln 2.5 - 1.20763...; Simpson quadrature of (cos t - 1)/t agrees to
		// 2e-14), so 0.2858711963653835 is pinned.
		{"Ci(2.5)", cmplxCi, 2.5, 0.2858711963653835},
		{"Si(10)", cmplxSi, 10, 1.658347594218874},
		{"Ci(10)", cmplxCi, 10, -0.04545643300445537},
	}
	for _, c := range cases {
		got, ok := c.f(complex(c.x, 0))
		if !ok {
			t.Fatalf("%s: evaluator declined", c.name)
		}
		if math.Abs(imag(got)) > 1e-14 {
			t.Errorf("%s: spurious imaginary part %v", c.name, imag(got))
		}
		if e := relErrC(got, complex(c.want, 0)); e > 1e-12 {
			t.Errorf("%s = %.15g, want %.15g (rel %.3g)", c.name, real(got), c.want, e)
		}
	}
}

// TestComplexADSiCiLargeArgumentAsymptotics checks |z| up to 30, where the power series terms reach
// ~1e12 and a plain float64 accumulator would be garbage, against the asymptotic expansion
// Si = pi/2 - f cos x - g sin x, Ci = f sin x - g cos x, f ~ sum (-1)^k (2k)!/x^(2k+1),
// g ~ sum (-1)^k (2k+1)!/x^(2k+2) (NIST 6.12.3-6.12.6, truncated at the smallest term).
func TestComplexADSiCiLargeArgumentAsymptotics(t *testing.T) {
	for _, x := range []float64{24, 27, 30} {
		f, g := 0.0, 0.0
		term := 1 / x // (2k)!/x^(2k+1) at k = 0
		gterm := 1 / (x * x)
		for k := 0; k < 40; k++ {
			nextTerm := term * float64((2*k+1)*(2*k+2)) / (x * x)
			if nextTerm > term { // past the smallest term of the divergent asymptotic series
				break
			}
			sgn := 1.0
			if k%2 == 1 {
				sgn = -1
			}
			f += sgn * term
			g += sgn * gterm
			term = nextTerm
			gterm *= float64((2*k+2)*(2*k+3)) / (x * x)
		}
		wantSi := math.Pi/2 - f*math.Cos(x) - g*math.Sin(x)
		wantCi := f*math.Sin(x) - g*math.Cos(x)
		si, ok := cmplxSi(complex(x, 0))
		if !ok {
			t.Fatalf("Si(%v) declined", x)
		}
		ci, ok := cmplxCi(complex(x, 0))
		if !ok {
			t.Fatalf("Ci(%v) declined", x)
		}
		if math.Abs(real(si)-wantSi) > 1e-9 {
			t.Errorf("Si(%v) = %.12g, asymptotic %.12g", x, real(si), wantSi)
		}
		if math.Abs(real(ci)-wantCi) > 1e-9 {
			t.Errorf("Ci(%v) = %.12g, asymptotic %.12g", x, real(ci), wantCi)
		}
	}
}

func TestComplexADSiCiRangeAndSingularities(t *testing.T) {
	// The range is |z| <= cmplxSiCiMaxAbs = 400 (raised from 30 by Ferratica-3pgle: the series and its
	// precision rule are exact for every |z|; Ci(5b/d (c+dx)) reached |z| ~ 40 at the verifier's samples).
	if _, ok := cmplxSi(complex(31, 0)); !ok {
		t.Error("Si(31) should be in range")
	}
	if _, ok := cmplxSi(complex(401, 0)); ok {
		t.Error("Si(401) should be out of range")
	}
	if _, ok := cmplxCi(complex(0, 401)); ok {
		t.Error("Ci(401i) should be out of range")
	}
	if _, ok := cmplxCi(0); ok {
		t.Error("Ci(0) must be undefined (logarithmic singularity)")
	}
	if v, ok := cmplxSi(0); !ok || v != 0 {
		t.Errorf("Si(0) = %v, %v; want 0, true", v, ok)
	}
	if c := cmplxSinc(1e-14); c != 1 {
		t.Errorf("sin(z)/z near 0 = %v, want 1", c)
	}
}

// TestComplexADSiCiDerivativesAtComplexPoints finite-differences the evaluators at complex points
// (including both sides of the negative real axis, where Ci's principal log jumps) against
// D Si = sin z / z and D Ci = cos z / z (NIST 6.2.9, 6.2.11).
func TestComplexADSiCiDerivativesAtComplexPoints(t *testing.T) {
	pts := []complex128{
		complex(0.3, 0.1), complex(-0.4, 0.1), complex(-0.4, -0.1), complex(1.7, -2.2),
		complex(-3.1, 0.9), complex(0.05, 0.02), complex(5, 4), complex(-8, -6),
	}
	const h = 1e-5
	for _, z := range pts {
		for _, which := range []string{"Si", "Ci"} {
			f, exact := cmplxSi, cmplx.Sin(z)/z
			if which == "Ci" {
				f, exact = cmplxCi, cmplx.Cos(z)/z
			}
			fp, ok1 := f(z + h)
			fm, ok2 := f(z - h)
			if !ok1 || !ok2 {
				t.Fatalf("%s declined near %v", which, z)
			}
			fd := (fp - fm) / complex(2*h, 0)
			if e := relErrC(fd, exact); e > 1e-7 {
				t.Errorf("D%s at %v: finite difference %v, exact %v (rel %.3g)", which, z, fd, exact, e)
			}
		}
	}
}

// TestComplexADSiCiIdentities: Si is odd and Ci(-z) = Ci(z) +/- i*pi off the cut (NIST 6.4.4:
// Ci(z e^{pi i}) = Ci(z) + pi i), so a branch slip in the evaluator shows here.
func TestComplexADSiCiIdentities(t *testing.T) {
	z := complex(1.3, 0.8)
	a, _ := cmplxSi(z)
	b, _ := cmplxSi(-z)
	if cmplx.Abs(a+b) > 1e-13 {
		t.Errorf("Si not odd: Si(z)+Si(-z) = %v", a+b)
	}
	ci, _ := cmplxCi(z)
	cim, _ := cmplxCi(-z) // z in the upper half plane: -z = z e^{-pi i}... principal arg is arg z - pi
	if e := cmplx.Abs(cim - (ci - complex(0, math.Pi))); e > 1e-12 {
		t.Errorf("Ci(-z) = %v, want Ci(z) - i*pi = %v", cim, ci-complex(0, math.Pi))
	}
}

func TestComplexADSiCiVerifiesAnswers(t *testing.T) {
	good := verifyHypergeometricAnswerByComplexAD("cos(3*x)/x", "Ci(3*x)", "x")
	if !good.Certifies() {
		t.Fatalf("Ci(3*x) should certify cos(3*x)/x: %+v", good)
	}
	bad := verifyHypergeometricAnswerByComplexAD("cos(3*x)/x", "1.01*Ci(3*x)", "x")
	if bad.Certifies() {
		t.Fatalf("1.01*Ci(3*x) must not certify")
	}
	if !bad.Refuted() {
		t.Errorf("1.01*Ci(3*x) should be decisively refuted, got %+v", bad)
	}
	goodSi := verifyHypergeometricAnswerByComplexAD("sin(a*x)/x", "Si(a*x)", "x")
	if !goodSi.Certifies() {
		t.Fatalf("Si(a*x) should certify sin(a*x)/x: %+v", goodSi)
	}
	// Wrong function of the pair: Si for the cosine integrand.
	if verifyHypergeometricAnswerByComplexAD("cos(3*x)/x", "Si(3*x)", "x").Certifies() {
		t.Error("Si(3*x) must not certify cos(3*x)/x")
	}
	// The combined phase form used by the integration route.
	if v := verifyHypergeometricAnswerByComplexAD("cos(2*x+1)/x", "cos(1)*Ci(2*x)-sin(1)*Si(2*x)", "x"); !v.Certifies() {
		t.Errorf("phase form should certify: %+v", v)
	}
}

func TestComplexADSiCiRubiResultEquivalent(t *testing.T) {
	fres := "2*sqrt(pi/2)*FresnelC(sqrt(2/pi)*sqrt(x))"
	if !RubiResultEquivalent("cos(x)/x^(1/2)", "x", fres, "unrelated-reference") {
		t.Error("FresnelC answer should be certified equivalent")
	}
	if RubiResultEquivalent("cos(x)/x^(1/2)", "x", "1.01*("+fres+")", "unrelated-reference") {
		t.Error("1.01-scaled FresnelC answer must not be equivalent")
	}
	if !RubiResultEquivalent("cos(3*x)/x", "x", "Ci(3*x)", "unrelated-reference") {
		t.Error("Ci answer should be certified equivalent")
	}
	if RubiResultEquivalent("cos(3*x)/x", "x", "Si(3*x)", "unrelated-reference") {
		t.Error("Si answer must not be equivalent to the cosine integrand's primitive")
	}
	if RubiResultEquivalent("sin(x)/x", "x", "erf(x)", "unrelated-reference") {
		t.Error("erf answer must not be equivalent to sin(x)/x")
	}
}

func TestComplexADSiCiRubiTriggerBoundary(t *testing.T) {
	for _, r := range []string{"arcsin(x)", "Sin(x)", "sinh(x)", "myerf(x)", "Hypergeometric2F1x"} {
		if rubiSpecialFunctionCall.MatchString(r) {
			t.Errorf("%q must not trigger the special-function certificate", r)
		}
	}
	for _, r := range []string{"Ci(x)", "2*Si(x)", "(FresnelC(x))", "x*erf(x)", "1-erfi(x)", "Hypergeometric2F1(1,2,3,x)", "AppellF1(1,2,3,4,x,x)", "FresnelS(x)"} {
		if !rubiSpecialFunctionCall.MatchString(r) {
			t.Errorf("%q must trigger the special-function certificate", r)
		}
	}
}
