package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// The principal-branch continuation of p+1 F p outside the unit disc (special_function_pfq_continuation.go)
// against closed forms and the series.

// asinh(z)^2 = z^2 * 3F2(1,1,1; 3/2, 2; -z^2) (DLMF 4.38.1 squared; NIST 16.5): the principal asinh has its
// cuts at i*t, |t| >= 1, exactly where -z^2 lies on [1, inf).
func TestB25PFQContinuationAsinhSquared(t *testing.T) {
	a := []complex128{1, 1, 1}
	b := []complex128{1.5, 2}
	for _, z := range []complex128{0.3 + 0.1i, 1.7 + 0.6i, -2.3 + 0.4i, 0.4 + 1.9i, 5 - 3i, -0.2 - 1.1i, 12 + 1i} {
		got, _, ok := cmplxPFQContinued(a, b, -z*z)
		if !ok {
			t.Fatalf("continuation declined at z=%v", z)
		}
		want := cmplx.Asinh(z) * cmplx.Asinh(z) / (z * z)
		if cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
			t.Fatalf("3F2 at -z^2, z=%v: got %v want %v", z, got, want)
		}
	}
}

// asinh(z)/sqrt(1+z^2) = z * 2F1(1,1; 3/2; -z^2) (DLMF 4.38.1 / 15.4.16); the p = 2 case of the same code
// against the repo's 2F1 continuation.
func TestB25PFQContinuationTwoFOneAgrees(t *testing.T) {
	for _, z := range []complex128{0.3 + 0.1i, 1.7 + 0.6i, -2.3 + 0.4i, 5 - 3i} {
		got, _, ok := cmplxPFQContinued([]complex128{1, 1}, []complex128{1.5}, -z*z)
		if !ok {
			t.Fatalf("declined at %v", z)
		}
		want := cmplx.Asinh(z) / (z * cmplx.Sqrt(1+z*z))
		if cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
			t.Fatalf("2F1 at -z^2, z=%v: got %v want %v", z, got, want)
		}
	}
}

// Inside the unit disc the continuation reproduces the series, for a 4F3 with generic parameters, and its
// derivative is 16.3.1.
func TestB25PFQContinuationMatchesSeriesAndDerivative(t *testing.T) {
	a := []complex128{1, 1.3, 0.7, 2.2}
	b := []complex128{1.5, 2.4, 3.1}
	for _, z := range []complex128{0.8 * cmplx.Exp(1i), -0.85, 0.6 - 0.5i} {
		got, dgot, ok := cmplxPFQContinued(a, b, z)
		want, okS := cmplxHypergeometricPFQ(a, b, z)
		if !ok || !okS || cmplx.Abs(got-want) > 1e-10*(1+cmplx.Abs(want)) {
			t.Fatalf("4F3 at %v: continuation %v (ok=%v), series %v (ok=%v)", z, got, ok, want, okS)
		}
		_, dwant, _ := cmplxHypergeometricPFQDual(a, b, z)
		if cmplx.Abs(dgot-dwant) > 1e-9*(1+cmplx.Abs(dwant)) {
			t.Fatalf("4F3' at %v: %v vs %v", z, dgot, dwant)
		}
	}
	// Outside: the derivative of the value is the carried derivative (central difference).
	z := -3.1 + 0.9i
	_, d, ok := cmplxPFQContinued(a, b, z)
	h := 1e-5 + 0i
	fp, _, ok1 := cmplxPFQContinued(a, b, z+h)
	fm, _, ok2 := cmplxPFQContinued(a, b, z-h)
	if !ok || !ok1 || !ok2 || cmplx.Abs((fp-fm)/(2*h)-d) > 1e-6*(1+cmplx.Abs(d)) {
		t.Fatalf("derivative at %v: carried %v, difference %v", z, d, (fp-fm)/(2*h))
	}
}

// The cut [1, inf) is not evaluated; the evaluator entry point reaches the continuation for |z| > 0.9.
func TestB25PFQContinuationCutAndEntryPoint(t *testing.T) {
	a := []complex128{1, 1, 1}
	b := []complex128{1.5, 2}
	if _, _, ok := cmplxPFQContinued(a, b, 2); ok {
		t.Fatalf("a point on the cut was evaluated")
	}
	v, ok := cmplxHypergeometricPFQ(a, b, -(1.7+0.6i)*(1.7+0.6i))
	z := 1.7 + 0.6i
	want := cmplx.Asinh(z) * cmplx.Asinh(z) / (z * z)
	if !ok || cmplx.Abs(v-want) > 1e-9*(1+cmplx.Abs(want)) {
		t.Fatalf("entry point: %v ok=%v want %v", v, ok, want)
	}
}

// ---- integrate_inverse_hyperbolic_series.go -------------------------------------------------------------

// acosh(z) = V*(pi/2 - asin(z)) with V = sqrt(z-1)/sqrt(1-z) (= -+i by the half plane of z), and the two
// Gosper-summed Euler blocks of negativeEulerBlocks, termwise against the series.
func TestB25SeriesIdentities(t *testing.T) {
	for _, z := range []complex128{0.3 + 0.1i, 0.3 - 0.1i, -0.4 + 0.1i, 2 + 0.5i, -2 - 0.5i, 0.5 + 3i} {
		v := cmplx.Sqrt(z-1) / cmplx.Sqrt(1-z)
		want := cmplx.Acosh(z)
		got := v * (complex(math.Pi/2, 0) - cmplx.Asin(z))
		if cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Fatalf("acosh(%v) = %v, V*(pi/2-asin) = %v", z, want, got)
		}
	}
	f := func(a, b []complex128, w complex128) complex128 {
		v, ok := cmplxHypergeometricPFQ(a, b, w)
		if !ok {
			t.Fatalf("pFq declined at %v", w)
		}
		return v
	}
	for _, w := range []complex128{0.3, -0.5 + 0.2i, 0.4 - 0.4i, -0.8} {
		one := f([]complex128{1, 1}, []complex128{1.5}, w)
		lhs1 := one / (1 - w)
		rhs1 := 2*f([]complex128{1, 2}, []complex128{1.5}, w) - 1/(1-w)
		lhs2 := one / ((1 - w) * (1 - w))
		rhs2 := complex(8.0/3, 0)*f([]complex128{1, 3}, []complex128{1.5}, w) - complex(2.0/3, 0)/(1-w) - 1/((1-w)*(1-w))
		if cmplx.Abs(lhs1-rhs1) > 1e-11 || cmplx.Abs(lhs2-rhs2) > 1e-11 {
			t.Fatalf("Euler blocks at %v: %v vs %v, %v vs %v", w, lhs1, rhs1, lhs2, rhs2)
		}
	}
}

// The corpus families, end to end through the public entry point and certified against the integrand.
func TestB25InverseHyperbolicSeriesCorpusFamilies(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"x^m*asinh(a*x)^2", []string{"a", "m"}},
		{"x^m*acosh(a*x)^2", []string{"a", "m"}},
		{"(d*x)^m*(a+b*acosh(c*x))^2", []string{"a", "b", "c", "d", "m"}},
		{"x^m*(d+c^2*d*x^2)^(3/2)*(a+b*asinh(c*x))", []string{"a", "b", "c", "d", "m"}},
		{"x^m*(a+b*asinh(c*x))/sqrt(d+c^2*d*x^2)", []string{"a", "b", "c", "d", "m"}},
		{"x^m*(a+b*asinh(c*x))/(d+c^2*d*x^2)^(5/2)", []string{"a", "b", "c", "d", "m"}},
		{"(f*x)^m*(d1+c*d1*x)^(1/2)*(d2-c*d2*x)^(1/2)*(a+b*acosh(c*x))", []string{"a", "b", "c", "d1", "d2", "f", "m"}},
		{"(c*e+d*e*x)^(3/2)*(a+b*asinh(c+d*x))^2", []string{"a", "b", "c", "d", "e"}},
		{"(c*e+d*e*x)^m*(a+b*acosh(c+d*x))^2", []string{"a", "b", "c", "d", "e", "m"}},
		{"asinh(a*x^2)/x^2", []string{"a"}},
		{"x^m*asinh(a*x^n)", []string{"a", "m", "n"}},
		{"acosh(a*x^n)/x", []string{"a", "n"}},
		{"(a+b*atanh(c*x^n))/x^3", []string{"a", "b", "c", "n"}},
		{"(d*x)^m*(a+b*atanh(c*x^n))", []string{"a", "b", "c", "d", "m", "n"}},
	} {
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, c.params, "HypergeometricPFQ") })
	}
}

// Variations outside the corpus: other numeric multipliers, exponents and shifts.
func TestB25InverseHyperbolicSeriesVariations(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"x^m*asinh(3*x)^2", []string{"m"}},
		{"(2*x+1)^(9/2)*asinh(2*x+1)^2", nil},
		{"x^m*acosh(2*x)/sqrt(3-12*x^2)", []string{"m"}},
		{"x^m*(1+c^2*x^2)^(7/2)*asinh(c*x)", []string{"c", "m"}},
		{"asinh(a*x^3)/x^2", []string{"a"}},
		{"x^(5/2)*(1+atanh(x^2))", nil},
		{"(x+3)^m*(1+asinh(x+3)+asinh(x+3)^2)", []string{"m"}},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(c.integrand, "x", c.params)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(answer, "HypergeometricPFQ") {
				t.Skipf("answer not in series form: %s", answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, answer, "x"); !ver.Certifies() {
				t.Fatalf("not certified: %s (%s)", answer, ver.Details)
			}
		})
	}
}

// A tampered answer is refuted by the same certificate.
func TestB25InverseHyperbolicSeriesTamperedAnswerRefuted(t *testing.T) {
	integrand := "x^m*asinh(a*x)^2"
	answer, err := IntegrateStringWithParams(integrand, "x", []string{"a", "m"})
	if err != nil || !strings.Contains(answer, "HypergeometricPFQ") {
		t.Fatalf("no series answer: %s (%v)", answer, err)
	}
	for _, bad := range []string{"(" + answer + ")+x", "(" + answer + ")*2", strings.Replace(answer, "3/2, 2", "3/2, 3", 1)} {
		if ver := verifyHypergeometricAnswerByComplexAD(integrand, bad, "x"); ver.Certifies() {
			t.Errorf("tampered answer certified: %s", bad)
		}
	}
}

// By parts against the radical's antiderivative, the remainder through the theta substitution.
func TestB25InverseHyperbolicLogByParts(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"(a+b*asinh(c*x))*log(h*(f+g*x)^m)/sqrt(1+c^2*x^2)", []string{"a", "b", "c", "f", "g", "h", "m"}},
		{"(a+b*asinh(c*x))^2*log(h*(f+g*x)^m)/sqrt(1+c^2*x^2)", []string{"a", "b", "c", "f", "g", "h", "m"}},
		{"(a+b*acosh(c*x))*log(h*(f+g*x)^m)/sqrt(1-c^2*x^2)", []string{"a", "b", "c", "f", "g", "h", "m"}},
		// outside the corpus: numeric coefficients
		{"(1+2*asinh(3*x))*log(2*(1+x)^m)/sqrt(1+9*x^2)", []string{"m"}},
	} {
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, c.params, "log") })
	}
}

// Powers and products of quadratics in E (exp_polylog_squarefree.go): the cube of c*d + e*sinh(theta) and
// cosh(theta)*(c*f + g*sinh(theta)) of the theta images.
func TestB25ExpPolylogCompositeDenominators(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"(a+b*asinh(c*x))^2/(d+e*x)^3", []string{"a", "b", "c", "d", "e"}},
		{"(a+b*asinh(c*x))/((f+g*x)*sqrt(d+c^2*d*x^2))", []string{"a", "b", "c", "d", "f", "g"}},
	} {
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, c.params, "polylog") })
	}
}

// RUBI 7.3.4 lines 1003 and 1214: e^(+-atanh(a*x))*x^m*(c - a^2*c*x^2)^p, the quadratic written as a locally constant
// unit times its two linear factors and one Appell F1 (integrate_exp_atanh_binomial_units.go); variations outside
// the corpus: a cube of the exponential, c = 1, an integer power of x with a symbolic p.
func TestB25ExpAtanhBinomialUnit(t *testing.T) {
	for _, integrand := range []string{
		"e^atanh(a*x)*x^m*(c-a^2*c*x^2)^p",
		"x^m*(c-a^2*c*x^2)^p/e^atanh(a*x)",
		"e^(3*atanh(a*x))*x^m*(c-a^2*c*x^2)^p",
		"e^atanh(a*x)*x^m*(1-a^2*x^2)^p",
		"e^atanh(a*x)*x^2*(c-a^2*c*x^2)^p",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { b25EndToEnd(t, integrand, []string{"a", "c", "e", "m", "p"}, "appellf1") })
	}
	merged := bppfTestParse(t, "sqrt(1+a*x)/sqrt(1-a*x)*x^m*(c-a^2*c*x^2)^p")
	answer, ok := expAtanhBinomialUnitAnswer(merged, "x")
	if !ok {
		t.Fatalf("no answer for the merged product")
	}
	if ver := verifyHypergeometricAnswerByComplexAD("e^atanh(a*x)*x^m*(c-a^2*c*x^2)^p", "(11/10)*("+answer+")", "x"); ver.Certifies() {
		t.Errorf("a scaled answer was certified")
	}
}

// The RUBI comparison decides a HypergeometricPFQ answer by the complex-AD certificate, as it does 2F1 and F1: the
// symbolic path cannot evaluate it, and asinh(sqrt(x))/x (RUBI 7.1.2 numeric line 294) compared as DIFFER.
func TestB25RubiComparisonCertifiesPFQ(t *testing.T) {
	const integrand = "asinh(sqrt(x))/x"
	answer := "2*sqrt(x)*HypergeometricPFQ([1/2, 1/2, 1/2], [3/2, 3/2], -x)"
	rubi := "-asinh(sqrt(x))^2+2*asinh(sqrt(x))*log(1-e^(2*asinh(sqrt(x))))+polylog(2,e^(2*asinh(sqrt(x))))"
	if !RubiResultEquivalent(integrand, "x", answer, rubi) {
		t.Errorf("the correct 3F2 answer was not confirmed")
	}
	if RubiResultEquivalent(integrand, "x", "(11/10)*"+answer, rubi) {
		t.Errorf("a scaled 3F2 answer was confirmed")
	}
}

// The RUBI comparison reads the printer's PolyLog spelling as it reads polylog: acosh(sqrt(x))/x (RUBI 7.2.2 numeric
// line 234) compared as DIFFER although its answer certifies.
func TestB25RubiComparisonReadsPolyLog(t *testing.T) {
	const integrand = "acosh(sqrt(x))/x"
	w := "(sqrt(x) + sqrt(sqrt(x) - 1)*sqrt(sqrt(x) + 1))"
	answer := "(2*log(1 + (-i)*" + w + ") + 2*log(1 + i*" + w + "))*acosh(sqrt(x)) - acosh(sqrt(x))^2 + 2*PolyLog(2, i*" + w + ") + 2*PolyLog(2, (-i)*" + w + ")"
	rubi := "-acosh(sqrt(x))^2+2*acosh(sqrt(x))*log(1+e^(2*acosh(sqrt(x))))+polylog(2,-e^(2*acosh(sqrt(x))))"
	if !RubiResultEquivalent(integrand, "x", answer, rubi) {
		t.Errorf("the certified PolyLog answer was not confirmed")
	}
	if RubiResultEquivalent(integrand, "x", "(11/10)*("+answer+")", rubi) {
		t.Errorf("a scaled PolyLog answer was confirmed")
	}
}
