package polynomial

// Tests for complex_special_functions.go (Ferratica-g1ha, part A). Sources: DLMF,
// https://dlmf.nist.gov -- §7.2/7.6 for erf/erfc/erfi/Fresnel C,S; §15.2/15.4/15.5/15.10 for the
// Gauss hypergeometric function. Where a check needs an oracle independent of the code under test,
// it uses either Go's math.Erf (erf on the real axis), a hand-rolled composite Gauss-Legendre
// quadrature of the defining integral (erf/erfi/C/S at complex points), or DLMF's own closed forms
// and the DLMF 15.5.1 derivative identity (2F1).

import (
	"math"
	"math/cmplx"
	"testing"
)

// ------------------------------------------------------------------------------------------
// Independent oracle: composite 5-point Gauss-Legendre quadrature along the straight segment
// from 0 to z. erf, erfi, C and S are entire (DLMF §7.2), so the integrand has no singularities
// anywhere in the plane and the straight path is as good as any other.
// ------------------------------------------------------------------------------------------

var gl5Nodes = [5]float64{-0.906179845938664, -0.5384693101056831, 0, 0.5384693101056831, 0.906179845938664}
var gl5Weights = [5]float64{0.2369268850561891, 0.4786286704993665, 0.5688888888888889, 0.4786286704993665, 0.2369268850561891}

// quadGL5 integrates f over the straight segment [0, z] using a composite 5-point Gauss-Legendre
// rule with the given number of subintervals. This is a general-purpose numerical utility (not a
// DLMF-sourced formula) used only as an independent cross-check in these tests.
func quadGL5(f func(complex128) complex128, z complex128, subintervals int) complex128 {
	step := z / complex(float64(subintervals), 0)
	total := complex(0, 0)
	for i := 0; i < subintervals; i++ {
		a := step * complex(float64(i), 0)
		b := a + step
		mid := (a + b) / 2
		halfLen := (b - a) / 2
		for k := 0; k < 5; k++ {
			t := mid + halfLen*complex(gl5Nodes[k], 0)
			total += complex(gl5Weights[k], 0) * f(t) * halfLen
		}
	}
	return total
}

func relErr(got, want complex128) float64 {
	den := cmplx.Abs(want)
	if den < 1e-12 {
		den = 1
	}
	return cmplx.Abs(got-want) / den
}

// ------------------------------------------------------------------------------------------
// erf on the real axis vs math.Erf (DLMF 7.2.1 defines erf as an entire function that restricts
// to the real error function on the real axis, so math.Erf is a valid independent oracle there).
// ------------------------------------------------------------------------------------------

func TestSpecialFunction_ErfRealAxis(t *testing.T) {
	xs := []float64{0.3, 1, 2.5, -1.7}
	maxErr := 0.0
	for _, x := range xs {
		got, ok := cmplxErf(complex(x, 0))
		if !ok {
			t.Fatalf("cmplxErf(%v) unexpectedly unsupported", x)
		}
		want := math.Erf(x)
		e := math.Abs(real(got) - want)
		if math.Abs(imag(got)) > 1e-14 {
			t.Errorf("cmplxErf(%v) has spurious imaginary part %v", x, imag(got))
		}
		if e > maxErr {
			maxErr = e
		}
		if e > 1e-14 {
			t.Errorf("cmplxErf(%v) = %v, math.Erf = %v, |diff| = %v > 1e-14", x, got, want, e)
		}
	}
	t.Logf("max |cmplxErf(x)-math.Erf(x)| over real axis sample = %.3e", maxErr)
}

func TestSpecialFunction_ErfOddAndConjugateSymmetric(t *testing.T) {
	pts := []complex128{complex(1, 0.5), complex(2, -1.3), complex(-0.4, 2)}
	maxErr := 0.0
	for _, z := range pts {
		fz, ok1 := cmplxErf(z)
		fmz, ok2 := cmplxErf(-z)
		if !ok1 || !ok2 {
			t.Fatalf("cmplxErf unexpectedly unsupported at z=%v", z)
		}
		e := cmplx.Abs(fmz - (-fz))
		if e > maxErr {
			maxErr = e
		}
		if e > 1e-13 {
			t.Errorf("erf(-z) != -erf(z) at z=%v: erf(-z)=%v, -erf(z)=%v, diff=%v", z, fmz, -fz, e)
		}

		fconj, ok3 := cmplxErf(cmplx.Conj(z))
		if !ok3 {
			t.Fatalf("cmplxErf unexpectedly unsupported at conj(z)=%v", cmplx.Conj(z))
		}
		e2 := cmplx.Abs(fconj - cmplx.Conj(fz))
		if e2 > maxErr {
			maxErr = e2
		}
		if e2 > 1e-13 {
			t.Errorf("erf(conj z) != conj(erf(z)) at z=%v: got %v, want %v, diff=%v", z, fconj, cmplx.Conj(fz), e2)
		}
	}
	t.Logf("max odd/conjugate-symmetry error = %.3e", maxErr)
}

// ------------------------------------------------------------------------------------------
// erf, erfi, C, S at complex points vs an independent Gauss-Legendre quadrature of the defining
// integral (DLMF 7.2.1, 7.2.7, 7.2.8, and erfi = -i erf(i.)).
// ------------------------------------------------------------------------------------------

func TestSpecialFunction_ErfErfiFresnelQuadrature(t *testing.T) {
	pts := []complex128{
		complex(1, 1),
		complex(-0.7, 1.9),
		complex(2.2, -0.4),
		complex(0.1, 3),
	}
	const subintervals = 400
	twoOverSqrtPi := complex(2/math.Sqrt(math.Pi), 0)

	maxErf, maxErfi, maxC, maxS := 0.0, 0.0, 0.0, 0.0
	for _, z := range pts {
		// erf
		gotErf, ok := cmplxErf(z)
		if !ok {
			t.Fatalf("cmplxErf(%v) unexpectedly unsupported", z)
		}
		wantErf := twoOverSqrtPi * quadGL5(func(t complex128) complex128 { return cmplx.Exp(-t * t) }, z, subintervals)
		e := relErr(gotErf, wantErf)
		if e > maxErf {
			maxErf = e
		}
		if e > 1e-10 {
			t.Errorf("erf(%v): got %v, quadrature %v, relerr %.3e", z, gotErf, wantErf, e)
		}

		// erfi
		gotErfi, ok := cmplxErfi(z)
		if !ok {
			t.Fatalf("cmplxErfi(%v) unexpectedly unsupported", z)
		}
		wantErfi := twoOverSqrtPi * quadGL5(func(t complex128) complex128 { return cmplx.Exp(t * t) }, z, subintervals)
		e = relErr(gotErfi, wantErfi)
		if e > maxErfi {
			maxErfi = e
		}
		if e > 1e-10 {
			t.Errorf("erfi(%v): got %v, quadrature %v, relerr %.3e", z, gotErfi, wantErfi, e)
		}

		// Fresnel C
		gotC, ok := cmplxFresnelC(z)
		if !ok {
			t.Fatalf("cmplxFresnelC(%v) unexpectedly unsupported", z)
		}
		wantC := quadGL5(func(t complex128) complex128 { return cmplx.Cos(complex(math.Pi/2, 0) * t * t) }, z, subintervals)
		e = relErr(gotC, wantC)
		if e > maxC {
			maxC = e
		}
		if e > 1e-10 {
			t.Errorf("FresnelC(%v): got %v, quadrature %v, relerr %.3e", z, gotC, wantC, e)
		}

		// Fresnel S
		gotS, ok := cmplxFresnelS(z)
		if !ok {
			t.Fatalf("cmplxFresnelS(%v) unexpectedly unsupported", z)
		}
		wantS := quadGL5(func(t complex128) complex128 { return cmplx.Sin(complex(math.Pi/2, 0) * t * t) }, z, subintervals)
		e = relErr(gotS, wantS)
		if e > maxS {
			maxS = e
		}
		if e > 1e-10 {
			t.Errorf("FresnelS(%v): got %v, quadrature %v, relerr %.3e", z, gotS, wantS, e)
		}
	}
	t.Logf("max relerr vs quadrature: erf=%.3e erfi=%.3e FresnelC=%.3e FresnelS=%.3e", maxErf, maxErfi, maxC, maxS)
}

func TestSpecialFunction_FresnelAtOne(t *testing.T) {
	wantC := 0.7798934003768228
	wantS := 0.4382591473903548

	gotC, ok := cmplxFresnelC(complex(1, 0))
	if !ok {
		t.Fatalf("cmplxFresnelC(1) unexpectedly unsupported")
	}
	gotS, ok := cmplxFresnelS(complex(1, 0))
	if !ok {
		t.Fatalf("cmplxFresnelS(1) unexpectedly unsupported")
	}
	eC := math.Abs(real(gotC) - wantC)
	eS := math.Abs(real(gotS) - wantS)
	if math.Abs(imag(gotC)) > 1e-13 || math.Abs(imag(gotS)) > 1e-13 {
		t.Errorf("FresnelC(1)/FresnelS(1) have spurious imaginary parts: %v, %v", imag(gotC), imag(gotS))
	}
	t.Logf("|FresnelC(1)-const| = %.3e, |FresnelS(1)-const| = %.3e", eC, eS)
	if eC > 1e-13 {
		t.Errorf("FresnelC(1) = %v, want %v, diff %.3e", gotC, wantC, eC)
	}
	if eS > 1e-13 {
		t.Errorf("FresnelS(1) = %v, want %v, diff %.3e", gotS, wantS, eS)
	}
}

// ------------------------------------------------------------------------------------------
// 2F1 closed forms, DLMF §15.4, and the 15.5.1 derivative cross-check.
// ------------------------------------------------------------------------------------------

// onHyp2F1Cut reports whether arg sits on 2F1's principal-branch cut, Im(arg) == 0 and
// Re(arg) >= 1 (DLMF §15.2, sector |ph(1-z)| <= pi). Points landing there are excluded from an
// identity check: cmplxHyp2F1 correctly returns ok=false, which is the guardrail working, not a
// disagreement to report as an error.
func onHyp2F1Cut(arg complex128) bool {
	return imag(arg) == 0 && real(arg) >= 1
}

type hyp2F1Identity struct {
	name    string
	a, b, c float64
	arg     func(z complex128) complex128
	closed  func(z complex128) complex128
}

func hyp2F1TestIdentities() []hyp2F1Identity {
	return []hyp2F1Identity{
		{
			name: "F(1,1;2;z) = -log(1-z)/z",
			a:    1, b: 1, c: 2,
			arg:    func(z complex128) complex128 { return z },
			closed: func(z complex128) complex128 { return -cmplx.Log(1-z) / z },
		},
		{
			name: "F(1/2,b;b;z) = (1-z)^(-1/2)",
			a:    0.5, b: 2, c: 2,
			arg:    func(z complex128) complex128 { return z },
			closed: func(z complex128) complex128 { return cmplx.Pow(1-z, -0.5) },
		},
		{
			name: "F(-3/4,b;b;z) = (1-z)^(3/4)",
			a:    -0.75, b: 2, c: 2,
			arg:    func(z complex128) complex128 { return z },
			closed: func(z complex128) complex128 { return cmplx.Pow(1-z, 0.75) },
		},
		{
			name: "F(1/2,1;3/2;-z^2) = arctan(z)/z",
			a:    0.5, b: 1, c: 1.5,
			arg:    func(z complex128) complex128 { return -z * z },
			closed: func(z complex128) complex128 { return cmplx.Atan(z) / z },
		},
		{
			name: "F(1/2,1/2;3/2;z^2) = arcsin(z)/z",
			a:    0.5, b: 0.5, c: 1.5,
			arg:    func(z complex128) complex128 { return z * z },
			closed: func(z complex128) complex128 { return cmplx.Asin(z) / z },
		},
	}
}

func hyp2F1TestPoints() []complex128 {
	return []complex128{
		complex(0.3, 0),
		complex(-0.8, 0),
		complex(0.4, 0.3),
		complex(3, 0.5),
		complex(3, -0.5),
		complex(-10, 0),
		complex(0, 5),
		complex(1.5, 0.01),
		complex(0.9, -1.2),
	}
}

func TestHyp2F1_ClosedForms(t *testing.T) {
	pts := hyp2F1TestPoints()
	overallMax := 0.0
	for _, id := range hyp2F1TestIdentities() {
		maxErr := 0.0
		checked := 0
		for _, z := range pts {
			arg := id.arg(z)
			if onHyp2F1Cut(arg) {
				t.Logf("%s: skipping z=%v (2F1 argument %v is on the principal-branch cut)", id.name, z, arg)
				continue
			}
			w, _, ok := cmplxHyp2F1(id.a, id.b, id.c, arg)
			if !ok {
				t.Errorf("%s: cmplxHyp2F1(%v,%v,%v, arg=%v) unexpectedly ok=false at z=%v", id.name, id.a, id.b, id.c, arg, z)
				continue
			}
			want := id.closed(z)
			e := relErr(w, want)
			checked++
			if e > maxErr {
				maxErr = e
			}
			if e > 1e-10 {
				t.Errorf("%s at z=%v (arg=%v): got %v, want %v, relerr %.3e", id.name, z, arg, w, want, e)
			}
		}
		if checked == 0 {
			t.Fatalf("%s: no points checked (all landed on the cut)", id.name)
		}
		t.Logf("%s: checked %d/%d points, max relerr = %.3e", id.name, checked, len(pts), maxErr)
		if maxErr > overallMax {
			overallMax = maxErr
		}
	}
	t.Logf("overall max relerr across all 2F1 closed-form identities = %.3e", overallMax)
}

func TestHyp2F1_DerivativeCrossCheck(t *testing.T) {
	pts := hyp2F1TestPoints()
	overallMax := 0.0
	for _, id := range hyp2F1TestIdentities() {
		maxErr := 0.0
		checked := 0
		for _, z := range pts {
			arg := id.arg(z)
			if onHyp2F1Cut(arg) {
				continue
			}
			_, dw, ok := cmplxHyp2F1(id.a, id.b, id.c, arg)
			if !ok {
				continue // already reported as an error in TestHyp2F1_ClosedForms
			}
			// DLMF 15.5.1: F'(z) = (ab/c) F(a+1,b+1;c+1;z).
			shifted, _, ok2 := cmplxHyp2F1(id.a+1, id.b+1, id.c+1, arg)
			if !ok2 {
				t.Errorf("%s: shifted 2F1(%v,%v,%v; arg=%v) for the 15.5.1 cross-check unexpectedly ok=false",
					id.name, id.a+1, id.b+1, id.c+1, arg)
				continue
			}
			want := complex(id.a*id.b/id.c, 0) * shifted
			e := relErr(dw, want)
			checked++
			if e > maxErr {
				maxErr = e
			}
			if e > 1e-9 {
				t.Errorf("%s derivative at z=%v (arg=%v): got dw=%v, 15.5.1 gives %v, relerr %.3e", id.name, z, arg, dw, want, e)
			}
		}
		if checked == 0 {
			t.Fatalf("%s: no points checked for the derivative cross-check", id.name)
		}
		t.Logf("%s derivative: checked %d/%d points, max relerr = %.3e", id.name, checked, len(pts), maxErr)
		if maxErr > overallMax {
			overallMax = maxErr
		}
	}
	t.Logf("overall max relerr across all 2F1 derivative cross-checks = %.3e", overallMax)
}

// ------------------------------------------------------------------------------------------
// Guardrails.
// ------------------------------------------------------------------------------------------

func TestHyp2F1_GuardrailOnCut(t *testing.T) {
	_, _, ok := cmplxHyp2F1(1, 1, 2, complex(2, 0))
	if ok {
		t.Errorf("cmplxHyp2F1(1,1,2, 2) should be ok=false (z=2 is exactly on the principal-branch cut)")
	}
}

func TestHyp2F1_GuardrailNonpositiveIntegerC(t *testing.T) {
	_, _, ok := cmplxHyp2F1(1, 1, -2, complex(0.3, 0))
	if ok {
		t.Errorf("cmplxHyp2F1(1,1,-2, 0.3) should be ok=false (c=-2 is a nonpositive integer)")
	}
}

func TestSpecialFunction_ErfGuardrailLargeZ(t *testing.T) {
	// The bound is the float64 range of the result (cmplxErfMaxAbs = 26; it was 6 until Ferratica-hoebr).
	for _, z := range []complex128{27, 27i, 19 + 19i} {
		if _, ok := cmplxErf(z); ok {
			t.Errorf("cmplxErf(%v) should be ok=false (|z| > %d)", z, cmplxErfMaxAbs)
		}
	}
	for _, z := range []complex128{7, 7i, 26, 26i} {
		if v, ok := cmplxErf(z); !ok || cmplx.IsInf(v) || cmplx.IsNaN(v) {
			t.Errorf("cmplxErf(%v) = %v, ok=%v: inside the bound it must be a finite value", z, v, ok)
		}
	}
}

// ------------------------------------------------------------------------------------------
// End to end: verifyByComplexADAt on the repo's own rendered answers.
// ------------------------------------------------------------------------------------------

func hyp2F1EndToEndPoints() []complex128 {
	return []complex128{
		complex(1.3, 0.1), complex(1.3, -0.1),
		complex(0.4, 0.2), complex(0.4, -0.2),
		complex(-1.7, 0.1), complex(-1.7, -0.1),
		complex(0.2, 1.5), complex(0.2, -1.5),
		complex(-0.3, 1.5), complex(-0.3, -1.5),
	}
}

func TestComplexAD_EndToEnd_Hyp2F1Answer(t *testing.T) {
	answer := "x^(3/2)/(3/2)*Hypergeometric2F1(-1/2, 3/4, 7/4, -(x^2))"
	integrand := "sqrt(x)*sqrt(x^2+1)"
	pts := hyp2F1EndToEndPoints()

	agg, err := verifyByComplexADAt(answer, integrand, "x", nil, pts)
	if err != nil {
		t.Fatalf("verifyByComplexADAt error: %v", err)
	}
	if agg.checked == 0 {
		t.Fatalf("checked == 0 (every point excluded): %v", agg.excluded)
	}
	t.Logf("aggregate: checked=%d worst=%.3e excluded=%v", agg.checked, agg.worst, agg.excluded)

	worstOverall := 0.0
	for _, p := range pts {
		v, err := verifyByComplexADAt(answer, integrand, "x", nil, []complex128{p})
		if err != nil {
			t.Fatalf("verifyByComplexADAt(%v) error: %v", p, err)
		}
		if v.checked == 0 {
			t.Logf("point x=%v: EXCLUDED (%v)", p, v.excluded)
			continue
		}
		t.Logf("point x=%v: worst=%.3e", p, v.worst)
		if v.worst > worstOverall {
			worstOverall = v.worst
		}
		if v.worst > 1e-8 {
			t.Errorf("point x=%v did NOT verify: worst=%.3e > 1e-8 (answer may be branch-wrong there)", p, v.worst)
		}
	}
	t.Logf("worst over all points = %.3e", worstOverall)
	if agg.worst > 1e-8 {
		t.Errorf("aggregate worst=%.3e > 1e-8", agg.worst)
	}
}

func TestComplexAD_EndToEnd_ErfFresnelAnswers(t *testing.T) {
	pts := hyp2F1EndToEndPoints()

	cases := []struct {
		name, answer, integrand string
	}{
		{"erf", "sqrt(pi)/2*erf(x)", "exp(-x^2)"},
		{"FresnelS", "FresnelS(x)", "sin(pi/2*x^2)"},
	}

	for _, c := range cases {
		agg, err := verifyByComplexADAt(c.answer, c.integrand, "x", nil, pts)
		if err != nil {
			t.Fatalf("%s: verifyByComplexADAt error: %v", c.name, err)
		}
		if agg.checked == 0 {
			t.Fatalf("%s: checked == 0 (every point excluded): %v", c.name, agg.excluded)
		}

		worstOverall := 0.0
		for _, p := range pts {
			v, err := verifyByComplexADAt(c.answer, c.integrand, "x", nil, []complex128{p})
			if err != nil {
				t.Fatalf("%s: verifyByComplexADAt(%v) error: %v", c.name, p, err)
			}
			if v.checked == 0 {
				t.Logf("%s point x=%v: EXCLUDED (%v)", c.name, p, v.excluded)
				continue
			}
			t.Logf("%s point x=%v: worst=%.3e", c.name, p, v.worst)
			if v.worst > worstOverall {
				worstOverall = v.worst
			}
			if v.worst > 1e-10 {
				t.Errorf("%s point x=%v did NOT verify: worst=%.3e > 1e-10", c.name, p, v.worst)
			}
		}
		t.Logf("%s: worst over all points = %.3e, aggregate worst = %.3e", c.name, worstOverall, agg.worst)
		if agg.worst > 1e-10 {
			t.Errorf("%s: aggregate worst=%.3e > 1e-10", c.name, agg.worst)
		}
	}
}
