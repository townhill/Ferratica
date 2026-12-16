package polynomial

import (
	"math/cmplx"
	"testing"
)

var hyp2f1TestPoints = []complex128{0.3 + 0.2i, -0.8 + 0.1i, 0.9 + 0.3i, 1.4 - 0.7i, -3.5 + 2i, 2.5 + 0.02i, 0.999 + 0.01i, 40 - 25i, -60, 0.5 + 0.8660254i}

// DLMF 15.6.1 (Euler's integral) with b = 2, c = 4 and a complex a:
// F(a, 2; 4; z) = Gamma(4)/(Gamma(2)Gamma(2)) int_0^1 t (1-t) (1 - z t)^(-a) dt, by quadrature, with the
// principal power, which is the principal branch of F for z off [1, +inf). Also with the two upper
// parameters exchanged (15.2.1 is symmetric), so that the complex one is read in both places.
func TestHyp2F1ComplexParamsAgainstEulerIntegral(t *testing.T) {
	for _, a := range []complex128{0.7 + 1.3i, -1.6 + 0.4i, 2.2 - 0.9i} {
		for _, z := range hyp2f1TestPoints {
			if real(z) > 1 && imag(z) < 0.05 && imag(z) > -0.05 {
				continue // the integrand is nearly singular at t = 1/z: the quadrature, not F, loses digits
			}
			want := 6 * pfqQuadrature(func(s float64) complex128 {
				return complex(s*(1-s), 0) * cmplx.Pow(1-z*complex(s, 0), -a)
			})
			got, _, ok := cmplxHyp2F1ComplexParams(a, 2, 4, z)
			swapped, _, ok2 := cmplxHyp2F1ComplexParams(2, a, 4, z)
			if !ok || !ok2 || !pfqClose(got, want, 1e-9) || !pfqClose(swapped, want, 1e-9) {
				t.Fatalf("F(%v, 2; 4; %v) = %v, swapped %v (ok=%v,%v), quadrature %v", a, z, got, swapped, ok, ok2, want)
			}
		}
	}
}

// The hypergeometric equation DLMF 15.10.1 at 256 bits with complex a, b and c: w” is taken from
// 15.5.2, w” = a(a+1)b(b+1)/(c(c+1)) F(a+2, b+2; c+2; z), an independent continuation, and w' from the
// evaluator's own derivative, which is also compared with 15.5.1.
func TestHyp2F1SatisfiesTheHypergeometricEquation(t *testing.T) {
	const prec = 256
	// Dyadic parameters, so that a+1, a+2, ... are exact in float64.
	a, b, c := complex(0.375, 0.625), complex(-1.25, 0.5), complex(1.75, -0.875)
	big := func(v complex128) bigC { return newBigC(prec+hyp2f1GuardBits, v) }
	for _, z := range hyp2f1TestPoints {
		w, dw, ok := bigHyp2F1(big(a), big(b), big(c), big(z), prec)
		w1, _, ok1 := bigHyp2F1(big(a+1), big(b+1), big(c+1), big(z), prec)
		w2, _, ok2 := bigHyp2F1(big(a+2), big(b+2), big(c+2), big(z), prec)
		if !ok || !ok1 || !ok2 {
			t.Fatalf("z=%v: evaluator declined", z)
		}
		quot := func(num, den complex128) bigC {
			q, _ := big(num).div(big(den))
			return q
		}
		// 15.5.1
		d1 := quot(1, 1).mul(big(a)).mul(big(b))
		d1, _ = d1.div(big(c))
		d1 = d1.mul(w1)
		if diff := d1.sub(dw); !diff.isZero() && diff.log2Abs() > dw.log2Abs()-230 {
			t.Fatalf("z=%v: derivative differs from 15.5.1 by 2^%v", z, diff.log2Abs()-dw.log2Abs())
		}
		ddw := big(a).mul(big(a + 1)).mul(big(b)).mul(big(b + 1))
		ddw, _ = ddw.div(big(c).mul(big(c + 1)))
		ddw = ddw.mul(w2)
		zb := big(z)
		one := big(1)
		t1 := zb.mul(one.sub(zb)).mul(ddw)
		t2 := big(c).sub(big(a + b + 1).mul(zb)).mul(dw)
		t3 := big(a).mul(big(b)).mul(w)
		residual := t1.add(t2).sub(t3)
		scale := t1.log2Abs()
		for _, term := range []bigC{t2, t3} {
			if s := term.log2Abs(); s > scale {
				scale = s
			}
		}
		if !residual.isZero() && residual.log2Abs() > scale-220 {
			t.Fatalf("z=%v: residual of 15.10.1 is 2^%v of its largest term", z, residual.log2Abs()-scale)
		}
	}
}

// Closed forms and the float64 evaluator: F(a, b; b; z) = (1-z)^(-a) (15.4.6) with complex a and b,
// F(1, 1; 2; z) = -ln(1-z)/z (15.4.1), and cmplxHyp2F1 for real parameters.
func TestHyp2F1ClosedFormsAndDeclines(t *testing.T) {
	a, b := complex(0.6, -1.1), complex(1.3, 0.7)
	for _, z := range hyp2f1TestPoints {
		got, dgot, ok := cmplxHyp2F1ComplexParams(a, b, b, z)
		if want := cmplx.Pow(1-z, -a); !ok || !pfqClose(got, want, 1e-12) || !pfqClose(dgot, a*cmplx.Pow(1-z, -a-1), 1e-11) {
			t.Fatalf("(1-z)^(-a) at %v: %v, derivative %v (ok=%v), want %v", z, got, dgot, ok, want)
		}
		got, _, ok = cmplxHyp2F1ComplexParams(1, 1, 2, z)
		if want := -cmplx.Log(1-z) / z; !ok || !pfqClose(got, want, 1e-12) {
			t.Fatalf("-ln(1-z)/z at %v: %v (ok=%v), want %v", z, got, ok, want)
		}
		ref, dref, okR := cmplxHyp2F1(0.5, 1.25, 2.75, z)
		got, dgot, ok = cmplxHyp2F1ComplexParams(0.5, 1.25, 2.75, z)
		if okR && (!ok || !pfqClose(got, ref, 1e-9) || !pfqClose(dgot, dref, 1e-8)) {
			t.Fatalf("real parameters at %v: %v, %v against cmplxHyp2F1 %v, %v", z, got, dgot, ref, dref)
		}
	}
	for _, z := range []complex128{1, 2.5, 1e6} {
		if _, _, ok := cmplxHyp2F1ComplexParams(a, b, 2.5, z); ok {
			t.Fatalf("z = %v on the cut accepted", z)
		}
	}
	if _, _, ok := cmplxHyp2F1ComplexParams(a, b, -2, 0.3); ok {
		t.Fatal("c = -2 accepted")
	}
	// HypergeometricPFQ with p = 2, q = 1 and complex parameters outside the unit disc.
	if v, ok := cmplxHypergeometricPFQ([]complex128{a, b}, []complex128{b}, -3.5+2i); !ok || !pfqClose(v, cmplx.Pow(4.5-2i, -a), 1e-12) {
		t.Fatalf("pFq 2F1 with complex parameters = %v (ok=%v)", v, ok)
	}
}
