package polynomial

// The one-sided values of the elliptic evaluators that casbench needs (bench H rubi_1_1_1_4_r33/r35,
// rubi_1_1_1_7_r10/r12/r16/r17, bench F 363): an amplitude arcsin(u) with u > 1 lands on Re phi = pi/2, where
// cos(phi)^2 and, past the branch point, D = 1 - m sin(phi)^2 are both negative and 1 - n sin(phi)^2 can be too;
// an imaginary amplitude meets the pole 1 + n sinh(tau)^2 = 0 when n < 0. Each value is checked against a route
// that does not share the code under test: the real-axis path of NIST 19.16.2 against its rotation onto the
// imaginary axis, the pole limit against NIST Handbook 19.20.14 plus the residue, the edge value against the
// strip's own Carlson value extrapolated to the edge, and principal values by their derivative.

import (
	"math"
	"math/cmplx"
	"testing"
)

// refCarlsonRFRotated is R_F(x, y, z) = (1/2) int_0^inf dt / sqrt((t+x)(t+y)(t+z)) (NIST 19.16.1) along t = i s,
// for arguments in the closed upper half-plane, a real one read as its limit from above.
func refCarlsonRFRotated(x, y, z complex128) complex128 {
	val, _ := adaptiveGauss16(func(v float64) complex128 {
		oneMinus := 1 - v
		u := v / oneMinus
		t := complex(0, u*u)
		return complex(0, 2*u/(oneMinus*oneMinus)) / (cmplx.Sqrt(t+x) * cmplx.Sqrt(t+y) * cmplx.Sqrt(t+z))
	}, 0, 1, 1e-14)
	return val / 2
}

func closeRel(got, want complex128, tol float64) bool {
	return cmplx.Abs(got-want) <= tol*math.Max(cmplx.Abs(want), 1e-300)
}

func mustRJRotated(t *testing.T, x, y, z, p complex128) complex128 {
	t.Helper()
	v, ok := cmplxCarlsonRJRotated(x, y, z, p, 1e-13)
	if !ok {
		t.Fatalf("rotated R_J(%v, %v, %v, %v) declined", x, y, z, p)
	}
	return v
}

// TestCarlsonRJRotatedAgreesWithRealAxisPath: with every argument in the closed upper half-plane both paths of
// the defining integral are valid, the real one cut at each negative argument and the rotated one; they agree.
func TestCarlsonRJRotatedAgreesWithRealAxisPath(t *testing.T) {
	for _, tc := range [][4]complex128{
		{2, 3, 1, 0.5},
		{-0.4, 1.3, 1, 0.7},     // one negative argument
		{-0.4, -1.1, 1, 0.7},    // two (the strip edge past the branch point)
		{-0.4, -1.1, -2.5, 0.7}, // three
		{-0.48, -0.42, 1, 2.1},  // two close together
		{0, -0.9, 1, 1.3},       // a zero and a negative
		{0.3 + 0.2i, -1, 1, 2 + 0.5i},
	} {
		rot, okR := cmplxCarlsonRJRotated(tc[0], tc[1], tc[2], tc[3], 1e-13)
		path, okP := cmplxCarlsonRJQuadrature(tc[0], tc[1], tc[2], tc[3], 1e-13)
		if !okR || !okP {
			t.Fatalf("R_J%v: rotated ok=%v, real path ok=%v", tc, okR, okP)
		}
		if !closeRel(rot, path, 1e-10) {
			t.Errorf("R_J%v: rotated %v, real path %v", tc, rot, path)
		}
	}
	if v, ok := cmplxCarlsonRJ(2, 3, 1, 0.5); !ok || !closeRel(v, mustRJRotated(t, 2, 3, 1, 0.5), 1e-12) {
		t.Errorf("duplication R_J(2,3,1,0.5) = %v disagrees with the rotated path", v)
	}
}

// TestCarlsonRJPoleLimitIsPrincipalValueMinusResidue: for p = -q + i0 (q > 0) the pole t = q is just below the
// path, so 1/(t - q + i0) = PV 1/(t - q) - i pi delta(t - q):
//
//	R_J(x, y, z, -q + i0) = PV R_J(x, y, z, -q) - (3 pi i / 2) / sqrt((q + x)(q + y)(q + z)),
//
// with the principal value of NIST Handbook 19.20.14 (carlsonRJPrincipalValue).
func TestCarlsonRJPoleLimitIsPrincipalValueMinusResidue(t *testing.T) {
	for _, tc := range [][4]float64{{0.5, 1.2, 1, 0.8}, {2.3, 1.9, 1, 4.2}, {0, 1.5, 1, 0.3}, {0.04, 0.9, 1, 7}} {
		x, y, z, q := tc[0], tc[1], tc[2], tc[3]
		pv, _, ok := carlsonRJPrincipalValue(x, y, z, q)
		if !ok {
			t.Fatalf("principal value of R_J(%v, %v, %v, %v) declined", x, y, z, -q)
		}
		want := pv - complex(0, 1.5*math.Pi/math.Sqrt((q+x)*(q+y)*(q+z)))
		for name, f := range map[string]func(x, y, z, p complex128) (complex128, bool){
			"quadrature": func(x, y, z, p complex128) (complex128, bool) { return cmplxCarlsonRJQuadrature(x, y, z, p, 1e-13) },
			"checked":    cmplxCarlsonRJChecked,
		} {
			got, ok := f(complex(x, 0), complex(y, 0), complex(z, 0), complex(-q, 0))
			if !ok {
				t.Fatalf("%s R_J(%v, %v, %v, %v + i0) declined", name, x, y, z, -q)
			}
			if !closeRel(got, want, 1e-10) {
				t.Errorf("%s R_J(%v, %v, %v, %v + i0) = %v, want %v", name, x, y, z, -q, got, want)
			}
		}
	}
	// A parameter on the cut beside an argument in the lower half-plane has no limit from above that the
	// rotation can reach: declined, never guessed.
	if _, ok := cmplxCarlsonRJQuadrature(0.5-0.2i, 1, 1, -0.8, 1e-9); ok {
		t.Error("R_J with p on the cut and an argument below the axis: want a decline")
	}
}

// TestCarlsonRFTwoNegativeArgumentsIsTheLimitFromAbove: duplication with principal roots reads negative
// arguments as w + i0 (cmplxPlusZeroImag), which is the limit the edge evaluator relies on.
func TestCarlsonRFTwoNegativeArgumentsIsTheLimitFromAbove(t *testing.T) {
	for _, tc := range [][3]complex128{{-0.48, -0.42, 1}, {-2, -0.3, 1}, {-0.4, 1.3, 1}, {-1.5, -0.2, -0.7}} {
		got, ok := cmplxCarlsonRF(tc[0], tc[1], tc[2])
		if !ok {
			t.Fatalf("R_F%v declined", tc)
		}
		if want := refCarlsonRFRotated(tc[0], tc[1], tc[2]); !closeRel(got, want, 1e-12) {
			t.Errorf("R_F%v = %v, want %v", tc, got, want)
		}
	}
}

// refEllipticRay is the defining integral of F(phi | m) (withPi false) or Pi(n; phi | m) along the ray from 0
// to phi, with the principal root of D = 1 - m sin(t)^2: the strip's convention wherever D stays off the cut on
// the ray before its end (special_function_elliptic_f_pi.go). For phi on Re phi = pi/2 the ray approaches the
// line from inside the strip, so it gives the limit from the left.
func refEllipticRay(phi, n, m complex128, withPi bool) complex128 {
	val, _ := adaptiveGauss16(func(r float64) complex128 {
		s := cmplx.Sin(complex(r, 0) * phi)
		f := phi / cmplx.Sqrt(cmplxPlusZeroImag(1-m*s*s))
		if withPi {
			f /= 1 - n*s*s
		}
		return f
	}, 0, 1, 1e-14)
	return val
}

// TestEllipticStripEdgeIsTheLimitFromInsideTheStrip: the value on Re phi = pi/2 (ellipticFPiStripEdge) is the
// limit from inside the strip, which the ray integral to the point gives: past the branch point (cos^2 and D
// both negative), for m > 1, for m < 0, and with 1 - n sin(phi)^2 < 0 (n > 0).
func TestEllipticStripEdgeIsTheLimitFromInsideTheStrip(t *testing.T) {
	for _, tc := range []struct{ n, m, tau float64 }{
		{-2.0911, 0.95995, 0.6449},  // casbench H r35, first set: s = 1.2174 > 1/sqrt(m)
		{-2.0911, 0.95995, -0.6449}, // the other side of the real axis
		{-2.0911, 0.95995, 0.15},    // before the branch point
		{2, -1.8333, -0.5886},       // casbench F 363: 1 - n s^2 < 0
		{2, -1.8333, -1.3668},
		{0.5, 0.3, 1.2},  // 1 - n s^2 < 0 past cosh(tau)^2 = 1/n
		{-0.7, 1.3, 0.8}, // m > 1: D < 0 along the whole line
	} {
		for _, withPi := range []bool{false, true} {
			phi := complex(math.Pi/2, tc.tau)
			edge, ok := ellipticFPiStripEdge(phi, complex(tc.n, 0), complex(tc.m, 0), withPi)
			if !ok {
				t.Errorf("edge n=%v m=%v tau=%v pi=%v declined", tc.n, tc.m, tc.tau, withPi)
				continue
			}
			if want := refEllipticRay(phi, complex(tc.n, 0), complex(tc.m, 0), withPi); !closeRel(edge, want, 1e-9) {
				t.Errorf("n=%v m=%v tau=%v pi=%v: edge %v, ray integral %v", tc.n, tc.m, tc.tau, withPi, edge, want)
			}
		}
	}
}

// TestEllipticPiPastPoleOnImaginaryAxis: on phi = k*pi + i tau with n < 0 the path from k*pi meets the pole
// 1 + n sinh(t)^2 = 0; past it the principal value (casbench H r35, second set: n = -18.02, m = 0.6435)
// still differentiates to i/((1 + n sinh(tau)^2) sqrt(1 + m sinh(tau)^2)), and the quasi-period is added.
func TestEllipticPiPastPoleOnImaginaryAxis(t *testing.T) {
	const h = 1e-5
	for _, tc := range []struct{ n, m float64 }{{-18.0216, 0.6435}, {-3, 0.2}, {-5, -0.4}} {
		for _, k := range []float64{0, 1, -2} {
			at := func(tau float64) complex128 {
				v, ok := ellipticPiPastPole(complex(k*math.Pi, tau), tc.n, tc.m)
				if !ok {
					t.Fatalf("Pi(%v; %v pi + %v i | %v) declined", tc.n, k, tau, tc.m)
				}
				return v
			}
			for _, tau := range []float64{0.68, 0.81, 0.89, -0.75} {
				sh := math.Sinh(tau)
				if 1+tc.n*sh*sh >= 0 {
					continue // before the pole: the strip evaluator's range, not this one's
				}
				want := complex(0, 1/((1+tc.n*sh*sh)*math.Sqrt(1+tc.m*sh*sh)))
				got := (at(tau+h) - at(tau-h)) / complex(2*h, 0)
				if !closeRel(got, want, 1e-6) {
					t.Errorf("n=%v m=%v k=%v tau=%v: d/dtau %v, want %v", tc.n, tc.m, k, tau, got, want)
				}
			}
		}
	}
	// A point before the pole is not this function's: declined, so that the strip evaluator answers it.
	if _, ok := ellipticPiPastPole(complex(0, 0.1), -18.0216, 0.6435); ok {
		t.Error("Pi before the pole on the imaginary axis: want a decline")
	}
}
