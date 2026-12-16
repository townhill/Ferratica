package polynomial

// Complex parameter m (and n) of elliptic_f, elliptic_e, elliptic_pi: the Carlson definition against
// quadrature of the defining integrals NIST 19.2.4, 19.2.5, 19.2.7 along the straight path from 0 with
// principal roots, and the behaviour on both sides of the discontinuity {m sin(phi)^2 in [1, +inf)}.

import (
	"math"
	"math/cmplx"
	"testing"
)

// ellipticTestPathIntegral integrates f(t) dt on the straight path 0 -> phi by composite Simpson.
func ellipticTestPathIntegral(f func(complex128) complex128, phi complex128) complex128 {
	const n = 4000
	var sum complex128
	for i := 0; i <= n; i++ {
		w := 2.0
		switch {
		case i == 0 || i == n:
			w = 1
		case i%2 == 1:
			w = 4
		}
		sum += complex(w, 0) * f(phi*complex(float64(i)/n, 0))
	}
	return sum * phi / complex(3*n, 0)
}

func ellipticTestIntegrands(m, n complex128) (f, e, pi func(complex128) complex128) {
	root := func(t complex128) complex128 {
		s := cmplx.Sin(t)
		return cmplx.Sqrt(1 - m*s*s)
	}
	f = func(t complex128) complex128 { return 1 / root(t) }
	e = root
	pi = func(t complex128) complex128 {
		s := cmplx.Sin(t)
		return 1 / ((1 - n*s*s) * root(t))
	}
	return f, e, pi
}

// ellipticTestPathAvoidsCut reports that D(t) = 1 - m sin(t)^2 stays off the closed negative real axis.
func ellipticTestPathAvoidsCut(m, phi complex128) bool {
	prev := complex128(1)
	for i := 1; i <= 4000; i++ {
		s := cmplx.Sin(phi * complex(float64(i)/4000, 0))
		d := 1 - m*s*s
		if real(d) <= 0 && real(prev) <= 0 && (imag(d) >= 0) != (imag(prev) >= 0) {
			return false
		}
		if real(d) <= 0 && imag(d) == 0 {
			return false
		}
		prev = d
	}
	return true
}

func TestEllipticComplexParameterAgainstQuadrature(t *testing.T) {
	ms := []complex128{0.3 + 0.8i, -1.2 + 0.4i, 1.5 + 0.5i, 0.6i, 2 - 3i, 0.4 - 1.1i}
	ns := []complex128{2, 0.7 - 0.3i, -1.5 + 0.2i}
	phis := []complex128{0.4, 1.1, -0.9, 0.5 + 0.6i, -0.7 + 0.3i, 1.2 - 0.8i, 0.2 - 1.1i, 2.0, 4.0, -2.6}
	checked := 0
	for _, m := range ms {
		for _, phi := range phis {
			if !ellipticTestPathAvoidsCut(m, phi) {
				continue
			}
			fInt, eInt, _ := ellipticTestIntegrands(m, 0)
			got, ok := cmplxEllipticFPiComplexM(phi, 0, m, false)
			if want := ellipticTestPathIntegral(fInt, phi); !ok || cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
				t.Errorf("F(%v | %v) = %v (ok %v), quadrature %v", phi, m, got, ok, want)
			}
			got, ok = cmplxEllipticEComplexM(phi, m)
			if want := ellipticTestPathIntegral(eInt, phi); !ok || cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
				t.Errorf("E(%v | %v) = %v (ok %v), quadrature %v", phi, m, got, ok, want)
			}
			for _, n := range ns {
				// The path must also avoid the poles' cut 1 - n sin^2 <= 0 (declined by the evaluator).
				if !ellipticTestPathAvoidsCut(n, phi) {
					continue
				}
				_, _, piInt := ellipticTestIntegrands(m, n)
				got, ok = cmplxEllipticFPiComplexM(phi, n, m, true)
				if !ok {
					continue // R_J declined: never approximated
				}
				if want := ellipticTestPathIntegral(piInt, phi); cmplx.Abs(got-want) > 1e-8*(1+cmplx.Abs(want)) {
					t.Errorf("Pi(%v; %v | %v) = %v, quadrature %v", n, phi, m, got, want)
				}
				checked++
			}
			checked++
		}
	}
	if checked < 60 {
		t.Fatalf("only %d points checked", checked)
	}
}

// Both sides of the discontinuity: phi0 with m sin(phi0)^2 = 1.3 lies on the curve. On each side the
// derivative is the principal root; the values jump across; the point on the curve is declined.
func TestEllipticComplexParameterDiscontinuity(t *testing.T) {
	for _, m := range []complex128{1.5 + 0.5i, 0.3 + 0.8i, -1.2 + 0.4i} {
		phi0 := cmplx.Asin(cmplx.Sqrt(1.3 / m))
		// D = 1 - m s^2 moves along i*R when phi moves along normal = i / (dD/dphi).
		s, c := cmplx.Sin(phi0), cmplx.Cos(phi0)
		normal := 1i / (-2 * m * s * c)
		normal /= complex(cmplx.Abs(normal), 0)
		const delta = 1e-3
		sides := [2]complex128{phi0 + complex(delta, 0)*normal, phi0 - complex(delta, 0)*normal}
		var fVal, eVal [2]complex128
		for k, phi := range sides {
			var ok1, ok2 bool
			fVal[k], ok1 = cmplxEllipticFPiComplexM(phi, 0, m, false)
			eVal[k], ok2 = cmplxEllipticEComplexM(phi, m)
			if !ok1 || !ok2 {
				t.Fatalf("m=%v side %d declined", m, k)
			}
			const h = 1e-6
			fp, _ := cmplxEllipticFPiComplexM(phi+h, 0, m, false)
			fm, _ := cmplxEllipticFPiComplexM(phi-h, 0, m, false)
			ep, _ := cmplxEllipticEComplexM(phi+h, m)
			em, _ := cmplxEllipticEComplexM(phi-h, m)
			sn := cmplx.Sin(phi)
			root := cmplx.Sqrt(1 - m*sn*sn)
			if d := (fp - fm) / (2 * h); cmplx.Abs(d-1/root) > 1e-6*(1+cmplx.Abs(1/root)) {
				t.Errorf("m=%v side %d: D F = %v, principal 1/root %v", m, k, d, 1/root)
			}
			if d := (ep - em) / (2 * h); cmplx.Abs(d-root) > 1e-6*(1+cmplx.Abs(root)) {
				t.Errorf("m=%v side %d: D E = %v, principal root %v", m, k, d, root)
			}
		}
		if cmplx.Abs(fVal[0]-fVal[1]) < 10*delta || cmplx.Abs(eVal[0]-eVal[1]) < 10*delta {
			t.Errorf("m=%v: no jump across the curve: F %v %v, E %v %v", m, fVal[0], fVal[1], eVal[0], eVal[1])
		}
		// Exactly one side is the straight-path integral of the principal root (the path of the other crosses).
		fInt, _, _ := ellipticTestIntegrands(m, 0)
		agree := 0
		for k, phi := range sides {
			if cmplx.Abs(fVal[k]-ellipticTestPathIntegral(fInt, phi)) < 1e-6 {
				agree++
			}
		}
		if agree != 1 {
			t.Errorf("m=%v: %d sides agree with the straight-path integral, want 1", m, agree)
		}
		if _, ok := cmplxEllipticFPiComplexM(phi0, 0, m, false); ok && math.Abs(imag(1-m*s*s)) <= ellipticCutBand*1.3 {
			t.Errorf("m=%v: the point on the curve was not declined", m)
		}
	}
}

// A real m passed as a complex number is the real-parameter function, bit for bit.
func TestEllipticComplexParameterReducesToRealBitForBit(t *testing.T) {
	for _, m := range []float64{-2.5, 0.3, 0.999, 1, 1.7, 4} {
		for _, phi := range []complex128{0.3, 1.2, 2.5, -4.1, 0.4 + 0.7i, -1.1 - 0.2i} {
			a, okA := cmplxEllipticFPi(phi, 0, m, false)
			b, okB := cmplxEllipticFPiComplexM(phi, 0, complex(m, 0), false)
			if okA != okB || okA && a != b {
				t.Errorf("F(%v | %v): %v vs %v", phi, m, a, b)
			}
			a, okA = cmplxEllipticE(phi, m)
			b, okB = cmplxEllipticEComplexM(phi, complex(m, 0))
			if okA != okB || okA && a != b {
				t.Errorf("E(%v | %v): %v vs %v", phi, m, a, b)
			}
			a, okA = cmplxEllipticFPi(phi, -0.6, m, true)
			b, okB = cmplxEllipticFPiComplexM(phi, -0.6, complex(m, 0), true)
			if okA != okB || okA && a != b {
				t.Errorf("Pi(-0.6; %v | %v): %v vs %v", phi, m, a, b)
			}
		}
	}
}
