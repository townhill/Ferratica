package polynomial

// The real-axis check of Pi for m > 1: D = 1 - m sin^2 changes sign at t0 = asin(1/sqrt m), where the
// integrand has an integrable 1/sqrt singularity. The reference splits the path at t0 and removes the
// singularity by t = t0 -+ u^2, then uses a converged composite Gauss-Legendre rule (independent of Carlson
// duplication and of cmplxCarlsonRJQuadrature). A plain path quadrature across t0 is only good to ~1e-2.
// Where cmplxCarlsonRJ (duplication) and the defining integral disagree (see
// TestEllipticRJDisagreementUsesTheDefiningIntegral), the quadrature value is the one used.

import (
	"math"
	"math/cmplx"
	"testing"
)

// reference Pi on the real axis with m>1 (D changes sign at t0=asin(1/sqrt m)), singularity removed by t = t0 -+ u^2.
func refPiReal(n, m, phi float64) complex128 {
	t0 := math.Asin(1 / math.Sqrt(m))
	f := func(t float64) complex128 {
		s := math.Sin(t)
		D := 1 - m*s*s
		den := complex(1-n*s*s, 0)
		if D >= 0 {
			return 1 / (den * complex(math.Sqrt(D), 0))
		}
		return 1 / (den * complex(0, math.Sqrt(-D)))
	}
	integ := func(a, b float64, singAtA bool, singAtB bool) complex128 {
		// integrate f over [a,b] with substitution removing 1/sqrt singularity at the flagged end
		if singAtB {
			L := math.Sqrt(b - a)
			return adaptiveGauss(func(u float64) complex128 { return 2 * complex(u, 0) * f(b-u*u) }, 0, L)
		}
		if singAtA {
			L := math.Sqrt(b - a)
			return adaptiveGauss(func(u float64) complex128 { return 2 * complex(u, 0) * f(a+u*u) }, 0, L)
		}
		return adaptiveGauss(f, a, b)
	}
	sgn := 1.0
	if phi < 0 {
		sgn = -1
		phi = -phi
	}
	if phi <= t0 {
		return complex(sgn, 0) * integ(0, phi, false, false)
	}
	return complex(sgn, 0) * (integ(0, t0, false, true) + integ(t0, phi, true, false))
}

func adaptiveGauss(f func(float64) complex128, a, b float64) complex128 {
	var sum complex128
	const panels = 400
	h := (b - a) / panels
	for i := 0; i < panels; i++ {
		sum += gauss16(f, a+float64(i)*h, a+float64(i+1)*h)
	}
	return sum
}

func TestEllipticPiRealAxisAcrossBranchPointMatchesResolvedReference(t *testing.T) {
	worst := 0.0
	for _, m := range []float64{2, 5} {
		for _, n := range []float64{-2, 0.4, 0.9, 1.5} {
			for _, phi := range []float64{-1.4, -0.9, 0.9, 1.3} {
				if n > 1 && 1/math.Sqrt(n) < math.Abs(phi) && math.Abs(phi) < 1.5707 {
					continue
				}
				got, ok := cmplxEllipticFPi(complex(phi, 0), complex(n, 0), m, true)
				if !ok {
					t.Errorf("declined m=%v n=%v phi=%v", m, n, phi)
					continue
				}
				want := refPiReal(n, m, phi)
				e := cmplx.Abs(got-want) / cmplx.Abs(want)
				worst = math.Max(worst, e)
				if e > 1e-9 {
					t.Errorf("m=%v n=%v phi=%v: %v, reference %v (rel %g)", m, n, phi, got, want, e)
				}
			}
		}
	}
	if worst > 1e-8 {
		t.Fatalf("worst relative error %g against the singularity-resolved reference", worst)
	}
}

// TestEllipticRJDisagreementUsesTheDefiningIntegral: at complex phi the duplication value of R_J can sit
// on another sheet (the duplication step R_C(alpha, beta) with beta = p (p + lambda)^2 winds across its
// cut). Wherever duplication and the defining integral differ by more than 1e-6 (relative), the value
// returned for Pi must still equal the path integral of the defining integrand.
func TestEllipticRJDisagreementUsesTheDefiningIntegral(t *testing.T) {
	disagree := 0
	for _, m := range []float64{-3, 0.3, 0.9, 2, 5} {
		for _, n := range []float64{-2, 0.4, 0.9, 1.5, 3} {
			for _, re := range []float64{-1.4, -0.4, 0.1, 0.9} {
				for _, im := range []float64{0.3, -0.3, 1, -1} {
					phi := complex(re, im)
					s, c := cmplx.Sin(phi), cmplx.Cos(phi)
					x := cmplxPlusZeroImag(c * c)
					d := cmplxPlusZeroImag(1 - complex(m, 0)*s*s)
					q := cmplxPlusZeroImag(1 - complex(n, 0)*s*s)
					dup, okD := cmplxCarlsonRJ(x, d, 1, q)
					quad, okQ := cmplxCarlsonRJQuadrature(x, d, 1, q, 1e-9)
					if okD && okQ && cmplx.Abs(dup-quad) <= 1e-6*cmplx.Abs(quad) {
						continue
					}
					disagree++
					got, ok := cmplxEllipticFPi(phi, complex(n, 0), m, true)
					if !ok {
						continue
					}
					want := ellipticQuadrature(phi, func(z complex128) complex128 {
						sz := cmplx.Sin(z)
						return 1 / ((1 - complex(n, 0)*sz*sz) * ellipticPrincipalRoot(m, z))
					})
					if ellRelErr(got, want) > 1e-7 {
						t.Errorf("Pi(%v; %v|%v) = %v, path quadrature %v", n, phi, m, got, want)
					}
				}
			}
		}
	}
	if disagree == 0 {
		t.Fatal("expected some duplication/quadrature disagreements in the sample")
	}
}

// Complex n (a conjugate pair of Pi terms comes from an unsplit quadratic factor): Pi(n; phi | m) against
// the path integral of the defining integrand, and the conjugate pair sums to a real value at real phi.
func TestEllipticPiComplexN(t *testing.T) {
	for _, m := range []float64{-3, 0.3, 0.9} {
		for _, n := range []complex128{0.4 + 0.7i, -1 + 0.2i, 2 - 1.5i, 0.5i} {
			for _, phi := range []complex128{0.3 + 0.2i, -0.7 + 0.5i, 0.5, 1.1 - 0.3i} {
				got, ok := cmplxEllipticFPi(phi, n, m, true)
				if !ok {
					t.Errorf("Pi declined at n=%v phi=%v m=%v", n, phi, m)
					continue
				}
				want := ellipticQuadrature(phi, func(z complex128) complex128 {
					sz := cmplx.Sin(z)
					return 1 / ((1 - n*sz*sz) * ellipticPrincipalRoot(m, z))
				})
				if ellRelErr(got, want) > 1e-8 {
					t.Errorf("Pi(%v; %v|%v) = %v, quadrature %v", n, phi, m, got, want)
				}
			}
			a, _ := cmplxEllipticFPi(0.6, n, m, true)
			b, _ := cmplxEllipticFPi(0.6, cmplx.Conj(n), m, true)
			if math.Abs(imag(a)+imag(b)) > 1e-12*(1+cmplx.Abs(a)) && imag(a) != 0 {
				// the principal root is real for m < 1 at phi = 0.6: the pair must be conjugate
				if m < 1 && cmplx.Abs(a-cmplx.Conj(b)) > 1e-10*(1+cmplx.Abs(a)) {
					t.Errorf("Pi(n) and Pi(conj n) are not conjugate: %v vs %v", a, b)
				}
			}
		}
	}
}
