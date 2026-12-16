package polynomial

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// pfqQuadrature integrates f over [0, 1] by composite Gauss-Legendre (5 points, 400 panels).
func pfqQuadrature(f func(float64) complex128) complex128 {
	nodes := []float64{0, 0.5384693101056831, -0.5384693101056831, 0.9061798459386640, -0.9061798459386640}
	weights := []float64{0.5688888888888889, 0.4786286704993665, 0.4786286704993665, 0.2369268850561891, 0.2369268850561891}
	const panels = 400
	h := 1.0 / panels
	var sum complex128
	for k := 0; k < panels; k++ {
		mid := (float64(k) + 0.5) * h
		for i, x := range nodes {
			sum += complex(weights[i]*h/2, 0) * f(mid+x*h/2)
		}
	}
	return sum
}

func pfqClose(a, b complex128, tol float64) bool {
	return cmplx.Abs(a-b) <= tol*(1+cmplx.Abs(b))
}

// 1F1(a; b; z) against Euler's integral, NIST 13.4.1:
// Gamma(b)/(Gamma(a)Gamma(b-a)) * int_0^1 e^(z t) t^(a-1) (1-t)^(b-a-1) dt, here with a = 1, b = 3.
func TestPFQKummerAgainstEulerIntegral(t *testing.T) {
	for _, z := range []complex128{0.3, -4.5, 12 + 3i, -30, -45 + 20i, 25i, -60} {
		want := 2 * pfqQuadrature(func(s float64) complex128 { return cmplx.Exp(z*complex(s, 0)) * complex(1-s, 0) })
		got, ok := cmplxHypergeometricPFQ([]complex128{1}, []complex128{3}, z)
		if !ok || !pfqClose(got, want, 1e-11) {
			t.Fatalf("1F1(1;3;%v) = %v (ok=%v), quadrature %v", z, got, ok, want)
		}
	}
}

// 2F2(1,1;2,2;z) = int_0^1 (e^(z t) - 1)/(z t) dt, from NIST 6.6.4 (Ein) termwise, and
// 3F3(1,1,1;2,2,2;z) = int_0^1 2F2(1,1;2,2;z t) dt.
func TestPFQHigherOrderAgainstQuadrature(t *testing.T) {
	for _, z := range []complex128{0.7, -9, 4 - 6i, -35, 30i, -20 + 20i} {
		f22 := func(w complex128) complex128 {
			return pfqQuadrature(func(s float64) complex128 {
				u := w * complex(s, 0)
				if cmplx.Abs(u) < 1e-8 {
					return 1 + u/2
				}
				return (cmplx.Exp(u) - 1) / u
			})
		}
		got, ok := cmplxHypergeometricPFQ([]complex128{1, 1}, []complex128{2, 2}, z)
		if want := f22(z); !ok || !pfqClose(got, want, 1e-10) {
			t.Fatalf("2F2(1,1;2,2;%v) = %v (ok=%v), quadrature %v", z, got, ok, want)
		}
		want := pfqQuadrature(func(s float64) complex128 {
			v, _ := cmplxHypergeometricPFQ([]complex128{1, 1}, []complex128{2, 2}, z*complex(s, 0))
			return v
		})
		got, ok = cmplxHypergeometricPFQ([]complex128{1, 1, 1}, []complex128{2, 2, 2}, z)
		if !ok || !pfqClose(got, want, 1e-10) {
			t.Fatalf("3F3(1,1,1;2,2,2;%v) = %v (ok=%v), quadrature %v", z, got, ok, want)
		}
	}
}

// NIST 7.6.1/7.11.4: erf(z) = 2z/sqrt(pi) * 1F1(1/2; 3/2; -z^2), against the repo's erf at arguments where
// the alternating series cancels 20 digits and more.
func TestPFQErfIdentityUnderCancellation(t *testing.T) {
	for _, z := range []complex128{0.4, 2.5, 5, 5.5 + 0.5i, 1 + 3i, 5.8} {
		f, ok := cmplxHypergeometricPFQ([]complex128{0.5}, []complex128{1.5}, -z*z)
		want, okE := cmplxErf(z)
		got := 2 * z / complex(math.Sqrt(math.Pi), 0) * f
		if !ok || !okE || !pfqClose(got, want, 1e-12) {
			t.Fatalf("erf(%v): pFq form %v (ok=%v), erf %v", z, got, ok, want)
		}
	}
}

// NIST 16.3.1 against a central difference, and the cdEval spelling with list literals.
func TestPFQDerivativeAndSpelling(t *testing.T) {
	for _, text := range []string{"HypergeometricPFQ([1,1],[3/2,2],b^2*x^2)", "hypergeometric([n,n],[1+n,1+n],-b*x)", "HypergeometricPFQ([],[],x)", "HypergeometricPFQ([1/2,1],[3/2],x/3)"} {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", text, errs)
		}
		again, errs := parser.Parse(formatExpr(parsed))
		if len(errs) > 0 || formatExpr(again) != formatExpr(parsed) {
			t.Fatalf("%q does not round-trip: %q", text, formatExpr(parsed))
		}
		env := func(x complex128) map[string]complex128 {
			return map[string]complex128{"x": x, "b": 1.3, "n": 0.37}
		}
		x0, h := complex(0.6, 0.45), complex(1e-5, 0)
		mid, err := cdEval(parsed, "x", env(x0))
		if err != nil {
			t.Fatalf("%q: %v", text, err)
		}
		up, _ := cdEval(parsed, "x", env(x0+h))
		down, _ := cdEval(parsed, "x", env(x0-h))
		if fd := (up.v - down.v) / (2 * h); !pfqClose(mid.d, fd, 1e-8) {
			t.Fatalf("%q: derivative %v, difference quotient %v", text, mid.d, fd)
		}
	}
	// Hypergeometric1F1(a, b, z), the core's spelling: M(1, 2, z) = (e^z - 1)/z (NIST 13.2.2 summed).
	kummer, _ := parser.Parse("Hypergeometric1F1(1, 2, x)")
	if v, err := cdEval(kummer, "x", map[string]complex128{"x": -3 + 2i}); err != nil || !pfqClose(v.v, (cmplx.Exp(-3+2i)-1)/(-3+2i), 1e-13) ||
		!pfqClose(v.d, (cmplx.Exp(-3+2i)*(-3+2i)-cmplx.Exp(-3+2i)+1)/((-3+2i)*(-3+2i)), 1e-12) {
		t.Fatalf("Hypergeometric1F1(1,2,z) = %v (%v)", v, err)
	}
	// 0F0(;;x) = exp(x).
	if v, ok := cmplxHypergeometricPFQ(nil, nil, 2-3i); !ok || !pfqClose(v, cmplx.Exp(2-3i), 1e-14) {
		t.Fatalf("0F0 = %v", v)
	}
}

// Declines: a lower parameter at a nonpositive integer, p = q+1 outside the disc with complex parameters,
// p > q+1, and an argument beyond the precision cap. Terminating series are polynomials.
func TestPFQDeclinesRatherThanGuesses(t *testing.T) {
	if _, ok := cmplxHypergeometricPFQ([]complex128{1}, []complex128{-2}, 0.5); ok {
		t.Fatal("lower parameter -2 accepted")
	}
	if _, ok := cmplxHypergeometricPFQ([]complex128{1, 1, 1}, []complex128{2, 2}, 3); ok {
		t.Fatal("3F2 outside the unit disc accepted")
	}
	if _, ok := cmplxHypergeometricPFQ([]complex128{1, 1, 1}, []complex128{2}, 0.1); ok {
		t.Fatal("3F1 accepted")
	}
	if _, ok := cmplxHypergeometricPFQ([]complex128{1}, []complex128{3}, -1e6); ok {
		t.Fatal("argument beyond the precision cap accepted")
	}
	// M(a, a+1, z) is not summed there: it is a(-z)^(-a)(Gamma(a) - Gamma(a, -z)) (special_function_kummer_shifted.go,
	// Ferratica-1pfgo), exact, so M(1, 2, -1e6) = (e^z - 1)/z = 1e-6 is a value, not a guess.
	if v, ok := cmplxHypergeometricPFQ([]complex128{1}, []complex128{2}, -1e6); !ok || !pfqClose(v, 1e-6, 1e-14) {
		t.Fatalf("M(1, 2, -1e6) = %v (ok=%v), want 1e-6", v, ok)
	}
	// 2F1(-2, 1; 3; z) = 1 - 2z/3 + z^2/6; 3F2 inside the disc against 2F1 with a cancelled pair.
	if v, ok := cmplxHypergeometricPFQ([]complex128{-2, 1}, []complex128{3}, 5); !ok || !pfqClose(v, 1-10.0/3+25.0/6, 1e-14) {
		t.Fatalf("terminating 2F1 = %v (ok=%v)", v, ok)
	}
	a, okA := cmplxHypergeometricPFQ([]complex128{0.5, 1, 0.3}, []complex128{1.5, 0.3}, 0.4-0.3i)
	b, _, okB := cmplxHyp2F1(0.5, 1, 1.5, 0.4-0.3i)
	if !okA || !okB || !pfqClose(a, b, 1e-13) {
		t.Fatalf("3F2 %v against 2F1 %v", a, b)
	}
	if v, ok := cmplxHypergeometricPFQ([]complex128{0.5, 1}, []complex128{1.5}, -3); !ok || !pfqClose(v, complex(math.Atan(math.Sqrt(3))/math.Sqrt(3), 0), 1e-12) {
		t.Fatalf("2F1 outside the disc = %v (ok=%v)", v, ok)
	}
}

// E_nu of a non-integer order (NIST 8.19.2: E_nu(z) = int_1^inf e^(-z t) t^(-nu) dt, here as
// int_0^1 e^(-z/s) s^(nu-2) ds) and Euler's constant (NIST 5.2.3 against 6.6.2: E_1(1) + Ein... = psi).
func TestExpIntRealOrderAndEulerGamma(t *testing.T) {
	for _, nu := range []float64{2.5, 3.5, 2.25} {
		for _, z := range []complex128{0.8, 2 + 1i, 1.5 - 2i} {
			want := pfqQuadrature(func(s float64) complex128 {
				return cmplx.Exp(-z/complex(s, 0)) * complex(math.Pow(s, nu-2), 0)
			})
			got, ok := cmplxExpIntERealOrder(nu, z)
			if !ok || !pfqClose(got, want, 1e-9) {
				t.Fatalf("E_%v(%v) = %v (ok=%v), quadrature %v", nu, z, got, ok, want)
			}
		}
	}
	parsed, _ := parser.Parse("Ei(-3/2, b*x) + EulerGamma")
	env := map[string]complex128{"x": 0.7 + 0.2i, "b": 1.1}
	v, err := cdEval(parsed, "x", env)
	if err != nil {
		t.Fatal(err)
	}
	h := complex(1e-5, 0)
	env["x"] += h
	up, _ := cdEval(parsed, "x", env)
	env["x"] -= 2 * h
	down, _ := cdEval(parsed, "x", env)
	if fd := (up.v - down.v) / (2 * h); !pfqClose(v.d, fd, 1e-8) {
		t.Fatalf("D E_nu: %v against %v", v.d, fd)
	}
	// gamma = -psi(1) (NIST 5.4.12).
	psi, _ := cmplxPolyGamma(0, 1)
	if math.Abs(real(psi)+eulerGammaConstant) > 1e-13 {
		t.Fatalf("EulerGamma %v against -psi(1) %v", eulerGammaConstant, -real(psi))
	}
	if names := collectFreeParams(parsed, "x"); len(names) != 1 || names[0] != "b" {
		t.Fatalf("free parameters %v", names)
	}
}
