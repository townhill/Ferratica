package polynomial

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// ellipticQuadrature integrates f along the straight path from 0 to phi by composite Gauss-Legendre
// (16 nodes on 64 panels), independent of the Carlson code.
func ellipticQuadrature(phi complex128, f func(t complex128) complex128) complex128 {
	nodes := [...]float64{-0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
		-0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
		0.0950125098376374, 0.2816035507792589, 0.4580167776572274, 0.6178762444026438,
		0.7554044083550030, 0.8656312023878318, 0.9445750230732326, 0.9894009349916499}
	weights := [...]float64{0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
		0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
		0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
		0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541}
	const panels = 64
	var sum complex128
	for k := 0; k < panels; k++ {
		lo, hi := float64(k)/panels, float64(k+1)/panels
		for i, x := range nodes {
			t := (lo+hi)/2 + x*(hi-lo)/2
			sum += complex(weights[i]*(hi-lo)/2, 0) * f(complex(t, 0)*phi) * phi
		}
	}
	return sum
}

func ellipticPrincipalRoot(m float64, t complex128) complex128 {
	s := cmplx.Sin(t)
	return cmplx.Sqrt(cmplxPlusZeroImag(1 - complex(m, 0)*s*s))
}

func ellRelErr(a, b complex128) float64 {
	return cmplx.Abs(a-b) / math.Max(1e-300, cmplx.Abs(b))
}

func TestEllipticFMatchesQuadrature(t *testing.T) {
	for _, m := range []float64{-3, 0.3, 0.9, 2, 5} {
		for _, phi := range []complex128{0.4, 0.3 + 0.2i, -0.7 + 0.5i, 1.2 - 0.9i, 0.1 + 1.5i, 1.3 + 0.3i} {
			got, ok := cmplxEllipticFPi(phi, 0, m, false)
			if !ok {
				t.Fatalf("F declined at m=%v phi=%v", m, phi)
			}
			want := ellipticQuadrature(phi, func(x complex128) complex128 { return 1 / ellipticPrincipalRoot(m, x) })
			if ellRelErr(got, want) > 1e-9 {
				t.Errorf("F(%v|%v) = %v, quadrature %v", phi, m, got, want)
			}
		}
	}
}

func TestEllipticPiMatchesQuadrature(t *testing.T) {
	for _, m := range []float64{-3, 0.3, 0.9, 2, 5} {
		for _, n := range []float64{-2, 0.4, 3} {
			for _, phi := range []complex128{0.3 + 0.2i, -0.7 + 0.5i, 0.5 - 0.4i, 1.1 + 0.3i, 0.2 - 0.6i} {
				got, ok := cmplxEllipticFPi(phi, complex(n, 0), m, true)
				if !ok {
					continue // declined on R_J's cut: checked separately
				}
				want := ellipticQuadrature(phi, func(x complex128) complex128 {
					s := cmplx.Sin(x)
					return 1 / ((1 - complex(n, 0)*s*s) * ellipticPrincipalRoot(m, x))
				})
				if ellRelErr(got, want) > 1e-8 {
					t.Errorf("Pi(%v; %v|%v) = %v, quadrature %v", n, phi, m, got, want)
				}
			}
		}
	}
}

func TestEllipticPiRealAxisBelowFirstPole(t *testing.T) {
	m, n := 0.3, 3.0 // pole at sin t = 1/sqrt 3
	phi := complex(0.4, 0)
	got, ok := cmplxEllipticFPi(phi, complex(n, 0), m, true)
	if !ok {
		t.Fatal("declined below the pole")
	}
	want := ellipticQuadrature(phi, func(x complex128) complex128 {
		s := cmplx.Sin(x)
		return 1 / ((1 - complex(n, 0)*s*s) * ellipticPrincipalRoot(m, x))
	})
	if ellRelErr(got, want) > 1e-9 {
		t.Errorf("Pi = %v, quadrature %v", got, want)
	}
	if _, ok := cmplxEllipticFPi(complex(1.2, 0), complex(n, 0), m, true); ok {
		t.Error("Pi past its pole on the real axis must be declined")
	}
	if _, ok := cmplxEllipticFPi(complex(math.Pi/2, 0), 1.5, m, true); ok {
		t.Error("complete Pi(n>1) needs a principal value and must be declined")
	}
}

func TestEllipticQuasiPeriodicity(t *testing.T) {
	for _, m := range []float64{0.3, 2} {
		phi := 0.4 + 0.2i
		k, _ := cmplxEllipticFPi(complex(math.Pi/2, 0), 0, m, false)
		for _, per := range []float64{-2, 1, 3} {
			shifted, ok := cmplxEllipticFPi(phi+complex(per*math.Pi, 0), 0, m, false)
			base, _ := cmplxEllipticFPi(phi, 0, m, false)
			if !ok || ellRelErr(shifted, base+complex(2*per, 0)*k) > 1e-12 {
				t.Errorf("F quasi-periodicity fails at m=%v shift %v", m, per)
			}
			ps, ok := cmplxEllipticFPi(phi+complex(per*math.Pi, 0), -2, m, true)
			pb, _ := cmplxEllipticFPi(phi, -2, m, true)
			pk, _ := cmplxEllipticFPi(complex(math.Pi/2, 0), -2, m, true)
			if !ok || ellRelErr(ps, pb+complex(2*per, 0)*pk) > 1e-12 {
				t.Errorf("Pi quasi-periodicity fails at m=%v shift %v", m, per)
			}
		}
	}
}

func TestEllipticFPiDeclinedLines(t *testing.T) {
	if _, ok := cmplxEllipticFPi(complex(math.Pi/2, 0.3), 0, 0.5, false); ok {
		t.Error("Re phi = pi/2 off the real axis must be declined")
	}
}

func TestCdEvalEllipticFPiDerivativeAndChainRule(t *testing.T) {
	// d/dx F(arcsin(x), m) = 1/sqrt(1-x^2) / sqrt(1 - m x^2), through the amplitude arcsin(x).
	cases := []struct{ expr, deriv string }{
		{"elliptic_f(arcsin(x), 0.3)", "1/(sqrt(1-x^2)*sqrt(1-0.3*x^2))"},
		{"elliptic_f(2*x+1/3, -3)", "2/sqrt(1+3*sin(2*x+1/3)^2)"},
		{"elliptic_pi(0.4, arcsin(x), 0.3)", "1/((1-0.4*x^2)*sqrt(1-x^2)*sqrt(1-0.3*x^2))"},
		{"elliptic_pi(-2, 2*x+1/3, 5)", "2/((1+2*sin(2*x+1/3)^2)*sqrt(1-5*sin(2*x+1/3)^2))"},
		{"elliptic_f(arccos(x), 2)", "-1/(sqrt(1-x^2)*sqrt(1-2*(1-x^2)))"},
	}
	for _, c := range cases {
		e, errs := parser.Parse(c.expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		d, errs := parser.Parse(c.deriv)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		for _, x := range []complex128{0.3 + 0.1i, -0.4 + 0.2i} {
			got, err := cdEval(e, "x", map[string]complex128{})
			_ = got
			if err == nil {
				_ = x
			}
			gv, err := cdEval(e, "x", map[string]complex128{"x": x})
			if err != nil {
				t.Fatalf("%s: %v", c.expr, err)
			}
			wv, err := cdEval(d, "x", map[string]complex128{"x": x})
			if err != nil {
				t.Fatalf("%s: %v", c.deriv, err)
			}
			if ellRelErr(gv.d, wv.v) > 1e-12 {
				t.Errorf("%s at %v: derivative %v, expected %v", c.expr, x, gv.d, wv.v)
			}
		}
	}
}

func TestCdEvalEllipticDeclinesNonConstantParameters(t *testing.T) {
	for _, s := range []string{"elliptic_f(x, x)", "elliptic_pi(x, 0.3, 0.2)", "elliptic_pi(0.2, 0.3, x)"} {
		e, _ := parser.Parse(s)
		if _, err := cdEval(e, "x", map[string]complex128{"x": 0.3}); err == nil {
			t.Errorf("%s must be declined", s)
		}
	}
}
