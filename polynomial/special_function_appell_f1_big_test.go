package polynomial

import (
	"math"
	"math/cmplx"
	"testing"
)

// The 256-bit F1 must agree with the float64 evaluator where that is accurate, and with the Euler integral
// F1 = al * Int_0^1 v^(al-1) (1-vX)^(-be) (1-vY)^(-bp) dv (NIST 16.15.1 with gamma - al = 1, Re al > 0),
// computed here by composite Gauss-Legendre on a graded mesh.
func eulerF1(al, be, bp float64, X, Y complex128) complex128 {
	nodes := []float64{-0.9061798459386640, -0.5384693101056831, 0, 0.5384693101056831, 0.9061798459386640}
	weights := []float64{0.2369268850561891, 0.4786286704993665, 0.5688888888888889, 0.4786286704993665, 0.2369268850561891}
	// v = u^q removes the endpoint singularity v^(al-1): dv = q u^(q-1) du, integrand v^(al-1) -> u^(q al - q) q u^(q-1).
	q := math.Ceil(8 / al)
	const panels = 400
	var sum complex128
	for p := 0; p < panels; p++ {
		lo, hi := float64(p)/panels, float64(p+1)/panels
		for i, xn := range nodes {
			u := lo + (hi-lo)*(xn+1)/2
			v := math.Pow(u, q)
			f := complex(q*math.Pow(u, q*al-1), 0) * cmplx.Pow(1-complex(v, 0)*X, complex(-be, 0)) * cmplx.Pow(1-complex(v, 0)*Y, complex(-bp, 0))
			sum += complex(weights[i]*(hi-lo)/2, 0) * f
		}
	}
	return complex(al, 0) * sum
}

func TestBigAppellF1AgainstFloatAndEuler(t *testing.T) {
	cases := []struct {
		al, be, bp float64
		X, Y       complex128
	}{
		{2.5, -1.3, 0.7, 0.3 + 0.1i, -0.4 + 0.2i},
		{1.5, 0.9, -2.2, 0.9 + 0.05i, 1.7 + 0.4i},
		{3.3, -2.0, 1.0, 0.99 + 0.02i, 1.98 + 0.03i},
		{0.7, 1.5, 1.5, -0.8 + 0.6i, 0.3 - 0.9i},
	}
	for _, c := range cases {
		big, ok := bigAppellF1G1(newBigC(256, complex(c.al, 0)), newBigC(256, complex(c.be, 0)), newBigC(256, complex(c.bp, 0)),
			newBigC(256, c.X), newBigC(256, c.Y), 256)
		if !ok {
			t.Fatalf("declined %+v", c)
		}
		want := eulerF1(c.al, c.be, c.bp, c.X, c.Y)
		got := big.complex128()
		if cmplx.Abs(got-want) > 1e-9*math.Max(1, cmplx.Abs(want)) {
			t.Errorf("%+v: big %v, Euler integral %v", c, got, want)
		}
		if f, ok2 := cmplxAppellF1Gamma1(c.al, c.be, c.bp, c.X, c.Y); ok2 && cmplx.Abs(f-got) > 1e-9*math.Max(1, cmplx.Abs(got)) {
			t.Errorf("%+v: big %v, float64 %v", c, got, f)
		}
	}
}

func TestBigAppellF1DeclinesOnCut(t *testing.T) {
	_, ok := bigAppellF1G1(newBigC(256, 2), newBigC(256, 1), newBigC(256, 1), newBigC(256, 1.5), newBigC(256, 0.2), 256)
	if ok {
		t.Fatal("X on the cut [1,inf) must decline")
	}
}
