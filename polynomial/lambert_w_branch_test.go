package polynomial

import (
	"math"
	"math/big"
	"testing"
)

func TestLambertWPrincipalSeed(t *testing.T) {
	for _, y := range []float64{0, -1e-20, -1e-13, -1e-8} {
		if lambertWPrincipalRegion(-1/math.E, complex(-1, y), true) {
			t.Errorf("accepted cut seed with Im = %g", y)
		}
	}
	for _, x := range []float64{-1 / math.E, math.Nextafter(-1/math.E, -1), -0.4, -1, -10} {
		w, ok := lambertWSeed(complex(x, 0), true)
		if !ok || imag(w) <= 0 {
			t.Errorf("seed at %g: %v, ok=%v", x, w, ok)
		}
	}
}

func TestLambertWBranchPoint(t *testing.T) {
	const prec = 256
	check := func(z bigC, sign int) {
		t.Helper()
		w, ok := bigLambertW(z, prec)
		if !ok {
			t.Fatalf("declined %v + %vi", z.re, z.im)
		}
		if w.im.Sign() != sign || sign == 0 && w.re.Cmp(big.NewFloat(-1)) <= 0 {
			t.Errorf("wrong sheet at %v + %vi: %v + %vi", z.re, z.im, w.re, w.im)
		}
		exp, ok := bigCExp(w, prec)
		if !ok || w.mul(exp).sub(z).log2Abs() > -245 {
			t.Errorf("bad residual for %v + %vi", z.re, z.im)
		}
	}
	x := float64(-1 / math.E)
	check(newBigC(prec, complex(x, 0)), 1)
	check(newBigC(prec, complex(math.Nextafter(x, -1), 0)), 1)
	check(newBigC(prec, complex(math.Nextafter(x, 0), 0)), 0)
	// Both sides round to the same float64. Also approach the cut from
	// above and below, with perturbations too small for float64 addition.
	bp, ok := bigCExp(bigCInt(prec, -1), prec)
	if !ok {
		t.Fatal("exp(-1)")
	}
	bp.re.Neg(bp.re)
	for _, bits := range []int{80, 160, 230} {
		h := new(big.Float).SetPrec(prec).SetMantExp(big.NewFloat(1), -bits)
		left := bp.sub(bigC{h, bigCInt(prec, 0).im})
		right := bp.add(bigC{h, bigCInt(prec, 0).im})
		check(left, 1)
		check(right, 0)
		check(bigC{left.re, h}, 1)
		check(bigC{left.re, new(big.Float).Neg(h)}, -1)
	}
}
