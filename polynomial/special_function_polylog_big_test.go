package polynomial

import (
	"fmt"
	"math/cmplx"
	"testing"
)

// The 256-bit polylogarithm agrees with the float64 evaluator on both sides of the unit circle, and
// satisfies Li_2(z)+Li_2(1/z) = -pi^2/6 - log(-z)^2/2 (NIST 25.12.4) to 1e-70.
func TestBigPolylogAgreesWithFloat(t *testing.T) {
	env, _ := newRsBigEnv(nil)
	pts := []complex128{0.3 + 0.1i, -0.4 + 0.2i, 0.7 - 0.5i, 3 + 1i, -2.5 - 0.7i, 0.2 + 5i, -30 + 2i, 1.4 - 0.3i}
	for _, s := range []int{2, 3, 4, 5} {
		for _, z := range pts {
			zb, _ := rsBigFromComplex(z)
			got, ok := env.bigPolylog(s, zb)
			if !ok {
				t.Fatalf("s=%d z=%v unavailable", s, z)
			}
			want, err := cdEval(mustParseOrNil(fmt.Sprintf("polylog(%d, x)", s)), "x", map[string]complex128{"x": z})
			if err != nil {
				t.Fatal(err)
			}
			g, _ := got.c128()
			if cmplx.Abs(g-want.v) > 1e-12*(1+cmplx.Abs(want.v)) {
				t.Errorf("s=%d z=%v big=%v float=%v", s, z, g, want.v)
			}
		}
	}
	for _, z := range pts[:5] {
		zb, _ := rsBigFromComplex(z)
		a, _ := env.bigPolylog(2, zb)
		inv, _ := rsBigDiv(rsBigOne(), zb)
		b, _ := env.bigPolylog(2, inv)
		lg, _ := env.bigLog(rsBigNeg(zb))
		pi := rsTransConsts().pi
		rhs := rsBigSub(rsBigReal(rsBFloat().Quo(rsBFloat().Mul(pi, pi), rsBFloat().SetInt64(-6))),
			rsBigScale(rsBigMul(lg, lg), rsBFloat().SetFloat64(0.5)))
		diff := rsBigSub(rsBigAdd(a, b), rhs)
		d, _ := rsBigAbs(diff).Float64()
		if d > 1e-70 {
			t.Errorf("Li2 inversion identity off by %g at %v", d, z)
		}
	}
}
