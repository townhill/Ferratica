package ball

import (
	"fmt"
	"math"
	"math/big"
	"testing"
	"time"
)

func zeroAt(t *testing.T, second bool, nu float64, k int64, prec uint) Real {
	t.Helper()
	c := NewCtx(prec, 1<<40)
	var v Complex
	if stopped := Catch(func() {
		if second {
			v = c.BesselYZero(FromReal(Float(nu)), FromInt(k))
		} else {
			v = c.BesselJZero(FromReal(Float(nu)), FromInt(k))
		}
	}); stopped != nil {
		t.Fatalf("zero %d of order %v (Y: %v): %v", k, nu, second, stopped)
	}
	return v.Re
}

// TestBesselZeroIndex counts the zeros in another way: below the k-th zero, the function changes its sign k-1 times on a
// grid. Two zeros of J_nu or Y_nu of one order are more than 2.9 apart for |nu| <= 1/2 and more than pi otherwise (Sturm's
// comparison theorem for sqrt(x)*J), so that a grid of step 1 separates them, and that of step x/2 the first ones.
func TestBesselZeroIndex(t *testing.T) {
	const count = 25
	for _, nu := range []float64{0, 0.25, 0.5, 1, 1.5, 2, 3, 7.3, 20, 50, -0.25, -0.5, -0.75, -1, -2.5, -3.2, -7} {
		for _, second := range []bool{false, true} {
			t.Run(fmt.Sprintf("%v,%v", nu, second), func(t *testing.T) {
				t.Parallel()
				c := NewCtx(80, 1<<40)
				f := Ctx.BesselJ
				if second {
					f = Ctx.BesselY
				}
				var zeros []float64
				for k := int64(1); k <= count; k++ {
					zeros = append(zeros, zeroAt(t, second, nu, k, 64).approx())
				}
				sign := func(x float64) int {
					s, known := f(c, FromReal(Float(nu)), FromReal(Float(x))).Re.sign()
					if !known {
						t.Fatalf("no sign at %v", x)
					}
					return s
				}
				found := 0
				x := 1e-9
				last := sign(x)
				for x < zeros[count-1]+0.5 {
					step := math.Min(1, x/4)
					if s := sign(x + step); s != last {
						last = s
						if found < count && (zeros[found] < x || zeros[found] > x+step) {
							t.Errorf("zero %d is %v, not between %v and %v", found+1, zeros[found], x, x+step)
						}
						found++
					}
					x += step
				}
				if found != count {
					t.Errorf("%d changes of sign up to zero %d", found, count)
				}
			})
		}
	}
}

// TestBesselZeroKnown: orders whose zeros have a formula, large indices, and McMahon's expansion (NIST 10.21.19).
func TestBesselZeroKnown(t *testing.T) {
	for _, tc := range []struct {
		nu     float64
		second bool
		shift  float64 // the zero is (k + shift)*pi
	}{{0.5, false, 0}, {0.5, true, -0.5}, {-0.5, false, -0.5}, {-0.5, true, 0}} {
		for _, k := range []int64{1, 2, 17, 1000, 1000000} {
			got := zeroAt(t, tc.second, tc.nu, k, 200)
			w := NewCtx(300, 1<<40)
			want := w.mul(w.pi(), w.add(Int(k), Float(tc.shift)))
			if !overlap(got, want) || got.rad.log2() > float64(got.mid.MantExp(nil))-190 {
				t.Errorf("order %v, zero %d: %s ± %v", tc.nu, k, got.mid.Text('g', 40), got.rad.float())
			}
		}
	}
	for _, nu := range []float64{0, 1, 5, 50, 200} {
		for _, second := range []bool{false, true} {
			for _, k := range []int64{1000, 100000, 1000000000} {
				a := (float64(k) + nu/2 - 0.25) * math.Pi
				if second {
					a -= math.Pi / 2
				}
				mu := 4 * nu * nu
				want := a - (mu-1)/(8*a) - 4*(mu-1)*(7*mu-31)/(3*math.Pow(8*a, 3))
				if nu == 200 && k == 1000 {
					continue // not yet in the reach of the expansion
				}
				if got := zeroAt(t, second, nu, k, 100).approx(); math.Abs(got-want) > 0.01+1e-9*want {
					t.Errorf("order %v, Y %v, zero %d: %v, expansion %v", nu, second, k, got, want)
				}
			}
		}
	}
}

// TestBesselZeroDigits: more precision gives the same number, and the order may be a ball.
func TestBesselZeroDigits(t *testing.T) {
	for _, nu := range []float64{0, 1.0 / 3, 3, 50, -0.75} {
		for _, k := range []int64{1, 6, 300} {
			for _, second := range []bool{false, true} {
				short, long := zeroAt(t, second, nu, k, 90), zeroAt(t, second, nu, k, 700)
				if !overlap(short, long) || long.rad.log2() > float64(long.mid.MantExp(nil))-690 {
					t.Errorf("order %v, zero %d: %s and %s", nu, k, short.mid.Text('g', 30), long.mid.Text('g', 30))
				}
			}
		}
	}
	c := NewCtx(150, 1<<40)
	third := FromReal(c.Rat(big.NewRat(1, 3)))
	for _, order := range []Complex{third, third.Neg()} {
		if v := c.BesselJZero(order, FromInt(2)).Re; v.rad.log2() > -130 {
			t.Errorf("the order 1/3: radius %v", v.rad.float())
		}
	}
}

func TestBesselZeroDeclines(t *testing.T) {
	c := NewCtx(100, 1<<40)
	for _, tc := range []struct {
		nu, k Complex
		kind  Kind
	}{
		{FromInt(0), FromInt(0), Unsupported},
		{FromInt(0), FromInt(-2), Unsupported},
		{FromInt(0), FromReal(Float(1.5)), Unsupported},
		{FromInt(0), I(), Unsupported},
		{I(), FromInt(1), Unsupported},
		{FromInt(0), FromInt(1 << 50), Limit},
	} {
		stopped := Catch(func() { c.BesselJZero(tc.nu, tc.k) })
		if stopped == nil || stopped.Kind != tc.kind {
			t.Errorf("order %s, index %s: %v", text(tc.nu), text(tc.k), stopped)
		}
	}
}

func TestBesselZeroSpeed(t *testing.T) {
	for _, tc := range []struct {
		nu float64
		k  int64
	}{{0, 1}, {3, 5}, {50, 1}, {50, 1000}} {
		started := time.Now()
		v := zeroAt(t, false, tc.nu, tc.k, 256)
		t.Logf("order %v, zero %d: %s in %v", tc.nu, tc.k, v.mid.Text('g', 20), time.Since(started))
	}
}
