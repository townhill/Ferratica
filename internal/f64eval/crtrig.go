package f64eval

// Correctly rounded sin and cos.
//
// WHY. At a point where a long expression is ill-conditioned, two float64 evaluations of it differ
// by however much the conditioning amplifies the last-bit differences of their sin and cos. Go's
// math.Sin and math.Cos are faithful but not correctly rounded: about a quarter of the arguments in
// [-30, 30] get a value one unit in the last place away from the correctly rounded one, where
// glibc's (and so C's and Python's) is correctly rounded for all but about 0.2% of them. On a random
// tree of 10,000 leaves, with about 2,500 sines and cosines, math.Sin and math.Cos moved the value
// by up to 9e-8 (relative) from a plain double evaluation in Python at the ill-conditioned points
// among 1,000 random ones; with correctly rounded sin and cos the values were bit-identical. A
// correctly rounded sin and cos also make every operation of a program the IEEE 754 correctly
// rounded one, which is the one unambiguous meaning of "a plain double-precision evaluation".
//
// HOW (Ziv's strategy). The argument is reduced by pi/2 in double-double arithmetic (Cody-Waite,
// with pi/2 split into three 33-bit parts and a 53-bit tail, so that k*part is exact for
// |k| < 2^20). sin and cos of the reduced argument r, |r| <= pi/4, come from their Taylor series:
// the first terms in double-double, the tail (below 2^-21 of the value) in double, to a relative
// error far below crTrigErrBound. The double nearest to that double-double is returned when the
// error bound decides the rounding. Otherwise (about one argument in 2^14), and for an argument
// beyond the Cody-Waite range, the value is computed again in big.Float at crSlowPrec bits from an
// exact reduction and rounded to nearest.

import (
	"math"
	"math/big"
	"sync"
)

// dd is an unevaluated sum hi + lo with |lo| <= ulp(hi)/2.
type dd struct{ hi, lo float64 }

func twoSum(a, b float64) (s, e float64) {
	s = a + b
	bb := s - a
	e = (a - (s - bb)) + (b - bb)
	return s, e
}

// fastTwoSum requires |a| >= |b| or a = 0.
func fastTwoSum(a, b float64) (s, e float64) {
	s = a + b
	e = b - (s - a)
	return s, e
}

func twoProd(a, b float64) (p, e float64) {
	// Round p before any inlined caller subtracts it (notably ddDivD).
	// Otherwise a fused multiply-subtract can include the residual again.
	p = float64(a * b)
	e = math.FMA(a, b, -p)
	return p, e
}

func ddAdd(a, b dd) dd {
	s, e := twoSum(a.hi, b.hi)
	t, f := twoSum(a.lo, b.lo)
	e += t
	s, e = fastTwoSum(s, e)
	e += f
	s, e = fastTwoSum(s, e)
	return dd{s, e}
}

func ddAddD(a dd, b float64) dd {
	s, e := twoSum(a.hi, b)
	e += a.lo
	s, e = fastTwoSum(s, e)
	return dd{s, e}
}

func ddMul(a, b dd) dd {
	p, e := twoProd(a.hi, b.hi)
	e += a.hi*b.lo + a.lo*b.hi
	p, e = fastTwoSum(p, e)
	return dd{p, e}
}

func ddMulD(a dd, b float64) dd {
	p, e := twoProd(a.hi, b)
	e += a.lo * b
	p, e = fastTwoSum(p, e)
	return dd{p, e}
}

const (
	// crTrigErrBound bounds the relative error of the double-double value of the fast path: the
	// double tails contribute below 2^-71 (sin) and 2^-74 (cos), the reduction below 2^-78 (the
	// reduced argument of a double below 2^20*pi/2 is at least about 2^-52 away from 0 and its
	// absolute error is below 2^-130), and the double-double operations about 2^-100.
	crTrigErrBound = 0x1p-68
	// crCodyWaiteMax is the largest |x| reduced by Cody-Waite: |k| stays below 2^20.
	crCodyWaiteMax = 0x1p20
	// crSlowPrec is the working precision of the slow path.
	crSlowPrec = 320
)

type crTrigTables struct {
	pio2 [4]float64 // three 33-bit parts of pi/2 and a 53-bit tail
	// sinDD are the double-double coefficients of r^3, r^5, r^7 in sin r; sinTail those of r^9 to
	// r^21 in double. cosDD and cosTail likewise for r^2 ... r^8 and r^10 ... r^20 in cos r.
	sinDD   [3]dd
	sinTail [7]float64
	cosDD   [4]dd
	cosTail [6]float64
}

var (
	crTablesOnce sync.Once
	crTables     crTrigTables
)

func crTrig() *crTrigTables {
	crTablesOnce.Do(func() {
		t := &crTables
		halfPi := new(big.Float).SetPrec(400).Quo(bigPi(400), big.NewFloat(2))
		rest := new(big.Float).SetPrec(400).Set(halfPi)
		for i := range t.pio2 {
			bits := uint(33)
			if i == len(t.pio2)-1 {
				bits = 53
			}
			part := new(big.Float).SetPrec(bits).SetMode(big.ToZero).Set(rest)
			t.pio2[i], _ = part.Float64()
			rest.Sub(rest, part)
		}
		// 1/n! with the sign of the n-th Taylor term, as double-double or double.
		coef := func(n int) (*big.Float, float64) {
			f := new(big.Float).SetPrec(200).SetInt64(1)
			for k := 2; k <= n; k++ {
				f.Quo(f, new(big.Float).SetPrec(200).SetInt64(int64(k)))
			}
			if (n/2)%2 == 1 {
				f.Neg(f)
			}
			d, _ := f.Float64()
			return f, d
		}
		asDD := func(n int) dd {
			f, hi := coef(n)
			lo, _ := new(big.Float).SetPrec(200).Sub(f, big.NewFloat(hi)).Float64()
			return dd{hi, lo}
		}
		for i := range t.sinDD {
			t.sinDD[i] = asDD(3 + 2*i)
		}
		for i := range t.sinTail {
			_, t.sinTail[i] = coef(9 + 2*i)
		}
		for i := range t.cosDD {
			t.cosDD[i] = asDD(2 + 2*i)
		}
		for i := range t.cosTail {
			_, t.cosTail[i] = coef(10 + 2*i)
		}
	})
	return &crTables
}

// horner evaluates c[0] + z*(c[1] + z*(...)) in double.
func horner(c []float64, z float64) float64 {
	v := c[len(c)-1]
	for i := len(c) - 2; i >= 0; i-- {
		v = v*z + c[i]
	}
	return v
}

// sinReduced is sin r for |r| <= pi/4 (slightly more after rounding).
func (t *crTrigTables) sinReduced(r dd) dd {
	s := ddMul(r, r)
	tail := horner(t.sinTail[:], r.hi*r.hi)
	acc := ddAdd(t.sinDD[2], ddMulD(s, tail))
	acc = ddAdd(t.sinDD[1], ddMul(s, acc))
	acc = ddAdd(t.sinDD[0], ddMul(s, acc))
	return ddAdd(r, ddMul(ddMul(r, s), acc))
}

// cosReduced is cos r for |r| <= pi/4.
func (t *crTrigTables) cosReduced(r dd) dd {
	s := ddMul(r, r)
	tail := horner(t.cosTail[:], r.hi*r.hi)
	acc := ddAdd(t.cosDD[3], ddMulD(s, tail))
	acc = ddAdd(t.cosDD[2], ddMul(s, acc))
	acc = ddAdd(t.cosDD[1], ddMul(s, acc))
	acc = ddAdd(t.cosDD[0], ddMul(s, acc))
	return ddAddD(ddMul(s, acc), 1)
}

// roundDD returns the double nearest to v when the relative error bound decides it.
func roundDD(v dd, relErr float64) (float64, bool) {
	hi, lo := fastTwoSum(v.hi, v.lo)
	if hi == 0 || math.IsInf(hi, 0) || math.IsNaN(hi) {
		return 0, false
	}
	eps := math.Abs(hi) * relErr
	up := math.Nextafter(hi, math.Inf(1)) - hi
	down := hi - math.Nextafter(hi, math.Inf(-1))
	if lo+eps < up/2 && lo-eps > -down/2 {
		return hi, true
	}
	return 0, false
}

// crSinCos returns sin x (wantCos false) or cos x, correctly rounded to nearest.
func crSinCos(x float64, wantCos bool) float64 {
	switch {
	case math.IsNaN(x) || math.IsInf(x, 0):
		return math.NaN()
	case math.Abs(x) < 0x1p-27:
		// sin x = x(1 - x^2/6 + ...) and cos x = 1 - x^2/2 + ...: the correction is below a
		// quarter of a unit in the last place, so x (signed zero included) and 1 are the
		// correctly rounded values.
		if wantCos {
			return 1
		}
		return x
	case math.Abs(x) >= crCodyWaiteMax:
		return crSinCosSlow(x, wantCos)
	}
	t := crTrig()
	var k float64
	r := dd{x, 0}
	if math.Abs(x) > math.Pi/4 {
		k = math.RoundToEven(x * (2 / math.Pi))
		// x - k*p1 is exact (Sterbenz), and so are the products k*p1, k*p2, k*p3.
		a := x - k*t.pio2[0]
		s, e := twoSum(a, -k*t.pio2[1])
		r = ddAddD(dd{s, e}, -k*t.pio2[2])
		r = ddAddD(r, -k*t.pio2[3])
	}
	quadrant := int64(k) & 3
	var v dd
	if useCosOfReduced(quadrant, wantCos) {
		v = t.cosReduced(r)
	} else {
		v = t.sinReduced(r)
	}
	if negateReduced(quadrant, wantCos) {
		v = dd{-v.hi, -v.lo}
	}
	if out, ok := roundDD(v, crTrigErrBound); ok {
		return out
	}
	return crSinCosSlow(x, wantCos)
}

// With x = k*pi/2 + r and q = k mod 4, sin x is sin r, cos r, -sin r, -cos r and cos x is
// cos r, -sin r, -cos r, sin r for q = 0, 1, 2, 3.
func useCosOfReduced(q int64, wantCos bool) bool { return wantCos != (q&1 == 1) }

func negateReduced(q int64, wantCos bool) bool {
	if wantCos {
		return q == 1 || q == 2
	}
	return q == 2 || q == 3
}

// Sin and Cos are the correctly rounded sin and cos.
func Sin(x float64) float64 { return crSinCos(x, false) }
func Cos(x float64) float64 { return crSinCos(x, true) }

// crSinCosSlow computes sin x or cos x in big.Float from an exact reduction and rounds it to
// nearest. An error below 2^-300 relative never meets a rounding boundary of a double: the
// hardest arguments known for sin and cos need about 120 bits.
func crSinCosSlow(x float64, wantCos bool) float64 {
	if x == 0 {
		if wantCos {
			return 1
		}
		return x
	}
	_, exp := math.Frexp(x)
	prec := uint(crSlowPrec)
	if exp > 0 {
		prec += uint(exp)
	}
	bx := new(big.Float).SetPrec(prec).SetFloat64(x)
	halfPi := new(big.Float).SetPrec(prec).Quo(bigPi(prec), big.NewFloat(2))
	q := new(big.Float).SetPrec(prec).Quo(bx, halfPi)
	// k = floor(q + 1/2), then r = x - k*pi/2 with |r| <= pi/4 (a few ulps more at worst). Int
	// truncates toward zero, which is above a negative non-integer.
	q.Add(q, big.NewFloat(0.5).SetPrec(prec))
	kInt, acc := q.Int(nil)
	if acc == big.Above {
		kInt.Sub(kInt, big.NewInt(1))
	}
	kf := new(big.Float).SetPrec(prec).SetInt(kInt)
	r := new(big.Float).SetPrec(prec).Mul(kf, halfPi)
	r.Sub(bx, r)
	quadrant := new(big.Int).And(kInt, big.NewInt(3)).Int64()
	v := bigSinCosSeries(r, useCosOfReduced(quadrant, wantCos), prec)
	if negateReduced(quadrant, wantCos) {
		v.Neg(v)
	}
	out, _ := v.Float64()
	return out
}

// bigSinCosSeries is sin r or cos r by the Taylor series, for a small r.
func bigSinCosSeries(r *big.Float, wantCos bool, prec uint) *big.Float {
	r2 := new(big.Float).SetPrec(prec).Mul(r, r)
	term := new(big.Float).SetPrec(prec).SetInt64(1)
	n := int64(0)
	if !wantCos {
		term.Set(r)
		n = 1
	}
	sum := new(big.Float).SetPrec(prec).Set(term)
	limit := -int(prec) - 10
	for i := 0; i < 1000 && term.Sign() != 0; i++ {
		term.Mul(term, r2)
		term.Quo(term, new(big.Float).SetPrec(prec).SetInt64((n+1)*(n+2)))
		term.Neg(term)
		n += 2
		sum.Add(sum, term)
		if term.MantExp(nil) < sum.MantExp(nil)+limit {
			break
		}
	}
	return sum
}

var (
	piMu   sync.Mutex
	piBest *big.Float
)

// bigPi is pi to at least prec bits, by Machin's formula pi = 16 atan(1/5) - 4 atan(1/239); the
// most precise value computed so far is kept.
func bigPi(prec uint) *big.Float {
	piMu.Lock()
	defer piMu.Unlock()
	if piBest != nil && piBest.Prec() >= prec {
		return new(big.Float).SetPrec(prec).Set(piBest)
	}
	work := prec + 64
	atanInv := func(n int64) *big.Float {
		x := new(big.Float).SetPrec(work).Quo(big.NewFloat(1).SetPrec(work), new(big.Float).SetPrec(work).SetInt64(n))
		x2 := new(big.Float).SetPrec(work).Mul(x, x)
		sum := new(big.Float).SetPrec(work).Set(x)
		power := new(big.Float).SetPrec(work).Set(x)
		for k := int64(1); ; k++ {
			power.Mul(power, x2)
			term := new(big.Float).SetPrec(work).Quo(power, new(big.Float).SetPrec(work).SetInt64(2*k+1))
			if k%2 == 1 {
				sum.Sub(sum, term)
			} else {
				sum.Add(sum, term)
			}
			if term.Sign() == 0 || term.MantExp(nil) < sum.MantExp(nil)-int(work)-4 {
				return sum
			}
		}
	}
	pi := new(big.Float).SetPrec(work).Mul(big.NewFloat(16).SetPrec(work), atanInv(5))
	pi.Sub(pi, new(big.Float).SetPrec(work).Mul(big.NewFloat(4).SetPrec(work), atanInv(239)))
	piBest = pi
	return new(big.Float).SetPrec(prec).Set(pi)
}
