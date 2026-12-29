// Package ball computes with real and complex numbers that carry a proved error bound.
//
// A Real is a midpoint and a radius: the number it stands for lies within the radius of the midpoint. Every
// operation returns a ball that holds every value the operation can take on the balls it is given, with the
// rounding of its own arithmetic and the remainder of every truncated series included. So the digits on which
// both ends of a ball agree are digits of the exact value. Where the bounds come from is stated at each
// function; "NIST" is the NIST Handbook of Mathematical Functions (2010).
//
// A number known exactly has radius 0. A Complex keeps that apart for its two parts, so an imaginary part that
// is exactly 0 stays exactly 0, and a real argument on a branch cut is told from one near it.
//
// A function that cannot give a value stops: it panics with a *Stop, which Catch turns into an error. Its Kind
// says whether the value does not exist, or whether more precision may settle it.
package ball

import (
	"math"
	"math/big"
)

// Kind is why a computation stopped.
type Kind int

const (
	// Precision: the balls are too wide to decide a branch or to divide. More precision may settle it.
	Precision Kind = iota
	// Undefined: the function has no value there.
	Undefined
	// Limit: the value exists, but it takes more work or a larger number than the package allows.
	Limit
	// Unsupported: the package has no method for these arguments.
	Unsupported
)

// Stop is the error of a computation that gives no value.
type Stop struct {
	Kind   Kind
	Reason string
}

func (s *Stop) Error() string { return s.Reason }

func stop(kind Kind, reason string) { panic(&Stop{kind, reason}) }

// Catch runs f and returns the *Stop that ended it, or nil. Any other panic goes on.
func Catch(f func()) (stopped *Stop) {
	defer func() {
		if r := recover(); r != nil {
			s, ok := r.(*Stop)
			if !ok {
				panic(r)
			}
			stopped = s
		}
	}()
	f()
	return nil
}

// Ctx is the working precision in bits, with the work that is left. The precision is that of the midpoints; the
// result of a function can be less accurate, and its radius says how much.
type Ctx struct {
	Prec uint
	work *int64
}

// NewCtx is a context with a budget of work, in units of about one multiplication of 64-bit words.
func NewCtx(prec uint, work int64) Ctx { return Ctx{prec, &work} }

// Left is the work that is left, 0 once the budget is spent.
func (c Ctx) Left() int64 {
	if c.work == nil || *c.work < 0 {
		return 0
	}
	return *c.work
}

// more is the context with extra bits of precision and the same budget.
func (c Ctx) more(extra float64) Ctx {
	if extra < 0 || math.IsNaN(extra) {
		extra = 0
	}
	if extra > maxExtraBits {
		stop(Limit, "it takes more precision than evalf works with")
	}
	return Ctx{c.Prec + uint(extra) + 1, c.work}
}

// maxExtraBits bounds what one function may add to the precision to make up for cancellation.
const maxExtraBits = 1 << 21

// tick takes n multiplications of numbers of the working precision from the budget.
func (c Ctx) tick(n int) {
	if c.work == nil {
		return
	}
	words := int64(c.Prec/64) + 4
	*c.work -= int64(n) * words
	if words > 16 {
		*c.work -= int64(n) * words * int64(math.Sqrt(float64(words))-4) / 4
	}
	if *c.work < 0 {
		stop(Limit, "it takes more work than evalf allows")
	}
}

// ---- radii ----

// Mag is an upper bound f*2^e, 1/2 <= f < 1, or 0, or +Inf in f. Its operations round up.
type Mag struct {
	f float64
	e int
}

var infinite = Mag{math.Inf(1), 0}

func mag(f float64, e int) Mag {
	if f == 0 || math.IsInf(f, 0) {
		return Mag{math.Abs(f), 0}
	}
	g, k := math.Frexp(math.Abs(f))
	return Mag{g, e + k}
}

// pow2 is 2^e.
func pow2(e int) Mag { return Mag{0.5, e + 1} }

const (
	upward   = 1 + 0x1p-50
	downward = 1 - 0x1p-50
)

func (a Mag) isInf() bool { return math.IsInf(a.f, 1) }

func (a Mag) add(b Mag) Mag {
	if a.f == 0 || b.isInf() {
		return b
	}
	if b.f == 0 || a.isInf() {
		return a
	}
	if a.e < b.e {
		a, b = b, a
	}
	d := a.e - b.e
	if d > 60 {
		return mag(a.f*upward, a.e) // b < a*2^-59
	}
	return mag((a.f+math.Ldexp(b.f, -d))*upward, a.e)
}

func (a Mag) mul(b Mag) Mag {
	if a.f == 0 || b.f == 0 {
		return Mag{}
	}
	return mag(a.f*b.f*upward, a.e+b.e)
}

// div is a/b for a LOWER bound b of the divisor.
func (a Mag) div(b Mag) Mag {
	if b.f == 0 {
		return infinite
	}
	if a.f == 0 {
		return a
	}
	return mag(a.f/b.f*upward, a.e-b.e)
}

func (a Mag) sqrt() Mag {
	if a.f == 0 || a.isInf() {
		return a
	}
	if a.e%2 != 0 {
		a.f, a.e = a.f*2, a.e-1
	}
	return mag(math.Sqrt(a.f)*upward, a.e/2)
}

func (a Mag) cmp(b Mag) int {
	switch {
	case a.f == b.f && (a.e == b.e || a.f == 0 || a.isInf()):
		return 0
	case b.f == 0 || a.isInf():
		return 1
	case a.f == 0 || b.isInf():
		return -1
	case a.e != b.e:
		if a.e > b.e {
			return 1
		}
		return -1
	case a.f > b.f:
		return 1
	}
	return -1
}

func magMax(a, b Mag) Mag {
	if a.cmp(b) >= 0 {
		return a
	}
	return b
}

// log2 is the binary logarithm of the bound, for choosing sizes only.
func (a Mag) log2() float64 {
	if a.f == 0 {
		return math.Inf(-1)
	}
	return math.Log2(a.f) + float64(a.e)
}

// float is an upper bound as a float64, +Inf where it is too large for one.
func (a Mag) float() float64 {
	if a.f == 0 || a.isInf() {
		return a.f
	}
	if a.e > 1023 {
		return math.Inf(1)
	}
	if a.e < -1000 {
		return 0x1p-1000
	}
	return math.Ldexp(a.f, a.e)
}

// magFloat is an upper bound of a non-negative float64.
func magFloat(f float64) Mag { return mag(f*upward, 0) }

// magExp is an upper bound of e^x.
func magExp(x float64) Mag {
	if math.IsNaN(x) || x > 1e15 {
		return infinite
	}
	if x < -1e15 {
		x = -1e15
	}
	n := math.Floor(x / math.Ln2)
	// The error of x - n*ln2 is below |x|*2^-51.
	return mag(math.Exp(x-n*math.Ln2+math.Abs(x)*0x1p-50+0x1p-40), int(n))
}

func (a Mag) big() *big.Float {
	if a.f == 0 {
		return new(big.Float)
	}
	return new(big.Float).SetMantExp(big.NewFloat(a.f), a.e)
}

// ---- real balls ----

// Real is a real number within rad of mid.
type Real struct {
	mid *big.Float
	rad Mag
}

// Int is the integer n exactly.
func Int(n int64) Real { return Real{mid: new(big.Float).SetInt64(n)} }

// BigInt is the integer n exactly.
func BigInt(n *big.Int) Real { return Real{mid: new(big.Float).SetInt(n)} }

// Float is the float64 exactly.
func Float(f float64) Real { return Real{mid: new(big.Float).SetFloat64(f)} }

// Between is a ball that holds the numbers from lo to hi, which are finite.
func Between(lo, hi float64) Real {
	if lo == hi {
		return Float(lo)
	}
	mid := lo/2 + hi/2
	return Real{mid: new(big.Float).SetFloat64(mid), rad: magFloat(math.Max(hi-mid, mid-lo))}
}

// Rat is the rational number q, exactly where the working precision holds it.
func (c Ctx) Rat(q *big.Rat) Real {
	if q.IsInt() {
		return BigInt(q.Num())
	}
	return c.finish(c.float().SetRat(q), Mag{})
}

func (c Ctx) float() *big.Float { return new(big.Float).SetPrec(c.Prec) }

// finish is the ball around a result rounded once to nearest, with the radius r of the exact operation.
func (c Ctx) finish(z *big.Float, r Mag) Real {
	if z.IsInf() {
		return Real{new(big.Float), infinite}
	}
	if z.Acc() != big.Exact {
		if z.Sign() == 0 {
			r = r.add(pow2(big.MinExp)) // underflow
		} else {
			r = r.add(pow2(z.MantExp(nil) - int(z.Prec()) - 1)) // half a unit in the last place
		}
	}
	return Real{z, r}
}

// Mid is the midpoint. It must not be changed.
func (a Real) Mid() *big.Float { return a.mid }

// Exact reports a number known exactly.
func (a Real) Exact() bool { return a.rad.f == 0 }

// IsZero reports the number 0, known exactly.
func (a Real) IsZero() bool { return a.rad.f == 0 && a.mid.Sign() == 0 }

// ends are the two ends of the ball at the given precision, rounded outward.
func (a Real) ends(prec uint) (lo, hi *big.Float) {
	r := a.rad.big()
	lo = new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).Sub(a.mid, r)
	hi = new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Add(a.mid, r)
	return lo, hi
}

// Ends are the two ends of the ball, rounded outward. ok is false for a ball without a bound.
func (a Real) Ends() (lo, hi *big.Float, ok bool) {
	if a.rad.isInf() {
		return nil, nil, false
	}
	if a.rad.f == 0 {
		return a.mid, a.mid, true
	}
	lo, hi = a.ends(a.mid.Prec() + 64)
	return lo, hi, true
}

// midMag is an upper bound of the midpoint's absolute value.
func midMag(x *big.Float) Mag {
	if x.Sign() == 0 {
		return Mag{}
	}
	m := new(big.Float)
	e := x.MantExp(m)
	f, _ := m.Float64()
	return mag(math.Abs(f)*upward, e)
}

// upper is an upper bound of |a|.
func (a Real) upper() Mag { return midMag(a.mid).add(a.rad) }

// lower is a lower bound of |a|, 0 where the ball holds 0.
func (a Real) lower() Mag {
	if a.mid.Sign() == 0 || a.rad.isInf() {
		return Mag{}
	}
	m := new(big.Float)
	e := a.mid.MantExp(m)
	f, _ := m.Float64()
	f = math.Abs(f)
	if d := a.rad.e - e; a.rad.f != 0 {
		if d > 2 {
			return Mag{}
		}
		if d < -60 {
			f -= 0x1p-60
		} else {
			f -= math.Ldexp(a.rad.f, d)
		}
	}
	f -= 0x1p-50
	if f <= 0 {
		return Mag{}
	}
	return mag(f, e)
}

// HasZero reports that 0 lies in the ball.
func (a Real) HasZero() bool { return a.IsZero() || a.lower().f == 0 }

// sign is the sign where the ball decides it; known is false otherwise.
func (a Real) sign() (sign int, known bool) {
	if a.IsZero() {
		return 0, true
	}
	if a.lower().f == 0 {
		return 0, false
	}
	return a.mid.Sign(), true
}

// Sign is the sign of the number, where the ball decides it.
func (a Real) Sign() (sign int, known bool) { return a.sign() }

// isInt is the integer the ball is, exactly.
func (a Real) isInt() (*big.Int, bool) {
	if a.rad.f != 0 || !a.mid.IsInt() {
		return nil, false
	}
	n, _ := a.mid.Int(nil)
	return n, true
}

// smallInt is the integer the ball is, exactly, where it is below 2^31.
func (a Real) smallInt() (int, bool) {
	n, ok := a.isInt()
	if !ok || !n.IsInt64() || n.Int64() > math.MaxInt32 || n.Int64() < -math.MaxInt32 {
		return 0, false
	}
	return int(n.Int64()), true
}

// approx is the midpoint as a float64, for choosing sizes only.
func (a Real) approx() float64 { f, _ := a.mid.Float64(); return f }

// widen adds r to the radius.
func (a Real) widen(r Mag) Real { return Real{a.mid, a.rad.add(r)} }

// round brings the midpoint to the working precision.
func (c Ctx) round(a Real) Real {
	if a.mid.Prec() <= c.Prec {
		return a
	}
	return c.finish(c.float().Set(a.mid), a.rad)
}

func (a Real) neg() Real { return Real{new(big.Float).Neg(a.mid), a.rad} }

func (a Real) abs() Real {
	if a.mid.Sign() < 0 {
		return a.neg()
	}
	return a
}

func (c Ctx) add(a, b Real) Real {
	if a.IsZero() {
		return c.round(b)
	}
	if b.IsZero() {
		return c.round(a)
	}
	return c.finish(c.float().Add(a.mid, b.mid), a.rad.add(b.rad))
}

func (c Ctx) sub(a, b Real) Real { return c.add(a, b.neg()) }

func (c Ctx) mul(a, b Real) Real {
	if a.IsZero() || b.IsZero() {
		return Int(0)
	}
	var r Mag
	if a.rad.f != 0 || b.rad.f != 0 {
		r = midMag(a.mid).mul(b.rad).add(midMag(b.mid).mul(a.rad)).add(a.rad.mul(b.rad))
	}
	return c.finish(c.float().Mul(a.mid, b.mid), r)
}

func (c Ctx) mulInt(a Real, n int64) Real { return c.mul(a, Int(n)) }

// shift is a*2^k.
func shift(a Real, k int) Real {
	r := a.rad
	if r.f != 0 && !r.isInf() {
		r.e += k
	}
	z := new(big.Float).SetMantExp(a.mid, k)
	if z.IsInf() || (z.Sign() == 0 && a.mid.Sign() != 0) {
		stop(Limit, "a number in it is too large or too small to write down")
	}
	return Real{z, r}
}

// div is a/b. |a/b - ma/mb| <= (|ma/mb|*rb + ra)/|b|.
func (c Ctx) div(a, b Real) Real {
	low := b.lower()
	if low.f == 0 {
		if b.IsZero() {
			stop(Undefined, "division by 0")
		}
		stop(Precision, "a divisor cannot be told from 0")
	}
	if a.IsZero() {
		return a
	}
	q := c.float().Quo(a.mid, b.mid)
	var r Mag
	if a.rad.f != 0 || b.rad.f != 0 {
		r = midMag(q).mul(b.rad).add(a.rad).div(low)
	}
	return c.finish(q, r)
}

func (c Ctx) inv(a Real) Real { return c.div(Int(1), a) }

func (c Ctx) divInt(a Real, n int64) Real { return c.div(a, Int(n)) }

// sqrt is the square root of a number that is not negative. |sqrt(m+h) - sqrt(m)| <= |h|/sqrt(m).
func (c Ctx) sqrt(a Real) Real {
	if a.IsZero() {
		return a
	}
	if a.rad.f == 0 && a.mid.Sign() > 0 {
		z := c.float().Sqrt(a.mid)
		if new(big.Float).SetPrec(2*c.Prec).Mul(z, z).Cmp(a.mid) == 0 {
			return Real{mid: z}
		}
		return Real{mid: z}.sqrtAcc()
	}
	if a.lower().f == 0 {
		return Real{new(big.Float), a.upper().sqrt()}
	}
	if a.mid.Sign() < 0 {
		stop(Precision, "the sign under a square root is not decided")
	}
	z := c.float().Sqrt(a.mid)
	return Real{z, a.rad.div(midLower(z))}.sqrtAcc()
}

// sqrtAcc adds one unit in the last place: big.Float.Sqrt does not report its accuracy.
func (a Real) sqrtAcc() Real { return a.widen(pow2(a.mid.MantExp(nil) - int(a.mid.Prec()))) }

func midLower(x *big.Float) Mag { return Real{mid: x}.lower() }

// hypot2 is a^2 + b^2.
func (c Ctx) hypot2(a, b Real) Real { return c.add(c.mul(a, a), c.mul(b, b)) }

// powInt is a^n for n >= 0.
func (c Ctx) powInt(a Real, n uint64) Real {
	out := Int(1)
	for {
		if n&1 == 1 {
			out = c.mul(out, a)
		}
		if n >>= 1; n == 0 {
			return out
		}
		a = c.mul(a, a)
		c.tick(2)
	}
}
