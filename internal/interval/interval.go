// Package interval computes with intervals of float64 numbers.
//
// THE CONTRACT. The result of an operation holds every value that the operation has when its operands run over their
// intervals: an end is rounded away from the inside whenever it is not exact. So a sign, a bound or the absence
// of a zero that an interval shows is a proof.
//
// The four operations and the square root find the sign of their rounding error exactly (the two-sum of Knuth, and
// a fused multiply-add), and move an end by one float64 only when there is an error. The elementary functions
// take the value of package math and move it by margin, which is far more than the error of those functions
// (TestElementaryMargins compares them with the enclosures of package ball).
//
// An end may be infinite. Program (program.go) evaluates an expression, its gradient and its second derivatives over
// a box of intervals.
package interval

import "math"

// Interval holds the numbers from Lo to Hi. It is empty when Lo > Hi.
type Interval struct{ Lo, Hi float64 }

var (
	infinity = math.Inf(1)
	// Whole is the real line.
	Whole = Interval{-infinity, infinity}
	// Empty holds no number.
	Empty = Interval{infinity, -infinity}
	one   = Interval{1, 1}
)

// Point is the interval of one number.
func Point(x float64) Interval { return Interval{x, x} }

func (a Interval) IsEmpty() bool          { return !(a.Lo <= a.Hi) }
func (a Interval) IsPoint() bool          { return a.Lo == a.Hi }
func (a Interval) Has(x float64) bool     { return a.Lo <= x && x <= a.Hi }
func (a Interval) Inside(b Interval) bool { return b.Lo <= a.Lo && a.Hi <= b.Hi }
func (a Interval) Width() float64         { return a.Hi - a.Lo }

// Finite reports that both ends are numbers.
func (a Interval) Finite() bool {
	return a.Lo <= a.Hi && a.Lo > -infinity && a.Hi < infinity
}

// Mid is a finite number inside, near the middle of a finite interval.
func (a Interval) Mid() float64 {
	switch {
	case a.Lo == -infinity && a.Hi == infinity:
		return 0
	case a.Lo == -infinity:
		return math.Min(a.Hi, math.Max(-math.MaxFloat64, 2*a.Hi-math.Abs(a.Hi)-1))
	case a.Hi == infinity:
		return math.Max(a.Lo, math.Min(math.MaxFloat64, 2*a.Lo+math.Abs(a.Lo)+1))
	}
	m := a.Lo/2 + a.Hi/2
	return math.Min(a.Hi, math.Max(a.Lo, m))
}

// Magnitude is the largest absolute value.
func (a Interval) Magnitude() float64 { return math.Max(math.Abs(a.Lo), math.Abs(a.Hi)) }

// Meet is the common part of a and b.
func Meet(a, b Interval) Interval {
	c := Interval{math.Max(a.Lo, b.Lo), math.Min(a.Hi, b.Hi)}
	if c.IsEmpty() {
		return Empty
	}
	return c
}

// Hull is the smallest interval that holds a and b.
func Hull(a, b Interval) Interval {
	switch {
	case a.IsEmpty():
		return b
	case b.IsEmpty():
		return a
	}
	return Interval{math.Min(a.Lo, b.Lo), math.Max(a.Hi, b.Hi)}
}

func below(x float64) float64 { return math.Nextafter(x, -infinity) }
func above(x float64) float64 { return math.Nextafter(x, infinity) }

// ends are the largest float64 that is not above s + e, and the smallest that is not below it, for a rounded result s with an error
// e of known sign.
func lowerEnd(s, e float64) float64 {
	switch {
	case s != s:
		return -infinity
	case s == infinity:
		return math.MaxFloat64
	case e < 0 || e != e:
		return below(s)
	}
	return s
}

func upperEnd(s, e float64) float64 {
	switch {
	case s != s:
		return infinity
	case s == -infinity:
		return -math.MaxFloat64
	case e > 0 || e != e:
		return above(s)
	}
	return s
}

func addDown(a, b float64) float64 {
	s := a + b
	if a-a != 0 || b-b != 0 { // an infinite end is exact
		if s != s {
			return -infinity
		}
		return s
	}
	t := s - a
	return lowerEnd(s, (a-(s-t))+(b-t))
}

func addUp(a, b float64) float64 {
	s := a + b
	if a-a != 0 || b-b != 0 {
		if s != s {
			return infinity
		}
		return s
	}
	t := s - a
	return upperEnd(s, (a-(s-t))+(b-t))
}

// tiny is the size below which the error of a product may itself be lost.
const tiny = 0x1p-960

func mulDown(a, b float64) float64 {
	if a == 0 || b == 0 {
		return 0 // the end of an interval that reaches to infinity stands for finite numbers
	}
	p := a * b
	if a-a != 0 || b-b != 0 {
		return p
	}
	if math.Abs(p) < tiny {
		return below(p)
	}
	return lowerEnd(p, math.FMA(a, b, -p))
}

func mulUp(a, b float64) float64 {
	if a == 0 || b == 0 {
		return 0
	}
	p := a * b
	if a-a != 0 || b-b != 0 {
		return p
	}
	if math.Abs(p) < tiny {
		return above(p)
	}
	return upperEnd(p, math.FMA(a, b, -p))
}

func divDown(a, b float64) float64 {
	q := a / b
	if a == 0 || a-a != 0 || b-b != 0 {
		if q != q {
			return -infinity
		}
		return q
	}
	if math.Abs(q) < tiny || math.Abs(a) < tiny {
		return below(q)
	}
	r := math.FMA(q, b, -a) // q - a/b has the sign of r/b
	if b < 0 {
		r = -r
	}
	return lowerEnd(q, -r)
}

func divUp(a, b float64) float64 { return -divDown(-a, b) }

func Neg(a Interval) Interval { return Interval{-a.Hi, -a.Lo} }

func Add(a, b Interval) Interval {
	if a.IsEmpty() || b.IsEmpty() {
		return Empty
	}
	return Interval{addDown(a.Lo, b.Lo), addUp(a.Hi, b.Hi)}
}

func Sub(a, b Interval) Interval { return Add(a, Neg(b)) }

func Mul(a, b Interval) Interval {
	switch {
	case a.IsEmpty() || b.IsEmpty():
		return Empty
	case a.Lo >= 0 && b.Lo >= 0:
		return Interval{mulDown(a.Lo, b.Lo), mulUp(a.Hi, b.Hi)}
	case a.Lo >= 0 && b.Hi <= 0:
		return Interval{mulDown(a.Hi, b.Lo), mulUp(a.Lo, b.Hi)}
	case a.Hi <= 0 && b.Lo >= 0:
		return Interval{mulDown(a.Lo, b.Hi), mulUp(a.Hi, b.Lo)}
	case a.Hi <= 0 && b.Hi <= 0:
		return Interval{mulDown(a.Hi, b.Hi), mulUp(a.Lo, b.Lo)}
	}
	return Interval{
		math.Min(math.Min(mulDown(a.Lo, b.Lo), mulDown(a.Lo, b.Hi)), math.Min(mulDown(a.Hi, b.Lo), mulDown(a.Hi, b.Hi))),
		math.Max(math.Max(mulUp(a.Lo, b.Lo), mulUp(a.Lo, b.Hi)), math.Max(mulUp(a.Hi, b.Lo), mulUp(a.Hi, b.Hi))),
	}
}

// Div holds a/b for every nonzero number of b. It is empty when b is 0 alone.
func Div(a, b Interval) Interval {
	switch {
	case a.IsEmpty() || b.IsEmpty() || b.Lo == 0 && b.Hi == 0:
		return Empty
	case b.Hi <= 0:
		a, b = Neg(a), Neg(b)
	case b.Lo < 0: // both signs
		if a.Lo == 0 && a.Hi == 0 {
			return a
		}
		return Whole
	}
	out := Interval{}
	switch { // b >= 0
	case a.Lo >= 0:
		out = Interval{divDown(a.Lo, b.Hi), infinity}
		if b.Lo > 0 {
			out.Hi = divUp(a.Hi, b.Lo)
		} else if a.Hi == 0 {
			out.Hi = 0
		}
	case a.Hi <= 0:
		return Neg(Div(Neg(a), b))
	default:
		if b.Lo == 0 {
			return Whole
		}
		out = Interval{divDown(a.Lo, b.Lo), divUp(a.Hi, b.Lo)}
	}
	return out
}

// Sqr is a*a.
func Sqr(a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	lo, hi := math.Abs(a.Lo), math.Abs(a.Hi)
	if lo > hi {
		lo, hi = hi, lo
	}
	if a.Lo <= 0 && a.Hi >= 0 {
		return Interval{0, mulUp(hi, hi)}
	}
	return Interval{mulDown(lo, lo), mulUp(hi, hi)}
}

// powInt is a^n for n >= 0.
func powInt(a Interval, n int) Interval {
	switch {
	case a.IsEmpty():
		return a
	case n == 0:
		return one
	case n == 1:
		return a
	case n == 2:
		return Sqr(a)
	}
	if n%2 == 0 {
		return powInt(Sqr(a), n/2)
	}
	end := func(x float64, up bool) float64 { // of an odd power, which increases
		p := positivePower(math.Abs(x), n)
		if x < 0 {
			p = Neg(p)
		}
		if up {
			return p.Hi
		}
		return p.Lo
	}
	return Interval{end(a.Lo, false), end(a.Hi, true)}
}

func positivePower(x float64, n int) Interval {
	out, square := one, Point(x)
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out = Mul(out, square)
		}
		square = Mul(square, square)
	}
	return out
}

// Sqrt is the square root of the numbers of a that are not negative.
func Sqrt(a Interval) Interval {
	if a.IsEmpty() || a.Hi < 0 {
		return Empty
	}
	root := func(x float64) (down, up float64) {
		s := math.Sqrt(x)
		if x == 0 || x == infinity {
			return s, s
		}
		if x < tiny {
			return below(s), above(s)
		}
		e := math.FMA(s, s, -x) // the sign of s - sqrt(x)
		return lowerEnd(s, -e), upperEnd(s, -e)
	}
	lo, _ := root(math.Max(a.Lo, 0))
	_, hi := root(a.Hi)
	return Interval{lo, hi}
}

// Abs is |a|.
func Abs(a Interval) Interval {
	switch {
	case a.IsEmpty() || a.Lo >= 0:
		return a
	case a.Hi <= 0:
		return Neg(a)
	}
	return Interval{0, math.Max(-a.Lo, a.Hi)}
}

// Rational is the interval around num/den, for a rational number that is given by its nearest float64 and by
// whether that is exact.
func Rational(nearest float64, exact bool) Interval {
	if exact {
		return Point(nearest)
	}
	return Interval{below(nearest), above(nearest)}
}
