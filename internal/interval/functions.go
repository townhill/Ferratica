package interval

import "math"

// margin is the relative distance by which a value of package math is moved outwards: eight times the largest spacing of float64
// numbers. Its functions are within one or two units in the last place.
const margin = 0x1p-49

func down(y float64) float64 {
	if y-y != 0 {
		if y == infinity {
			return math.MaxFloat64
		}
		return -infinity
	}
	return y - math.Abs(y)*margin - math.SmallestNonzeroFloat64
}

func up(y float64) float64 { return -down(-y) }

// increasing is a function that increases on a.
func increasing(f func(float64) float64, a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	return Interval{down(f(a.Lo)), up(f(a.Hi))}
}

// Exp is e^a.
func Exp(a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	out := Interval{0, infinity}
	if a.Lo > -infinity {
		out.Lo = math.Max(0, down(math.Exp(a.Lo)))
	}
	if a.Hi < infinity {
		out.Hi = up(math.Exp(a.Hi))
	}
	if a.Lo <= 0 && a.Hi >= 0 {
		out.Lo, out.Hi = math.Min(out.Lo, 1), math.Max(out.Hi, 1)
	}
	if a.Hi <= 0 {
		out.Hi = math.Min(out.Hi, 1)
	}
	if a.Lo >= 0 {
		out.Lo = math.Max(out.Lo, 1)
	}
	return out
}

// Log is the logarithm of the positive numbers of a.
func Log(a Interval) Interval {
	if a.IsEmpty() || a.Hi <= 0 {
		return Empty
	}
	out := Interval{-infinity, infinity}
	if a.Lo > 0 {
		out.Lo = down(math.Log(a.Lo))
	}
	if a.Hi < infinity {
		out.Hi = up(math.Log(a.Hi))
	}
	if a.Lo >= 1 {
		out.Lo = math.Max(out.Lo, 0)
	}
	if a.Hi <= 1 {
		out.Hi = math.Min(out.Hi, 0)
	}
	return out
}

// largeAngle is the size from which on an angle is not reduced: its sine is only known to be in [-1, 1].
const largeAngle = 1e8

// absolute moves a value of sin or cos outwards: near a zero the error is not small against the value.
func absolute(y float64) Interval {
	const slack = 0x1p-50
	return Interval{math.Max(-1, y-slack*(math.Abs(y)+0x1p-3)), math.Min(1, y+slack*(math.Abs(y)+0x1p-3))}
}

// wave is sin (shift = 1/4) or cos (shift = 0), which has its largest value 1 at the angles 2*pi*(shift + k).
func wave(f func(float64) float64, shift float64, a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	if !a.Finite() || a.Magnitude() > largeAngle || a.Width() >= 2*math.Pi {
		return Interval{-1, 1}
	}
	out := Hull(absolute(f(a.Lo)), absolute(f(a.Hi)))
	// passes reports that some angle 2*pi*(s + k) may lie in a.
	passes := func(s float64) bool {
		lo, hi := a.Lo/(2*math.Pi)-s, a.Hi/(2*math.Pi)-s
		slack := 0x1p-48 * (1 + math.Abs(lo) + math.Abs(hi))
		return math.Floor(hi+slack) >= math.Ceil(lo-slack)
	}
	if passes(shift) {
		out.Hi = 1
	}
	if passes(shift + 0.5) {
		out.Lo = -1
	}
	return out
}

func Sin(a Interval) Interval { return wave(math.Sin, 0.25, a) }
func Cos(a Interval) Interval { return wave(math.Cos, 0, a) }

// Tan is the tangent, and the whole line where a may hold a pole.
func Tan(a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	if !a.Finite() || a.Magnitude() > largeAngle || a.Width() >= math.Pi {
		return Whole
	}
	lo, hi := a.Lo/math.Pi-0.5, a.Hi/math.Pi-0.5
	slack := 0x1p-48 * (1 + math.Abs(lo) + math.Abs(hi))
	if math.Floor(hi+slack) >= math.Ceil(lo-slack) {
		return Whole
	}
	end := func(x float64) Interval { return Div(absolute(math.Sin(x)), absolute(math.Cos(x))) }
	l, h := end(a.Lo), end(a.Hi)
	return Interval{l.Lo, h.Hi}
}

func Atan(a Interval) Interval { return increasing(math.Atan, a) }

func Asin(a Interval) Interval { return increasing(math.Asin, Meet(a, Interval{-1, 1})) }

func Acos(a Interval) Interval {
	a = Meet(a, Interval{-1, 1})
	if a.IsEmpty() {
		return a
	}
	return Interval{math.Max(0, down(math.Acos(a.Hi))), up(math.Acos(a.Lo))}
}

func Sinh(a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	return Interval{unbounded(down(math.Sinh(a.Lo)), a.Lo), unbounded(up(math.Sinh(a.Hi)), a.Hi)}
}

// unbounded keeps an infinite end for an infinite argument.
func unbounded(y, x float64) float64 {
	if x-x != 0 {
		return x
	}
	return y
}

func Cosh(a Interval) Interval {
	b := Abs(a)
	if b.IsEmpty() {
		return b
	}
	return Interval{math.Max(1, down(math.Cosh(b.Lo))), unbounded(up(math.Cosh(b.Hi)), b.Hi)}
}

func Tanh(a Interval) Interval {
	return Meet(increasing(math.Tanh, a), Interval{-1, 1})
}

func Asinh(a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	return Interval{unbounded(down(math.Asinh(a.Lo)), a.Lo), unbounded(up(math.Asinh(a.Hi)), a.Hi)}
}

func Acosh(a Interval) Interval {
	a = Meet(a, Interval{1, infinity})
	if a.IsEmpty() {
		return a
	}
	return Interval{math.Max(0, down(math.Acosh(a.Lo))), unbounded(up(math.Acosh(a.Hi)), a.Hi)}
}

// Atanh is the inverse of tanh on the numbers of a strictly between -1 and 1.
func Atanh(a Interval) Interval {
	a = Meet(a, Interval{-1, 1})
	if a.IsEmpty() || a.Lo == 1 || a.Hi == -1 {
		return Empty
	}
	out := Whole
	if a.Lo > -1 {
		out.Lo = down(math.Atanh(a.Lo))
	}
	if a.Hi < 1 {
		out.Hi = up(math.Atanh(a.Hi))
	}
	return out
}

// Pow is x^(num/den) for the numbers x >= 0 of a, and for x > 0 when the exponent is negative. num/den is not an integer.
func powRat(a Interval, num, den int) Interval {
	if num < 0 {
		if a.Hi <= 0 {
			return Empty
		}
		return Div(one, powRat(a, -num, den))
	}
	a = Meet(a, Interval{0, infinity})
	if a.IsEmpty() {
		return a
	}
	whole, rest := num/den, num%den
	part := func(x Interval) Interval {
		switch {
		case den == 2:
			return Sqrt(x)
		case den == 4:
			return powInt(Sqrt(Sqrt(x)), rest)
		case den == 3:
			return powInt(increasingRoot(math.Cbrt, x), rest)
		}
		e := float64(rest) / float64(den)
		return increasingRoot(func(t float64) float64 { return math.Pow(t, e) }, x)
	}
	// Both factors increase, so that the ends come from the ends.
	at := func(x float64) Interval { return Mul(powInt(Point(x), whole), part(Point(x))) }
	return Interval{at(a.Lo).Lo, at(a.Hi).Hi}
}

// increasingRoot is a root, 0 at 0 and infinite at infinity.
func increasingRoot(f func(float64) float64, a Interval) Interval {
	const slack = 0x1p-46 // of math.Pow for an exponent between 0 and 1
	end := func(x, sign float64) float64 {
		if x == 0 || x == infinity {
			return x
		}
		y := f(x)
		return math.Max(0, y+sign*(y*slack+math.SmallestNonzeroFloat64))
	}
	return Interval{end(a.Lo, -1), end(a.Hi, 1)}
}

// Floor holds the integer parts.
func Floor(a Interval) Interval { return monotone(math.Floor, a) }
func Ceil(a Interval) Interval  { return monotone(math.Ceil, a) }
func Trunc(a Interval) Interval { return monotone(math.Trunc, a) }

// monotone is for a function of package math that is exact.
func monotone(f func(float64) float64, a Interval) Interval {
	if a.IsEmpty() {
		return a
	}
	return Interval{f(a.Lo), f(a.Hi)}
}
