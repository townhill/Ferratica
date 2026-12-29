package polynomial

// Is the value of an equation at a candidate 0? The equation solver keeps a candidate where it is, and drops
// one where it is not, so the answer must not depend on a factor in front of the equation: 10^20*f = 0 has the
// solutions of f = 0. A bound on |f| alone gives 10^20*(sqrt(x^5+x+1)+sqrt(x^5+x+2)-3) = 0 no solution, because
// rounding leaves more than the bound, and it gives 10^(-30)*(sqrt(x)+x+3) = 0 two false ones.
//
// The value is therefore enclosed in ball arithmetic (internal/ball), whose radius is a proved bound of all errors:
//
//	a ball without 0      the value is not 0, however small it is. This is a proof.
//	a ball with 0         at every precision, and shrinking as the precision grows: the value is 0 to more than 100
//	                      bits below the rounding of its own terms. This is evidence and not a proof (CLAUDE.md
//	                      section 7), as the bound 1e-25 before it was. What it is applied to are candidates of an
//	                      exact derivation, and it only chooses among them.
//	no ball               a branch cut that is met only up to rounding, or a function without an enclosure. The
//	                      256-bit value decides, by bounds relative to the largest term of the equation.

import (
	"math"
	"math/big"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// zeroVerdict is what is known about a value.
type zeroVerdict int

const (
	zeroOpen    zeroVerdict = iota // neither
	zeroHolds                      // 0 to every bit that was computed
	zeroFails                      // different from 0: proved by a ball, and clear from the 256-bit value where no ball decides
	zeroNoValue                    // the expression has no value there
)

const (
	// zeroBallWork bounds the work at one precision, in the unit of digitsWork.
	zeroBallWork = int64(5e8)
	// The bounds 1e-10 and 1e-25 of the 256-bit value, as powers of 2.
	clearlyNonzeroBits = -33.2
	clearlyZeroBits    = -83.0
)

var zeroBallPrecisions = []uint{128, 512, 2048}

func newZeroRun(point map[string]Coordinate) *digitsRun {
	return &digitsRun{point: point, work: zeroBallWork, ballsOnly: true, zeros: map[string]bool{}, reals: map[string]bool{}, shared: map[digitsKey]*digitsNode{}}
}

// againstZero compares a value with 0 at rising precisions.
func (d *digitsRun) againstZero(value func() ball.Complex) zeroVerdict {
	firstPrec, firstSize := uint(0), math.Inf(1)
	for i, prec := range zeroBallPrecisions {
		d.last = i == len(zeroBallPrecisions)-1
		var v ball.Complex
		stopped := d.attempt(prec, func() { v = value() })
		switch {
		case stopped != nil && stopped.Kind == ball.Undefined:
			return zeroNoValue
		case stopped != nil && stopped.Kind != ball.Precision:
			return zeroOpen
		case stopped != nil:
			continue
		case v.IsZero():
			return zeroHolds
		case !v.HasZero():
			return zeroFails
		}
		size := math.Max(ballBits(v.Re), ballBits(v.Im))
		switch {
		case math.IsInf(firstSize, 1):
			firstPrec, firstSize = prec, size
		case d.last && size <= firstSize-float64(prec-firstPrec)/16:
			// The radius of a sum shrinks by a bit for each bit of precision, and that of a root of 0 by the
			// index of the root less. A ball that does not shrink says nothing.
			return zeroHolds
		}
	}
	return zeroOpen
}

// ballBits is log2 of the largest absolute value in a ball: -Inf for 0, and +Inf for a ball without a bound.
func ballBits(a ball.Real) float64 {
	if a.IsZero() {
		return math.Inf(-1)
	}
	lo, hi, ok := a.Ends()
	if !ok {
		return math.Inf(1)
	}
	return math.Max(bigBits(lo), bigBits(hi))
}

// bigBits is log2|x|, for numbers outside the range of a float64 too.
func bigBits(x *big.Float) float64 {
	switch {
	case x == nil || x.Sign() == 0:
		return math.Inf(-1)
	case x.IsInf():
		return math.Inf(1)
	}
	mantissa := new(big.Float)
	exponent := x.MantExp(mantissa)
	m, _ := mantissa.Float64()
	return float64(exponent) + math.Log2(math.Abs(m))
}

func (v AnswerValue) bits() float64 { return math.Max(bigBits(v.Re), bigBits(v.Im)) }

// sizeText is the absolute value for a message.
func (v AnswerValue) sizeText() string {
	square := new(big.Float).Mul(v.Re, v.Re)
	return new(big.Float).Sqrt(square.Add(square, new(big.Float).Mul(v.Im, v.Im))).Text('g', 3)
}

// ballAgainstZero is the verdict of the enclosures alone on an expression without free symbols beside those of the point.
func ballAgainstZero(e ast.Expr, point map[string]Coordinate) zeroVerdict {
	run := newZeroRun(point)
	var root *digitsNode
	if ball.Catch(func() { root = run.build(run.putPoint(e, false)) }) != nil {
		return zeroOpen
	}
	return run.againstZero(func() ball.Complex { return run.value(root).b })
}

// solveAgainstZero compares the constant expression text with 0 at a point, where the 256-bit evaluator gives v.
func solveAgainstZero(text string, point map[string]complex128, v AnswerValue) zeroVerdict {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return zeroOpen
	}
	exact := map[string]Coordinate{}
	for name, z := range point {
		if exact[name], err = FloatCoordinate(z); err != nil {
			return zeroOpen
		}
	}
	if verdict := ballAgainstZero(e, exact); verdict != zeroOpen {
		return verdict
	}
	largest, ok := largestTermBits(e, point)
	if !ok {
		largest = 0
	}
	switch bits := v.bits(); {
	case bits > largest+clearlyNonzeroBits:
		return zeroFails
	case bits <= math.Min(largest, 0)+clearlyZeroBits:
		// A term that cancels against another says nothing about the rest, so large terms do not raise this bound.
		return zeroHolds
	}
	return zeroOpen
}

// largestTermBits is log2 of the largest term of e at a point, where a factor in front of a sum belongs to each of its
// terms.
func largestTermBits(e ast.Expr, point map[string]complex128) (float64, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return largestTermBits(n.Expr, point)
	case *ast.BinaryExpr:
		left, okLeft := 0.0, false
		if n.Op != ast.BinaryPow {
			if left, okLeft = largestTermBits(n.Left, point); !okLeft {
				return 0, false
			}
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			right, ok := largestTermBits(n.Right, point)
			return math.Max(left, right), ok
		case ast.BinaryMul:
			right, ok := largestTermBits(n.Right, point)
			if math.IsInf(left, -1) || math.IsInf(right, -1) {
				return math.Inf(-1), ok
			}
			return left + right, ok
		case ast.BinaryDiv:
			right, ok := valueBits(n.Right, point)
			return left - right, ok && !math.IsInf(right, -1)
		}
	}
	return valueBits(e, point)
}

func valueBits(e ast.Expr, point map[string]complex128) (float64, bool) {
	v, ok := constantAnswerValue(ast.Format(e), point)
	if !ok {
		return 0, false
	}
	return v.bits(), true
}

// constantAnswerValue is the 256-bit value of an expression at a point.
func constantAnswerValue(text string, point map[string]complex128) (AnswerValue, bool) {
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		return AnswerValue{}, false
	}
	v := ev.Eval(point)
	return v, v.Err == "" && v.Re != nil && v.Im != nil
}

// clearPhase is the argument of a constant that is not small beside its terms, so that rounding does not reach it.
func clearPhase(text string) (float64, bool) {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return 0, false
	}
	v, ok := constantAnswerValue(text, nil)
	largest, hasLargest := largestTermBits(e, nil)
	if !ok || !hasLargest || !(v.bits() > largest+clearlyNonzeroBits) {
		return 0, false
	}
	shift := -int(v.bits())
	re, _ := new(big.Float).SetMantExp(v.Re, shift).Float64()
	im, _ := new(big.Float).SetMantExp(v.Im, shift).Float64()
	return math.Atan2(im, re), true
}

// noRootVanishes proves that f, an expression in x alone, is different from 0 at every root of the polynomial in x with these
// rational coefficients, the lowest power first. The roots must be simple. It is false when that is not established.
func noRootVanishes(coefficients []*big.Rat, f ast.Expr, x string) bool {
	run := newZeroRun(nil)
	var node *digitsNode
	if ball.Catch(func() { node = run.buildIn(f, x) }) != nil {
		return false
	}
	for i, prec := range zeroBallPrecisions {
		run.last = i == len(zeroBallPrecisions)-1
		clear := true
		stopped := run.attempt(prec, func() {
			balls := make([]ball.Complex, len(coefficients))
			for k, q := range coefficients {
				balls[k] = ball.FromReal(run.c.Rat(q))
			}
			for _, z := range run.c.Roots(balls) {
				run.rootValue = inexact(z)
				clear = clear && !run.value(node).b.HasZero()
			}
		})
		switch {
		case stopped == nil && clear:
			return true
		case stopped != nil && stopped.Kind != ball.Precision:
			return false
		}
	}
	return false
}
