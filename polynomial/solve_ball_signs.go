package polynomial

import (
	"math/big"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// Signs of constants for the equation and inequality solvers, proved by enclosures (internal/ball). A sign is given
// only when a ball excludes 0, or is the number 0 exactly; a ball that holds 0 decides nothing, and the caller declines.

// signVerdict says what the enclosures established about a constant.
type signVerdict int

const (
	signOpen    signVerdict = iota // nothing: the balls hold 0 at every precision, or the value was not computed
	signProved                     // the sign of the real part; the ball of the imaginary part holds 0
	signNotReal                    // the imaginary part is not 0
	signNoValue                    // the expression has no value: a pole, or the logarithm of 0
)

// solveBallSign is the sign of a constant without symbols beside e, pi and i.
func solveBallSign(e ast.Expr) (int, signVerdict) {
	run := newZeroRun(nil)
	var root *digitsNode
	if ball.Catch(func() { root = run.build(e) }) != nil {
		return 0, signOpen
	}
	for i, prec := range zeroBallPrecisions {
		run.last = i == len(zeroBallPrecisions)-1
		var v ball.Complex
		stopped := run.attempt(prec, func() { v = run.value(root).b })
		switch {
		case stopped != nil && stopped.Kind == ball.Undefined:
			return 0, signNoValue
		case stopped != nil && stopped.Kind != ball.Precision:
			return 0, signOpen
		case stopped != nil:
			continue
		case !v.Im.HasZero():
			return 0, signNotReal
		}
		if sign, known := v.Re.Sign(); known {
			return sign, signProved
		}
	}
	return 0, signOpen
}

// solveBallEnds are the ends of an enclosure of the real part of a constant, at the highest precision of the zero test.
func solveBallEnds(e ast.Expr) (lo, hi *big.Float, ok bool) {
	run := newZeroRun(nil)
	var root *digitsNode
	if ball.Catch(func() { root = run.build(e) }) != nil {
		return nil, nil, false
	}
	for i := len(zeroBallPrecisions) - 1; i >= 0; i-- {
		run.last = true
		var v ball.Complex
		if run.attempt(zeroBallPrecisions[i], func() { v = run.value(root).b }) != nil {
			continue
		}
		if lo, hi, ok = v.Re.Ends(); ok {
			return lo, hi, true
		}
	}
	return nil, nil, false
}

// solveBallFloat is the middle of the enclosure of a real constant, for a search that proves nothing by it.
func solveBallFloat(e ast.Expr) (float64, bool) {
	lo, hi, ok := solveBallEnds(e)
	if !ok {
		return 0, false
	}
	a, _ := lo.Float64()
	b, _ := hi.Float64()
	return (a + b) / 2, true
}

// solveBallFloor is the largest integer below a constant that is proved not to be an integer.
func solveBallFloor(e ast.Expr) (*big.Int, bool) {
	lo, hi, ok := solveBallEnds(e)
	if !ok || lo.IsInf() || hi.IsInf() {
		return nil, false
	}
	floor := func(x *big.Float) *big.Int {
		n, rounded := x.Int(nil)
		if rounded == big.Above {
			n.Sub(n, big.NewInt(1))
		}
		return n
	}
	below, above := floor(lo), floor(hi)
	if below.Cmp(above) != 0 || lo.IsInt() || hi.IsInt() {
		return nil, false
	}
	return below, true
}

// provedRealConstant reports a constant that is real by its form: sums, products and quotients of real numbers, their
// whole powers, exp, the circular and hyperbolic functions and arctan of a real number, and log, a root or a real
// power of a number that an enclosure proves positive.
func provedRealConstant(e ast.Expr) bool {
	positive := func(e ast.Expr) bool {
		sign, verdict := solveBallSign(e)
		return verdict == signProved && sign > 0
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return n.Name == "e" || n.Name == "pi"
	case *ast.UnaryExpr:
		return provedRealConstant(n.Expr)
	case *ast.BinaryExpr:
		if !provedRealConstant(n.Left) || !provedRealConstant(n.Right) {
			return false
		}
		if n.Op != ast.BinaryPow {
			return true
		}
		if k, ok := evalNumericRat(n.Right); ok && k.IsInt() {
			return true
		}
		return positive(n.Left)
	case *ast.CallExpr:
		if len(n.Args) != 1 || !provedRealConstant(n.Args[0]) {
			return false
		}
		switch n.Callee.Name {
		case "exp", "sin", "cos", "sinh", "cosh", "tanh", "arctan", "atan", "abs":
			return true
		case "log", "ln", "sqrt":
			return positive(n.Args[0])
		}
	}
	return false
}
