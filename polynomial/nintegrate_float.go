package polynomial

// Float64 evaluation with a bound on its rounding error, for the integrands of nintegrate_multiple.go.
//
// WHY. A multiple integral takes 10^4 to 10^7 evaluations, and a 256-bit one takes 10 to 50
// microseconds. Here each operation computes, beside its float64 value, a bound on the distance from
// the exact value: the bounds of the operands carried through the operation, plus its own rounding.
// The value is used only when that bound is at most nintegrateFloatAccuracy of it, or
// negligible next to the integral. Otherwise (a
// cancellation, a branch point nearby, an overflow, a value that is not real) the caller evaluates the
// point at 256 bits, which alone decides whether the integrand has a value there. So a value from
// here is as good as a rounded 256-bit value, and the bound is added to the
// error estimate.
//
// SCOPE. The arithmetic operations, powers, and sqrt, exp, log, sin, cos, tan, arctan, sinh, cosh and
// tanh of real arguments, and the functions by cases and with a step of nintegrate_edges.go.
// compileBoundedFloat returns nil for an expression with anything else.
//
// The kernels are those of Go's math package, whose errors are below one unit in the last place; the
// bounds here allow four.

import (
	"math"
	"strings"

	"ferratica/ast"
)

const (
	// nintegrateFloatAccuracy is the largest relative error bound of a value that is used.
	nintegrateFloatAccuracy = 0x1p-45
	// floatUnit bounds the relative rounding error of one operation (2^-53) with a factor 2 to spare,
	// which also covers the rounding in the computation of the bounds.
	floatUnit = 0x1p-52
	// floatTiny covers the absolute rounding error of a result in the subnormal range.
	floatTiny = 0x1p-1070
)

// boundedFloat is a value and a bound on its absolute error. A bound of +Inf or NaN means that
// nothing is known.
type boundedFloat struct{ v, err float64 }

// usable reports whether the value stands for the exact one: its error is within
// nintegrateFloatAccuracy, or within the absolute error negligible.
func (x boundedFloat) usable(negligible float64) bool {
	return !math.IsInf(x.v, 0) && !math.IsNaN(x.v) &&
		(x.err <= nintegrateFloatAccuracy*math.Abs(x.v) || x.err <= negligible)
}

// boundedFloatFunc evaluates an expression at the values of its variables.
type boundedFloatFunc func(point []boundedFloat) boundedFloat

var boundedUnknown = boundedFloat{math.NaN(), math.Inf(1)}

func boundedAdd(a, b boundedFloat) boundedFloat {
	v := a.v + b.v
	return boundedFloat{v, a.err + b.err + floatUnit*math.Abs(v)}
}

func boundedNeg(a boundedFloat) boundedFloat { return boundedFloat{-a.v, a.err} }

func boundedMul(a, b boundedFloat) boundedFloat {
	v := a.v * b.v
	return boundedFloat{v, math.Abs(a.v)*b.err + math.Abs(b.v)*a.err + a.err*b.err + floatUnit*math.Abs(v) + floatTiny}
}

func boundedDiv(a, b boundedFloat) boundedFloat {
	room := math.Abs(b.v) - b.err
	if !(room > 0) {
		return boundedUnknown
	}
	v := a.v / b.v
	return boundedFloat{v, (a.err+math.Abs(v)*b.err)/room + 2*floatUnit*math.Abs(v) + floatTiny}
}

func boundedSqrt(a boundedFloat) boundedFloat {
	if a.v == 0 && a.err == 0 {
		return a
	}
	if !(a.v > a.err) {
		return boundedUnknown
	}
	v := math.Sqrt(a.v) // |sqrt(a) - sqrt(b)| = |a-b|/(sqrt(a)+sqrt(b)) <= |a-b|/sqrt(a)
	return boundedFloat{v, a.err/v + 2*floatUnit*v}
}

func boundedExp(a boundedFloat) boundedFloat {
	if !(a.err < 1) {
		return boundedUnknown
	}
	v := math.Exp(a.v) // e^d - 1 <= 2*d for 0 <= d <= 1
	return boundedFloat{v, 2*v*a.err + 4*floatUnit*v + floatTiny}
}

func boundedLog(a boundedFloat) boundedFloat {
	if !(a.v > a.err) {
		return boundedUnknown
	}
	v := math.Log(a.v)
	return boundedFloat{v, a.err/(a.v-a.err) + 4*floatUnit*math.Abs(v)}
}

// boundedCircular is sin or cos: the derivative is at most 1. Away from 0 the reduction of the argument
// leaves an absolute error.
func boundedCircular(f func(float64) float64) func(boundedFloat) boundedFloat {
	return func(a boundedFloat) boundedFloat {
		v := f(a.v)
		size := 1.0
		if math.Abs(a.v) < 0.5 {
			size = math.Abs(v)
		}
		return boundedFloat{v, a.err + 4*floatUnit*size}
	}
}

// boundedHyperbolic is sinh or cosh: the derivative is at most cosh.
func boundedHyperbolic(f func(float64) float64) func(boundedFloat) boundedFloat {
	return func(a boundedFloat) boundedFloat {
		v := f(a.v)
		return boundedFloat{v, a.err*math.Cosh(math.Abs(a.v)+a.err) + 4*floatUnit*math.Abs(v)}
	}
}

// boundedContraction is arctan or tanh: the derivative is at most 1.
func boundedContraction(f func(float64) float64) func(boundedFloat) boundedFloat {
	return func(a boundedFloat) boundedFloat {
		v := f(a.v)
		return boundedFloat{v, a.err + 4*floatUnit*math.Abs(v)}
	}
}

var (
	boundedSin       = boundedCircular(math.Sin)
	boundedCos       = boundedCircular(math.Cos)
	boundedFunctions = map[string]func(boundedFloat) boundedFloat{
		"sqrt": boundedSqrt, "exp": boundedExp, "log": boundedLog, "ln": boundedLog,
		"sin": boundedSin, "cos": boundedCos,
		"tan":    func(a boundedFloat) boundedFloat { return boundedDiv(boundedSin(a), boundedCos(a)) },
		"arctan": boundedContraction(math.Atan), "atan": boundedContraction(math.Atan),
		"sinh": boundedHyperbolic(math.Sinh), "cosh": boundedHyperbolic(math.Cosh),
		"tanh": boundedContraction(math.Tanh),
	}
)

func boundedConstant(v float64) boundedFloatFunc {
	c := boundedFloat{v, floatUnit * math.Abs(v)}
	return func([]boundedFloat) boundedFloat { return c }
}

// compileBoundedFloat compiles e, a function of the variables, or returns nil when it has a node this
// evaluation does not cover.
func compileBoundedFloat(e ast.Expr, variables []string) boundedFloatFunc {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil
		}
		v, exact := n.Value.Float64()
		if math.IsInf(v, 0) {
			return nil
		}
		if exact {
			return func([]boundedFloat) boundedFloat { return boundedFloat{v: v} }
		}
		return boundedConstant(v)
	case *ast.Symbol:
		for i, name := range variables {
			if n.Name == name {
				return func(point []boundedFloat) boundedFloat { return point[i] }
			}
		}
		switch n.Name {
		case "pi":
			return boundedConstant(math.Pi)
		case "e":
			return boundedConstant(math.E)
		}
	case *ast.UnaryExpr:
		a := compileBoundedFloat(n.Expr, variables)
		switch {
		case a == nil:
		case n.Op == ast.UnaryPlus:
			return a
		case n.Op == ast.UnaryMinus:
			return func(p []boundedFloat) boundedFloat { return boundedNeg(a(p)) }
		}
	case *ast.CallExpr:
		if step := compileBoundedStep(n, variables); step != nil {
			return step
		}
		if n.Callee == nil || len(n.Args) != 1 {
			return nil
		}
		f, a := boundedFunctions[strings.ToLower(n.Callee.Name)], compileBoundedFloat(n.Args[0], variables)
		if f == nil || a == nil {
			return nil
		}
		return func(p []boundedFloat) boundedFloat { return f(a(p)) }
	case *ast.BinaryExpr:
		a := compileBoundedFloat(n.Left, variables)
		if a == nil {
			return nil
		}
		if n.Op == ast.BinaryPow {
			if k, ok := smallIntegerLiteral(n.Right); ok {
				return func(p []boundedFloat) boundedFloat { return boundedPower(a(p), k) }
			}
		}
		b := compileBoundedFloat(n.Right, variables)
		if b == nil {
			return nil
		}
		switch n.Op {
		case ast.BinaryAdd:
			return func(p []boundedFloat) boundedFloat { return boundedAdd(a(p), b(p)) }
		case ast.BinarySub:
			return func(p []boundedFloat) boundedFloat { return boundedAdd(a(p), boundedNeg(b(p))) }
		case ast.BinaryMul:
			return func(p []boundedFloat) boundedFloat { return boundedMul(a(p), b(p)) }
		case ast.BinaryDiv:
			return func(p []boundedFloat) boundedFloat { return boundedDiv(a(p), b(p)) }
		case ast.BinaryPow:
			// a^b = exp(b*log(a)), the principal value, for a > 0; boundedLog knows nothing otherwise.
			return func(p []boundedFloat) boundedFloat { return boundedExp(boundedMul(b(p), boundedLog(a(p)))) }
		}
	}
	return nil
}

// smallIntegerLiteral reads an integer exponent of at most 64 in size, with or without a minus sign.
func smallIntegerLiteral(e ast.Expr) (int, bool) {
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		k, ok := smallIntegerLiteral(u.Expr)
		return -k, ok
	}
	lit, ok := e.(*ast.NumberLiteral)
	if !ok || lit.Value == nil || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
		return 0, false
	}
	k := lit.Value.Num().Int64()
	return int(k), k >= -64 && k <= 64
}

// boundedPower is a^k by repeated squaring. 0^0 is left to the 256-bit evaluator.
func boundedPower(a boundedFloat, k int) boundedFloat {
	if k <= 0 && a.v == 0 {
		return boundedUnknown
	}
	out := boundedFloat{v: 1}
	for m := max(k, -k); m > 0; m >>= 1 {
		if m&1 == 1 {
			out = boundedMul(out, a)
		}
		a = boundedMul(a, a)
	}
	if k < 0 {
		return boundedDiv(boundedFloat{v: 1}, out)
	}
	return out
}
