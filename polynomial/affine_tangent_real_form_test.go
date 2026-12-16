package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-7ppr: half-integer powers of an affine tangent must come back in REAL
// partial-fraction form, not as a complex splitting-field logarithm.
//
// After u = sqrt(a + b*tan(theta)) the integral is K * integral u^m/Q(u) du with
// Q = u^4 - 2a u^2 + (a^2+b^2), which factors over R as (u^2-lu+c)(u^2+lu+c) for
// c = sqrt(a^2+b^2), l = sqrt(2(c+a)). Only m = -2 (p = -3/2) had a real form; m = 0, 2, 4
// (p = -1/2, +1/2, +3/2) fell through to the generic rational integrator.
//
// The oracle here is numeric differentiation of the returned antiderivative against the original
// integrand, which is independent of how either is written.

// evalNum evaluates the small function set these antiderivatives use.
func evalNum(e ast.Expr, v string, x float64) (float64, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return f, true
	case *ast.Symbol:
		if n.Name == v {
			return x, true
		}
		switch n.Name {
		case "pi":
			return math.Pi, true
		case "e":
			return math.E, true
		}
		return 0, false
	case *ast.UnaryExpr:
		a, ok := evalNum(n.Expr, v, x)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -a, true
		}
		return a, true
	case *ast.BinaryExpr:
		a, ok1 := evalNum(n.Left, v, x)
		b, ok2 := evalNum(n.Right, v, x)
		if !ok1 || !ok2 {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return a + b, true
		case ast.BinarySub:
			return a - b, true
		case ast.BinaryMul:
			return a * b, true
		case ast.BinaryDiv:
			if b == 0 {
				return 0, false
			}
			return a / b, true
		case ast.BinaryPow:
			return math.Pow(a, b), true
		}
		return 0, false
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, false
		}
		a, ok := evalNum(n.Args[0], v, x)
		if !ok {
			return 0, false
		}
		switch n.Callee.Name {
		case "sqrt":
			if a < 0 {
				return 0, false
			}
			return math.Sqrt(a), true
		case "tan":
			return math.Tan(a), true
		case "arctan", "atan":
			return math.Atan(a), true
		case "log", "ln":
			// Antiderivatives are conventionally written with log meaning log|.|: the CAS emits
			// log(u) for what is really log|u|, and d/dx log|u| = u'/u either way. Reading it
			// strictly would reject correct answers -- e.g. int sqrt(1-x^2)/x dx comes back as
			// sqrt(1-x^2) + (1/2)log((sqrt(1-x^2)-1)/(sqrt(1-x^2)+1)), whose argument is negative
			// on 0<x<1 yet equals the textbook -log|(1+sqrt(1-x^2))/x| once the absolute value is
			// applied.
			if a == 0 {
				return 0, false
			}
			return math.Log(math.Abs(a)), true
		case "atanh", "arctanh":
			if a == 1 || a == -1 {
				return 0, false
			}
			if a > -1 && a < 1 {
				return math.Atanh(a), true
			}
			// Outside (-1,1) the real primitive is arccoth, which differs from atanh only by a
			// constant on each branch, so it differentiates identically: atanh(u) = (1/2)log|(1+u)/(1-u)|.
			return 0.5 * math.Log(math.Abs((1+a)/(1-a))), true
		case "sin":
			return math.Sin(a), true
		case "cos":
			return math.Cos(a), true
		case "arcsin", "asin":
			if a < -1 || a > 1 {
				return 0, false
			}
			return math.Asin(a), true
		case "arccos", "acos":
			if a < -1 || a > 1 {
				return 0, false
			}
			return math.Acos(a), true
		case "abs":
			return math.Abs(a), true
		case "sinh":
			return math.Sinh(a), true
		case "cosh":
			return math.Cosh(a), true
		case "arcsinh", "asinh":
			return math.Asinh(a), true
		case "arccosh", "acosh":
			if a < 1 {
				return 0, false
			}
			return math.Acosh(a), true
		case "exp":
			return math.Exp(a), true
		}
		return 0, false
	}
	return 0, false
}

func evalStr(s string, v string, x float64) (float64, bool) {
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		return 0, false
	}
	return evalNum(e, v, x)
}

// TestAffineTangentHalfIntegerPowersAreCorrect differentiates each returned antiderivative
// numerically and compares it to the integrand. This is the check that matters: it is blind to how
// the answer is written, so it validates the new real forms without pinning their text.
func TestAffineTangentHalfIntegerPowersAreCorrect(t *testing.T) {
	cases := []string{
		"(1+tan(x))^(-1/2)", // m = 0, new
		"(1+tan(x))^(1/2)",  // m = 2, new
		"(1+tan(x))^(3/2)",  // m = 4, new
		"(1+tan(x))^(-3/2)", // m = -2, pre-existing real form; must not regress
		"(2+3*tan(x))^(-1/2)",
		"(2+3*tan(x))^(1/2)",
		"(2-tan(x))^(3/2)", // negative tangent scale
		"(3-2*tan(x))^(-1/2)",
	}
	for _, s := range cases {
		F, err := IntegrateString(s, "x")
		if err != nil {
			t.Fatalf("%s: %v", s, err)
		}
		if IsNoElementaryAnswerOutput(F) {
			t.Fatalf("%s: these are elementary, got %q", s, F)
		}
		const h = 1e-6
		checked := 0
		for _, x0 := range []float64{0.2, 0.35, 0.5, 0.8} {
			fp, o1 := evalStr(F, "x", x0+h)
			fm, o2 := evalStr(F, "x", x0-h)
			g, o3 := evalStr(s, "x", x0)
			if !o1 || !o2 || !o3 || g == 0 {
				continue
			}
			if rel := math.Abs(((fp-fm)/(2*h) - g) / g); rel > 1e-5 {
				t.Fatalf("%s at x=%g: d/dx of the antiderivative is %g but the integrand is %g "+
					"(relative error %.2e)\nantiderivative: %s", s, x0, (fp-fm)/(2*h), g, rel, F)
			}
			checked++
		}
		if checked < 3 {
			t.Fatalf("%s: only %d of 4 sample points evaluated, so the answer went largely "+
				"unverified\nantiderivative: %s", s, checked, F)
		}
	}
}

// TestAffineTangentRealFormIsCompact guards the actual complaint in the issue: the answers were
// correct but enormous complex splitting-field expressions. Measured before the fix,
// (1+tan(x))^(-1/2) was 1733 characters and (1+tan(x))^(1/2) was 1960; the real partial-fraction
// form brings both under 500. The bound is deliberately loose -- a tripwire for falling back to the
// splitting-field route, not a pin on the exact text.
func TestAffineTangentRealFormIsCompact(t *testing.T) {
	cases := []struct {
		expr  string
		limit int
	}{
		{"(1+tan(x))^(-1/2)", 600},   // was 1733
		{"(1+tan(x))^(1/2)", 600},    // was 1960
		{"(2+3*tan(x))^(-1/2)", 700}, // was 2121
		{"(1+tan(x))^(-3/2)", 400},   // pre-existing real form, was 282
	}
	for _, tc := range cases {
		F, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if len(F) > tc.limit {
			t.Fatalf("%s: answer is %d characters (limit %d); the complex splitting-field fallback "+
				"appears to be in use again instead of the real partial-fraction form\n%s",
				tc.expr, len(F), tc.limit, F)
		}
	}
}

// TestAffineTangentRealFormIsReal: the returned answers must contain no imaginary unit.
func TestAffineTangentRealFormIsReal(t *testing.T) {
	for _, s := range []string{
		"(1+tan(x))^(-1/2)", "(1+tan(x))^(1/2)", "(1+tan(x))^(3/2)", "(2+3*tan(x))^(-1/2)",
	} {
		F, err := IntegrateString(s, "x")
		if err != nil {
			t.Fatalf("%s: %v", s, err)
		}
		for _, tok := range []string{"i*", "*i)", "(i)", "sqrt(-"} {
			if strings.Contains(F, tok) {
				t.Fatalf("%s: answer contains %q, so it is not a real form\n%s", s, tok, F)
			}
		}
	}
}
