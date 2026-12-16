package polynomial

import (
	"math"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Regression for the "PolyModInverse: elements are not coprime (gcd degree 1)" crash on
// int(sqrt(-a^2+x^2)/x^4, x). The integrand is a rational function of x and sqrt(g(x)) where g has a
// SYMBOLIC parameter a, and the radicand x^2-a^2=(x-a)(x+a) factors over Q(a) — a reducible/genus-0
// curve the generic algebraic integrator (HermiteReduce) cannot handle. The numeric Euler candidate
// declines parametric coefficients, so the integrand fell through to the algebraic core and crashed.
//
// tryIntegrateRationalOfSqrtQuadraticSymbolic integrates the whole family by Euler's substitution
// over the parameter field. These tests assert: no crash/hang, an elementary primitive is returned,
// and d/dx(primitive)==integrand at several points for a concrete parameter value (independent
// finite-difference check, since the package verifier can be lenient on algebraic forms).

func evalSqrtQuadParam(e ast.Expr, x, a float64) (float64, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return f, true
	case *ast.Symbol:
		switch n.Name {
		case "x":
			return x, true
		case "a":
			return a, true
		}
		return 0, false
	case *ast.UnaryExpr:
		v, ok := evalSqrtQuadParam(n.Expr, x, a)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.BinaryExpr:
		l, o1 := evalSqrtQuadParam(n.Left, x, a)
		r, o2 := evalSqrtQuadParam(n.Right, x, a)
		if !o1 || !o2 {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l + r, true
		case ast.BinarySub:
			return l - r, true
		case ast.BinaryMul:
			return l * r, true
		case ast.BinaryDiv:
			if r == 0 {
				return 0, false
			}
			return l / r, true
		case ast.BinaryPow:
			return math.Pow(l, r), true
		}
		return 0, false
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, false
		}
		v, ok := evalSqrtQuadParam(n.Args[0], x, a)
		if !ok {
			return 0, false
		}
		switch n.Callee.Name {
		case "sqrt":
			if v < 0 {
				return 0, false
			}
			return math.Sqrt(v), true
		case "log", "ln":
			// Differentiating a log antiderivative gives u'/u, which is real and correct even where
			// the argument is negative (the primitive is log|u| up to an imaginary constant that
			// drops under d/dx), so evaluate as log|v| for the finite-difference check.
			if v == 0 {
				return 0, false
			}
			return math.Log(math.Abs(v)), true
		case "arctan", "atan":
			return math.Atan(v), true
		case "arcsin", "asin":
			return math.Asin(v), true
		}
		return 0, false
	}
	return 0, false
}

func assertSqrtQuadParamPrimitive(t *testing.T, integrand string, a float64, points []float64) {
	t.Helper()
	done := make(chan string, 1)
	go func() {
		r, err := IntegrateString(integrand, "x", NoOpTracer{})
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- r
	}()
	var result string
	select {
	case result = <-done:
	case <-time.After(parallelLoadTimeout(25 * time.Second)):
		t.Fatalf("IntegrateString(%q) hung (>25s)", integrand)
	}
	if result == "" || IsNoElementaryAnswerOutput(result) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, result)
	}
	ra, e1 := parser.Parse(result)
	ia, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || ra == nil || ia == nil {
		t.Fatalf("%q: parse failure (result=%q)", integrand, result)
	}
	checked := 0
	for _, x0 := range points {
		const h = 1e-6
		fp, o1 := evalSqrtQuadParam(ra, x0+h, a)
		fm, o2 := evalSqrtQuadParam(ra, x0-h, a)
		ig, o3 := evalSqrtQuadParam(ia, x0, a)
		if !o1 || !o2 || !o3 {
			continue
		}
		fd := (fp - fm) / (2 * h)
		if math.Abs(fd-ig) > 1e-3*(1+math.Abs(ig)) {
			t.Fatalf("%q: WRONG primitive — d/dx(result)=%.8f but integrand=%.8f at x=%.4f (a=%.2f)\n  result=%s",
				integrand, fd, ig, x0, a, result)
		}
		checked++
	}
	if checked < 2 {
		t.Fatalf("%q: could not finite-difference-check the result %q (only %d valid points)", integrand, result, checked)
	}
}

// TestSqrtQuadraticSymbolic_ReportedCase is the exact reported integral.
func TestSqrtQuadraticSymbolic_ReportedCase(t *testing.T) {
	assertSqrtQuadParamPrimitive(t, "sqrt(-a^2+x^2)/x^4", 2.0, []float64{2.4, 3.1, 3.7, 4.5, 5.2})
}

// TestSqrtQuadraticSymbolic_Family covers R(x, sqrt(quadratic)) with a symbolic parameter for the
// three sign patterns and a few denominators, exercising both Euler branches.
func TestSqrtQuadraticSymbolic_Family(t *testing.T) {
	cases := []struct {
		expr   string
		a      float64
		points []float64
	}{
		{"sqrt(x^2-a^2)/x^4", 2.0, []float64{2.4, 3.1, 3.7, 4.5}}, // Euler 1st, x>a
		{"sqrt(x^2-a^2)/x^2", 2.0, []float64{2.4, 3.1, 3.7, 4.5}}, // Euler 1st, log term
		{"sqrt(x^2+a^2)/x^4", 2.0, []float64{0.6, 1.2, 2.0, 3.0}}, // Euler 1st, always real
		{"sqrt(a^2-x^2)/x^2", 3.0, []float64{0.7, 1.3, 1.9, 2.4}}, // Euler 2nd, |x|<a, arctan
		{"x^2/sqrt(x^2-a^2)", 2.0, []float64{2.4, 3.1, 3.7, 4.5}}, // radical in denominator
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) { assertSqrtQuadParamPrimitive(t, c.expr, c.a, c.points) })
	}
}
