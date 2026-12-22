package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-c0dff: the derivative of |u(x)| agrees with a difference quotient on both sides of
// 0, where log(x) and sqrt(x) are real and where they are not.
func TestAbsDerivativeOfAComplexValuedArgument(t *testing.T) {
	for _, expr := range []string{
		"abs(log(x))", "abs(sqrt(x)+1)", "abs(x+i)", "abs(asin(x))", "abs(exp(i*x)+x)", "abs(log(x)+2)",
		"abs(x*log(x))", "abs(3*log(x)-x)", "log(abs(log(x)))", "sin(abs(sqrt(x)+1))", "sqrt(abs(log(x))+x^2)",
		"abs(abs(log(x))-1)", "abs(log(x))^3", "abs(x^(1/3)+x)", "abs(log(x)/x)", "abs(sqrt(x))",
		"re(log(x)*x)", "im(sqrt(x)+x)", "conjugate(log(x)*x)", "re(x)", "abs(sqrt(2)-2+x*i)",
		"abs(x)", "abs(sin(x))", "abs(x^3-x)", "abs(log(x^2+1))", "abs(log(abs(x)))",
	} {
		derivative, err := DiffExprString(expr, "x")
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		shown, err := DifferentiateFunctionString(expr, "x")
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		for _, x := range []float64{-2.3, -0.7, 0.4, 0.8, 2.6} {
			const h = 1e-5
			want := (evalForAbsTest(t, expr, x+h) - evalForAbsTest(t, expr, x-h)) / (2 * h)
			for _, text := range []string{derivative, shown} {
				if got := evalForAbsTest(t, text, x); !(cmplx.Abs(got-want) < 1e-6*(1+cmplx.Abs(want))) {
					t.Errorf("D %s = %s at x = %g: got %v, want %v", expr, text, x, got, want)
				}
			}
		}
	}
}

// Where the argument is real, the short form x/abs(x) stays; and re(log(v)) is written log(abs(v)).
func TestAbsDerivativeForms(t *testing.T) {
	for expr, want := range map[string]string{
		"abs(x)":            "x/abs(x)",
		"abs(a*x+b)":        "a*(a*x + b)/abs(a*x + b)",
		"abs(sin(x))":       "cos(x)*sin(x)/abs(sin(x))",
		"abs(gamma(x))":     "Gamma(x)*digamma(x)*gamma(x)/abs(gamma(x))",
		"abs(log(x^2 + 1))": "2*x*log(x^2 + 1)/((x^2 + 1)*abs(log(x^2 + 1)))",
		"abs(log(x))":       "log(abs(x))/(x*abs(log(x)))",
		"abs(log(x) + a)":   "(log(abs(x)) + a)/(x*abs(log(x) + a))",
		"abs(x + i)":        "x/abs(x + i)",
	} {
		raw, err := DiffExprString(expr, "x")
		if got := TidyDisplayString(raw); err != nil || got != want {
			t.Errorf("D %s: got %q, %v, want %q", expr, got, err, want)
		}
	}
}

func evalForAbsTest(t *testing.T, text string, x float64) complex128 {
	t.Helper()
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	calls := map[string]func(complex128) complex128{
		"log": cmplx.Log, "sqrt": cmplx.Sqrt, "exp": cmplx.Exp, "sin": cmplx.Sin, "cos": cmplx.Cos,
		"conjugate": cmplx.Conj, "conj": cmplx.Conj,
		"re":  func(z complex128) complex128 { return complex(real(z), 0) },
		"im":  func(z complex128) complex128 { return complex(imag(z), 0) },
		"abs": func(z complex128) complex128 { return complex(cmplx.Abs(z), 0) },
		"sgn": func(z complex128) complex128 { return complex(math.Copysign(1, real(z)), 0) },
		// arcsin is counter-clockwise continuous on its cuts (DLMF 4.23(ii)).
		"asin": func(z complex128) complex128 {
			if imag(z) == 0 && math.Abs(real(z)) > 1 {
				z = complex(real(z), math.Copysign(1e-300, -real(z)))
			}
			return cmplx.Asin(z)
		},
	}
	var eval func(ast.Expr) complex128
	eval = func(e ast.Expr) complex128 {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			v, _ := n.Value.Float64()
			return complex(v, 0)
		case *ast.ComplexLiteral:
			re, _ := n.Real.Float64()
			im, _ := n.Imag.Float64()
			return complex(re, im)
		case *ast.Symbol:
			if n.Name == "x" {
				return complex(x, 0)
			}
			if isImaginaryUnitSymbolExpr(n) {
				return 1i
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				return 0 - eval(n.Expr)
			}
			return eval(n.Expr)
		case *ast.BinaryExpr:
			l, r := eval(n.Left), eval(n.Right)
			switch n.Op {
			case ast.BinaryAdd:
				return l + r
			case ast.BinarySub:
				return l - r
			case ast.BinaryMul:
				return l * r
			case ast.BinaryDiv:
				return l / r
			case ast.BinaryPow:
				return cmplx.Exp(r * cmplx.Log(l))
			}
		case *ast.CallExpr:
			if f := calls[strings.ToLower(n.Callee.Name)]; f != nil {
				return f(eval(n.Args[0]))
			}
		}
		t.Fatalf("%s: cannot evaluate %T %s", text, e, ast.Format(e))
		return 0
	}
	return eval(parsed)
}

func TestDerivativeOfACallOverAComplexAbs(t *testing.T) {
	if got, err := DiffExprString("besselj(0,abs(log(x)))", "x"); err != nil || !strings.Contains(got, "log(abs(x))") {
		t.Errorf("besselj: got %q, %v", got, err)
	}
	for _, expr := range []string{"sgn(conjugate(log(x)))", "sgn(log(x))", "polylog(abs(log(x)), abs(log(x)))"} {
		if got, err := DiffExprString(expr, "x"); err == nil {
			t.Errorf("%s: got %q, want a decline", expr, got)
		}
	}
}

// diff by several variables, gradient and hessian collect terms in their own differentiator, which has the
// same rule for an abs of a complex value (Ferratica-c0dff).
func TestPartialDerivativesOfAbsOfComplexValue(t *testing.T) {
	for _, c := range []struct {
		expr, want string
		variables  []string
	}{
		{"abs(log(x))*y", "log(abs(x))/(x*abs(log(x)))", []string{"x", "y"}},
		{"abs(x+i*y)", "1/abs(x + i*y) - x^2/abs(x + i*y)^3", []string{"x", "x"}},
		{"abs(x*y)", "2*x*y/abs(x*y) - x^3*y^3/abs(x*y)^3", []string{"x", "y"}},
		{"re(log(x+i*y))", "re(-i/(x + i*y)^2)", []string{"x", "y"}},
	} {
		got, err := DiffPartialString(c.expr, c.variables)
		if err != nil || got.Text != c.want {
			t.Errorf("%s by %v: got %q, %v, want %q", c.expr, c.variables, got.Text, err, c.want)
		}
	}
	got, err := GradientStrings("abs(log(x))*y", []string{"x", "y"})
	if err != nil || len(got) != 2 || got[0] != "y*log(abs(x))/(x*abs(log(x)))" {
		t.Errorf("gradient: got %q, %v", got, err)
	}
	if got, err := DiffPartialString("sgn(log(x))*y", []string{"x", "y"}); err == nil {
		t.Errorf("sgn of a complex value: got %q, want a decline", got.Text)
	}
}
