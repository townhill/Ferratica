package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

func evalParametricComplex(e ast.Expr, env map[string]complex128) (complex128, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		v, _ := n.Value.Float64()
		return complex(v, 0), true
	case *ast.ComplexLiteral:
		if n == nil {
			return 0, false
		}
		realPart, imagPart := 0.0, 0.0
		if n.Real != nil {
			realPart, _ = n.Real.Float64()
		}
		if n.Imag != nil {
			imagPart, _ = n.Imag.Float64()
		}
		return complex(realPart, imagPart), true
	case *ast.Symbol:
		switch n.Name {
		case "i", "I":
			return complex(0, 1), true
		}
		v, ok := env[n.Name]
		return v, ok
	case *ast.UnaryExpr:
		v, ok := evalParametricComplex(n.Expr, env)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.BinaryExpr:
		left, okLeft := evalParametricComplex(n.Left, env)
		right, okRight := evalParametricComplex(n.Right, env)
		if !okLeft || !okRight {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return left + right, true
		case ast.BinarySub:
			return left - right, true
		case ast.BinaryMul:
			return left * right, true
		case ast.BinaryDiv:
			if right == 0 {
				return 0, false
			}
			return left / right, true
		case ast.BinaryPow:
			return cmplx.Pow(left, right), true
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, false
		}
		arg, ok := evalParametricComplex(n.Args[0], env)
		if !ok {
			return 0, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return cmplx.Sqrt(arg), true
		case "log", "ln":
			if arg == 0 {
				return 0, false
			}
			return cmplx.Log(arg), true
		case "exp":
			return cmplx.Exp(arg), true
		case "arctan", "atan":
			return cmplx.Atan(arg), true
		case "arctanh", "atanh":
			return cmplx.Atanh(arg), true
		}
	}
	return 0, false
}

func assertParametricComplexPrimitive(
	t *testing.T,
	integrand string,
	params map[string]complex128,
	points []float64,
) {
	t.Helper()
	done := make(chan string, 1)
	go func() {
		result, err := IntegrateString(integrand, "x", NoOpTracer{})
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- result
	}()
	var result string
	select {
	case result = <-done:
	case <-time.After(parallelLoadTimeout(20 * time.Second)):
		t.Fatalf("IntegrateString(%q) exceeded 20 seconds", integrand)
	}
	if result == "" || IsNoElementaryAnswerOutput(result) || strings.HasPrefix(result, "ERR:") {
		t.Fatalf("%q: expected elementary primitive, got %q", integrand, result)
	}

	primitiveAST, primitiveErrs := parser.Parse(result)
	integrandAST, integrandErrs := parser.Parse(integrand)
	if len(primitiveErrs) > 0 || len(integrandErrs) > 0 || primitiveAST == nil || integrandAST == nil {
		t.Fatalf("parse failure for %q: result=%q primitive_errs=%v integrand_errs=%v",
			integrand, result, primitiveErrs, integrandErrs)
	}

	const h = 1e-6
	checked := 0
	for _, x := range points {
		envPlus := make(map[string]complex128, len(params)+1)
		envMinus := make(map[string]complex128, len(params)+1)
		envAt := make(map[string]complex128, len(params)+1)
		for name, value := range params {
			envPlus[name], envMinus[name], envAt[name] = value, value, value
		}
		envPlus["x"] = complex(x+h, 0)
		envMinus["x"] = complex(x-h, 0)
		envAt["x"] = complex(x, 0)

		plus, okPlus := evalParametricComplex(primitiveAST, envPlus)
		minus, okMinus := evalParametricComplex(primitiveAST, envMinus)
		want, okWant := evalParametricComplex(integrandAST, envAt)
		if len(params) == 0 {
			plus, okPlus = cevalRadicalSum(primitiveAST, complex(x+h, 0))
			minus, okMinus = cevalRadicalSum(primitiveAST, complex(x-h, 0))
			want, okWant = cevalRadicalSum(integrandAST, complex(x, 0))
		}
		if !okPlus || !okMinus || !okWant {
			continue
		}
		got := (plus - minus) / complex(2*h, 0)
		if cmplx.Abs(got-want) > 2e-4*(1+cmplx.Abs(want)) {
			t.Fatalf("%q: wrong derivative at x=%.3f: got %v, want %v\nprimitive=%s",
				integrand, x, got, want, result)
		}
		checked++
	}
	if checked < 2 {
		t.Fatalf("%q: only %d branch-safe points checked for primitive %q", integrand, checked, result)
	}
}

func TestParametricInverseHyperbolicSignFamily(t *testing.T) {
	cases := []struct {
		integrand string
		params    map[string]complex128
		points    []float64
	}{
		{"1/(c^2-x^2)", map[string]complex128{"c": 3}, []float64{0.4, 1.1, 2.0}},
		{"sqrt(a+b*x)/x", map[string]complex128{"a": 4, "b": 2}, []float64{0.5, 1.0, 1.8}},
		{"sqrt(a+b*x)/x^2", map[string]complex128{"a": 4, "b": 2}, []float64{0.5, 1.0, 1.8}},
		{"1/(x*sqrt(a+b*x))", map[string]complex128{"a": 4, "b": 2}, []float64{0.5, 1.0, 1.8}},
		{"1/(x^2*sqrt(a+b*x))", map[string]complex128{"a": 4, "b": 2}, []float64{0.5, 1.0, 1.8}},
		{"1/(A^4-A^2*B^2+(-A^2+B^2)*x^2)", map[string]complex128{"A": 3, "B": 1}, []float64{0.4, 1.0, 1.8}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			assertParametricComplexPrimitive(t, tc.integrand, tc.params, tc.points)
		})
	}
}
