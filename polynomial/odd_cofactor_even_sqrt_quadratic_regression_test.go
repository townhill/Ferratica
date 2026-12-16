package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Regression (Ferratica, RUBI/Hearn parametric family): x*R(x^2)/sqrt(Q(x^2)) —
// an odd cofactor over a biquadratic (EVEN quartic) radical — declined as "non-elementary"
// with SYMBOLIC coefficients, even though the exact substitution u=x^2 reduces it to the
// parametric sqrt-quadratic Euler integral the pipeline already handles. The exact core
// integrates the concrete-coefficient version directly, so only the parametric cases
// regressed. tryIntegrateOddCofactorEvenSqrtQuadratic performs the reduction and certifies
// by differentiation (these integrands are complex-valued on part of the real axis, so a
// real finite-difference check cannot sample them — the test verifies in the complex plane).
func TestOddCofactorEvenSqrtQuadratic(t *testing.T) {
	cases := []struct {
		integrand string
		variable  string
		params    map[string]complex128
	}{
		{"r/sqrt(-alpha^2+2*e*r^2-2*k*r^4)", "r", map[string]complex128{"alpha": 1.3, "e": 0.7, "k": 0.9}},
		{"r/sqrt(-alpha^2+2*b*r^2-2*k*r^4)", "r", map[string]complex128{"alpha": 1.1, "b": 0.8, "k": 1.2}},
		{"x/sqrt(a+b*x^2+c*x^4)", "x", map[string]complex128{"a": 0.6, "b": 1.4, "c": 0.5}},
		{"x^3/sqrt(1-x^4)", "x", map[string]complex128{}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			params := make([]string, 0, len(tc.params))
			for p := range tc.params {
				params = append(params, p)
			}
			got, err := IntegrateStringWithParams(tc.integrand, tc.variable, params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q) error: %v", tc.integrand, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
			}
			iAST, e1 := parser.Parse(tc.integrand)
			rAST, e2 := parser.Parse(got)
			if e1 != nil || e2 != nil {
				t.Fatalf("parse error: %v %v", e1, e2)
			}
			// Independent complex finite-difference derivative check at several points
			// (real and off-axis), sound where the integrand/primitive are complex-valued.
			const h = 1e-6
			checked := 0
			for _, x0 := range []complex128{0.35 + 0.1i, 0.8, 1.2 + 0.2i, 0.5 - 0.15i} {
				bind := func(xv complex128) map[string]complex128 {
					m := map[string]complex128{tc.variable: xv}
					for k, v := range tc.params {
						m[k] = v
					}
					return m
				}
				fp, ok1 := evalMultiVarComplex(rAST, bind(x0+h))
				fm, ok2 := evalMultiVarComplex(rAST, bind(x0-h))
				ig, ok3 := evalMultiVarComplex(iAST, bind(x0))
				if !ok1 || !ok2 || !ok3 {
					continue
				}
				d := (fp - fm) / (2 * h)
				if cmplx.Abs(d-ig) > 1e-4*(1+cmplx.Abs(ig)) {
					t.Fatalf("derivative mismatch for %q at %v: d=%v integrand=%v", tc.integrand, x0, d, ig)
				}
				checked++
			}
			if checked < 2 {
				t.Fatalf("could not verify %q at enough complex sample points (%d)", tc.integrand, checked)
			}
		})
	}
}

// evalMultiVarComplex evaluates an AST in complex128 with the given symbol bindings.
// Supports the operators and functions these primitives use (+,-,*,/,^, sqrt, log, arctan,
// and the constants i, pi, e when unbound).
func evalMultiVarComplex(e ast.Expr, env map[string]complex128) (complex128, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return 0, false
		}
		f, _ := n.Value.Float64()
		return complex(f, 0), true
	case *ast.Symbol:
		if v, ok := env[n.Name]; ok {
			return v, true
		}
		switch strings.ToLower(n.Name) {
		case "i":
			return 1i, true
		case "pi":
			return complex(3.141592653589793, 0), true
		case "e":
			return complex(2.718281828459045, 0), true
		}
		return 0, false
	case *ast.UnaryExpr:
		v, ok := evalMultiVarComplex(n.Expr, env)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, false
		}
		a, ok := evalMultiVarComplex(n.Args[0], env)
		if !ok {
			return 0, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return cmplx.Sqrt(a), true
		case "log":
			return cmplx.Log(a), true
		case "arctan", "atan":
			return cmplx.Atan(a), true
		}
		return 0, false
	case *ast.BinaryExpr:
		l, ok1 := evalMultiVarComplex(n.Left, env)
		r, ok2 := evalMultiVarComplex(n.Right, env)
		if !ok1 || !ok2 {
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
			return l / r, true
		case ast.BinaryPow:
			return cmplx.Pow(l, r), true
		}
	}
	return 0, false
}
