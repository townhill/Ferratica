package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// cevalSqrtQuad evaluates an AST over the complex plane with x bound to a complex value,
// supporting the operators and functions that appear in R(x,sqrt(quadratic)) primitives.
// Complex evaluation is required because correct real-valued primitives of these integrals
// are routinely written with complex-looking sub-terms (sqrt of a negative golden-ratio
// conjugate, etc.) whose imaginary parts cancel; a real-only evaluator (NaN on sqrt<0)
// cannot check them.
func cevalSqrtQuad(e ast.Expr, x complex128) (complex128, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return complex(f, 0), true
	case *ast.Symbol:
		if n.Name == "x" {
			return x, true
		}
		if n.Name == "pi" {
			return complex(math.Pi, 0), true
		}
		return 0, false
	case *ast.UnaryExpr:
		v, ok := cevalSqrtQuad(n.Expr, x)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.BinaryExpr:
		l, o1 := cevalSqrtQuad(n.Left, x)
		r, o2 := cevalSqrtQuad(n.Right, x)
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
			return l / r, true
		case ast.BinaryPow:
			return cmplx.Pow(l, r), true
		}
		return 0, false
	case *ast.CallExpr:
		if len(n.Args) != 1 || n.Callee == nil {
			return 0, false
		}
		a, ok := cevalSqrtQuad(n.Args[0], x)
		if !ok {
			return 0, false
		}
		switch n.Callee.Name {
		case "sqrt":
			// Normalize signed zero before choosing the principal square-root branch.
			// Algebraically identical spellings such as -1-5*x^2 and
			// (-1)+(-5)*x^2 can otherwise carry opposite ±0 imaginary parts through
			// unary negation, making cmplx.Sqrt choose conjugate branches.
			if imag(a) == 0 {
				a = complex(real(a), 0)
			}
			return cmplx.Sqrt(a), true
		case "log", "ln":
			return cmplx.Log(a), true
		case "arctan", "atan":
			return cmplx.Atan(a), true
		case "arcsin", "asin":
			return cmplx.Asin(a), true
		case "arctanh", "atanh":
			return cmplx.Atanh(a), true
		}
		return 0, false
	}
	return 0, false
}

// complexFDVerify checks d/dx(answer) ≈ integrand at several real points via a complex
// finite difference. Returns the worst error and the number of points checked.
func complexFDVerify(t *testing.T, answer, integrand string, samples []float64) (float64, int) {
	t.Helper()
	fa, e1 := parser.Parse(answer)
	ga, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || fa == nil || ga == nil {
		return math.Inf(1), 0
	}
	const h = 1e-6
	worst, n := 0.0, 0
	for _, xr := range samples {
		x := complex(xr, 0)
		fp, o1 := cevalSqrtQuad(fa, x+complex(h, 0))
		fm, o2 := cevalSqrtQuad(fa, x-complex(h, 0))
		g, o3 := cevalSqrtQuad(ga, x)
		if !o1 || !o2 || !o3 {
			continue
		}
		d := (fp - fm) / complex(2*h, 0)
		if e := cmplx.Abs(d - g); e > worst {
			worst = e
		}
		n++
	}
	return worst, n
}

// TestAlgebraicSqrtQuadraticCorrectness is the regression for Ferratica-2pjs: the
// generic algebraic Rothstein-Trager log part returned WRONG primitives (missing the
// first-kind/arcsin part; wrong residues) for a class of R(x, sqrt(1-x^2)) integrands —
// e.g. arctan(x+sqrt(1-x^2)) and x^2/(sqrt(1-x^2)*(1-x^2+x^4)) — and the symbolic verifier
// SKIPS over the algebraic tower, so the wrong answers were emitted unflagged.
//
// The fix routes these through the complete, self-verifying Euler-substitution method:
//   - the rational t-integral's complex-conjugate quadratic Rothstein-Trager residue is
//     canonicalized to a real arctan/log form (extractZLinearPartsModQuadratic);
//   - the inverse-trig·algebraic IBP candidate computes its algebraic sub-integral via the
//     forced Euler path and accepts on a numeric finite-difference check when symbolic
//     verification skips.
//
// Each primitive must be elementary, expose no internal variable, and have a derivative
// that numerically matches the integrand (complex finite difference).
func TestAlgebraicSqrtQuadraticCorrectness(t *testing.T) {
	cases := []string{
		"arctan(x+sqrt(1-x^2))",               // headline 2pjs reproducer (was wrong)
		"x*arctan(x+sqrt(1-x^2))/sqrt(1-x^2)", // sibling (was wrong)
		"x^2/(sqrt(1-x^2)*(1-x^2+x^4))",       // direct algebraic, quartic denom (was wrong Sigma)
		"x^2*(x^2-2)/(2*sqrt(1-x^2)*(1-x^2+x^4))",
		// Controls that were already correct and must stay correct (and clean):
		"x*arctan(x)/sqrt(1-x^2)",
		"1/((1+x^2)*sqrt(1-x^2))",
		"sqrt(1-x^2)/(1+x^2)",
	}
	samples := []float64{0.15, 0.3, 0.45, 0.6, -0.4}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			res, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(res) == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, res)
			}
			if strings.Contains(res, "Σ") || strings.Contains(res, "z*log") {
				t.Fatalf("result for %q still carries an unresolved Σ root-sum: %q", expr, res)
			}
			if containsExposedInternalVar(res, "x") || strings.Contains(res, "tEuler") {
				t.Fatalf("result for %q leaks an internal variable: %q", expr, res)
			}
			worst, n := complexFDVerify(t, res, expr, samples)
			if n == 0 {
				t.Fatalf("could not numerically evaluate the primitive for %q: %q", expr, res)
			}
			if worst > 1e-6 {
				t.Fatalf("d/dx of primitive for %q does not match integrand (worst err %.2e): %q", expr, worst, res)
			}
		})
	}
}

// TestSqrtQuadraticLogDerivativeStaysClean guards that the clean log-derivative form for
// the norm-artifact (1+sqrt) family is preserved (the forced-Euler routing is scoped to the
// inverse-trig IBP sub-integral, so directly-integrated log-derivatives keep their clean
// closed form rather than an equivalent uglier Euler form — Ferratica-j6ld).
func TestSqrtQuadraticLogDerivativeStaysClean(t *testing.T) {
	res, err := IntegrateString("x/(sqrt(x^2+2)*(1+sqrt(x^2+2)))", "x")
	if err != nil {
		t.Fatalf("error: %v", err)
	}
	flat := strings.ReplaceAll(res, " ", "")
	if !strings.Contains(flat, "log(1+sqrt(x^2+2))") && !strings.Contains(flat, "log(1+sqrt(2+x^2))") {
		t.Fatalf("expected the clean log(1+sqrt(x^2+2)) form, got: %q", res)
	}
}

func TestQuadraticRadicalQuotientAtanhRegression(t *testing.T) {
	base := "(1+2*x)*sqrt(1-5*x-5*x^2)/(x*(1+x)*(2+x)*sqrt(1-x-x^2))"
	cases := []string{
		base,
		"2*(" + base + ")",
	}
	samples := []float64{0.08, 0.15, -0.25, -0.5}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			start := time.Now()
			res, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if time.Since(start) > parallelLoadTimeout(3*time.Second) {
				t.Fatalf("IntegrateString(%q) took too long: %v, result=%q", expr, time.Since(start), res)
			}
			if strings.TrimSpace(res) == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, res)
			}
			if !strings.Contains(strings.ToLower(res), "atanh(") {
				t.Fatalf("expected an atanh logarithmic-differential primitive for %q, got %q", expr, res)
			}
			if containsExposedInternalVar(res, "x") {
				t.Fatalf("result for %q leaks an internal variable: %q", expr, res)
			}
			worst, n := complexFDVerify(t, res, expr, samples)
			if n == 0 {
				t.Fatalf("could not numerically evaluate the primitive for %q: %q", expr, res)
			}
			if worst > 1e-6 {
				t.Fatalf("d/dx of primitive for %q does not match integrand (worst err %.2e): %q", expr, worst, res)
			}
		})
	}
}

func TestRadicalSumLogDerivativeRegression(t *testing.T) {
	cases := []struct {
		expr        string
		wantSnippet string
		samples     []float64
	}{
		{
			expr:        "x*(-sqrt(-4+x^2)+x^2*sqrt(-4+x^2)-4*sqrt(-1+x^2)+x^2*sqrt(-1+x^2))/((4-5*x^2+x^4)*(1+sqrt(-4+x^2)+sqrt(-1+x^2)))",
			wantSnippet: "log(1+sqrt(-4+x^2)+sqrt(-1+x^2))",
			samples:     []float64{2.25, 2.8, 3.4},
		},
		{
			expr:        "x*((x^2-4)*sqrt(x^2-9)-(x^2-9)*sqrt(x^2-4))/((x^2-9)*(x^2-4)*(1+sqrt(x^2-9)-sqrt(x^2-4)))",
			wantSnippet: "log(1+sqrt(x^2-9)-sqrt(x^2-4))",
			samples:     []float64{3.4, 4.2, 5.5},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			start := time.Now()
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if time.Since(start) > parallelLoadTimeout(3*time.Second) {
				t.Fatalf("IntegrateString(%q) took too long: %v, result=%q", tc.expr, time.Since(start), res)
			}
			flat := strings.ReplaceAll(res, " ", "")
			if !strings.Contains(flat, tc.wantSnippet) {
				t.Fatalf("expected clean radical-sum logarithm containing %q, got %q", tc.wantSnippet, res)
			}
			if containsExposedInternalVar(res, "x") {
				t.Fatalf("result for %q leaks an internal variable: %q", tc.expr, res)
			}
			worst, n := complexFDVerify(t, res, tc.expr, tc.samples)
			if n == 0 {
				t.Fatalf("could not numerically evaluate the primitive for %q: %q", tc.expr, res)
			}
			if worst > 1e-6 {
				t.Fatalf("d/dx of primitive for %q does not match integrand (worst err %.2e): %q", tc.expr, worst, res)
			}
		})
	}
}
