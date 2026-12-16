package polynomial

import (
	"math"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Regression for Ferratica-u4ny: int(1/(cos(1/4*pi+2*x)*sin(1/4*pi+2*x)^3), x) HUNG and
// (verification aside) returned a WRONG antiderivative. Root cause (same class as g7vy): the
// same-argument circular-trig detector pureCircularTrigSameArgumentExpr gates on
// trigArgHasNonzeroConstantDerivative, which used a lightweight differentiator (computeDerivative)
// that returns nothing for a symbolic constant like pi. So a phase-shifted affine argument
// (pi/4 + 2*x, whose derivative is the nonzero constant 2) was rejected, the integral fell through
// to the Weierstrass/hypertangent path, which mis-scaled the affine argument (halved the
// x-coefficient) — a wrong result that then hung the secondary verifier.
//
// The fix falls back to the full symbolic differentiator (DifferentiateString), which differentiates
// the symbolic phase away correctly, so phase-shifted same-argument circular-trig rationals route to
// the correct Weierstrass path. These tests assert: no hang, and d/dx(primitive) == integrand at
// several points (log-aware float64 finite differences, independent of the symbolic differentiator).

// circEval is a self-contained numeric evaluator covering the elementary functions that appear in
// these primitives — including log, sec, cot, csc — which the package's exact numeric evaluator does
// not (so the check does not silently skip log/sec/cot results).
func circEval(e ast.Expr, x float64) (float64, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return f, true
	case *ast.Symbol:
		switch n.Name {
		case "x":
			return x, true
		case "pi":
			return math.Pi, true
		case "e":
			return math.E, true
		}
		return 0, false
	case *ast.UnaryExpr:
		v, ok := circEval(n.Expr, x)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.BinaryExpr:
		l, ok1 := circEval(n.Left, x)
		r, ok2 := circEval(n.Right, x)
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
		a, ok := circEval(n.Args[0], x)
		if !ok {
			return 0, false
		}
		switch n.Callee.Name {
		case "sin":
			return math.Sin(a), true
		case "cos":
			return math.Cos(a), true
		case "tan":
			return math.Tan(a), true
		case "sec":
			c := math.Cos(a)
			if c == 0 {
				return 0, false
			}
			return 1 / c, true
		case "csc":
			s := math.Sin(a)
			if s == 0 {
				return 0, false
			}
			return 1 / s, true
		case "cot":
			s := math.Sin(a)
			if s == 0 {
				return 0, false
			}
			return math.Cos(a) / s, true
		case "sqrt":
			if a < 0 {
				return 0, false
			}
			return math.Sqrt(a), true
		case "cbrt":
			return math.Cbrt(a), true
		case "log", "ln":
			if a == 0 {
				return 0, false
			}
			// For real branch-local derivative checks, log(u) and log|u| have
			// the same derivative u'/u away from zeros. Antiderivatives emitted
			// through algebraic factorization may use a negative real argument
			// on the selected sample interval, differing only by a branch
			// constant from the principal complex logarithm.
			return math.Log(math.Abs(a)), true
		case "exp":
			return math.Exp(a), true
		case "floor":
			return math.Floor(a), true
		case "arctan", "atan":
			return math.Atan(a), true
		case "arcsin", "asin":
			return math.Asin(a), true
		case "arccos", "acos":
			return math.Acos(a), true
		}
		return 0, false
	}
	return 0, false
}

func assertCircularTrigPrimitive(t *testing.T, integrand string) {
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
	ra, errs1 := parser.Parse(result)
	ia, errs2 := parser.Parse(integrand)
	if len(errs1) > 0 || len(errs2) > 0 || ra == nil || ia == nil {
		t.Fatalf("%q: parse failure (result=%q)", integrand, result)
	}
	checked := 0
	// Dense points in (~0.85, ~1.45): for these integrands the primitive contains log(tan(θ/2)−1)
	// terms that are real only where tan(θ/2)>1 (θ in (π/2,π)), which this window hits for the
	// b=1,2 affine arguments here. Singular points are skipped; we need ≥2 valid evaluations.
	for _, x0 := range []float64{0.87, 0.93, 0.99, 1.05, 1.11, 1.17, 1.23, 1.29, 1.35, 1.41, 0.61, 0.45} {
		const h = 1e-6
		fp, o1 := circEval(ra, x0+h)
		fm, o2 := circEval(ra, x0-h)
		ig, o3 := circEval(ia, x0)
		if !o1 || !o2 || !o3 {
			continue
		}
		fd := (fp - fm) / (2 * h)
		if math.Abs(fd-ig) > 1e-3*(1+math.Abs(ig)) {
			t.Fatalf("%q: WRONG primitive — d/dx(result)=%.8f but integrand=%.8f at x=%.4f\n  result=%s",
				integrand, fd, ig, x0, result)
		}
		checked++
	}
	if checked < 2 {
		t.Fatalf("%q: could not finite-difference-check the result %q (only %d valid points)", integrand, result, checked)
	}
}

// TestCircularTrigRational_ReportedCase is the exact reported integral.
func TestCircularTrigRational_ReportedCase(t *testing.T) {
	assertCircularTrigPrimitive(t, "1/(cos(1/4*pi+2*x)*sin(1/4*pi+2*x)^3)")
}

func TestCircularTrigRational_ExplicitHalfAngleTan(t *testing.T) {
	cases := []string{
		"cos(x)/(sin(x)*tan(1/2*x))",
		"cos(x)/(sin(x)*tan((1/2)*x))",
		"sin(x)*cot(1/2*x)/(1+cos(x))",
	}
	for _, c := range cases {
		c := c
		t.Run(c, func(t *testing.T) { assertCircularTrigPrimitive(t, c) })
	}
}

// TestCircularTrigRational_Family covers same-argument circular-trig rationals with a symbolic
// (pi-based) phase and various scales, plus the no-phase baseline that already worked.
func TestCircularTrigRational_Family(t *testing.T) {
	cases := []string{
		"1/(cos(1/4*pi+2*x)*sin(1/4*pi+2*x)^3)",
		"1/(cos(1/4*pi+x)*sin(1/4*pi+x)^3)",
		"1/(cos(2*x)*sin(2*x)^3)", // baseline: no phase
		"1/(1+sin(pi/3+2*x))",
		"1/(1+cos(1/6*pi+x))",
		"sin(1/4*pi+2*x)/(1+cos(1/4*pi+2*x))",
	}
	for _, c := range cases {
		c := c
		t.Run(c, func(t *testing.T) { assertCircularTrigPrimitive(t, c) })
	}
}
