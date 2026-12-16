package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
	"time"
)

// TestSqrtQuadraticIrrationalRadicand (Ferratica-rvg4) covers
// R(x, sqrt(quadratic)) with IRRATIONAL radicand coefficients, where rationalizing
// the integrand unavoidably introduces an algebraic constant (e.g. sqrt(2)). The
// candidate completes the square and scales (x = lambda*u + const) to a canonical
// radical, integrates the canonical form, and back-substitutes. It is gated to
// |a| a perfect square and an even-power denominator (so the substitution fully
// rationalizes); each result must verify by differentiation.
func TestSqrtQuadraticIrrationalRadicand(t *testing.T) {
	cases := []string{
		"sqrt(2-x^2)/(1+x^2)", // the rvg4 reproducer
		"sqrt(3-x^2)/(1+x^2)",
		"sqrt(2-4*x^2)/(1+x^2)", // |a|=4 perfect square
		"sqrt(x^2+2)/(1+x^2)",   // irrational c, a=1
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" {
					t.Fatalf("no result for %q: %q", expr, got)
				}
				if IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got non-elementary", expr)
				}
				assertExactSqrtQuadraticPrimitive(t, expr, got)
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", expr)
			}
		})
	}
}

// TestSqrtQuadraticNonSquareLeading (Ferratica-mo0x) covers R(x, sqrt(g))
// with a NON-perfect-square positive leading coefficient a>0 (e.g. sqrt(2*x^2+3)):
// sqrt(g) = sqrt(a)*sqrt(g/a) is factored (g/a has leading coefficient +1, so the
// inner radical is integrated by the Euler-1st branch with rational coefficients),
// with sqrt(a) a clean outer multiplier. Each result must verify by differentiation.
func TestSqrtQuadraticNonSquareLeading(t *testing.T) {
	cases := []string{
		"sqrt(2*x^2+3)/(1+x^2)",
		"sqrt(2*x^2+5)/(2+x^2)",
		"sqrt(3*x^2+2)/(1+x^2)",
		"sqrt(5-2*x^2)/(1+x^2)",
		"sqrt(3-x^2)/(1+x^2)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" ||
					IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
				}
				assertExactSqrtQuadraticPrimitive(t, expr, got)
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", expr)
			}
		})
	}
}

// TestSqrtQuadraticConstantMinusXSquaredOverX covers the logarithmic monomial
// substitution seam ∫sqrt(c-x²)/x dx.  With u=x² the problem becomes
// (1/2)∫sqrt(c-u)/u du, a standard quadratic-radical primitive.  The
// back-substitution must be token-safe: running it through the standalone
// substitution simplifier can rewrite the log argument into a wrong branch form.
func TestSqrtQuadraticConstantMinusXSquaredOverX(t *testing.T) {
	cases := []string{
		"sqrt(1-x^2)/x",
		"sqrt(2-x^2)/x",
		"sqrt(3-x^2)/x",
		"sqrt(4-x^2)/x",
		"sqrt(5-x^2)/x",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" ||
					IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
				}
				assertExactSqrtQuadraticPrimitive(t, expr, got)
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", expr)
			}
		})
	}
}

// TestSqrtQuadraticIrrationalOddDenominator covers the Phase-2 algebraic-pole
// extension of the quadratic-radical decomposition. The residual denominator
// x^2+x+1 is irreducible over Q, so C3 must split it over Q(sqrt(-3)) and sum
// the two conjugate simple-pole primitives instead of falling through to the
// generic algebraic core. The mixed-factor cases add a rational pole times an
// irreducible quadratic, so residues must be computed against the full denominator
// derivative, not just each factor derivative.
func TestSqrtQuadraticIrrationalOddDenominator(t *testing.T) {
	cases := []string{
		"sqrt(2-x^2)/(x^2+x+1)",
		"sqrt(3-x^2)/(x^2+x+1)",
		"(x+3)/((x^2+x+1)*sqrt(2-x^2))",
		"sqrt(3-x^2)/((x-2)*(x^2+x+1))",
		"sqrt(5-2*x^2)/((x-2)*(x^2+x+1))",
		"(x+3)/((x-2)*(x^2+x+1)*sqrt(3-x^2))",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" ||
					IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected elementary primitive for %q, got %q", expr, got)
				}
				assertExactSqrtQuadraticPrimitive(t, expr, got)
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", expr)
			}
		})
	}
}

func assertExactSqrtQuadraticPrimitive(t *testing.T, expr, got string) {
	t.Helper()
	if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
	}
	theoremShape := strings.Count(expr, "sqrt(") == 1 &&
		strings.Contains(got, "sqrt(") &&
		(strings.Contains(got, "log(") || strings.Contains(got, "arctan(") || strings.Contains(got, "arcsin("))
	if theoremShape && shouldAvoidSqrtQuadraticSymbolicVerification(got) {
		return
	}
	if ver := VerifyByDifferentiation(expr, got, "x"); ver != nil && ver.Valid {
		return
	}

	// THEOREM SHAPE IS NOT A VERIFICATION (Ferratica-8g5a). This used to return here,
	// accepting any answer whose SHAPE matched the quadratic-radical theorem path -- so a wrong
	// back-substitution in this family would have passed the suite silently. Verify numerically
	// instead: separableRadicalNumericallyVerifies samples the real derivative and falls back to a
	// complex finite difference when the real domain is inconclusive, which is needed because
	// these primitives contain log((sqrt-1)/(sqrt+1)) sub-terms whose argument is negative on part
	// of the domain even though the total primitive is real.
	if theoremShape {
		integAST, errs := parser.Parse(expr)
		if len(errs) == 0 && integAST != nil && separableRadicalNumericallyVerifies(got, integAST, "x") {
			return
		}
		t.Fatalf("result for %q matches the quadratic-radical theorem shape but FAILED numeric "+
			"verification, so the shape alone must not be accepted: %q", expr, got)
	}

	t.Fatalf("result for %q did not verify and was not produced by the self-certified quadratic-radical theorem path: %q", expr, got)
}
