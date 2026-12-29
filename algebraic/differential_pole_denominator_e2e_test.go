package algebraic_test

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// These ended in "incompatible field variables" on most runs or on all of them: the residue step took
// the poles of dx from a generator other than the curve's base variable (Ferratica-bl7hl).
// None of these is decided yet. The request must end undecided, never in an error and never in a proof.
func TestDifferentialPolesInAnotherGeneratorAreUndecided(t *testing.T) {
	for _, expr := range []string{
		"sqrt(1+sqrt(x+exp(x)))",
		"sqrt(x+sqrt(x+exp(x)))",
		"exp(x)*sqrt(1+sqrt(x+exp(x)))",
		"sqrt(1+sqrt(x+a*exp(x)))",
		"sqrt(1+sqrt(x+tan(x)))",
	} {
		t.Run(expr, func(t *testing.T) {
			for run := 0; run < 3; run++ {
				o, err := polynomial.IntegrateExpr(expr, "x", nil)
				if err != nil || o == nil {
					t.Fatalf("run %d: want an undecided outcome, got error %v", run, err)
				}
				if o.Status == polynomial.IntegrationStatusSuccess {
					checkRenderedPrimitive(t, expr, o.Formatted)
				} else if o.Status != polynomial.IntegrationStatusUnsupported {
					t.Fatalf("run %d: want an undecided outcome, got %s/%s: %s", run, o.Status, o.Semantics, o.Formatted)
				}
			}
		})
	}
}

// Two of the integrands above are proved non-elementary since the Risch equation is solved over a
// tower with radicals: the logarithmic mixed case (Bronstein 1990, Props 2.13-2.15, (S_log2), p.146)
// with θ = log x on top. All τ_p are zero, so f = c·y, y² = u + θ, has an elementary integral iff
// (B·y)' = c·y for some B in k[θ], that is 2(u + θ)·B' + (u' + 1/x)·B = 2c·(u + θ). By hand: if B has
// degree d ≥ 1 in θ, the θ^(d+1) coefficient makes b_d a constant, and the θ^d coefficient asks for
// b_(d−1)' = (r_d − b_d·u' − (2d+1)·b_d/x)/2 in k, r_d the θ^d coefficient of the right side,
// which needs log x unless b_d = 0. So B = b in k,
// b' = c, and the constant term leaves (u' + 1/x)·b = 0:
//   - u = tan x, c = 1: b = x + const, and (1 + tan²x + 1/x)(x + const) ≠ 0;
//   - u = exp x, c = exp x: b = exp x + const, and (exp x + 1/x)(exp x + const) ≠ 0.
func TestDifferentialPolesInAnotherGeneratorProvedOverLog(t *testing.T) {
	for _, expr := range []string{"exp(x)*sqrt(log(x)+exp(x))", "sqrt(tan(x)+log(x))"} {
		t.Run(expr, func(t *testing.T) {
			for run := 0; run < 3; run++ {
				o, err := polynomial.IntegrateExpr(expr, "x", nil)
				if err != nil || o == nil {
					t.Fatalf("run %d: no outcome: %v", run, err)
				}
				if o.Status != polynomial.IntegrationStatusNonElementary || o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
					t.Fatalf("run %d: want a proof, got %s/%s: %s", run, o.Status, o.Semantics, o.Formatted)
				}
				if o.ExactResult == nil || !strings.HasPrefix(o.ExactResult.NonElementaryReason, "certified non-elementary (logarithmic mixed case, Bronstein 1990)") {
					t.Fatalf("run %d: the verdict carries no certificate of the logarithmic mixed case: %+v", run, o.ExactResult)
				}
			}
		})
	}
}

// sqrt(exp(x)+exp(x^2)) is proved non-elementary over the certified lower tower
// (Ferratica-fk3ju). At infinity in the top exponential the coefficient of y solves
// g' + x*g = 1, which has no solution in Q(x)(exp(x)): Bronstein 1990, Prop 2.18, p.151. Its
// elementary sibling is in the test below.
func TestDifferentialPolesInAnotherGeneratorProved(t *testing.T) {
	const expr = "sqrt(exp(x)+exp(x^2))"
	for run := 0; run < 3; run++ {
		o, err := polynomial.IntegrateExpr(expr, "x", nil)
		if err != nil || o == nil {
			t.Fatalf("run %d: no outcome: %v", run, err)
		}
		if o.Status != polynomial.IntegrationStatusNonElementary || o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
			t.Fatalf("run %d: want a proof, got %s/%s: %s", run, o.Status, o.Semantics, o.Formatted)
		}
		if o.ExactResult == nil || !strings.HasPrefix(o.ExactResult.NonElementaryReason, "certified non-elementary (exponential mixed case, Bronstein 1990)") {
			t.Fatalf("run %d: the verdict carries no certificate of the exponential mixed case: %+v", run, o.ExactResult)
		}
	}
}

// Elementary integrands over the same fields keep their answers.
func TestDifferentialPolesInAnotherGeneratorKeepAnswers(t *testing.T) {
	for _, expr := range []string{
		"(1+exp(x))/(4*sqrt(x+exp(x))*sqrt(1+sqrt(x+exp(x))))",
		"(exp(x)+2*x*exp(x^2))/sqrt(exp(x)+exp(x^2))",
		"(1+exp(x))/(sqrt(x+exp(x))*(1+sqrt(x+exp(x)))^(3/2))",
		"(1+1/x)/(4*sqrt(x+log(x))*sqrt(1+sqrt(x+log(x))))",
	} {
		t.Run(expr, func(t *testing.T) {
			o, err := polynomial.IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("no outcome: %v", err)
			}
			if o.Status != polynomial.IntegrationStatusSuccess {
				t.Fatalf("want an answer, got %s: %s", o.Status, o.Formatted)
			}
			checkRenderedPrimitive(t, expr, o.Formatted)
		})
	}
}
