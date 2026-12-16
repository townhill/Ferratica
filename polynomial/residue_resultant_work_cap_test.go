package polynomial

import (
	"errors"
	"fmt"
	"strings"
	"testing"
)

// Ferratica-js2w6. The parametric residue resultant had only the after-the-fact bit cap
// on its remainders; the per-step coefficient-work estimate that guards the integral-domain PRS
// was passed as 0 on the field path, so one pseudo-division could run for minutes. The field PRS
// now checks the product estimate of each step against maxWork before running it.
func TestResultantWithFieldBudgetsWorkCapIsAStepGuard(t *testing.T) {
	field := NewDifferentialField("x")
	A := parsePolyOverField(t, "(a*x^2 + b*x + c)*(d*x + e2)", "x")
	B := parsePolyOverField(t, "(c*x^2 + a)*(x + d)", "x")
	exact, err := ResultantWithField(A, B, field)
	if err != nil {
		t.Fatal(err)
	}
	// The first step's estimate is the product of the operands' coefficient term counts.
	first := polyOverFieldMulWorkEstimate(A, B, 0)
	if first <= 1 {
		t.Fatalf("degenerate estimate %d", first)
	}
	if _, err := ResultantWithFieldBudgets(A, B, field, 0, first-1); !errors.Is(err, ErrCoefficientWorkBudget) {
		t.Fatalf("a cap below the first step's estimate must decline with ErrCoefficientWorkBudget, got %v", err)
	}
	generous, err := ResultantWithFieldBudgets(A, B, field, 0, 1<<40)
	if err != nil {
		t.Fatal(err)
	}
	if !generous.Sub(exact).IsZero() {
		t.Fatalf("a generous cap must reproduce the unbudgeted resultant")
	}
	zero, err := ResultantWithFieldBudgets(A, B, field, 0, 0)
	if err != nil || !zero.Sub(exact).IsZero() {
		t.Fatalf("maxWork 0 must be the unbudgeted resultant: %v", err)
	}
}

// Ferratica-yp96g. When the PRS ends with a defective step (degree m > 1 straight to a
// constant R_k) the resultant is formed outside the metered PRS loop, as R_k^m times powers of
// the leading coefficients. maxWork now bounds each of those products too. Fixture: the PRS of
// x^4+a+d and b*x^2+c+f is [4, 2, 0], and R_k = -(b^3*(a+d) + b*(c+f)^2) outweighs both operands,
// so forming R_k^2 costs more than the one pseudo-division step.
func TestResultantWithFieldBudgetsMetersTheDefectiveCorrection(t *testing.T) {
	field := NewDifferentialField("x")
	A := parsePolyOverField(t, "x^4 + a + d", "x")
	B := parsePolyOverField(t, "b*x^2 + c + f", "x")
	exact, err := ResultantWithField(A, B, field)
	if err != nil {
		t.Fatal(err)
	}
	prs, err := subresultantPRSWithFieldBudgets(A, B, field, 0, 0, 0, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(prs) < 3 || prs[1].Degree() != 2 || prs[2].Degree() != 0 {
		t.Fatalf("fixture drifted: want a PRS 4, 2, 0, got %v", prs)
	}
	step := polyOverFieldMulWorkEstimate(A, B, 0)
	rk := polyOverFieldCoefficientWeight(prs[2], 0)
	if rk*rk <= step {
		t.Fatalf("fixture drifted: R_k^2 (weight %d squared) no longer outweighs the step estimate %d", rk, step)
	}

	// One below R_k^2's product: the cap admits the PRS step, and the correction exceeds it.
	limit := rk*rk - 1
	if _, err := ResultantWithFieldBudgets(A, B, field, 0, limit); !errors.Is(err, ErrCoefficientWorkBudget) ||
		!strings.Contains(err.Error(), "subresultant correction") {
		t.Fatalf("a cap that admits the PRS step but not R_k^2 must decline in the correction with ErrCoefficientWorkBudget, got %v", err)
	}
	// Unmetered and generously metered corrections agree with the unbudgeted resultant.
	for _, stepWork := range []int{0, 1 << 40} {
		got, err := subresultantResultantFromPRSMetered(prs, stepWork)
		if err != nil {
			t.Fatalf("stepWork %d: %v", stepWork, err)
		}
		if !got.Sub(exact).IsZero() {
			t.Fatalf("stepWork %d: metered correction %s differs from the resultant %s", stepWork, got, exact)
		}
	}
	generous, err := ResultantWithFieldBudgets(A, B, field, 0, 1<<40)
	if err != nil || !generous.Sub(exact).IsZero() {
		t.Fatalf("a generous cap must reproduce the unbudgeted resultant: %v", err)
	}

	// Control: a PRS without a defective final step has no correction to meter, so the same cap
	// lets it through.
	C := parsePolyOverField(t, "x^2 + a + d", "x")
	D := parsePolyOverField(t, "b*x + c + f", "x")
	want, err := ResultantWithField(C, D, field)
	if err != nil {
		t.Fatal(err)
	}
	got, err := ResultantWithFieldBudgets(C, D, field, 0, limit)
	if err != nil || !got.Sub(want).IsZero() {
		t.Fatalf("a non-defective PRS under the same cap must succeed: %v", err)
	}
}

// The batch-6 row and its neighbours through the string API the harness uses; the core's
// residue step declines on the work cap and the Euler route answers. Each answer is checked by
// complex differentiation at two parameter sets.
func TestInverseSqrtQuadraticCubeOverLinearPowerParametricTerminates(t *testing.T) {
	for n := 2; n <= 5; n++ {
		input := fmt.Sprintf("1/((d+e*x)^%d*(a+c*x^2)^(3/2))", n)
		t.Run(input, func(t *testing.T) {
			s, err := IntegrateStringWithParams(input, "x", []string{"a", "c", "d", "e"})
			if err != nil || strings.TrimSpace(s) == "" || IsNoElementaryAnswerOutput(s) || strings.Contains(s, "Undecided") {
				t.Fatalf("%q, %v", s, err)
			}
			for _, p := range []map[string]float64{{"a": 3, "c": 2, "d": 5, "e": 7}, {"a": -2, "c": 3, "d": -1, "e": 2}} {
				assertRadicalPullbackDerivative(t, input, s, p)
			}
		})
	}
}

// Ferratica-ms2rs. resultantWithCoefficientWorkLimit passed its limit to the PRS steps
// but formed the defective-step correction unmetered, so the one limited resultant of
// residuesRefuteLogDerivative ran without end on the RUBI 6.1.7 row
// (d*sinh(e+f*x))^m*(a+b*sinh(e+f*x)^2)^p. The limit now bounds the correction's products too.
// Same fixture as the field-budget test above: a PRS of degrees 4, 2, 0 whose R_k^2 outweighs the
// one pseudo-division step.
func TestResultantWithCoefficientWorkLimitMetersTheDefectiveCorrection(t *testing.T) {
	fixtures := []struct{ a, b string }{
		{"x^4 + a + d", "b*x^2 + c + f"},
		{"x^6 + a + d", "b*x^3 + c + f"},
		{"b*x^2 + c + f", "x^4 + a + d"}, // swapped operands take the same path
	}
	for _, fx := range fixtures {
		t.Run(fx.a+" | "+fx.b, func(t *testing.T) {
			A := parsePolyOverField(t, fx.a, "x")
			B := parsePolyOverField(t, fx.b, "x")
			exact, err := Resultant(A, B)
			if err != nil {
				t.Fatal(err)
			}
			prs, err := SubresultantPRS(A, B)
			if err != nil {
				t.Fatal(err)
			}
			if len(prs) < 3 || prs[1].Degree() < 2 || prs[2].Degree() != 0 {
				t.Fatalf("fixture drifted: want a defective PRS ending m > 1 -> 0, got %v", prs)
			}
			step := polyOverFieldMulWorkEstimate(A, B, 0)
			rk := polyOverFieldCoefficientWeight(prs[2], 0)
			if rk*rk <= step {
				t.Fatalf("fixture drifted: R_k^2 (weight %d squared) no longer outweighs the step estimate %d", rk, step)
			}
			// One below R_k^2's product: the PRS is admitted, the correction is not.
			if _, err := subresultantPRSWithCoefficientWorkLimit(A, B, rk*rk-1); err != nil {
				t.Fatalf("fixture drifted: the PRS itself must fit under the cap: %v", err)
			}
			if _, err := resultantWithCoefficientWorkLimit(A, B, rk*rk-1); !errors.Is(err, ErrCoefficientWorkBudget) ||
				!strings.Contains(err.Error(), "subresultant correction") {
				t.Fatalf("a cap that admits the PRS but not R_k^2 must decline in the correction, got %v", err)
			}
			for _, limit := range []int{0, 1 << 40} {
				got, err := resultantWithCoefficientWorkLimit(A, B, limit)
				if err != nil {
					t.Fatalf("limit %d: %v", limit, err)
				}
				if !got.Sub(exact).IsZero() {
					t.Fatalf("limit %d: %s differs from the resultant %s", limit, got, exact)
				}
			}
		})
	}

	// Control: no defective final step, so there is no correction and a small cap that admits the
	// PRS step lets the resultant through.
	C := parsePolyOverField(t, "x^2 + a + d", "x")
	D := parsePolyOverField(t, "b*x + c + f", "x")
	want, err := Resultant(C, D)
	if err != nil {
		t.Fatal(err)
	}
	got, err := resultantWithCoefficientWorkLimit(C, D, polyOverFieldMulWorkEstimate(C, D, 0)+1)
	if err != nil || !got.Sub(want).IsZero() {
		t.Fatalf("a non-defective PRS under a cap that admits its step must succeed: %v", err)
	}
}
