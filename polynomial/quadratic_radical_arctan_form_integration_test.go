package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-zo56. y^2 = A*x^2+B*x+C with A = -s^2 and sqrt(B^2-4*A*C) OUTSIDE the
// coefficient field used to be declined by the algebraic core, which then reported the
// integral as non-elementary and left the service to an Euler substitution whose output was
// unusable, e.g.
//
//	INT dx/sqrt(a-x^2) = ((-2)*arctan(((sqrt(a-x^2)-sqrt(a))/x)/sqrt(1)))/sqrt(1).
//
// The arctan closed form needs no discriminant root. See
// algebraic/quadratic_radical_arctan_form_test.go for the shape table and the proof that the
// new term is covered by the derivative gate.

func TestQuadraticRadicalNonSquareDiscriminantIsElementary(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(3-x^2)",      // disc 12
		"1/sqrt(-x^2+x+1)",   // disc 5
		"1/sqrt(-x^2+2*x+2)", // disc 12
		"1/sqrt(a-x^2)",      // disc 4a, parametric
		"1/sqrt(b-x^2)",      // disc 4b, parametric
		"1/sqrt(2*a-x^2)",    // disc 8a, parametric
		"1/sqrt(-x^2+a*x+1)", // disc a^2+4, parametric
		"sqrt(3-x^2)/x^2",    //
		"sqrt(a-x^2)/x^2",    // parametric
	} {
		core, err := integrateExprExactCore(expr, "x", DefaultIntegrateOptions(), NoOpTracer{})
		if err != nil {
			t.Errorf("%s: core error: %v", expr, err)
			continue
		}
		if core.Result == nil || !core.Result.IsElementary {
			t.Errorf("%s: core reports NON-ELEMENTARY; this genus-0 integral is always elementary", expr)
		}
	}
}

// TestParametricQuadraticRadicalArctanEndToEnd pins the user-visible answers for the family
// that used to receive the sqrt(1)-carrying Euler output.
func TestParametricQuadraticRadicalArctanEndToEnd(t *testing.T) {
	cases := []struct{ expr, want string }{
		{"1/sqrt(a-x^2)", "arctan(x/sqrt(a - x^2))"},
		{"1/sqrt(b-x^2)", "arctan(x/sqrt(b - x^2))"},
		// Repeated origin poles are reduced by the symbolic Laurent route, which writes the arctan
		// tail in the same compact x/sqrt(Q) form as the 1/sqrt(a-x^2) case above. This was pinned
		// as x*sqrt(Q)/Q, the form the general algebraic path happened to emit; the two agree on
		// the same square-root sheet, and the derivative check below verifies the answer
		// independently (Ferratica-py81).
		{"sqrt(a-x^2)/x^2", "(-sqrt(a - x^2))/x - arctan(x/sqrt(a - x^2))"},
		// Moved from TestNumericQuadraticRadicalsKeepArcsinForm, where it pinned arcsin(x/a).
		// That differentiates to sign(a)/sqrt(a^2-x^2), wrong for every a < 0;
		// TestParametricQuadraticRadicalEndToEnd checks a = -3 and rejects it (Ferratica-py81).
		{"sqrt(a^2-x^2)/x^2", "(-sqrt(a^2 - x^2))/x - arctan(x/sqrt(a^2 - x^2))"},
	}
	for _, tc := range cases {
		out, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if out.Formatted != tc.want {
			t.Errorf("%s:\n got  %s\n want %s", tc.expr, out.Formatted, tc.want)
		}
		if strings.Contains(out.Formatted, "sqrt(1)") {
			t.Errorf("%s: answer still carries the Euler sqrt(1) artefact: %s", tc.expr, out.Formatted)
		}
		// x/sqrt(Q) and x*sqrt(Q)/Q agree on the same square-root sheet.
		// Pin the existing compact display while independently checking the
		// derivative, including complex points outside the real radical domain.
		assertRadicalPullbackDerivative(t, tc.expr, out.Formatted, map[string]float64{"a": 2, "b": 3})
	}
}

// TestNumericQuadraticRadicalsKeepArcsinForm guards against the arctan route displacing the
// more conventional arcsin answers on the numeric members of the same family.
func TestNumericQuadraticRadicalsKeepArcsinForm(t *testing.T) {
	cases := []struct{ expr, want string }{
		{"1/sqrt(1-x^2)", "arcsin(x)"},
		{"1/sqrt(3-x^2)", "arcsin(x/sqrt(3))"},
		{"1/sqrt(-x^2+x+1)", "arcsin((x - 1/2)/(sqrt(5/4)))"},
		// sqrt(a^2-x^2)/x^2 used to be pinned here as arcsin(x/a). It is a symbolic member, not a
		// numeric one, and arcsin(x/a) is wrong for a < 0; its sheet-safe arctan answer is pinned in
		// TestParametricQuadraticRadicalArctanEndToEnd instead (Ferratica-py81).
	}
	for _, tc := range cases {
		out, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if out.Formatted != tc.want {
			t.Errorf("%s:\n got  %s\n want %s", tc.expr, out.Formatted, tc.want)
		}
	}
}
