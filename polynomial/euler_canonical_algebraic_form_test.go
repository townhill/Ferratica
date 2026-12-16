package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-hrcz. The pre-exact Euler candidate runs BEFORE the generic algebraic core,
// so whenever both could answer, its output was the one the user saw -- and it shipped the raw
// back-substitution:
//
//	sqrt(x^2-1)/x^4 -> ((-1)*((-2)*(sqrt(x^2-1)-x)^4 - 2/3))
//	                   /((sqrt(x^2-1)-x)^6 + 3*(sqrt(x^2-1)-x)^4 + 3*(sqrt(x^2-1)-x)^2 + 1)
//
// That is correct but unreadable. Writing u = sqrt(x^2-1)-x and using u*(sqrt(x^2-1)+x) = -1,
// the denominator is (u^2+1)^3 = (-2xu)^3, and the whole expression reduces to
// (x^2-1)^(3/2)/(3x^3) + 1/3 -- the same primitive the algebraic core produces directly.
//
// The fix reduces the primitive to canonical A(x)+B(x)*sqrt(g) form, the same reduction the
// SYMBOLIC Euler route already applied, and adopts it only if it still certifies.

func TestEulerPrimitiveIsReducedToCanonicalAlgebraicForm(t *testing.T) {
	// Each answer must be the canonical A(x)+B(x)*sqrt(g), not a power of the Euler parameter.
	cases := []struct{ expr, wantContains string }{
		{"sqrt(x^2-1)/x^4", "sqrt(x^2 - 1)"},
		{"sqrt(x^2-4)/x^4", "sqrt(x^2 - 4)"},
		{"sqrt(x^2-9)/x^4", "sqrt(x^2 - 9)"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if !strings.Contains(got, tc.wantContains) {
				t.Fatalf("%s: expected a canonical form mentioning %s, got %q", tc.expr, tc.wantContains, got)
			}
			// The defect signature: the Euler parameter sqrt(g)-x raised to a power. A reduced
			// A(x)+B(x)*sqrt(g) never contains one.
			if strings.Contains(got, ")^4") || strings.Contains(got, ")^6") {
				t.Fatalf("%s: answer still carries un-reduced Euler-parameter powers: %q", tc.expr, got)
			}

			// Certify. The real-sample verdict ABSTAINS once the radicand is negative across the
			// default grid (sqrt(x^2-4) cannot be sampled for |x|<2), so a pass is required only
			// when it can decide; otherwise the branch-safe complex check must certify.
			ia, ierr := parser.Parse(tc.expr)
			aa, aerr := parser.Parse(got)
			if ierr != nil || aerr != nil || ia == nil || aa == nil {
				t.Fatalf("%s: could not reparse for verification", tc.expr)
			}
			switch verifyAntiderivativeNumericVerdict(tc.expr, got, "x", nil) {
			case numericDerivativeFail:
				t.Fatalf("%s: canonical answer %q fails the numeric derivative check", tc.expr, got)
			case numericDerivativePass:
			default:
				if !radicalSumComplexFDVerifies(aa, ia) {
					t.Fatalf("%s: canonical answer %q could not be certified by either check", tc.expr, got)
				}
			}
		})
	}
}

// TestEulerCanonicalFormChecksAreDecisive proves the adoption gate cannot be satisfied by a wrong
// reduction: the complex check, which is what decides when real sampling abstains, must REJECT a
// canonical form with a corrupted coefficient.
func TestEulerCanonicalFormChecksAreDecisive(t *testing.T) {
	ia, _ := parser.Parse("sqrt(x^2-4)/x^4")
	good, _ := parser.Parse("(1/12) + ((x^2 - 4)/(12*x^3))*sqrt(x^2 - 4)")
	bad, _ := parser.Parse("(1/12) + ((x^2 - 4)/(11*x^3))*sqrt(x^2 - 4)")

	if !radicalSumComplexFDVerifies(good, ia) {
		t.Fatal("the complex check failed the CORRECT canonical form; the adoption gate is broken")
	}
	if radicalSumComplexFDVerifies(bad, ia) {
		t.Fatal("the complex check accepted a canonical form with 1/11 for 1/12; the gate is vacuous")
	}
}

// TestEulerCanonicalReductionSkipsTranscendentalResults pins the structural guard. A primitive
// carrying log/arctan terms is not rational in x and one radical, so it can never reduce -- but
// discovering that costs a full field build on a large back-substituted expression. Without the
// skip these two went from answering promptly to exceeding 20 seconds.
func TestEulerCanonicalReductionSkipsTranscendentalResults(t *testing.T) {
	if !exprHasTranscendentalCall("1/3 + (x^2-1)/(3*x^3)*sqrt(x^2-1) + arctan(x)") {
		t.Fatal("an arctan-carrying primitive must be recognised as transcendental")
	}
	if exprHasTranscendentalCall("1/3 + (x^2 - 1)/(3*x^3)*sqrt(x^2 - 1)") {
		t.Fatal("a pure algebraic primitive must NOT be skipped, or the reduction never runs")
	}
	for _, expr := range []string{
		"sqrt(2-x^2)/(x^2+x+1)",
		"(x+3)/((x^2+x+1)*sqrt(2-x^2))",
	} {
		got, err := IntegrateString(expr, "x")
		if err != nil || strings.TrimSpace(got) == "" {
			t.Fatalf("%s must still be answered: %q err=%v", expr, got, err)
		}
	}
}
