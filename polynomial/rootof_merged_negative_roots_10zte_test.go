package polynomial

import (
	"math/big"
	"reflect"
	"strings"
	"testing"

	"ferratica/ast"
)

// Square roots of negative numbers beside a RootOf generator (Ferratica-10zte, Codex review of
// PR #444). Normalization merges sqrt(-2)*sqrt(-3) into sqrt(6), which is -sqrt(-2)*sqrt(-3) on
// principal branches (Corless-Jeffrey 1996, Theorem 5, p.31). The read-back identified the two up to
// sign, so it certified (2/3)*x*sqrt(6)*RootOf(y^2-x,y) for sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y): the
// wrong sign. The read-back is now branch-safe, and the answer is written back in the integrand's own
// square roots (rootof_numeric_root_transport.go).

// principalNumericRoots writes every sqrt(q) with q < 0 in expr as i*sqrt(-q), its principal value, so
// that no square root of a negative number is left to identify with another.
func principalNumericRoots(t *testing.T, expr string) ast.Expr {
	t.Helper()
	parsed := mustParse(t, expr)
	images := map[string]ast.Expr{}
	walkNumericConstants(parsed, func(*big.Rat) {}, func(q *big.Rat, _ rootSpelling) {
		if q.Sign() < 0 {
			images[q.RatString()] = timesImaginaryUnit(ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Neg(q))))
		}
	})
	return substituteNumericConstants(parsed, nil, images)
}

// principalRootOfOracle reads answer back against integrand with the square roots of negative numbers
// written as i*sqrt(-q) on both sides. What remains are the imaginary unit and square roots of positive
// numbers, which the branch-safe read-back identifies exactly, so no sign is chosen anywhere.
func principalRootOfOracle(t *testing.T, integrand, answer string) *VerificationResult {
	t.Helper()
	return verifyRootOfAnswerExactly(principalNumericRoots(t, integrand), formatExpr(principalNumericRoots(t, answer)), "x", nil)
}

func TestRootOfReadBackKeepsTheSignOfMergedNegativeRoots(t *testing.T) {
	cases := []struct {
		integrand, answer string
		certified         bool
	}{
		// The Codex counterexample, and its correct answer.
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", false},
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(-2)*sqrt(-3)*RootOf(y^2 - x, y)", true},
		// The right value, but sqrt(6) is not identified with a product of sqrt(-2) and sqrt(-3).
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "(-2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", false},
		// sqrt(6)/sqrt(-2) = -sqrt(-3).
		{"sqrt(-3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(6)/sqrt(-2)*RootOf(y^2 - x, y)", false},
		// The power path: with z = sqrt(-2) adjoined, the sign-blind builder read sqrt(-8) as z^3 = -2*sqrt(-2)
		// and sqrt(-1/2) as 1/z = -sqrt(-1/2); on principal branches sqrt(-2)*sqrt(-8) = -4 and
		// sqrt(-2)*sqrt(-1/2) = -1.
		{"sqrt(-2)*sqrt(-8)*RootOf(y^2-x,y)", "(8/3)*x*RootOf(y^2 - x, y)", false},
		{"sqrt(-2)*sqrt(-1/2)*RootOf(y^2-x,y)", "(2/3)*x*RootOf(y^2 - x, y)", false},
		// Square roots of positive numbers merge exactly.
		{"sqrt(2)*sqrt(3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", true},
	}
	for _, tc := range cases {
		t.Run(tc.integrand+" <- "+tc.answer, func(t *testing.T) {
			ver := verifyRootOfAnswerExactly(mustParse(t, tc.integrand), tc.answer, "x", nil)
			if ver.Certifies() != tc.certified {
				t.Fatalf("certified = %v, want %v: %s", ver.Certifies(), tc.certified, ver.Details)
			}
		})
	}
	// The oracle refuses the wrong sign and certifies the right one in either spelling.
	for _, tc := range []struct {
		integrand, answer string
		want              bool
	}{
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", false},
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "(-2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", true},
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(-2)*sqrt(-3)*RootOf(y^2 - x, y)", true},
		{"sqrt(-2)*sqrt(-8)*RootOf(y^2-x,y)", "(8/3)*x*RootOf(y^2 - x, y)", false},
		{"sqrt(-2)*sqrt(-8)*RootOf(y^2-x,y)", "(-8/3)*x*RootOf(y^2 - x, y)", true},
		{"sqrt(-2)*sqrt(-1/2)*RootOf(y^2-x,y)", "(2/3)*x*RootOf(y^2 - x, y)", false},
		{"sqrt(-2)*sqrt(-1/2)*RootOf(y^2-x,y)", "(-2/3)*x*RootOf(y^2 - x, y)", true},
	} {
		if got := principalRootOfOracle(t, tc.integrand, tc.answer); got.Certifies() != tc.want {
			t.Fatalf("oracle on %s for %s: certified = %v, want %v: %s", tc.answer, tc.integrand, got.Certifies(), tc.want, got.Details)
		}
	}
}

func TestRootOfAnswerNumericRootCandidates(t *testing.T) {
	codex := rootOfAnswerNumericRootCandidates("(2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", mustParse(t, "sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)"))
	want := []string{
		"2/3*x*sqrt(-2)*sqrt(-3)*RootOf(y^2 - x, y)",        // the substitution s -> sqrt(-2)*sqrt(-3)
		"2/3*x*(-((sqrt(-2)*sqrt(-3))))*RootOf(y^2 - x, y)", // the principal value of sqrt(6)
	}
	if !reflect.DeepEqual(codex, want) {
		t.Fatalf("candidates %q, want %q", codex, want)
	}

	// One negative factor: the two candidates coincide.
	one := rootOfAnswerNumericRootCandidates("x*sqrt(-6)*RootOf(y^2 - x, y)", mustParse(t, "sqrt(-3)*sqrt(2)*RootOf(y^2-x,y)"))
	if len(one) != 1 || !strings.Contains(one[0], "sqrt(-3)") || !strings.Contains(one[0], "sqrt(2)") || strings.Contains(one[0], "sqrt(-6)") {
		t.Fatalf("candidates %q, want one in sqrt(-3) and sqrt(2)", one)
	}

	// A rational multiple, and the spelling q^(3/2).
	scaled := rootOfAnswerNumericRootCandidates("x*sqrt(24)*RootOf(y^2 - x, y)", mustParse(t, "sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)"))
	if len(scaled) != 2 || !strings.Contains(scaled[0], "2*sqrt(-2)*sqrt(-3)") || strings.Contains(scaled[0], "-(") {
		t.Fatalf("candidates %q, want 2*sqrt(-2)*sqrt(-3) first", scaled)
	}
	power := rootOfAnswerNumericRootCandidates("x*6^(3/2)*RootOf(y^2 - x, y)", mustParse(t, "sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)"))
	if len(power) != 2 || !strings.Contains(power[0], "^3") || strings.Contains(power[0], "6^") {
		t.Fatalf("candidates %q, want (sqrt(-2)*sqrt(-3))^3 first", power)
	}

	// Nothing to rewrite: no square roots of numbers in the integrand, a square class outside theirs, or
	// only the integrand's own.
	for _, tc := range []struct{ answer, integrand string }{
		{"(2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", "RootOf(y^2-x,y)"},
		{"(2/3)*x*sqrt(5)*RootOf(y^2 - x, y)", "sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)"},
		{"(2/3)*x*sqrt(-2)*sqrt(-3)*RootOf(y^2 - x, y)", "sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)"},
	} {
		if got := rootOfAnswerNumericRootCandidates(tc.answer, mustParse(t, tc.integrand)); len(got) != 0 {
			t.Fatalf("%s for %s: candidates %q, want none", tc.answer, tc.integrand, got)
		}
	}
}

// End to end. An integrand whose square roots of negative numbers the normalizer merges is answered in
// its own square roots, or declined; whatever is answered, the principal-value oracle certifies.
func TestIntegrateRootOfBesideMergedNegativeRoots(t *testing.T) {
	cases := []struct {
		expr, want string
		answered   bool
	}{
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)", "2/3*x*sqrt(-2)*sqrt(-3)*RootOf(y^2 - x, y)", true},
		{"sqrt(-2)*sqrt(-3)*RootOf(y^3-x,y)", "3/4*x*sqrt(-2)*sqrt(-3)*RootOf(y^3 - x, y)", true},
		{"sqrt(-2)*sqrt(-3)*x*RootOf(y^2-x,y)", "", true},
		{"sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y)/(x+1)", "", true},
		{"1/(sqrt(-2)*sqrt(-3))*RootOf(y^2-x,y)", "", true},
		{"sqrt(2)*sqrt(3)*RootOf(y^2-x,y)", "(2/3)*x*sqrt(6)*RootOf(y^2 - x, y)", true},
		// sqrt(-1)*sqrt(-1) is merged into 1, so the answer has no square root to write back.
		{"sqrt(-1)*sqrt(-1)*RootOf(y^2-x,y)", "", false},
		// Merged into the square root of a negative number, which stays a second algebraic generator.
		{"sqrt(6)/sqrt(-2)*RootOf(y^2-x,y)", "", false},
		{"sqrt(-2)*sqrt(-3)*sqrt(-5)*RootOf(y^2-x,y)", "", false},
		// The power path: merged into the number 4, which has no square root to write back.
		{"sqrt(-2)*sqrt(-8)*RootOf(y^2-x,y)", "", false},
		{"sqrt(-2)*sqrt(-1/2)*RootOf(y^2-x,y)", "", false},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
			answered := err == nil && outcome != nil && outcome.Status == IntegrationStatusSuccess
			if answered != tc.answered {
				t.Fatalf("answered = %v, want %v (err %v, outcome %+v)", answered, tc.answered, err, outcome)
			}
			if !answered {
				if err == nil && outcome != nil && outcome.Status == IntegrationStatusNonElementary {
					t.Fatalf("declining is not a proof: %s reads as non-elementary (%s)", tc.expr, rootOfOutcomeReason(outcome))
				}
				return
			}
			if outcome.Semantics != IntegrationSemanticProvedElementary || outcome.Certificate == nil || !outcome.Certificate.Verified {
				t.Fatalf("%s: semantics %s, certificate %+v", tc.expr, outcome.Semantics, outcome.Certificate)
			}
			if tc.want != "" && outcome.Formatted != tc.want {
				t.Fatalf("%s: got %s, want %s", tc.expr, outcome.Formatted, tc.want)
			}
			if oracle := principalRootOfOracle(t, tc.expr, outcome.Formatted); !oracle.Certifies() {
				t.Fatalf("%s: the oracle does not certify %s: %s", tc.expr, outcome.Formatted, oracle.Details)
			}
		})
	}
}
