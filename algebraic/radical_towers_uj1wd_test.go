package algebraic

import (
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Ferratica-uj1wd: radicals over towers of logarithms, exponentials, tangents and inverse
// functions, end to end.

// verdicts requires the given verdict for every integrand.
func verdicts(t *testing.T, want polynomial.IntegrationSemanticStatus, integrands ...string) {
	t.Helper()
	for _, f := range integrands {
		t.Run(strings.ReplaceAll(f, "/", ":"), func(t *testing.T) {
			outcome, err := polynomial.IntegrateExpr(f, "x", nil)
			if err != nil || outcome == nil {
				t.Fatalf("%s: %v", f, err)
			}
			if outcome.Semantics != want {
				t.Errorf("%s: %s, want %s; answer %s", f, outcome.Semantics, want, outcome.Formatted)
			}
		})
	}
}

// Independent radicals over one tower: each term in its own simple radical field.
func TestRadicalsOverATowerOneTermAtATime(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"sqrt(x+6)*sqrt(log(x)+5)",
		"(x+6)^(1/3)*sqrt(log(x)+5)",
		"sqrt(x+1)*sqrt(x+2)*sqrt(exp(x)+3)",
		"sqrt(x+6)*sqrt(log(x)+5)+x*sqrt(x+6)",
	)
	verdicts(t, polynomial.IntegrationSemanticProvedNonElementary,
		"sqrt(x+6)*sqrt(log(x)+5)",
		"sqrt(x+6)/(x*sqrt(log(x)+5))",
		"sqrt(x+6)*sqrt(exp(x)+5)",
		// Neither term may be hidden behind the other.
		"sqrt(x+1)*sqrt(log(x)+1)+sqrt(x+2)*sqrt(log(x)+1)",
	)
}

// The top radical's powers are exact in the tower itself, whatever lies below.
func TestTopRadicalOverAnyTowerIsSolvedExactly(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"(x+5)^(1/3)*sqrt(log(sqrt(x+1)+4))",
		"asin(x)*sqrt(x+2)",
		"asin(x)*(x+2)^(1/3)",
		"atan(x)*sqrt(log(x)+2)",
		"tan(x)*(tan(x)+2)^(1/3)",
		"x*exp(x)*(log(x)+2)^(1/3)",
		"x*exp(x)*sqrt(tan(x)+2)",
		"exp(x)*(exp(x)+x)^(1/4)",
		"(x^2+3)^(3/4)*log(x)",
		"exp(x*sqrt(x+1))*(x+3)^(1/3)",
	)
}

// sqrt(x) and sqrt(-x) give sqrt(-1), so the hypertangent case may not use its descents.
func TestOppositeRadicandsStayCorrect(t *testing.T) {
	provedFamily(t, 20*time.Second, "sqrt(-x)*tan(x)", "sqrt(x)*tan(x)", "sqrt(x)*sqrt(-x)*exp(x)")
}

// Bronstein p.136: a proof about the part left in the coefficient field is a proof for the integrand.
func TestProofInTheCoefficientFieldIsTheVerdict(t *testing.T) {
	verdicts(t, polynomial.IntegrationSemanticProvedNonElementary,
		"asin(log(x))", "acos(log(x))", "atan(log(x))", "asin(log(x))+x", "asin(x*exp(x))")
	// erf is not elementary over the field below it, where p.136 says nothing.
	verdicts(t, polynomial.IntegrationSemanticUnsupported, "erf(x)+asin(log(x))")
	// Elementary neighbours.
	provedFamily(t, 20*time.Second, "asin(log(x))+x", "x*atan(log(x))", "asin(x*exp(x))+x")
}

// Exponents that are polynomials in a logarithm, an exponential or a tangent.
func TestExponentsInTheTowerAreDecided(t *testing.T) {
	verdicts(t, polynomial.IntegrationSemanticProvedNonElementary,
		"exp(x+log(x)^2)", "x*exp(x+log(x)^2)", "exp(x^2+log(x)^2)", "exp(exp(x)^2+x^2)", "exp(x+tan(x)^2)", "exp(x*sqrt(x+1))")
	provedFamily(t, 20*time.Second,
		"(x+1)*exp(x+log(x)^2)", "exp(x+log(x)^2)/(x+1)", "x*exp(x^2+tan(x)^2)")
}

// A rational residue that only one of two conjugate places carries: d/dx log(b + y), y^2 = e^x + 5, has
// residue 1 at (e^x = b^2 - 5, y = -b) and 0 at y = b. The norm-gcd argument e^x - b^2 + 5 carries both
// places; Trager's local block y + b carries one (log_part_mixed_rational_residue.go). The pole support
// factors only over Q(x, b), so it is factored over the coefficient field (log_part_support_factor.go).
func TestRationalResidueOnOneBranchOverAMonomial(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"log(b+sqrt(exp(x)+5))+atan(x*sqrt(exp(x)+5))",
		"3*log(b+sqrt(exp(x)+5))+atan(x*sqrt(exp(x)+5))",
		"log(b+sqrt(exp(x)+5))-2*atan(x*sqrt(exp(x)+5))",
		"log(b+sqrt(exp(x)+5))+atan(x^2*sqrt(exp(x)+5))",
		"log(b+sqrt(exp(x)+x))+atan(x*sqrt(exp(x)+x))",
		"log(b+sqrt(log(x)+5))+atan(x*sqrt(log(x)+5))",
		"log(2+sqrt(exp(x)+5))+atan(x*sqrt(exp(x)+5))",
	)
}
