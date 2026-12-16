package algebraic

import (
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-pm4fb. The polynomial step of the core (integrateWithFieldTracedRouted,
// step 2) used to check its candidate with no bound on the cost of that check. On a parametric
// conic its genus-0 fallback (integrateViaRationalParameterizationInField) residue-reduces the
// whole t-line integrand at once, so the residues at a finite pole and at the two places over
// x = infinity share ONE squarefree residue polynomial. For the RUBI row (1-a^2*x^2)^(3/2)/((1-a*x)^2*(c+d*x)) it is
//
//	[-d^4(ac+d) z^2 + (d-ac)^3] * [d^4 z^2 + (ac-2d)^2]
//
// over K = Q(a,c,d) (the arctan residues times the arcsin residues), and the exact derivative of a
// RootSum over it runs the compositum Bareiss solve over K(x, z): 310 GB allocated in 4 minutes
// without finishing, before the retry pass could fail and hand the integrand to the genus-0
// completion. The step now applies the CLAUDE.md §7 bounded-cost guard of
// parametricRootSumVerifiable (Ferratica-xxwqk) before checking, so the candidate is
// declined and the genus-0 completion answers with per-pole quadratic residue fields.
//
// Every case below hung on the unguarded step except the last, a control: with b in the radicand
// the integrand never reaches the step's fallback. The variations change the pole order at the
// branch point x = 1/a, move the branch-point pole to x = -1/a, and add a polynomial factor.
var polynomialStepBoundedCheckCases = []string{
	"(1-a^2*x^2)^(3/2)/((1-a*x)^2*(c+d*x))", // RUBI 1.2.1.4 row 619
	"(1-a^2*x^2)^(3/2)/((1-a*x)*(c+d*x))",
	"(1-a^2*x^2)^(5/2)/((1-a*x)^3*(c+d*x))",
	"(1-a^2*x^2)^(3/2)/((1+a*x)^2*(c+d*x))",
	"x*(1-a^2*x^2)^(3/2)/((1-a*x)^2*(c+d*x))",
	"(b^2-a^2*x^2)^(3/2)/((b-a*x)^2*(c+d*x))",
}

func polynomialStepBoundedCheckKey(integrand string) string {
	return "polynomial-step-bounded-check/" + integrand
}

func init() {
	for _, in := range polynomialStepBoundedCheckCases {
		BLRegisterSubprocCase(polynomialStepBoundedCheckKey(in), func(t *testing.T) {
			f, basis, D, field := parametricConicFixture(t, in)
			res, err := IntegrateWithField(f, basis, D, field)
			if err != nil {
				t.Fatalf("%s: genus-0 integrand not integrated: %v", in, err)
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("%s: non-elementary verdict on a genus-0 integrand: %+v", in, res)
			}
			if !res.verifiedAgainstIntegrand() {
				t.Fatalf("%s: answer returned without an exact derivative check", in)
			}
			if !logTermsVerifiableAtBoundedCost(res.LogTerms) {
				t.Fatalf("%s: answer carries a residue field of degree >= 3 over K", in)
			}
			assertParametricConicPrimitiveNumerically(t, f, res)
		})
	}
}

// TestPolynomialStepDeclinesUncheckableParametricRootSums integrates each case in a child process.
// The bound is a hang guard (every case takes about a second); the correctness of the answer is
// asserted in the child, numerically and by its exact-verification record.
func TestPolynomialStepDeclinesUncheckableParametricRootSums(t *testing.T) {
	for _, in := range polynomialStepBoundedCheckCases {
		t.Run(in, func(t *testing.T) {
			BLRunBounded(t, polynomialStepBoundedCheckKey(in), loadbudget.Scale(90*time.Second))
		})
	}
}
