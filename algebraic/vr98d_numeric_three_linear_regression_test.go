package algebraic_test

// Regression for the numeric genus-1 three-linear integrands that ground in the log part
// (Ferratica-vr98d). (1+2*x)^(1/3)/((3+x)*sqrt(2-x)) lives on y^6 = (1+2x)^2 (2-x)^3, its
// residues at the six places over x = -3 lie in K = Q[z]/(5z^6 - 1), and the sole-orbit order scan
// (kDivisorSumOrderLogTerm, orders 2..12) decides each order's exactness by deg_x Norm(u). That norm
// was a subresultant PRS over Q(z)(x): 0.9 s at l = 2, 50 s at l = 6, and after it every candidate
// span recomputed a norm per candidate. It ran for more than 150 s (140-190 GB) on main; with the
// norm by evaluation and interpolation over K (k_norm.go) and one norm per basis element the scan
// finishes and the Appell F1 fallback answers.
//
// Each integrand runs in a child process under algebraic.BLRunBounded: the regression is a
// NON-TERMINATION, and the gate runs with -timeout 0. The bound is a last-resort hang guard (the
// observed cost is seconds), not a performance assertion. The answer must be a decline or an
// antiderivative the harness certifies (polynomial.RubiResultEquivalent certifies an AppellF1
// answer by complex AD), never an uncertified formula.

import (
	"strings"
	"testing"
	"time"

	"ferratica/algebraic"
	"ferratica/polynomial"
)

var vr98dIntegrands = []string{
	"(1+2*x)^(1/3)/((3+x)*sqrt(2-x))",
	// Variations: the cube root squared, other poles and other signs.
	"(1-x)^(2/3)/((2+x)*sqrt(1+x))",
}

func vr98dKey(integrand string) string { return "vr98d-numeric-three-linear:" + integrand }

func init() {
	for _, integrand := range vr98dIntegrands {
		integrand := integrand
		algebraic.BLRegisterSubprocCase(vr98dKey(integrand), func(t *testing.T) {
			got, err := polynomial.IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("%s: %v", integrand, err)
			}
			if polynomial.IsNoElementaryAnswerOutput(got) {
				return // a decline is allowed; termination is the point
			}
			if !strings.Contains(got, "AppellF1(") || !polynomial.RubiResultEquivalent(integrand, "x", got, "0") {
				t.Fatalf("%s: an answer that is not a certified Appell F1 antiderivative: %s", integrand, got)
			}
		})
	}
}

func TestVr98dNumericThreeLinearTerminates(t *testing.T) {
	for _, integrand := range vr98dIntegrands {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			algebraic.BLRunBounded(t, vr98dKey(integrand), 300*time.Second)
		})
	}
}
