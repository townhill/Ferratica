package algebraic_test

// Regression for the cube-root tangent family that never terminated (Ferratica-nxwwc).
//
// THE FAMILY. On the genus-1 curve y^3 = x^3 + 2 the integrand (a*x + b)/((x + 1)*y) has its finite
// residues at the three places over x = -1, where y = w^k for a primitive cube root of unity w.
// The residue at the place with y = w^k is (b - a)*w^(-k), so R(z) is a multiple of
// z^3 - (b - a)^3 and the nonzero residues fall in TWO orbits: a rational root and a quadratic
// factor. The per-orbit generator of each orbit (kReducedOrbitLogPart, k_divisor_sum_order.go) is
// the TANGENT LINE y - w^k*(x + 2), which meets the curve twice at the place and once at a point
// over x = infinity, so its divisor is 2*Q_k minus TWO of the three places over infinity: it has
// poles there. A dlog carries a residue wherever its argument has a zero or a pole (Trager Ch.5
// §5.1, printed p.272), so the sum of the per-orbit terms has exactly the right residues at every
// FINITE place and the wrong ones at infinity. The exact derivative gate reports a mismatch, and
// the integrals were handed to the residue-lattice pipeline, whose exact verification of the
// degree-6 terms it builds did not terminate (that arithmetic is Ferratica-32hws):
//
//	(-1+x)/((1+x)*(2+x^3)^(1/3))    and    1/((1+x)*(2+x^3)^(1/3))
//
// ran forever on main. The fix completes the per-orbit sum by the infinity-divisor block of its
// remainder (kCompleteOrbitCandidateAtInfinity), accepted only by the exact gate; when the finite
// block of the mixed-residue split (residue_span_split.go) ends in such a block as well, the two
// infinity blocks over z^3 - 1 are added (mergeEqualRootSumBlocks), and for the first integrand
// above they cancel exactly, so its answer has no sum over z^3 - 1 at all. RUBI's answer for it is
//
//	log(1+x) - 3/2*log(2+x-(2+x^3)^(1/3)) + sqrt(3)*arctan((1+2*(2+x)/(2+x^3)^(1/3))/sqrt(3)),
//
// which is a different antiderivative of the same integrand, so the check here is differentiation
// of the PRINTED answer, not comparison with that string.
//
// WHAT IS ASSERTED, per integrand: (1) assertMixedResiduePrimitive re-parses the printed answer
// and differentiates it by the chain rule at complex points off the real axis (the answers carry
// cbrt and complex logs), sharing no code with the integrator; (2) the answer has the expected
// number of RootSum blocks over z^3 - 1 (0 when the two infinity blocks cancel, otherwise exactly 1:
// never two sums over the same logarithm); (3) it has no degree-6 block, the form of the
// common-residue-field lattice pipeline these integrals used to be sent to.
//
// EVERY integrand runs through algebraic.BLRunBounded, in a child process that is killed at the
// bound: the regression guarded here is a NON-TERMINATION, and the gate runs with -timeout 0, so a
// direct polynomial.IntegrateString call that regressed would hang the whole gate forever. The
// bound is a last-resort hang guard (observed cost is about a second per integrand), not a
// performance assertion.
//
// The family members: the numerator sweeps the residue (b - a) and the residues at infinity while
// the pole and the lines stay fixed; the scaled curve y^3 = x^3 + 16 (pole x = -2) is the x -> 2x
// image of y^3 = x^3 + 2, and y^3 = 2 - x^3 (pole x = 1) its reflection x -> -x, whose tangent
// lines are y - w^k*(2 - x). Both keep the shape of the problem and move every number in it.

import (
	"strings"
	"testing"
	"time"

	"ferratica/algebraic"
)

// tangentInfinityCase is one integrand and the number of RootSum blocks over z^3 - 1 its printed
// answer must contain: 0 when the infinity blocks of the finite half and of the whole cancel, 1
// otherwise.
type tangentInfinityCase struct {
	integrand      string
	infinityBlocks int
}

// tangentInfinityCorpora maps a corpus name to its cases. The parent test and the process-isolated
// child resolve cases from this same table, so only a key crosses the process boundary.
func tangentInfinityCorpora() map[string][]tangentInfinityCase {
	return map[string][]tangentInfinityCase{
		"reported-hangs": {
			{"(-1+x)/((1+x)*(2+x^3)^(1/3))", 0},
			{"1/((1+x)*(2+x^3)^(1/3))", 1},
		},
		"numerator-variations": {
			{"x/((1+x)*(2+x^3)^(1/3))", 1},
			{"(1+2*x)/((1+x)*(2+x^3)^(1/3))", 1},
			{"(3*x-1)/((1+x)*(2+x^3)^(1/3))", 1},
			{"(x+2)/((1+x)*(2+x^3)^(1/3))", 1},
		},
		"scaled-and-reflected-curves": {
			{"(x-2)/((x+2)*(16+x^3)^(1/3))", 0},
			{"1/((x+2)*(16+x^3)^(1/3))", 1},
			{"x/((x+2)*(16+x^3)^(1/3))", 1},
			{"(1+x)/((1-x)*(2-x^3)^(1/3))", 0},
			{"1/((1-x)*(2-x^3)^(1/3))", 1},
			{"x/((1-x)*(2-x^3)^(1/3))", 1},
		},
	}
}

func tangentInfinityKey(integrand string) string { return "nxwwc/" + integrand }

func init() {
	for _, cases := range tangentInfinityCorpora() {
		for _, tc := range cases {
			tc := tc
			algebraic.BLRegisterSubprocCase(tangentInfinityKey(tc.integrand), func(t *testing.T) {
				rendered := assertMixedResiduePrimitive(t, tc.integrand)
				if strings.Contains(rendered, "z^6") {
					t.Fatalf("%s: the answer has a degree-6 RootSum block, the form of the residue-lattice "+
						"pipeline this family used to be sent to: %s", tc.integrand, rendered)
				}
				if n := strings.Count(rendered, "z^3 - 1 = 0"); n != tc.infinityBlocks {
					t.Fatalf("%s: the answer has %d RootSum block(s) over z^3 - 1, want %d "+
						"(0 when the two infinity blocks cancel, otherwise exactly one): %s",
						tc.integrand, n, tc.infinityBlocks, rendered)
				}
			})
		}
	}
}

// runTangentInfinityCorpus runs every case of a corpus under the process-isolated hang bound.
func runTangentInfinityCorpus(t *testing.T, corpus string) {
	t.Helper()
	cases := tangentInfinityCorpora()[corpus]
	if len(cases) == 0 {
		t.Fatalf("corpus %q is empty: the test would pass vacuously", corpus)
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			algebraic.BLRunBounded(t, tangentInfinityKey(tc.integrand), 300*time.Second)
		})
	}
}

// TestCubeRootTangentFamily_ReportedHangs: the two integrals reported as never terminating.
func TestCubeRootTangentFamily_ReportedHangs(t *testing.T) {
	runTangentInfinityCorpus(t, "reported-hangs")
}

// TestCubeRootTangentFamily_NumeratorVariations: other numerators over the same curve and pole, so
// the route cannot be satisfied by anything tuned to the two reported integrands.
func TestCubeRootTangentFamily_NumeratorVariations(t *testing.T) {
	runTangentInfinityCorpus(t, "numerator-variations")
}

// TestCubeRootTangentFamily_ScaledAndReflectedCurves: the same family on y^3 = x^3 + 16 and
// y^3 = 2 - x^3, where the line, the residues and the places at infinity all move.
func TestCubeRootTangentFamily_ScaledAndReflectedCurves(t *testing.T) {
	runTangentInfinityCorpus(t, "scaled-and-reflected-curves")
}
