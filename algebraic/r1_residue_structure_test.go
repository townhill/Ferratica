package algebraic

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// TestR1ResidueStructure pins the R3.2 measurement
// (implementation_plan_research_grade_certificates_knapsack_cyclotomic.md §8): the residue
// polynomials R(z) = Res_x(Norm(A - z·D'), den) of the genus-1 R1 corpus pieces, computed
// exactly as the production log part does (A = h·den after Hermite reduction).
//
// Findings pinned here:
//   - the 3x3-case pieces share R(z) = 343z^6 + 49z^3 + 4, irreducible over Q AND over
//     Q(zeta_3) (the residue field is a degree-6 composite involving sqrt(-7), not reachable
//     by zeta_3 alone);
//   - the mixed 2x3 pieces have deg-12 R(z) with the RATIONAL root z = -1/3 (factor 3z+1)
//     plus irreducible factors of degree 2, 3 and 6 — so part of their log part is already
//     constructible via the existing rational-root divisor path.
//
// Consequence (recorded in the plan): the sound construction for these pieces must work with
// the residue parameter z SYMBOLICALLY modulo each irreducible factor P(z) (Trager's
// approach), not merely over Q(zeta_3).
// Ferratica-2hdo: this test used to race the residue-structure probe in a goroutine against
// time.After, neither cancelling nor joining it on expiry, so an over-budget piece kept running
// beside every later subtest. The work is not interruptible from outside, so the bound comes
// from process isolation. The WHOLE test runs in the child because its assertions aggregate
// across the loop, and only PASS/FAIL crosses the process boundary.
func init() {
	BLRegisterSubprocCase("r1/residue-structure", func(t *testing.T) {
		type want struct {
			degree       int
			hasRational  bool
			factorDegSet string // sorted multiset of nonconstant Q-factor degrees, e.g. "1,2,3,6"
		}
		wants := map[int]want{ // keyed by R(z) degree
			6:  {degree: 6, hasRational: false, factorDegSet: "6"},
			12: {degree: 12, hasRational: true, factorDegSet: "1,2,3,6"},
		}

		seen := map[int]int{}
		for _, piece := range polynomial.R1PieceCorpusEntries() {
			if piece.Gate != "single_radical_cert_budget" || !piece.FitsBudget || piece.MPoly == nil || piece.Genus != 1 {
				continue
			}
			piece := piece
			t.Run(piece.Case, func(t *testing.T) {
				one := polynomial.NewRationalConst(big.NewRat(1, 1))
				mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
				minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
					Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
				ext := NewAlgebraicExtension(minPoly, "x", "y")
				basis, err := ComputeIntegralBasis(ext)
				if err != nil {
					t.Errorf("basis: %v", err)
					return
				}
				rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
				f := NewAlgebraicFunction(rep, ext)
				D := polynomial.CreateBaseDiffOperator("x")
				field := polynomial.NewDifferentialField("x")
				_, h, err := HermiteReduce(f, basis, D)
				if err != nil {
					t.Errorf("hermite: %v", err)
					return
				}
				coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
				if err != nil {
					t.Errorf("coords: %v", err)
					return
				}
				den, _, err := prepareHermiteData(coords, "x")
				if err != nil || den == nil || den.Degree() == 0 {
					t.Errorf("den: %v", err)
					return
				}
				dMV := polyOverFieldToPolyMV(den)
				dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
				A := h.Scale(dRat)
				_, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, field)
				if err != nil {
					t.Errorf("residue polynomial: %v", err)
					return
				}
				w, ok := wants[Rz.Degree()]
				if !ok {
					t.Errorf("unexpected R(z) degree %d: %s", Rz.Degree(), Rz.String())
					return
				}
				seen[Rz.Degree()]++
				factors, err := factorResiduePolynomial(Rz)
				if err != nil {
					t.Errorf("factorization: %v", err)
					return
				}
				var degs []string
				hasRational := false
				for _, fac := range factors {
					if fac.Degree() < 1 {
						continue
					}
					if fac.Degree() == 1 {
						hasRational = true
					}
					degs = append(degs, itoa(fac.Degree()))
				}
				sortStrings(degs)
				got := strings.Join(degs, ",")
				if got != w.factorDegSet || hasRational != w.hasRational {
					t.Errorf("R(z) deg %d: factor degrees %q (rational=%v), want %q (rational=%v)",
						Rz.Degree(), got, hasRational, w.factorDegSet, w.hasRational)
				}
			})
		}
		if seen[6] == 0 || seen[12] == 0 {
			t.Fatalf("expected both residue families in the corpus, saw %v", seen)
		}
	})
}

func TestR1ResidueStructure(t *testing.T) {
	BLRunBounded(t, "r1/residue-structure", loadbudget.Scale(90*time.Second))
}

func itoa(n int) string { return new(big.Int).SetInt64(int64(n)).String() }

func sortStrings(s []string) {
	for i := 1; i < len(s); i++ {
		for j := i; j > 0 && s[j] < s[j-1]; j-- {
			s[j], s[j-1] = s[j-1], s[j]
		}
	}
}
