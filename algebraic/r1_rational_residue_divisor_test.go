package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// TestRationalResidueDivisorNonzero is the plan-R1.3 regression for the divisor-builder
// branch fix: the mixed 2x3 corpus pieces carry the genuine RATIONAL residue z = -1/3 at the
// place (x = 0, branch y = 1) on y^3 = M(x), and residueDivisorWithPuiseux must produce a
// NONZERO branch-resolved divisor for it.
//
// History: ComputePuiseuxPlacesAbove found NO places above x = 0 because
// constantRootsAtOrigin only handled deg <= 2 specializations — y^3 - 1 (one rational root
// among complex conjugates) returned nil, every Puiseux path came back empty, and the
// fallback norm-valuation floored a single-branch zero to 0 (valDiff = (numVal-denVal)/3).
// constantRootsAtOrigin now extracts the SIMPLE rational roots of any-degree specializations
// exactly via Q-factorization, so the rational branch is enumerated and the vanishing of
// A - c*D' on it is detected.
// Ferratica-2hdo: this test used to race residue divisor enumeration in a goroutine against
// time.After, neither cancelling nor joining it on expiry, so an over-budget piece kept running
// beside every later subtest. The work is not interruptible from outside, so the bound comes
// from process isolation. The WHOLE test runs in the child because its assertions aggregate
// across the loop, and only PASS/FAIL crosses the process boundary.
func init() {
	BLRegisterSubprocCase("r1/rational-residue-divisor-nonzero", func(t *testing.T) {
		ran := false
		for _, piece := range polynomial.R1PieceCorpusEntries() {
			if piece.Gate != "single_radical_cert_budget" || !piece.FitsBudget || piece.MPoly == nil || piece.Genus != 1 {
				continue
			}
			piece := piece
			t.Run(piece.Case, func(t *testing.T) {
				// failure/checked were the goroutine's out-parameters; they stay so the
				// post-loop aggregation below reads exactly as before (2hdo).
				failure := ""
				checked := false
				one := polynomial.NewRationalConst(big.NewRat(1, 1))
				mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
				minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
					Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
				ext := NewAlgebraicExtension(minPoly, "x", "y")
				basis, err := ComputeIntegralBasis(ext)
				if err != nil {
					failure = "integral basis: " + err.Error()
					return
				}
				rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
				f := NewAlgebraicFunction(rep, ext)
				D := polynomial.CreateBaseDiffOperator("x")
				field := polynomial.NewDifferentialField("x")
				_, h, err := HermiteReduce(f, basis, D)
				if err != nil {
					failure = "hermite: " + err.Error()
					return
				}
				coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
				if err != nil {
					failure = "coords: " + err.Error()
					return
				}
				den, _, err := prepareHermiteData(coords, "x")
				if err != nil || den == nil || den.Degree() == 0 {
					failure = "denominator preparation failed"
					return
				}
				dMV := polyOverFieldToPolyMV(den)
				dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
				A := h.Scale(dRat)
				DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, field)
				if err != nil {
					failure = "residue polynomial: " + err.Error()
					return
				}
				if Rz.Degree() != 12 {
					return // only the mixed deg-12 family carries the rational residue
				}
				checked = true
				c := polynomial.NewRationalConst(big.NewRat(-1, 3))
				div, err := residueDivisorWithPuiseux(A, DPrime, den, basis, c, D)
				if err != nil {
					failure = "residueDivisorWithPuiseux: " + err.Error()
					return
				}
				if div == nil || div.IsZero() {
					failure = "residue divisor for the genuine rational residue z=-1/3 is EMPTY (branch enumeration regressed)"
					return
				}
				if failure != "" {
					t.Fatal(failure)
				}
				if checked {
					ran = true
				}
			})
		}
		if !ran {
			t.Fatal("no deg-12 mixed corpus piece exercised the rational-residue divisor")
		}
	})
}

func TestRationalResidueDivisorNonzero(t *testing.T) {
	BLRunBounded(t, "r1/rational-residue-divisor-nonzero", loadbudget.Scale(180*time.Second))
}

// TestPuiseuxConstantRootsAnyDegree pins the constantRootsAtOrigin extension directly:
// specializations of degree >= 3 with a single simple rational root must enumerate it,
// and multiple roots must be excluded (they belong to the ramified Newton-polygon path).
func TestPuiseuxConstantRootsAnyDegree(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// F = y^3 - (x^2 + 1): F(0,y) = y^3 - 1 with the single simple rational root y = 1.
	x := polynomial.NewPolyVar("x")
	m := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	mRF := polynomial.NewRationalFunc(m, polynomial.NewPolyConst(big.NewRat(1, 1)))
	F := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	roots := constantRootsAtOrigin(F, "x", "y")
	if len(roots) != 1 || roots[0].Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("y^3 - (x^2+1) at x=0: roots=%v, want [1]", roots)
	}
	// Places above x=0 must now be nonempty.
	zero := polynomial.NewRationalConst(big.NewRat(0, 1))
	ext := NewAlgebraicExtension(F, "x", "y")
	places, err := ComputePuiseuxPlacesAbove(ext, zero)
	if err != nil || places == nil || len(places.Places) == 0 {
		t.Fatalf("no places above x=0 on y^3=x^2+1 (err=%v)", err)
	}

	// Multiple root: F2(0,y) = (y-1)^2 (y+2) — the double root must be excluded, the simple
	// root kept.
	yMinus1 := polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	yPlus2 := polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	F2 := yMinus1.Mul(yMinus1).Mul(yPlus2)
	roots2 := constantRootsAtOrigin(F2, "x", "y")
	if len(roots2) != 1 || roots2[0].Cmp(big.NewRat(-2, 1)) != 0 {
		t.Fatalf("(y-1)^2(y+2): roots=%v, want [-2] (double root excluded)", roots2)
	}
}
