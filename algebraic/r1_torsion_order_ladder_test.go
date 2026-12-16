package algebraic

import (
	"errors"
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// Plan R1.3 regressions: the Mazur-bound torsion order ladder for genus-1 residue divisor
// classes, and the exact machinery underneath it. Hand-verified model: y^3 = x^2 + 1 is the
// Mordell curve Y^2 = X^3 - 1 with E(Q) = Z/2; P = (0, 1) is the 2-torsion point;
// div(y-1) = 2P - 2*inf (y - 1 ~ x^2/3 at P; pole order 2 at the single infinite place).

func mordellCubicExtension(t *testing.T) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	return ext, basis
}

func mordellYMinus1(ext *AlgebraicExtension) *AlgebraicFunction {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	return NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", one, 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))),
		ext)
}

// TestPuiseuxConstantBranchExactOrder pins two fixes at once:
//   - evaluatePuiseux expands x-dependent coefficients (the old code dropped -x^2-1 from
//     F.Const, so Newton iteration saw a zero remainder and the branch series stayed at
//     [1,0,0] instead of [1,0,1/3]);
//   - PuiseuxValuation computes the EXACT zero order at constant branches by evaluating
//     along the extended series (the old fallback reported every cancellation as a simple
//     zero, so ord_P(y-1) read 1 instead of 2).
func TestPuiseuxConstantBranchExactOrder(t *testing.T) {
	ext, _ := mordellCubicExtension(t)
	zero := polynomial.NewRationalConst(big.NewRat(0, 1))
	places, err := ComputePuiseuxPlacesAbove(ext, zero)
	if err != nil || places == nil || len(places.Places) == 0 {
		t.Fatalf("no places above x=0: %v", err)
	}
	pl := places.Places[0]
	coeffs := pl.PuiseuxBranch.Coefficients
	if len(coeffs) < 3 || coeffs[0].Cmp(big.NewRat(1, 1)) != 0 ||
		coeffs[1].Sign() != 0 || coeffs[2].Cmp(big.NewRat(1, 3)) != 0 {
		t.Fatalf("branch series = %v, want [1, 0, 1/3] (x-dependent coefficients dropped?)", coeffs)
	}
	val, err := pl.PuiseuxValuation(mordellYMinus1(ext))
	if err != nil || val != 2 {
		t.Fatalf("ord_P(y-1) = %d (err=%v), want 2 (exact constant-branch order)", val, err)
	}
}

// TestRiemannRochExactRequiredZeros pins the required-zero conditions in the general
// Riemann-Roch route: L(2*inf - 2P) on y^3 = x^2+1 is spanned by y-1 alone. Before the fix
// the negative part of the divisor was silently dropped and the basis came back as {1}
// (and, with the infinite bound unenforced, as {x^2}).
func TestRiemannRochExactRequiredZeros(t *testing.T) {
	ext, basis := mordellCubicExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xPrime := polynomial.NewPolyOverFieldMonomial("x", one, 1)
	P := Place{Kind: PlaceFinite, Prime: xPrime, BranchIdx: 0}
	inf := InfinitePlace(ext)
	searchDiv := NewDivisor(ext)
	searchDiv.AddPlace(inf, 2)
	searchDiv.AddPlace(P, -2)
	rr, exact, err := riemannRochBasisGeneralExact(searchDiv, basis)
	if err != nil {
		t.Fatalf("riemannRochBasisGeneralExact: %v", err)
	}
	if !exact {
		t.Fatalf("exactness bit not set for fully-supported divisor shape")
	}
	if len(rr) != 1 {
		t.Fatalf("dim L(2inf-2P) = %d, want 1 (basis=%v)", len(rr), rr)
	}
	target := NewDivisor(ext)
	target.AddPlace(P, 2)
	target.AddPlace(inf, -2)
	match, merr := divisorMatchesAtPlaces(rr[0], target, basis)
	if merr != nil || !match {
		t.Fatalf("RR basis element %v does not have divisor 2P-2inf (err=%v)", rr[0].Rep, merr)
	}
}

// TestMazurLadderFindsOrderTwo pins the order ladder end to end on the hand-verified class:
// [P - inf] has order exactly 2 with generator y-1, so a residue c contributes
// (c/2)*log(y-1).
func TestMazurLadderFindsOrderTwo(t *testing.T) {
	ext, basis := mordellCubicExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xPrime := polynomial.NewPolyOverFieldMonomial("x", one, 1)
	P := Place{Kind: PlaceFinite, Prime: xPrime, BranchIdx: 0}
	inf := InfinitePlace(ext)
	d := NewDivisor(ext)
	d.AddPlace(P, 1)
	d.AddPlace(inf, -1)
	gen, order, ok, err := principalDivisorGeneratorWithOrder(basis, d)
	if err != nil || !ok || gen == nil {
		t.Fatalf("ladder failed: ok=%v err=%v", ok, err)
	}
	if order != 2 {
		t.Fatalf("order = %d, want 2 (E(Q) = Z/2 on y^3 = x^2+1)", order)
	}
	target := NewDivisor(ext)
	target.AddPlace(P, 2)
	target.AddPlace(inf, -2)
	match, merr := divisorMatchesAtPlaces(gen, target, basis)
	if merr != nil || !match {
		t.Fatalf("ladder generator %v does not have divisor 2P-2inf (err=%v)", gen.Rep, merr)
	}
}

// TestLadderUndecidedRungEmitsNoCertificate pins the verdict-honesty guard: when a rung of
// the ladder cannot be decided exactly (here: required zero above the IRREDUCIBLE QUADRATIC
// prime x^2+2, whose branch conditions the exact route does not support yet), the ladder
// must NOT emit a certified non-torsion error. (The class [P - 2inf] is actually principal
// with generator y+1, so any future outcome must be either "found" or "undecided" — a
// NonElementaryLogPartError here is always a false certificate.)
func TestLadderUndecidedRungEmitsNoCertificate(t *testing.T) {
	ext, basis := mordellCubicExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	quadPrime := polynomial.NewPolyOverFieldMonomial("x", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	P := Place{Kind: PlaceFinite, Prime: quadPrime, BranchIdx: 0}
	d := NewDivisor(ext)
	d.AddPlace(P, 1)
	_, _, ok, err := principalDivisorGeneratorWithOrder(basis, d)
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) {
		t.Fatalf("false certificate: undecided ladder rungs produced %v", err)
	}
	_ = ok
}

// TestCorpusRationalResidueLogTerms is the corpus-level end-to-end pin (plan R1.3): both
// genus-1 mixed 2x3 pieces carry the rational residue z = -1/3 whose divisor class has
// order 2, so the algebraic log part contains (-1/6)*log(u) with u = y-1 on y^3 = x^2+1
// and u = y^2/(x^2+1) - 1 on y^3 = (x^2+1)^2 (the same Mordell curve in the other Kummer
// radical: (y^2/(x^2+1))^3 = x^2+1).
// Ferratica-2hdo: this test used to race the torsion order ladder in a goroutine against
// time.After, neither cancelling nor joining it on expiry, so an over-budget piece kept running
// beside every later subtest. The work is not interruptible from outside, so the bound comes
// from process isolation. The WHOLE test runs in the child because its assertions aggregate
// across the loop, and only PASS/FAIL crosses the process boundary.
func init() {
	BLRegisterSubprocCase("r1/corpus-rational-residue-log-terms", func(t *testing.T) {
		decided := 0
		for _, piece := range polynomial.R1PieceCorpusEntries() {
			if piece.Gate != "single_radical_cert_budget" || !piece.FitsBudget || piece.MPoly == nil || piece.Genus != 1 {
				continue
			}
			piece := piece
			t.Run(piece.Case, func(t *testing.T) {
				failure := ""
				ranPiece := false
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
				ranPiece = true
				c := polynomial.NewRationalConst(big.NewRat(-1, 3))
				lt, ok, lerr := logTermFromResidueDivisor(A, DPrime, den, basis, c, D)
				if lerr != nil {
					failure = "logTermFromResidueDivisor: " + lerr.Error()
					return
				}
				if !ok {
					failure = "rational residue z=-1/3 left undecided (order-2 class must be found)"
					return
				}
				want := big.NewRat(-1, 6)
				got, okC := ratFromConstRationalFunc(lt.Coeff)
				if !okC || got.Cmp(want) != 0 {
					failure = "log coefficient = " + lt.Coeff.String() + ", want -1/6 (c/order for order 2)"
					return
				}
				if lt.Argument == nil || lt.Argument.Rep == nil || lt.Argument.Rep.IsZero() {
					failure = "log argument missing"
					return
				}
				// The argument must generate 2*(residue divisor): verify by places.
				div, derr := residueDivisorWithPuiseux(A, DPrime, den, basis, c, D)
				if derr != nil || div == nil || div.IsZero() {
					failure = "residue divisor unavailable for verification"
					return
				}
				target := normalizeDivisorPrimes(div)
				if deg := divisorWeightedDegree(target); deg != 0 {
					target.AddPlace(InfinitePlace(ext), -deg)
				}
				match, merr := divisorMatchesAtPlaces(lt.Argument, scaleDivisorCoeffs(target, 2), basis)
				if merr != nil || !match {
					failure = "log argument's divisor is not 2x the residue divisor class"
					return
				}
				if failure != "" {
					t.Fatal(failure)
				}
				if ranPiece {
					decided++
				}
			})
		}
		if decided != 2 {
			t.Fatalf("expected both deg-12 mixed pieces to be decided, got %d", decided)
		}
	})
}

func TestCorpusRationalResidueLogTerms(t *testing.T) {
	BLRunBounded(t, "r1/corpus-rational-residue-log-terms", loadbudget.Scale(300*time.Second))
}
