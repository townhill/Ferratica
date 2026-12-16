package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// Plan R1.4 regressions: the multi-factor log-part assembly over the mixed 2x3 corpus
// pieces, whose residue polynomial R(z) (deg 12) factors over Q into
// (3z+1)·(9z^2-3z+1)·(57z^3-76z^2+22z-2)·(deg 6), with den = x·(x^3-x^2-x-3).
//
// Place-degree accounting (deg R = Σ place degrees = 1 + 2 + 9): the deg-1 rational root
// z = -1/3 lives at (x=0, y=1); the deg-2 factor (disc -27, so K = Q(ζ_3)) at the ζ_3
// branch above x=0; the deg-3 and deg-6 factors share the degree-9 place over the cubic
// prime.

func mixedPieceSetup(t *testing.T, caseName string) (
	*IntegralBasis, *AlgebraicFunction, *AlgebraicFunction,
	*polynomial.PolyOverField, *polynomial.PolyOverField, *polynomial.PolyOverField,
	*polynomial.DiffOperator,
) {
	t.Helper()
	for _, piece := range polynomial.R1PieceCorpusEntries() {
		if piece.Case != caseName {
			continue
		}
		one := polynomial.NewRationalConst(big.NewRat(1, 1))
		mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
			Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("basis: %v", err)
		}
		rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
		f := NewAlgebraicFunction(rep, ext)
		D := polynomial.CreateBaseDiffOperator("x")
		field := polynomial.NewDifferentialField("x")
		_, h, err := HermiteReduce(f, basis, D)
		if err != nil {
			t.Fatalf("hermite: %v", err)
		}
		coords, _ := getCoordinates(h, basis, polynomial.NoOpTracer{})
		den, _, err := prepareHermiteData(coords, "x")
		if err != nil {
			t.Fatalf("den: %v", err)
		}
		dMV := polyOverFieldToPolyMV(den)
		dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
		A := h.Scale(dRat)
		DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, field)
		if err != nil {
			t.Fatalf("residue poly: %v", err)
		}
		return basis, h, A, DPrime, den, Rz, D
	}
	t.Fatalf("corpus case %q not found", caseName)
	return nil, nil, nil, nil, nil, nil, nil
}

// TestKResiduePlacesLinearPrimeBranch pins the generalized place-finder on the deg-2 factor:
// its residues live at the ζ_3 branch above the LINEAR prime x (ρ = 0), with K-rational
// branch r = -3z (r^2+r+1 = 0 since 9z^2-3z+1 = 0) — a place the original q.Degree()>=2
// pairing could not reach.
func TestKResiduePlacesLinearPrimeBranch(t *testing.T) {
	basis, _, A, DPrime, den, Rz, _ := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	factors, _ := factorResiduePolynomial(Rz)
	var P *polynomial.PolyOverField
	for _, fac := range factors {
		if fac.Degree() == 2 {
			P = fac
		}
	}
	if P == nil {
		t.Fatalf("no deg-2 factor of R(z)")
	}
	k := &kArith{P: P, zVar: "z"}
	places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
	if !ok || len(places) != 1 {
		t.Fatalf("deg-2 places: ok=%v count=%d, want exactly 1", ok, len(places))
	}
	if !k.isZero(places[0].rho) {
		t.Fatalf("deg-2 place ρ = %v, want 0 (residues above x=0)", places[0].rho)
	}
	// r must satisfy r^2 + r + 1 = 0 in K (the ζ_3 branch).
	r := places[0].r
	val := k.add(k.add(k.mul(r, r), r), polynomial.NewRationalOne())
	if !k.isZero(val) {
		t.Fatalf("deg-2 branch r = %v does not satisfy r^2+r+1 = 0 (got %v)", r, val)
	}
	// And the candidate ladder must produce a (deferred-verification) term at this place.
	work := newKWorkBudget(kStructuralWorkAllowance(basis))
	cand, found, err := kLadderSearch(P, places[0].rho, places[0].r, nil, basis,
		polynomial.CreateBaseDiffOperator("x"), k, 12, work, false)
	if err != nil || !found || cand == nil {
		t.Fatalf("deg-2 ladder candidate: found=%v err=%v", found, err)
	}
}

// TestMixedPieceAssemblyMeasurement pins the current decidability state of the mixed pieces
// (a measurement pin, like TestKLadderCorpusMeasurement). The multi-factor assembly resolves
// the deg-1 (rational) and deg-2 (K=Q(ζ_3)) factors but NOT the deg-3/deg-6 factors within
// the l <= 12 ladder budget — so the assembled sum is not produced and the pieces remain
// honest typed declines. A future improvement that decides them MUST flip this test (it
// would be the first decided mixed 2x3 integral).
// Ferratica-2hdo: process isolation replaces an unjoined goroutine raced against
// time.After; kMultiFactorLogPart is not interruptible from outside, and the setup helper
// calls t.Fatalf, which must not run on a non-test goroutine.
func init() {
	BLRegisterSubprocCase("k-multifactor/mixed-piece-assembly", func(t *testing.T) {
		// One representative piece: [0 1] and [0 2] share the same R(z) factorization shape and
		// residue fields, and the full deg-3/deg-6 ladder is expensive — measuring one suffices.
		const caseName = "independent mixed 2x3 sum [0 1]"
		basis, h, A, DPrime, den, Rz, D := mixedPieceSetup(t, caseName)
		factors, _ := factorResiduePolynomial(Rz)
		_, ok := kMultiFactorLogPart(A, DPrime, den, h, basis, D, factors, nil, newKWorkBudget(kStructuralWorkAllowance(basis)))
		if ok {
			t.Fatalf("MEASUREMENT CHANGED: mixed piece %q now assembles a verified log part — update this pin and the plan log", caseName)
		}
	})
}

func TestMixedPieceAssemblyMeasurement(t *testing.T) {
	BLRunBounded(t, "k-multifactor/mixed-piece-assembly", loadbudget.Scale(120*time.Second))
}

// cubeRootCurve builds the genus-0 extension y^3 = x.
func cubeRootCurve(t *testing.T) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(xRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis
}

// TestMultiFactorAssemblyGenus0 is the POSITIVE validation of the assembly: on the genus-0
// curve y^3 = x with f = y/(x(x-1)), the residue polynomial R(z) (deg 6) factors as
// (z-1)·(z^2+z+1)·(-z), and kMultiFactorLogPart must assemble AND verify the complete log
// part log(y-1) + Σ_{z^2+z+1=0} z·log(y-z) (the zero residue contributes nothing). This
// pins that the multi-factor machinery CONSTRUCTS correctly — the earlier corpus tests only
// pinned that it declines correctly.
func TestMultiFactorAssemblyGenus0(t *testing.T) {
	ext, basis := cubeRootCurve(t)
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	x := polynomial.NewPolyVar("x")
	denMV := x.Mul(x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1))))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denMV)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)
	_, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("hermite: %v", err)
	}
	coords, _ := getCoordinates(h, basis, polynomial.NoOpTracer{})
	den, _, err := prepareHermiteData(coords, "x")
	if err != nil {
		t.Fatalf("den: %v", err)
	}
	dMV := polyOverFieldToPolyMV(den)
	dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := h.Scale(dRat)
	DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, field)
	if err != nil {
		t.Fatalf("residue poly: %v", err)
	}
	factors, _ := factorResiduePolynomial(Rz)
	terms, ok := kMultiFactorLogPart(A, DPrime, den, h, basis, D, factors, nil, newKWorkBudget(kStructuralWorkAllowance(basis)))
	if !ok {
		t.Fatalf("assembly failed on the elementary genus-0 multi-factor case")
	}
	if len(terms) != 2 {
		t.Fatalf("got %d terms, want 2 (rational log(y-1) + Σ z·log(y-z))", len(terms))
	}
	// The assembled sum is verified inside kMultiFactorLogPart; re-confirm here independently.
	verified, mismatch, verr := verifyLogPartDerivative(h, terms, basis, D)
	if verr != nil || mismatch || !verified {
		t.Fatalf("assembled log part does not verify: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
	// Shape: one rational term and one algebraic (z^2+z+1) term.
	var sawRational, sawAlgebraic bool
	for _, tm := range terms {
		if tm.CoeffPoly != nil {
			sawAlgebraic = true
			if tm.CoeffPoly.Degree() != 2 {
				t.Fatalf("algebraic term CoeffPoly degree %d, want 2", tm.CoeffPoly.Degree())
			}
		} else {
			sawRational = true
		}
	}
	if !sawRational || !sawAlgebraic {
		t.Fatalf("expected one rational and one algebraic term; rational=%v algebraic=%v", sawRational, sawAlgebraic)
	}
}

// TestMixedHigherFactorsSinglePlace pins the cheap-but-decisive half of the deg-3/deg-6 gap
// localization: each higher factor has EXACTLY ONE residue place over K (just the gcd
// pairing, no ladder — fast). This RULES OUT the multi-place / divisor-sum hypothesis. The
// complementary fact — that no trace-trivial class exists at that place — is pinned by the
// full assembly declining (TestMixedPieceAssemblyMeasurement). Together: the obstruction is
// a single-place class not relatively-trivial in budget, i.e. (almost certainly) non-torsion
// over K, whose CERTIFICATION needs the descent/J(F_p) machinery, not more place bookkeeping.
func TestMixedHigherFactorsSinglePlace(t *testing.T) {
	basis, _, A, DPrime, den, Rz, _ := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	factors, _ := factorResiduePolynomial(Rz)
	checked := 0
	for _, P := range factors {
		if P.Degree() != 3 && P.Degree() != 6 {
			continue
		}
		checked++
		k := &kArith{P: P, zVar: P.Var}
		places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
		if !ok || len(places) != 1 {
			t.Fatalf("deg-%d factor: places ok=%v count=%d, want exactly 1 (single-place gap)", P.Degree(), ok, len(places))
		}
	}
	if checked != 2 {
		t.Fatalf("expected to check the deg-3 and deg-6 factors, checked %d", checked)
	}
}
