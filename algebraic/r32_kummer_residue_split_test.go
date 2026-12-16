package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestR32CorpusResidueFieldSplit pins the R3.2 enabling chain on the real corpus: for the
// two 3x3 pieces (R(z) = 343z^6+49z^3+4, irreducible of degree 6), the Hermite denominator
// is the single irreducible quadratic q = x^2+x+2, the minimal polynomial stays irreducible
// over Q[x]/(q) (ONE residue-field branch of full y-degree), and q SPLITS into two linear
// factors over K = Q[z]/(R) — the Galois-equivariant pairing residue <-> pole coordinate
// that the modulo-P(z) log-argument construction (R3.2 sub-target 2) is built on. Before
// the squarefree-norm route (and the extractCoefficientOfVar fix under it) q came back
// unsplit and the construction was unreachable.
func TestR32CorpusResidueFieldSplit(t *testing.T) {
	ran := 0
	for _, piece := range polynomial.R1PieceCorpusEntries() {
		if piece.Gate != "single_radical_cert_budget" || !piece.FitsBudget || piece.MPoly == nil || piece.Genus != 1 {
			continue
		}
		one := polynomial.NewRationalConst(big.NewRat(1, 1))
		mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
			Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("%s: integral basis: %v", piece.Case, err)
		}
		rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
		f := NewAlgebraicFunction(rep, ext)
		D := polynomial.CreateBaseDiffOperator("x")
		field := polynomial.NewDifferentialField("x")
		_, h, err := HermiteReduce(f, basis, D)
		if err != nil {
			t.Fatalf("%s: hermite: %v", piece.Case, err)
		}
		coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
		if err != nil {
			continue
		}
		den, _, err := prepareHermiteData(coords, "x")
		if err != nil || den == nil || den.Degree() == 0 {
			continue
		}
		dMV := polyOverFieldToPolyMV(den)
		dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
		A := h.Scale(dRat)
		_, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, field)
		if err != nil {
			t.Fatalf("%s: residue polynomial: %v", piece.Case, err)
		}
		if Rz.Degree() != 6 {
			continue // only the 3x3 family here
		}
		ran++
		if den.String() != "x^2 + x + 2" {
			t.Fatalf("%s: den = %v, want x^2 + x + 2", piece.Case, den)
		}
		branches, err := finitePrimeBranchesFromResidueField(ext, den)
		if err != nil || len(branches) != 1 {
			t.Fatalf("%s: branches above q: %d (err=%v), want exactly 1 (minPoly stays irreducible mod q)", piece.Case, len(branches), err)
		}
		if branches[0].Factor == nil || branches[0].Factor.Degree() != piece.D {
			t.Fatalf("%s: branch factor %v, want full y-degree %d", piece.Case, branches[0].Factor, piece.D)
		}
		kFactors, err := polynomial.FactorOverNumberField(den, Rz, "z", "x")
		if err != nil {
			t.Fatalf("%s: factor q over K: %v", piece.Case, err)
		}
		if len(kFactors) != 2 || kFactors[0].Degree() != 1 || kFactors[1].Degree() != 1 {
			t.Fatalf("%s: q over K = Q[z]/R splits as %v, want two linear factors", piece.Case, kFactors)
		}
		// Each K-root must satisfy q exactly (rho^2 + rho + 2 = 0 mod R).
		for _, g := range kFactors {
			rho := g.Const.Neg()
			val := polynomial.MultiplyInK(rho, rho, Rz, "z").
				Add(rho).
				Add(polynomial.NewRationalConst(big.NewRat(2, 1)))
			val = polynomial.MultiplyInK(val, polynomial.NewRationalOne(), Rz, "z")
			if !val.IsZero() {
				t.Fatalf("%s: K-root %v fails q: %v", piece.Case, rho, val)
			}
		}
	}
	if ran != 2 {
		t.Fatalf("expected both 3x3 pieces to be exercised, got %d", ran)
	}
}
