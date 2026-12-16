package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
	"testing"
)

func residuePolynomialTragerFormula7(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, error) {
	if A == nil || basis == nil || basis.Extension == nil {
		return nil, ErrResidueDivisorUnsupported
	}
	ext := basis.Extension
	zVar := "z"

	// Build P(y) = A(y) - z·D'(x) (constant in y).
	dPrimeRep, err := polyInBaseToAlgebraicRep(DPrime, ext)
	if err != nil {
		return nil, err
	}
	zRat := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	zConst := polynomial.NewPolyOverFieldConst(zRat)
	P := A.Rep.Sub(dPrimeRep.Mul(zConst))

	// First eliminate y: Res_y(P, F).
	// This is the "inner resultant" in Trager Chapter 5 formula (7)
	// (`Trager/images/Chapter 5/page_275.png`), up to an overall unit factor.
	resY, err := polynomial.Resultant(P, ext.MinimalPoly)
	if err != nil {
		return nil, err
	}
	if resY.IsZero() || resY.Const == nil {
		return polynomial.NewPolyOverFieldZero(), nil
	}

	// Use the numerator of the rational function for the outer resultant, matching
	// the implementation strategy in `IntegrateLogPart`.
	numX, err := polynomial.PolyMVToPolyOverFieldByVar(resY.Const.Num, ext.BaseVar)
	if err != nil {
		return nil, err
	}
	if field != nil {
		numX, err = reducePolyOverFieldInField(numX, field)
		if err != nil {
			return nil, err
		}
	}

	// Eliminate x: Res_x(numX, denom).
	resX, err := polynomial.ResultantWithField(numX, denom, field)
	if err != nil {
		return nil, err
	}
	if resX.IsZero() || resX.Const == nil {
		return polynomial.NewPolyOverFieldZero(), nil
	}

	numZ, err := polynomial.PolyMVToPolyOverFieldByVar(resX.Const.Num, zVar)
	if err != nil {
		return nil, err
	}
	denZ, err := polynomial.PolyMVToPolyOverFieldByVar(resX.Const.Den, zVar)
	if err != nil {
		return nil, err
	}
	if denZ.Degree() > 0 {
		return nil, fmt.Errorf("outer resultant is not a polynomial in %s", zVar)
	}
	if denZ.Const != nil && !denZ.Const.IsOne() {
		numZ = numZ.Mul(polynomial.NewPolyOverFieldConst(denZ.Const.Inv()))
	}
	return simplifyPolyOverFieldCoeffs(numZ), nil
}

func TestResiduePolynomial_TragerFormula7_MatchesNormInterpolation_Y2MinusX_YOverXMinus1(t *testing.T) {
	// Source: Trager/images/Chapter 5/page_275.png (formula (7)).
	//
	// Choose K = Q(x, y) with y^2 = x and f = y/(x-1).
	// Then D = x-1, g = f·D = y, and the residues at x=1 are y|_{x=1} = ±1.
	// Hence R(z) = z^2 - 1.

	baseVar := "x"
	extVar := "y"

	// Minimal polynomial: y^2 - x.
	x := polynomial.NewPolyOverFieldVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
	))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	D := polynomial.CreateBaseDiffOperator(baseVar)
	field := polynomial.NewDifferentialField(baseVar)

	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	denom := polynomial.NewPolyOverFieldVar(baseVar).Sub(one) // x-1

	// f = y/(x-1)
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denom.ToPolyMV())
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	// A = f * denom = y
	denomRat := polynomial.NewRationalFunc(denom.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := f.Scale(denomRat)

	DPrime, RzInterp, err := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, field)
	if err != nil {
		t.Fatalf("computeResiduePolynomialFromNormInterpolation failed: %v", err)
	}

	RzDirect, err := residuePolynomialTragerFormula7(A, DPrime, denom, basis, field)
	if err != nil {
		t.Fatalf("residuePolynomialTragerFormula7 failed: %v", err)
	}

	diff := simplifyPolyOverFieldCoeffs(RzInterp.Sub(RzDirect))
	if diff == nil || !diff.IsZero() {
		t.Fatalf("Rz mismatch: interp=%v, direct=%v, diff=%v", RzInterp, RzDirect, diff)
	}

	// Sanity: expected R(z) = z^2 - 1 up to a non-zero constant factor.
	z2Minus1 := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	normalized := simplifyPolyOverFieldCoeffs(RzDirect)
	// Check proportionality by comparing degrees and root set: for quadratics over Q,
	// normalization to monic is enough.
	if normalized.Degree() != 2 {
		t.Fatalf("expected deg(R)=2, got %d (R=%v)", normalized.Degree(), normalized)
	}
	lc := normalized.LeadingCoeff()
	if lc == nil || !lc.IsOne() {
		normalized = normalized.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	}
	diff2 := simplifyPolyOverFieldCoeffs(normalized.Sub(z2Minus1))
	if diff2 == nil || !diff2.IsZero() {
		t.Fatalf("unexpected R(z): got %v, want %v (diff=%v)", normalized, z2Minus1, diff2)
	}

	cert, err := CertifyFiniteRationalResiduePolynomial(A, denom, basis, D, field)
	if err != nil {
		t.Fatalf("CertifyFiniteRationalResiduePolynomial failed: %v", err)
	}
	if len(cert.Residues) != 2 {
		t.Fatalf("local residue count = %d, want 2", len(cert.Residues))
	}
	seen := map[string]bool{}
	for _, r := range cert.Residues {
		seen[r.RatString()] = true
	}
	if !seen["1"] || !seen["-1"] {
		t.Fatalf("local residues = %v, want ±1", cert.Residues)
	}
	if !monicPolyOverFieldEqual(cert.ResiduePolynomial, z2Minus1) {
		t.Fatalf("certified residue polynomial = %v, want %v", cert.ResiduePolynomial, z2Minus1)
	}
}

func TestResiduePolynomialCertificate_NonlinearSupportPrimeUsesResidueFieldBranches(t *testing.T) {
	// Source: Trager/images/Chapter 5/page_274.png and page_275.png.
	//
	// Curve: y^2 = x^2 + 2, support D=x^2+1.
	// Above p=x^2+1, the residue field has x^2=-1 and the curve splits as
	// y^2=1, giving two certified branches y=±1 in (Q[x]/p)[y].
	// For f=y/(x^2+1), A=y and D'=2x, so branch residues are ±1/(2x).
	// Taking the norm over Q[x]/(x^2+1) gives z^2+1/4 for each branch; hence
	// the full finite residue polynomial is (z^2+1/4)^2.
	ext, basis, denom := buildY2MinusX2Plus2Extension(t)
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	field := polynomial.NewDifferentialField(ext.BaseVar)
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)

	cert, err := CertifyFiniteResiduePolynomial(A, denom, basis, D, field)
	if err != nil {
		t.Fatalf("CertifyFiniteResiduePolynomial failed: %v", err)
	}
	if len(cert.Residues) != 0 {
		t.Fatalf("expected no rational Puiseux residues for nonlinear support, got %v", cert.Residues)
	}
	if len(cert.Branches) != 2 {
		t.Fatalf("expected two residue-field branch certificates, got %d", len(cert.Branches))
	}
	for i, br := range cert.Branches {
		if br.BranchCertificate == nil || br.BranchCertificate.Ramification != 1 {
			t.Fatalf("branch %d missing simple residue-field certificate: %+v", i, br.BranchCertificate)
		}
		wantBranch := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 4))))
		if !monicPolyOverFieldEqual(br.BranchPolynomial, wantBranch) {
			t.Fatalf("branch %d polynomial = %v, want %v", i, br.BranchPolynomial, wantBranch)
		}
	}

	z2PlusQuarter := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 4))))
	wantFull := z2PlusQuarter.Mul(z2PlusQuarter)
	if !monicPolyOverFieldEqual(cert.ResiduePolynomial, wantFull) {
		t.Fatalf("certified residue polynomial = %v, want %v", cert.ResiduePolynomial, wantFull)
	}
	if !monicPolyOverFieldEqual(cert.LocalPolynomial, wantFull) {
		t.Fatalf("certified local polynomial = %v, want %v", cert.LocalPolynomial, wantFull)
	}
}
