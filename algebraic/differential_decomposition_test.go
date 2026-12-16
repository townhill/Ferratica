package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"math/big"
	"testing"
)

func sumSecondThirdParts(t *testing.T, d *DifferentialDecomposition) *AlgebraicFunction {
	t.Helper()
	if d == nil {
		t.Fatal("nil decomposition")
	}
	ext := decompositionExtension(d.ExactPart, d.SecondKindPart, d.ThirdKindPart, d.ThirdKindLogTerms)
	if ext == nil {
		t.Fatal("decomposition has no extension context")
	}
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	out := zero
	if d.SecondKindPart != nil {
		out = out.Add(d.SecondKindPart)
	}
	if d.ThirdKindPart != nil {
		out = out.Add(d.ThirdKindPart)
	}
	return out
}

func assertAlgDiffZero(t *testing.T, got *AlgebraicFunction, want *AlgebraicFunction, field *polynomial.DifferentialField) {
	t.Helper()
	if got == nil || want == nil {
		t.Fatalf("nil algebraic function in comparison: got=%v want=%v", got, want)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	diff := got.Add(want.Scale(minusOne))
	if diff == nil || diff.Rep == nil || polyOverFieldZeroInField(diff.Rep, field) {
		return
	}
	t.Fatalf("algebraic functions differ: got=%v want=%v diff=%v", got.Rep, want.Rep, diff.Rep)
}

func TestDecomposeDifferential_ReconstructsOriginal(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	ext := basis.Extension

	x := polynomial.NewPolyOverFieldVar("x")
	uRep := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(rfFromPoly(x)))
	u := NewAlgebraicFunction(uRep, ext)

	du, err := u.Deriv(D)
	if err != nil {
		t.Fatalf("u' failed: %v", err)
	}
	uInv, err := u.Inv()
	if err != nil {
		t.Fatalf("u^{-1} failed: %v", err)
	}
	f := du.Mul(uInv) // f = D(u)/u

	dec, err := DecomposeDifferential(f, basis, D, nil)
	if err != nil {
		t.Fatalf("DecomposeDifferential failed: %v", err)
	}
	if dec == nil {
		t.Fatal("expected non-nil decomposition")
	}
	if len(dec.ThirdKindLogTerms) == 0 {
		t.Fatalf("expected third-kind log terms for D(u)/u decomposition")
	}
	reconstructed, err := dec.Reconstruct(D)
	if err != nil {
		t.Fatalf("reconstruct failed: %v", err)
	}
	assertAlgDiffZero(t, reconstructed, f, nil)
}

func TestDecomposeDifferential_UniqueUpToFirstKindUnderExactShift(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	ext := basis.Extension

	x := polynomial.NewPolyOverFieldVar("x")
	x3PlusX := x.Mul(x).Mul(x).Add(x)
	coeffInvY := polynomial.NewRationalFunc(
		x3PlusX.ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	).Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeffInvY, 1), ext) // 1/y

	dec1, err := DecomposeDifferential(f, basis, D, nil)
	if err != nil {
		t.Fatalf("decompose f failed: %v", err)
	}

	phi := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rfFromPoly(x)), ext) // phi = x
	dphi, err := phi.Deriv(D)
	if err != nil {
		t.Fatalf("D(phi) failed: %v", err)
	}
	fShifted := f.Add(dphi)

	dec2, err := DecomposeDifferential(fShifted, basis, D, nil)
	if err != nil {
		t.Fatalf("decompose f + D(phi) failed: %v", err)
	}

	recon1, err := dec1.Reconstruct(D)
	if err != nil {
		t.Fatalf("reconstruct dec1 failed: %v", err)
	}
	recon2, err := dec2.Reconstruct(D)
	if err != nil {
		t.Fatalf("reconstruct dec2 failed: %v", err)
	}
	assertAlgDiffZero(t, recon1, f, nil)
	assertAlgDiffZero(t, recon2, fShifted, nil)

	r1 := sumSecondThirdParts(t, dec1)
	r2 := sumSecondThirdParts(t, dec2)

	// Uniqueness up to first-kind: after adding an exact differential D(phi),
	// the residual split should not gain new third-kind (residue) terms.
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	delta := r2.Add(r1.Scale(minusOne))
	deltaLogs, logErr := IntegrateLogPart(delta, basis, D, nil, nil)
	if logErr != nil && !errors.Is(logErr, ErrNonElementaryLogPart) {
		t.Fatalf("log reduction on residual delta failed: %v", logErr)
	}
	if len(deltaLogs) != 0 {
		t.Fatalf("expected no third-kind terms in residual delta, got %d", len(deltaLogs))
	}
}
