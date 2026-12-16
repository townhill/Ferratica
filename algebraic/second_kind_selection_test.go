package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Lemma 5.5 selection hardening: on models with a known holomorphic basis, the selected
// second-kind representatives must be genuinely second-kind — independent of Ω₁ modulo the
// exact span. Previously on y³ = x²+2 the selection returned w2 = y, which satisfies
// y ≡ (4/5)·ω₁ mod d(xy) (a FIRST-kind class in disguise; verified both by the function
// identity d(xy) = (5/3)y − (4/3)·y/(x²+2) and by Weierstrass class reduction
// [y·dx] = (6/5)[dX/Y]).
func TestSecondKindSelection_ExcludesHolomorphicClasses(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")

	w2s, err := ComputeSecondKindDifferentials(basis, D)
	if err != nil || len(w2s) != 1 {
		t.Fatalf("second-kind selection: n=%d err=%v", len(w2s), err)
	}

	// The selected representative must NOT lie in span(Ω₁ ∪ T) — checked against a LARGER exact
	// span than the selection used (the obstruction-grade bound), so hidden dependencies through
	// higher exact generators are also excluded.
	w1s, okW1 := knownHolomorphicBasis(basis)
	if !okW1 || len(w1s) != 1 {
		t.Fatalf("holomorphic basis unavailable for y³=x²+2")
	}
	r, okR := obstructionExactSpanBound(w2s[0], basis)
	if !okR {
		t.Fatalf("span bound")
	}
	exactGens, _, err := buildExactSpanGenerators(basis, D, r)
	if err != nil || len(exactGens) == 0 {
		t.Fatalf("exact span: %v", err)
	}
	span := append(append([]*AlgebraicFunction{}, w1s...), exactGens...)
	inSpan, serr := inConstantSpanModuloBasis(w2s[0], span, basis)
	if serr != nil {
		t.Fatalf("span check: %v", serr)
	}
	if inSpan {
		t.Fatalf("selected second-kind representative is a holomorphic class modulo the exact span: %s",
			w2s[0].Rep.String())
	}
}

// TestSecondKindSelection_Genus2Count: the hardened selection still returns exactly g
// representatives on a genus-2 model (y² = x⁵+1) with the holomorphic pair excluded.
func TestSecondKindSelection_Genus2Count(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	f := x.Mul(x).Mul(x).Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	w2s, err := ComputeSecondKindDifferentials(basis, D)
	if err != nil || len(w2s) != 2 {
		t.Fatalf("genus-2 selection: n=%d err=%v", len(w2s), err)
	}
}
