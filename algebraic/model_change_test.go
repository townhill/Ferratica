package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestChooseModelShiftAvoidingBranchPoles_SimpleBranchCase(t *testing.T) {
	// Branch-place setup: y^2 = x, integrand = 1/(x*y) = y/x^2.
	// Original model has poles above x=0, which is also a branch point (disc ~ x).
	baseVar := "x"
	extVar := "y"

	x := polynomial.NewPolyOverFieldVar(baseVar)
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	x2 := polynomial.PolyPow(polynomial.NewPolyOverFieldVar(baseVar), 2)
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), x2.ToPolyMV())
	fRep := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	// m=0 should fail branch-avoidance check; a nonzero m should be accepted.
	m, fNew, extNew, basisNew, err := ChooseModelShiftAvoidingBranchPoles(f, ext, []int{0, 1, -1, 2, -2})
	if err != nil {
		t.Fatalf("ChooseModelShiftAvoidingBranchPoles failed: %v", err)
	}
	if m == 0 {
		t.Fatalf("expected nonzero model shift, got m=0")
	}
	if fNew == nil || extNew == nil || basisNew == nil {
		t.Fatalf("expected transformed model outputs")
	}

	ok, err := modelShiftAvoidsBranchPoles(fNew, basisNew)
	if err != nil {
		t.Fatalf("modelShiftAvoidsBranchPoles failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected transformed model to avoid branch poles")
	}
}
