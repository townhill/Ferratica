package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestComputeIntegralBasisNormalAtInfinity(t *testing.T) {
	// Example: y^2 = x^4 + 1
	// Minimal polynomial: Y^2 - (x^4 + 1)

	// Define base variable "x" and extension variable "y"
	baseVar := "x"
	extVar := "y"

	// Construct x^4 + 1
	x4 := polynomial.NewPolyOverFieldMonomial(baseVar, polynomial.NewRationalOne(), 4)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	f := x4.Add(one) // x^4 + 1

	// Construct Y^2 - (x^4 + 1)
	// Coeff of Y^2 is 1
	// Coeff of Y^0 is -(x^4 + 1)

	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2)
	constTerm := f.Neg()
	// We need to wrap constTerm (PolyOverField in x) into RationalFunc for coeff of Y^0
	constRat := polynomial.NewRationalFunc(constTerm.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))

	term0 := polynomial.NewPolyOverFieldConst(constRat)
	term0.Var = extVar // Ensure variable matches

	minPoly = minPoly.Add(term0)

	ext := NewAlgebraicExtension(minPoly, baseVar, extVar)

	// Compute integral basis normal at infinity
	basis, err := ComputeIntegralBasisNormalAtInfinity(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisNormalAtInfinity failed: %v", err)
	}

	// Trager §2.3 (printed pp.253-254): the basis stays a GLOBAL integral basis, here {1, y};
	// normality at infinity means some x^(k_i)·w_i form a local integral basis there, here
	// {1, y/x^2}. Both halves are checked.
	if len(basis.Elements) != 2 {
		t.Fatalf("Expected basis size 2, got %d", len(basis.Elements))
	}
	newtonSums, err := NewtonSums(ext.MinimalPoly, 4)
	if err != nil {
		t.Fatal(err)
	}
	for i, elem := range basis.Elements {
		ok, err := elementIsIntegralByPowerTraces(elem, newtonSums, 2, baseVar)
		if err != nil || !ok {
			t.Fatalf("Element %d = %v is not integral over K[x] (ok=%v err=%v)", i, elem, ok, err)
		}
	}
	localInf, err := localIntegralBasisAtInfinity(ext)
	if err != nil {
		t.Fatal(err)
	}
	scaled, err := NormalizeBasisAtInfinityWithLocal(ext, localInf, basis.Elements)
	if err != nil {
		t.Fatal(err)
	}
	for i, elem := range scaled {
		val, err := valuationAtInfinityFromNorm(elem)
		if err != nil {
			t.Fatalf("valuationAtInfinityFromNorm failed for scaled element %d: %v", i, err)
		}
		if val < 0 {
			t.Errorf("Scaled element %d = %v has a pole at infinity (norm valuation %d)", i, elem, val)
		}
	}
}
