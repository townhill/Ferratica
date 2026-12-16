package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestPolyPseudoDivideCoefficientWorkGuardIsStructural(t *testing.T) {
	x := NewPolyVar("x")
	z := NewPolyVar("z")
	coefficient := polyOne
	for i := int64(1); i <= 8; i++ {
		coefficient = coefficient.Add(polyMVPow(z, int(i)).Mul(NewPolyConst(big.NewRat(i, 1))))
	}

	a := NewPolyOverFieldMonomial(
		"x",
		NewRationalFunc(coefficient, polyOne),
		2,
	).Add(NewPolyOverFieldConst(NewRationalFunc(x.Add(polyOne), polyOne)))
	b := NewPolyOverFieldMonomial(
		"x",
		NewRationalFunc(coefficient, polyOne),
		1,
	).Add(NewPolyOverFieldConst(NewRationalOne()))

	_, _, err := polyPseudoDivideWithCoefficientWorkLimit(a, b, 4)
	if err == nil || !strings.Contains(err.Error(), "coefficient-work budget") {
		t.Fatalf("expected deterministic coefficient-work decline, got %v", err)
	}
}

func TestPolyPseudoDivideWithFieldCoefficientWorkGuardIsStructural(t *testing.T) {
	u := NewPolyVar("u")
	coefficient := polyOne
	for i := int64(1); i <= 8; i++ {
		coefficient = coefficient.Add(polyMVPow(u, int(i)).Mul(NewPolyConst(big.NewRat(i, 1))))
	}
	a := NewPolyOverFieldMonomial("z", NewRationalFunc(coefficient, polyOne), 2)
	b := NewPolyOverFieldMonomial("z", NewRationalFunc(coefficient, polyOne), 1).
		Add(NewPolyOverFieldConst(NewRationalOne()))

	_, _, err := polyPseudoDivideWithFieldAndCoefficientWorkLimit(
		a, b, NewDifferentialField("u"), 4,
	)
	if err == nil || !strings.Contains(err.Error(), "coefficient-work budget") {
		t.Fatalf("expected deterministic field coefficient-work decline, got %v", err)
	}
}

func TestResidueResultantStructuralBudgetRejectsCoefficientHeight(t *testing.T) {
	huge := new(big.Int).Lsh(big.NewInt(1), maxResidueResultantCoefficientBits+1)
	coefficient := NewRationalConst(new(big.Rat).SetInt(huge))
	resultant := NewPolyOverFieldMonomial("z", coefficient, 1).
		Add(NewPolyOverFieldConst(NewRationalOne()))

	err := checkResidueResultantStructuralBudget(resultant)
	if err == nil || !strings.Contains(err.Error(), "coefficient height") {
		t.Fatalf("expected deterministic coefficient-height decline, got %v", err)
	}
}

func TestSubresultantScalarPowerGuardIsStructural(t *testing.T) {
	z := NewPolyVar("z")
	coefficient := polyOne
	for i := int64(1); i <= 6; i++ {
		coefficient = coefficient.Add(polyMVPow(z, int(i)).Mul(NewPolyConst(big.NewRat(i, 1))))
	}
	base := NewRationalFunc(coefficient, polyOne)
	if err := checkSubresultantRationalPowerWork(base, 4, 16, "test power"); err == nil ||
		!strings.Contains(err.Error(), "coefficient-work budget") {
		t.Fatalf("expected deterministic scalar-power decline, got %v", err)
	}
	if err := checkSubresultantRationalPowerWork(base, 4, 0, "unbounded public PRS"); err != nil {
		t.Fatalf("zero structural limit changed public PRS behavior: %v", err)
	}
}

func TestSubresultantPowerGuardCountsCommutativeMonomials(t *testing.T) {
	// Four terms to the 11th power have at most C(14,11)=364 distinct
	// commutative products. Counting ordered products as 4^11 caused the
	// rational ResidueReduce degree-15 regression to be rejected before PRS.
	if integralSubresultantPowerEstimateExceeds(4, 11, 100000) {
		t.Fatal("sparse commutative power was rejected by ordered-product estimate")
	}
	if !integralSubresultantPowerEstimateExceeds(20, 20, 100000) {
		t.Fatal("genuinely large sparse power did not trip the structural guard")
	}
}
