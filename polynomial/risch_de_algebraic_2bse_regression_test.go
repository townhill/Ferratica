package polynomial

import (
	"math/big"
	"testing"
)

func TestPrepareQuadraticCoupledSystemData_UsesLCMForQ(t *testing.T) {
	xPlusOne := NewPolyVar("x").Add(NewPolyConst(big.NewRat(1, 1)))
	denSq := xPlusOne.Mul(xPlusOne)
	denLin := xPlusOne

	f0 := NewRationalFunc(polyOne, denSq)
	f1 := NewRationalFunc(polyOne, denLin)

	prep, err := prepareQuadraticCoupledSystemData(f0, f1, rationalZero, rationalZero, rationalZero, rationalZero)
	if err != nil {
		t.Fatalf("prepareQuadraticCoupledSystemData failed: %v", err)
	}
	if prep == nil || prep.Q == nil {
		t.Fatalf("expected non-nil prepared data with common denominator")
	}

	if got := prep.Q.Degree(); got != denSq.Degree() {
		t.Fatalf("expected lcm denominator degree %d, got %d (Q=%s)", denSq.Degree(), got, prep.Q.String())
	}
	if _, err := PolyMVExactDiv(prep.Q, denSq); err != nil {
		t.Fatalf("Q must be divisible by denSq: %v", err)
	}
	if _, err := PolyMVExactDiv(prep.Q, denLin); err != nil {
		t.Fatalf("Q must be divisible by denLin: %v", err)
	}

	productDegree := denSq.Mul(denLin).Degree()
	if prep.Q.Degree() >= productDegree {
		t.Fatalf("expected LCM degree less than product degree %d, got %d", productDegree, prep.Q.Degree())
	}
}
