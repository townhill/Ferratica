package algebraic

import (
	"math/big"
	"testing"
)

func TestNewtonEdgeSlopeHelpers(t *testing.T) {
	e := NewtonEdge{
		Start: NewtonVertex{I: 0, J: 2},
		End:   NewtonVertex{I: 3, J: 0},
		Slope: big.NewRat(-2, 3),
	}
	if e.SlopeNumerator().Cmp(big.NewInt(-2)) != 0 {
		t.Fatalf("expected numerator -2, got %v", e.SlopeNumerator())
	}
	if e.SlopeDenominator().Cmp(big.NewInt(3)) != 0 {
		t.Fatalf("expected denominator 3, got %v", e.SlopeDenominator())
	}
}
