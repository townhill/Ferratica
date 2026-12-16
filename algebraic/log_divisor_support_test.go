package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestTragerSupportPolynomial_StripsRepeatedFactors(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))

	denom := x.Sub(one)      // x-1
	denom = denom.Mul(denom) // (x-1)^2
	denom = denom.Mul(x.Add(one))

	D := polynomial.CreateBaseDiffOperator("x")
	denomPrime, err := D.DerivPolyOverField(denom)
	if err != nil {
		t.Fatalf("DerivPolyOverField failed: %v", err)
	}

	B, err := tragerSupportPolynomial(denom, denomPrime)
	if err != nil {
		t.Fatalf("tragerSupportPolynomial failed: %v", err)
	}

	// B should have only simple roots: (x-1)(x+1) = x^2 - 1.
	expected := x.Mul(x).Sub(one)
	if B == nil || B.IsZero() || B.String() != expected.String() {
		t.Fatalf("expected B=%v, got %v", expected, B)
	}
}
