package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestAlgebraicResultToPolynomial_PreservesBaseVariableDependentResiduePolynomial(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	sixXMinusSeven := x.Mul(polynomial.NewPolyConst(big.NewRat(6, 1))).Sub(polynomial.NewPolyConst(big.NewRat(7, 1)))
	twelveXMinusFifteen := x.Mul(polynomial.NewPolyConst(big.NewRat(12, 1))).Sub(polynomial.NewPolyConst(big.NewRat(15, 1)))

	coeffPoly := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalFunc(sixXMinusSeven, one), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(twelveXMinusFifteen.Neg(), one)))
	argPoly := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(1, 1)), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))

	converted, err := algebraicResultToPolynomial(&IntegrationResult{
		LogTerms: []LogTerm{{
			CoeffPoly:   coeffPoly,
			AlgArgument: argPoly,
		}},
		IsElementary: true,
	}, "x")
	if err != nil {
		t.Fatalf("algebraicResultToPolynomial returned error: %v", err)
	}
	if converted == nil || len(converted.LogParts) != 1 {
		t.Fatalf("expected one converted log part, got %#v", converted)
	}
	if converted.LogParts[0].CoeffPoly == nil {
		t.Fatalf("expected residue polynomial to be preserved")
	}
	if converted.LogParts[0].CoeffPoly.Degree() != 1 {
		t.Fatalf("expected unsimplified linear residue polynomial, got %v", converted.LogParts[0].CoeffPoly)
	}
}
