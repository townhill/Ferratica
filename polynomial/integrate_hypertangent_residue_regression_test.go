package polynomial

import (
	"math/big"
	"testing"
)

func TestMarkNonElementaryForHypertangentResidues_DoesNotDowngradeElementaryResult(t *testing.T) {
	field := NewDifferentialField("x")
	field.DerivOp.VarDeriv["t"] = CreateHypertangentDiffOperator("t", rationalOne).VarDeriv["t"]
	field.Extensions = append(field.Extensions,
		&Extension{
			Var:   "t",
			Type:  ExtensionTan,
			Deriv: field.DerivOp.VarDeriv["t"],
		},
		&Extension{
			Var:   "y",
			Type:  ExtensionAlgebraic,
			Deriv: rationalZero,
		},
	)
	field.DerivOp.VarDeriv["y"] = rationalZero

	// CoeffPoly deliberately depends on t and does not match any hard-coded
	// sqrt(tan)/sqrt(cot) formatting pattern.
	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 1).Add(
		NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t"), polyOne)),
	)
	argPoly := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(3, 1)), 1).Add(
		NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))),
	)

	result := &IntegrationResult{
		IsElementary: true,
		LogParts: []LogPart{
			{
				CoeffPoly: coeffPoly,
				ArgPoly:   argPoly,
			},
		},
	}

	markNonElementaryForHypertangentResidues(result, field, "y")
	if !result.IsElementary {
		t.Fatalf("expected verified elementary result to remain elementary")
	}
}
