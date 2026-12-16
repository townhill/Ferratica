package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIntegrateLogPart_CubicYOverXMinus1_ProducesZDependentArg(t *testing.T) {
	ext := simpleCubicExtension()
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed: %v", err)
	}

	// f = y/(x-1)
	x := polynomial.NewPolyVar(ext.BaseVar)
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xMinus1 := x.Sub(one)
	coeff := polynomial.NewRationalFunc(one, xMinus1)
	fRep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	terms, err := IntegrateLogPart(f, basis, D, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart error: %v", err)
	}

	found := false
	for _, lt := range terms {
		if lt.CoeffPoly != nil && lt.CoeffPoly.Degree() == 2 && lt.CoeffPoly.Var == "z" {
			if lt.AlgArgument == nil {
				t.Fatalf("algebraic term missing AlgArgument")
			}
			if lt.AlgArgument.Var != ext.ExtVar || lt.AlgArgument.Degree() != 1 {
				t.Fatalf("unexpected AlgArgument: %v", lt.AlgArgument)
			}
			if !polyOverFieldDependsOnVarName(lt.AlgArgument, "z") {
				t.Fatalf("expected AlgArgument to depend on z, got %v", lt.AlgArgument)
			}
			found = true
		}
	}
	if !found {
		t.Fatalf("expected an algebraic residue term with CoeffPoly degree 2")
	}
}
