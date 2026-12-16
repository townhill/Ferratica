package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"math/big"
	"testing"
)

func testXRF() *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
}

func testY2MinusXExtension() *AlgebraicExtension {
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	return NewAlgebraicExtension(y2.Add(polynomial.NewPolyOverFieldConst(testXRF().Neg())), "x", "y")
}

func TestCurveModelContract_ValidSimpleField(t *testing.T) {
	ext := testY2MinusXExtension()
	contract, err := ValidateFunctionFieldModel(ext)
	if err != nil {
		t.Fatalf("ValidateFunctionFieldModel failed: %v", err)
	}
	if contract == nil {
		t.Fatal("expected non-nil contract")
	}
	if contract.Degree != 2 || !contract.IsMonic || contract.BaseVar != "x" || contract.ExtVar != "y" {
		t.Fatalf("unexpected contract: %+v", contract)
	}
}

func TestCurveModelContract_InvalidModelsTypedDeclines(t *testing.T) {
	if _, err := ValidateCurveModel(nil); !IsCurveModelDecline(err, CurveModelInvalid) {
		t.Fatalf("expected invalid-model decline for nil extension, got %v", err)
	}

	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(2, 1)), 2)
	nonMonic := NewAlgebraicExtension(y2.Add(polynomial.NewPolyOverFieldConst(testXRF().Neg())), "x", "y")
	if _, err := ValidateCurveModel(nonMonic); !IsCurveModelDecline(err, CurveModelInvalid) {
		t.Fatalf("expected invalid-model decline for non-monic model, got %v", err)
	}

	wrongVar := NewAlgebraicExtension(polynomial.NewPolyOverFieldVar("z"), "x", "y")
	if _, err := ValidateCurveModel(wrongVar); !IsCurveModelDecline(err, CurveModelInvalid) {
		t.Fatalf("expected invalid-model decline for variable mismatch, got %v", err)
	}
}

func TestCurveModelContract_RepeatedFactorDeclinesBeforeFieldAlgorithms(t *testing.T) {
	// (y-x)^2 = y^2 - 2xy + x^2 is not a reduced function field model.
	x := testXRF()
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minus2x := x.Mul(polynomial.NewRationalConst(big.NewRat(-2, 1)))
	linear := polynomial.NewPolyOverFieldMonomial("y", minus2x, 1)
	x2 := x.Mul(x)
	T := y2.Add(linear).Add(polynomial.NewPolyOverFieldConst(x2))
	ext := NewAlgebraicExtension(T, "x", "y")

	_, err := ValidateFunctionFieldModel(ext)
	if !IsCurveModelDecline(err, CurveModelSingularRequiresNormalization) {
		t.Fatalf("expected singular/repeated-factor decline, got %v", err)
	}
}

func TestCurveModelContract_ReducibleModelDeclinesForSingleFieldEntryPoints(t *testing.T) {
	// y^2 - x^2 = (y-x)(y+x), so single-field algorithms must not consume it.
	x := testXRF()
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	x2 := x.Mul(x)
	T := y2.Add(polynomial.NewPolyOverFieldConst(x2.Neg()))
	ext := NewAlgebraicExtension(T, "x", "y")

	_, err := ValidateFunctionFieldModel(ext)
	if !IsCurveModelDecline(err, CurveModelReducibleFunctionAlgebraRequired) {
		t.Fatalf("expected reducible-function-algebra decline, got %v", err)
	}

	_, err = ComputeIntegralBasis(ext)
	if !IsCurveModelDecline(err, CurveModelReducibleFunctionAlgebraRequired) {
		t.Fatalf("expected ComputeIntegralBasis typed decline, got %v", err)
	}
}

func TestCurveModelContract_EntrypointsRejectMissingOrMismatchedBasis(t *testing.T) {
	ext := testY2MinusXExtension()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)

	if _, _, err := HermiteReduce(f, nil, nil); !IsCurveModelDecline(err, CurveModelInvalid) {
		t.Fatalf("expected HermiteReduce missing-basis decline, got %v", err)
	}
	if _, err := IntegrateLogPart(f, nil, nil, nil, nil); !IsCurveModelDecline(err, CurveModelInvalid) {
		t.Fatalf("expected IntegrateLogPart missing-basis decline, got %v", err)
	}

	other := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldConst(testXRF().Neg())),
		"x",
		"z",
	)
	basis := &IntegralBasis{
		Extension: other,
		Degree:    2,
		Elements: []*AlgebraicFunction{
			NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), other),
			NewAlgebraicFunction(polynomial.NewPolyOverFieldVar("z"), other),
		},
	}
	_, _, err := HermiteReduce(f, basis, nil)
	if !IsCurveModelDecline(err, CurveModelInvalid) {
		t.Fatalf("expected mismatched-basis decline, got %v", err)
	}
	var modelErr *CurveModelError
	if !errors.As(err, &modelErr) || modelErr.Reason != CurveModelInvalid {
		t.Fatalf("expected CurveModelError invalid reason, got %T %v", err, err)
	}
}
