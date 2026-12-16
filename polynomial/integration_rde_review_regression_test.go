package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestIntegrateInSubfieldPreservesLowerVariableTerms(t *testing.T) {
	field := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddLogExtension(xRF, "t"); err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	res, err := integrateInSubfield(NewPolyOverFieldVar("x"), NewPolyOverFieldConst(rationalOne), field, NoOpTracer{})
	if err != nil {
		t.Fatalf("integrateInSubfield returned error: %v", err)
	}
	if res == nil || res.RationalPartNum == nil {
		t.Fatalf("integrateInSubfield returned nil/empty result: %#v", res)
	}

	anti, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
	if err != nil {
		t.Fatalf("failed to convert antiderivative: %v", err)
	}
	subField := cloneFieldWithoutTopExtension(field)
	if subField == nil || subField.DerivOp == nil {
		t.Fatalf("failed to build subfield")
	}
	if residual := subField.DerivOp.DerivRationalFunc(anti).Sub(xRF).Simplify(); !residual.IsZero() {
		t.Fatalf("subfield integration dropped lower variable terms, residual=%s, antiderivative=%s", residual, anti)
	}
}

func TestSolveScalarODESecondOrderReductionIntegratesDerivativeSolution(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}
	ode := &scalarODE{
		Coeffs: []*RationalFunc{rationalZero, rationalZero},
		RHS:    rationalOne,
		Order:  2,
	}

	y, ok := solveScalarODE(ode, D, baseVar)
	if !ok || y == nil {
		t.Fatalf("expected y''=1 to have a rational particular solution")
	}
	if residual := scalarODEResidual(ode, y, D); residual == nil || !residual.IsZero() {
		t.Fatalf("returned solution does not satisfy y''=1: y=%s residual=%v", y, residual)
	}

	expected := NewRationalFunc(NewPolyMVTerm(baseVar, 2), polyOne).Mul(NewRationalConst(big.NewRat(1, 2))).Simplify()
	if diff := y.Sub(expected).Simplify(); !diff.IsZero() {
		t.Fatalf("expected y=x^2/2, got %s (diff=%s)", y, diff)
	}
}

func TestReviewFindingPublicAPIGuards(t *testing.T) {
	_, err := Integrate(NewPolyOverFieldConst(rationalOne), NewPolyOverFieldConst(rationalOne), &DifferentialField{BaseVar: "x"})
	if err == nil || !strings.Contains(err.Error(), "DerivOp") {
		t.Fatalf("expected Integrate to reject nil derivation operator, got %v", err)
	}

	field := NewDifferentialField("x")
	D := field.DerivOp
	_, err = RischDEAlgebraic(
		NewPolyOverFieldZero(),
		NewPolyOverFieldConst(rationalOne),
		nil,
		"y",
		D,
		field,
	)
	if err == nil || !strings.Contains(err.Error(), "minimal polynomial") {
		t.Fatalf("expected RischDEAlgebraic to reject nil minimal polynomial, got %v", err)
	}
}

func TestSolveCoupledRDESystemRejectsMalformedDimensions(t *testing.T) {
	field := NewDifferentialField("x")
	_, err := solveCoupledRDESystem(
		[][]*RationalFunc{{rationalZero, rationalZero}},
		[]*RationalFunc{rationalZero},
		field.DerivOp,
		"x",
		field,
	)
	if err == nil || !strings.Contains(err.Error(), "row 0 length") {
		t.Fatalf("expected row-shape error, got %v", err)
	}

	_, err = solveCoupledRDESystem(
		[][]*RationalFunc{{rationalZero}},
		nil,
		field.DerivOp,
		"x",
		field,
	)
	if err == nil || !strings.Contains(err.Error(), "G length") {
		t.Fatalf("expected RHS-shape error, got %v", err)
	}
}

func TestCollectCoefficientDenominatorsToleratesNilDenominator(t *testing.T) {
	p := &PolyOverField{
		Const: &RationalFunc{Num: polyOne, Den: nil},
	}
	if denoms := collectCoefficientDenominators(p); len(denoms) != 0 {
		t.Fatalf("expected nil coefficient denominator to be ignored, got %v", denoms)
	}
}
