package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestRound7_IntegrateRationalFuncInBaseField_RejectsLogOnlyIntegral(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
		},
	}

	f := NewRationalFunc(polyOne, NewPolyVar("x")) // 1/x
	anti, err := integrateRationalFuncInBaseField(f, D, "x")
	if err == nil {
		t.Fatalf("expected error for non-rational antiderivative, got %v", anti)
	}
	if !strings.Contains(err.Error(), "non-rational antiderivative") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestRound7_LimitedIntegratePrimitiveLeadingCoeffByRDE_DoesNotShortCircuitAlgebraic(t *testing.T) {
	field := NewDifferentialField("x")
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne))) // y^2 - x = 0
	field.Extensions = append(field.Extensions, &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
		Deriv:       rationalZero,
	})
	field.DerivOp.VarDeriv["y"] = rationalZero

	Dt := NewRationalFunc(polyOne, NewPolyVar("x")) // 1/x
	a := Dt

	b, c, ok, err := limitedIntegratePrimitiveLeadingCoeffByRDE(a, Dt, field.DerivOp, field)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !ok {
		t.Fatalf("expected solution for a=Dt with c=1")
	}
	if b == nil || c == nil {
		t.Fatalf("expected non-nil (b,c), got b=%v c=%v", b, c)
	}

	// Verify a = D(b) + c*Dt
	residual := field.DerivOp.DerivRationalFunc(b).Add(c.Mul(Dt)).Sub(a).Simplify()
	if !IsZeroInField(residual, field) {
		t.Fatalf("solution does not verify: residual=%v, b=%v, c=%v", residual, b, c)
	}
}

func TestRound7_FindBaseVar_NoUnitDerivativeReturnsEmpty(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalConst(big.NewRat(2, 1)),
		},
	}

	if v := findBaseVar(D); v != "" {
		t.Fatalf("expected empty base variable when no D(v)=1 exists, got %q", v)
	}
}

func TestRound7_FindBaseVar_NilOperatorEmpty(t *testing.T) {
	if v := findBaseVar(nil); v != "" {
		t.Fatalf("expected empty base var for nil operator, got %q", v)
	}
}

func TestRound7_IntegrateInBaseField_NoUnitDerivativeNoSolution(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalConst(big.NewRat(2, 1)),
		},
	}
	_, ok, err := integrateInBaseField(NewRationalConst(big.NewRat(3, 1)), D)
	if err != nil || ok {
		t.Fatalf("expected clean no-solution without D(v)=1 base variable, got ok=%v err=%v", ok, err)
	}
}
