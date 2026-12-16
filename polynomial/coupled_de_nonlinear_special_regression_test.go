package polynomial

import "testing"

func TestCoupledDESystem_NonlinearDecoupledUsesScalarRDEs(t *testing.T) {
	fieldVar := "t"
	field := makeTestField(fieldVar, makeSimpleNonlinearDt(fieldVar))
	D := field.DerivOp

	f1 := NewPolyOverFieldZero()
	f2 := NewPolyOverFieldZero()

	expectedY1 := NewPolyOverFieldVar(fieldVar)                                    // t
	expectedY2 := NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(2), 1) // 2*t

	dy1, err := D.DerivPolyOverField(expectedY1)
	if err != nil {
		t.Fatalf("Deriv(expectedY1) failed: %v", err)
	}
	dy2, err := D.DerivPolyOverField(expectedY2)
	if err != nil {
		t.Fatalf("Deriv(expectedY2) failed: %v", err)
	}

	g1 := dy1
	g2 := dy2

	result, err := CoupledDESystem(f1, f2, g1, g2, field, fieldVar, 3)
	if err != nil {
		t.Fatalf("CoupledDESystem returned error: %v", err)
	}
	if !result.HasSolution {
		t.Fatalf("expected solution in decoupled nonlinear case")
	}

	gotDy1, err := D.DerivPolyOverField(result.Y1)
	if err != nil {
		t.Fatalf("Deriv(result.Y1) failed: %v", err)
	}
	gotDy2, err := D.DerivPolyOverField(result.Y2)
	if err != nil {
		t.Fatalf("Deriv(result.Y2) failed: %v", err)
	}

	res1 := gotDy1.Add(f1.Mul(result.Y1)).Sub(f2.Mul(result.Y2)).Sub(g1)
	res2 := gotDy2.Add(f2.Mul(result.Y1)).Add(f1.Mul(result.Y2)).Sub(g2)
	if !res1.IsZero() || !res2.IsZero() {
		t.Fatalf("returned pair does not satisfy system exactly; residuals: (%v, %v)", res1, res2)
	}
}

func TestCoupledDESystem_NonlinearDecoupledWithNonZeroF1(t *testing.T) {
	fieldVar := "t"
	field := makeTestField(fieldVar, makeSimpleNonlinearDt(fieldVar))
	D := field.DerivOp

	f1 := NewPolyOverFieldConst(rationalOne)
	f2 := NewPolyOverFieldZero()

	expectedY1 := NewPolyOverFieldConst(NewRationalFuncFromInt(2))
	expectedY2 := NewPolyOverFieldConst(NewRationalFuncFromInt(3))

	g1, err := D.DerivPolyOverField(expectedY1)
	if err != nil {
		t.Fatalf("Deriv(expectedY1) failed: %v", err)
	}
	g2, err := D.DerivPolyOverField(expectedY2)
	if err != nil {
		t.Fatalf("Deriv(expectedY2) failed: %v", err)
	}
	g1 = g1.Add(f1.Mul(expectedY1))
	g2 = g2.Add(f1.Mul(expectedY2))

	result, err := CoupledDESystem(f1, f2, g1, g2, field, fieldVar, 2)
	if err != nil {
		t.Fatalf("CoupledDESystem returned error: %v", err)
	}
	if !result.HasSolution {
		t.Fatalf("expected solution in decoupled nonlinear case with nonzero f1")
	}

	gotDy1, err := D.DerivPolyOverField(result.Y1)
	if err != nil {
		t.Fatalf("Deriv(result.Y1) failed: %v", err)
	}
	gotDy2, err := D.DerivPolyOverField(result.Y2)
	if err != nil {
		t.Fatalf("Deriv(result.Y2) failed: %v", err)
	}

	res1 := gotDy1.Add(f1.Mul(result.Y1)).Sub(f2.Mul(result.Y2)).Sub(g1)
	res2 := gotDy2.Add(f2.Mul(result.Y1)).Add(f1.Mul(result.Y2)).Sub(g2)
	if !res1.IsZero() || !res2.IsZero() {
		t.Fatalf("returned pair does not satisfy system exactly; residuals: (%v, %v)", res1, res2)
	}
}
