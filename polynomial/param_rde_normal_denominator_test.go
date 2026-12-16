package polynomial

import (
	"math/big"
	"testing"
)

func TestParamRdeNormalDenominator_BasicReduction(t *testing.T) {
	fieldVar := "t"
	D := CreatePrimitiveDiffOperator(fieldVar, rationalOne) // d/dt

	tVar := NewPolyVar(fieldVar)
	den := tVar.Add(polyOne) // t + 1

	f := NewRationalFunc(polyOne, den) // 1/(t+1)
	g := NewRationalFunc(polyOne, den) // 1/(t+1)
	w1 := NewRationalFunc(tVar, den)   // t/(t+1)
	res, err := ParamRdeNormalDenominator(f, g, []*RationalFunc{w1}, D, fieldVar)
	if err != nil {
		t.Fatalf("ParamRdeNormalDenominator failed: %v", err)
	}

	wantA := NewPolyOverFieldVar(fieldVar).Add(NewPolyOverFieldConst(rationalOne)) // t+1
	wantB := NewPolyOverFieldConst(rationalOne)                                    // 1
	wantG := NewPolyOverFieldConst(rationalOne)                                    // 1
	wantW1 := NewPolyOverFieldVar(fieldVar)                                        // t
	wantH := NewPolyOverFieldConst(rationalOne)                                    // 1

	if !res.A.Sub(wantA).IsZero() {
		t.Fatalf("unexpected A: got %v, want %v", res.A, wantA)
	}
	if !res.B.Sub(wantB).IsZero() {
		t.Fatalf("unexpected B: got %v, want %v", res.B, wantB)
	}
	if !res.G.Sub(wantG).IsZero() {
		t.Fatalf("unexpected G: got %v, want %v", res.G, wantG)
	}
	if len(res.W) != 1 {
		t.Fatalf("unexpected number of W terms: got %d, want 1", len(res.W))
	}
	if !res.W[0].Sub(wantW1).IsZero() {
		t.Fatalf("unexpected W1: got %v, want %v", res.W[0], wantW1)
	}
	if !res.H.Sub(wantH).IsZero() {
		t.Fatalf("unexpected H: got %v, want %v", res.H, wantH)
	}
}

func TestRischDEParametricRecursiveStep_NormalDenominatorFallback(t *testing.T) {
	// Build K = Q(x, u, a), where D(u)=u and a is algebraic.
	// Recursive step from top level (a) solves in subfield Q(x, u), so denominators in u
	// trigger the normal-denominator fallback path.
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddExpExtension(x, "u"); err != nil {
		t.Fatalf("failed to add exp extension: %v", err)
	}

	minPolyA := NewPolyOverFieldMonomial("a", rationalOne, 2).
		Add(NewPolyOverFieldConst(rationalOne)) // a^2 + 1 = 0
	if err := field.AddAlgebraicExtension(minPolyA, "a"); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	u := NewPolyVar("u")
	uPlusOne := u.Add(polyOne)

	// beta = 1/(u+1), rhs = 0.
	// This still forces the denominator fallback path (beta has denominator in u)
	// but keeps the transformed equation in an easy non-cancellation branch.
	beta := NewRationalFunc(polyOne, uPlusOne)
	rhs := rationalZero

	y, params, hasSol, err := RischDEParametricRecursiveStep(beta, rhs, nil, field.DerivOp, field)
	if err != nil {
		t.Fatalf("RischDEParametricRecursiveStep failed: %v", err)
	}
	if !hasSol {
		t.Fatalf("expected a solution from normal-denominator fallback")
	}
	if len(params) != 0 {
		t.Fatalf("expected no parameters, got %d", len(params))
	}

	residual := field.DerivOp.DerivRationalFunc(y).Add(beta.Mul(y)).Sub(rhs).Simplify()
	if !residual.IsZero() {
		t.Fatalf("solution does not satisfy equation, residual=%s", residual.String())
	}
}

func TestParamRdeNormalDenominator_RejectsNonExactScaling(t *testing.T) {
	fieldVar := "t"
	D := CreatePrimitiveDiffOperator(fieldVar, rationalOne) // d/dt

	tVar := NewPolyVar(fieldVar)
	f := NewRationalFunc(polyOne, tVar.Add(polyOne)) // 1/(t+1)
	// g has denominator t^2+1, which is not cancelled by d_n*h^2 in this setup.
	g := NewRationalFunc(polyOne, tVar.Mul(tVar).Add(polyOne))

	_, err := ParamRdeNormalDenominator(f, g, nil, D, fieldVar)
	if err == nil {
		t.Fatalf("expected non-exact scaling error")
	}
}

func TestParamRdeNormalDenominator_ConstantRHSLCM(t *testing.T) {
	fieldVar := "t"
	D := CreatePrimitiveDiffOperator(fieldVar, rationalOne) // d/dt

	f := NewRationalConst(big.NewRat(3, 1)) // denominator 1
	g := NewRationalConst(big.NewRat(5, 1))

	res, err := ParamRdeNormalDenominator(f, g, nil, D, fieldVar)
	if err != nil {
		t.Fatalf("ParamRdeNormalDenominator failed on constant case: %v", err)
	}
	if res.A == nil || res.B == nil || res.G == nil || res.H == nil {
		t.Fatalf("unexpected nil output components")
	}
	if !res.A.IsOne() || !res.H.IsOne() {
		t.Fatalf("expected A=H=1 for constant-denominator case, got A=%v H=%v", res.A, res.H)
	}
}
