package polynomial

import "testing"

func verifyConstantFieldEquation(t *testing.T, beta, h, rhsG *RationalFunc, rhsW, params []*RationalFunc) {
	t.Helper()

	lhs := rationalZero
	if beta != nil && h != nil {
		lhs = beta.Mul(h)
	}

	rhs := rhsG
	if rhs == nil {
		rhs = rationalZero
	}
	for i := range rhsW {
		if i < len(params) && params[i] != nil && rhsW[i] != nil {
			rhs = rhs.Add(params[i].Mul(rhsW[i]))
		}
	}

	if !lhs.Sub(rhs).Simplify().IsZero() {
		t.Fatalf("constant-field RDE equation mismatch: lhs=%v rhs=%v", lhs, rhs)
	}
}

func TestSolveConstantFieldRDE_BetaNonZero_Parametric(t *testing.T) {
	beta := NewRationalFuncFromInt(2)
	rhsG := NewRationalFuncFromInt(1)
	rhsW := []*RationalFunc{
		NewRationalFuncFromInt(3),
		NewRationalFuncFromInt(5),
	}

	h, params, ok, err := solveConstantFieldRDE(beta, rhsG, rhsW, nil)
	if err != nil {
		t.Fatalf("solveConstantFieldRDE returned error: %v", err)
	}
	if !ok {
		t.Fatalf("expected solution, got none")
	}
	if len(params) != len(rhsW) {
		t.Fatalf("expected %d parameters, got %d", len(rhsW), len(params))
	}

	verifyConstantFieldEquation(t, beta, h, rhsG, rhsW, params)
}

func TestSolveConstantFieldRDE_BetaZero_ParametricCombination(t *testing.T) {
	beta := rationalZero
	rhsG := NewRationalFuncFromInt(1)
	rhsW := []*RationalFunc{
		NewRationalFuncFromInt(2),
		NewRationalFuncFromInt(3),
	}

	h, params, ok, err := solveConstantFieldRDE(beta, rhsG, rhsW, nil)
	if err != nil {
		t.Fatalf("solveConstantFieldRDE returned error: %v", err)
	}
	if !ok {
		t.Fatalf("expected solution, got none")
	}
	if h == nil || !h.IsZero() {
		t.Fatalf("expected h=0 when beta=0, got %v", h)
	}
	if len(params) != len(rhsW) {
		t.Fatalf("expected %d parameters, got %d", len(rhsW), len(params))
	}

	verifyConstantFieldEquation(t, beta, h, rhsG, rhsW, params)
}

func TestSolveConstantFieldRDE_BetaZero_NoParametersNoSolution(t *testing.T) {
	beta := rationalZero
	rhsG := NewRationalFuncFromInt(1)

	_, _, ok, err := solveConstantFieldRDE(beta, rhsG, nil, nil)
	if err != nil {
		t.Fatalf("solveConstantFieldRDE returned error: %v", err)
	}
	if ok {
		t.Fatalf("expected no solution when beta=0 and no parameters for nonzero rhs")
	}
}
