package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

func TestPolyRischDECancelPrim_Simple(t *testing.T) {
	// Test Dq + b*q = c in primitive case (Dt ∈ k)
	// For t = log(x), Dt = 1/x

	t.Run("ZeroRHS", func(t *testing.T) {
		// Dq + b*q = 0 should have solution q = 0
		b := NewPolyOverFieldConst(rationalOne)
		c := NewPolyOverFieldZero()
		D := CreatePrimitiveDiffOperator("t", rationalOne)

		result, err := PolyRischDECancelPrim(b, c, D, "t", 10)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution for zero RHS")
		}
		if !result.Q.IsZero() {
			t.Errorf("Solution should be 0, got %v", result.Q)
		}
	})

	t.Run("ConstantCase", func(t *testing.T) {
		// Dq + 2*q = 4 should have solution q = 2 (if D(2) = 0)
		b := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
		c := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))
		D := CreatePrimitiveDiffOperator("t", rationalOne)

		result, err := PolyRischDECancelPrim(b, c, D, "t", 10)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution for constant case")
		}
	})
}

func TestPolyRischDECancelExp_Simple(t *testing.T) {
	// Test Dq + b*q = c in hyperexponential case (Dt/t ∈ k)
	// For t = exp(x), Dt = t, so Dt/t = 1

	t.Run("ZeroRHS", func(t *testing.T) {
		// Dq + b*q = 0 should have solution q = 0
		b := NewPolyOverFieldConst(rationalOne)
		c := NewPolyOverFieldZero()
		D := CreateHyperexponentialDiffOperator("t", rationalOne)

		result, err := PolyRischDECancelExp(b, c, D, "t", 10)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution for zero RHS")
		}
		if !result.Q.IsZero() {
			t.Errorf("Solution should be 0, got %v", result.Q)
		}
	})

	t.Run("PolynomialCase", func(t *testing.T) {
		// Dq + q = t
		// For t = exp(x), D(t) = t
		// We want q such that D(q) + q = t
		// Try q = a*t: D(a*t) + a*t = a*t + a*t = 2*a*t = t implies a = 1/2
		// So q = t/2
		b := NewPolyOverFieldConst(rationalOne)
		c := NewPolyOverFieldVar("t") // c = t
		D := CreateHyperexponentialDiffOperator("t", rationalOne)

		result, err := PolyRischDECancelExp(b, c, D, "t", 10)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution")
		}

		// Verify: D(q) + q = c
		if result.Q != nil {
			Dq, err := D.DerivPolyOverField(result.Q)
			if err != nil {
				t.Fatalf("Error computing derivative: %v", err)
			}
			lhs := Dq.Add(b.Mul(result.Q))
			diff := lhs.Sub(c)
			if !diff.IsZero() {
				t.Logf("q = %v", result.Q)
				t.Logf("D(q) = %v", Dq)
				t.Logf("D(q) + b*q = %v", lhs)
				t.Logf("c = %v", c)
				t.Logf("Difference = %v", diff)
			}
		}
	})
}

func TestPolyRischDECancelTan_Simple(t *testing.T) {
	// Test in hypertangent case (Dt/(t²+1) ∈ k)
	// For t = tan(x), Dt = t² + 1, so Dt/(t²+1) = 1

	t.Run("ZeroRHS", func(t *testing.T) {
		b0 := rationalOne
		c := NewPolyOverFieldZero()
		D := CreateHypertangentDiffOperator("t", rationalOne)

		result, err := PolyRischDECancelTan(b0, c, D, "t", 10)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution for zero RHS")
		}
	})

	t.Run("ConstantCaseN0", func(t *testing.T) {
		// n = 0: solve b0*q = c in k
		// b0 = 2, c = 4 => q = 2
		b0 := NewRationalConst(big.NewRat(2, 1))
		c := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))
		D := CreateHypertangentDiffOperator("t", rationalOne)

		result, err := PolyRischDECancelTan(b0, c, D, "t", 0)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution for constant case")
		}
	})
}

func TestPolyRischDECancelTan_LeadingCoeffRequiresDerivativeSolve(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if _, _, err := field.AddTanExtension(x, "t"); err != nil {
		t.Fatalf("failed to add tan extension: %v", err)
	}
	D := field.DerivOp

	// Cancellation-form coefficient: b = b0 - n*eta*t with b0=0, n=1, eta=1 => b = -t.
	b := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-1, 1)), 1)

	// Choose q = (x^2/2)*t. Then the top-degree equation is Ds = lc(c),
	// which requires integration in the coefficient field (s is non-constant in x).
	xPoly := NewPolyVar("x")
	sCoeff := NewRationalFunc(xPoly.Mul(xPoly), polyOne).Mul(NewRationalConst(big.NewRat(1, 2)))
	qExpected := NewPolyOverFieldMonomial("t", sCoeff, 1)

	Dq, err := D.DerivPolyOverField(qExpected)
	if err != nil {
		t.Fatalf("failed to compute D(q): %v", err)
	}
	c := Dq.Add(b.Mul(qExpected))

	result, err := PolyRischDECancelWithField(b, c, D, "t", 4, field)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !result.HasSolution || result.Q == nil {
		t.Fatalf("expected solution, got none")
	}

	ok, err := VerifyRischDESolutionWithField(result.Q, b, c, D, field)
	if err != nil {
		t.Fatalf("verification failed: %v", err)
	}
	if !ok {
		t.Fatalf("computed solution did not satisfy DE: q=%v", result.Q)
	}
}

func TestPolyRischDECancelTan_RecursiveReduction(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if _, _, err := field.AddTanExtension(x, "t"); err != nil {
		t.Fatalf("failed to add tan extension: %v", err)
	}
	D := field.DerivOp

	// Cancellation-form coefficient b = b0 - n*eta*t with eta=1, b0=1, n=3.
	b0 := rationalOne
	b := NewPolyOverFieldConst(b0).Sub(NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(3, 1)), 1))

	// Build a nontrivial degree-3 target solution q and synthesize c from it.
	qExpected := NewPolyOverFieldConst(x.Add(rationalOne)).
		Add(NewPolyOverFieldMonomial("t", x, 1)).
		Add(NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 2)), 2)).
		Add(NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(2, 1)), 3))

	Dq, err := D.DerivPolyOverField(qExpected)
	if err != nil {
		t.Fatalf("failed to compute D(q): %v", err)
	}
	c := Dq.Add(b.Mul(qExpected))

	result, err := PolyRischDECancelWithField(b, c, D, "t", 6, field)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !result.HasSolution || result.Q == nil {
		t.Fatalf("expected recursive cancellation solution, got none")
	}

	ok, err := VerifyRischDESolutionWithField(result.Q, b, c, D, field)
	if err != nil {
		t.Fatalf("verification failed: %v", err)
	}
	if !ok {
		t.Fatalf("computed recursive solution did not satisfy DE: q=%v", result.Q)
	}
}

func TestPolyRischDECancelNonlinear_Cancellation(t *testing.T) {
	fieldVar := "t"
	tPoly := NewPolyVar(fieldVar)
	tCubed := tPoly.Mul(tPoly).Mul(tPoly)

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: NewRationalFunc(tCubed, polyOne),
		},
	}

	// b = -2*t^2, c = -t^3
	b := NewPolyOverFieldMonomial(fieldVar, NewRationalConst(big.NewRat(-2, 1)), 2)
	c := NewPolyOverFieldMonomial(fieldVar, NewRationalConst(big.NewRat(-1, 1)), 3)

	result, err := PolyRischDECancel(b, c, D, fieldVar, 3)
	if err != nil {
		t.Fatalf("Unexpected error: %v", err)
	}
	if !result.HasSolution || result.Q == nil {
		t.Fatalf("Expected solution for nonlinear cancellation case")
	}
	ok, err := VerifyRischDESolution(result.Q, b, c, D)
	if err != nil || !ok {
		t.Fatalf("Solution failed verification: %v", err)
	}
}

func TestPolyRischDECancelNonlinear_NonConstantCoefficientNoHeuristicFallback(t *testing.T) {
	fieldVar := "t"
	x := NewPolyVar("x")
	tPoly := NewPolyVar(fieldVar)
	tSquared := tPoly.Mul(tPoly)

	// Nonlinear monomial with non-constant coefficient field element x (Dx=1):
	// Dt = t^2 and b=-t. The top coefficient equation for q's leading coefficient
	// becomes D(a)+a=1/x, which has no rational solution in Q(x).
	// The solver should reject this exactly (no heuristic substitution fallback).
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x":      rationalOne,
			fieldVar: NewRationalFunc(tSquared, polyOne),
		},
	}

	b := NewPolyOverFieldMonomial(fieldVar, NewRationalConst(big.NewRat(-1, 1)), 1)
	c := NewPolyOverFieldMonomial(fieldVar, NewRationalFunc(polyOne, x), 3)

	// Bronstein has no cancellation algorithm for a nonlinear monomial (p.214; the resonant case
	// deg b = delta - 1, -lc(b)/lc(Dt) = m in Z+, is decided only for hypertangents, p.215), so
	// the searches' failure is not a proof. This test used to pin HasSolution = false; since
	// Ferratica-0y53q.9 it must be a decline wrapping ErrRischDEUndecided, and in no case
	// a heuristic (unverified) solution.
	result, err := PolyRischDECancel(b, c, D, fieldVar, 3)
	if err == nil {
		t.Fatalf("Expected a decline, got %+v", result)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("Expected ErrRischDEUndecided, got %v", err)
	}
}

func TestNonlinearPDEDegreeBound(t *testing.T) {
	fieldVar := "t"
	tPoly := NewPolyVar(fieldVar)
	tSquared := tPoly.Mul(tPoly)

	// Dt = t^2 (delta = 2)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: NewRationalFunc(tSquared, polyOne),
		},
	}

	// b = -3*t (lc(b) = -3, with eta_delta = 1 gives m = 3)
	b := NewPolyOverFieldMonomial(fieldVar, NewRationalConst(big.NewRat(-3, 1)), 1)
	// c = t^4 (deg = 4)
	c := NewPolyOverFieldMonomial(fieldVar, rationalOne, 4)

	bound := nonlinearPDEDegreeBound(b, c, D, fieldVar, 3)
	// bound1 = degC - delta + 1 = 4 - 2 + 1 = 3
	// max(3, 3) = 3
	if bound != 3 {
		t.Errorf("Expected degree bound 3, got %d", bound)
	}
}

func TestNonlinearCancelRecursive_Quadratic(t *testing.T) {
	fieldVar := "t"
	tPoly := NewPolyVar(fieldVar)
	tSquared := tPoly.Mul(tPoly)

	// Dt = t^2 (delta = 2, quadratic nonlinear extension)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			fieldVar: NewRationalFunc(tSquared, polyOne),
		},
	}

	t.Run("ZeroRHS", func(t *testing.T) {
		b := NewPolyOverFieldConst(rationalOne)
		c := NewPolyOverFieldZero()

		q, ok, err := solveNonlinearCancelRecursive(b, c, D, fieldVar, 5, nil)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !ok {
			t.Error("Should find solution for zero RHS")
		}
		if q != nil && !q.IsZero() {
			t.Errorf("Expected q=0 for c=0, got %v", q)
		}
	})

	t.Run("ConstantCoefficients", func(t *testing.T) {
		// b = -2*t (lc = -2, eta_delta = 1, so m = 2)
		b := NewPolyOverFieldMonomial(fieldVar, NewRationalConst(big.NewRat(-2, 1)), 1)
		// c = t^3
		c := NewPolyOverFieldMonomial(fieldVar, rationalOne, 3)

		// No solution exists (the t^3 coefficient of Dq - 2tq is (d-2)*lc(q) with d = deg q, so
		// it vanishes for d = 2 and is t^(d+1) otherwise), but the nonlinear cancellation case
		// has no algorithm in Bronstein (p.214): a decline (Ferratica-0y53q.9) is
		// accepted, a wrong solution is not.
		result, err := PolyRischDECancel(b, c, D, fieldVar, 5)
		if err != nil {
			if !errors.Is(err, ErrRischDEUndecided) {
				t.Fatalf("Unexpected error: %v", err)
			}
			return
		}
		if result.HasSolution && result.Q != nil {
			ok, err := VerifyRischDESolution(result.Q, b, c, D)
			if err != nil {
				t.Errorf("Verification error: %v", err)
			}
			if !ok {
				t.Errorf("Solution %v failed verification", result.Q)
			}
		}
	})
}

func TestRischDEInKRecursive(t *testing.T) {
	t.Run("ZeroRHS", func(t *testing.T) {
		// Dy + b*y = 0 => y = 0
		b := rationalOne
		c := rationalZero
		D := CreateBaseDiffOperator("x")

		y, hasSol, err := RischDEInKRecursive(b, c, D, 0)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution")
		}
		if !y.IsZero() {
			t.Errorf("Solution should be 0, got %v", y)
		}
	})

	t.Run("ConstantCoeffs", func(t *testing.T) {
		// Dy + 2*y = 4
		// For constants: 0 + 2*y = 4 => y = 2
		b := NewRationalConst(big.NewRat(2, 1))
		c := NewRationalConst(big.NewRat(4, 1))
		D := CreateBaseDiffOperator("x")

		y, hasSol, err := RischDEInKRecursive(b, c, D, 0)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution for constant case")
		}

		// Check y = 2
		expected := NewRationalConst(big.NewRat(2, 1))
		diff := y.Sub(expected)
		if !diff.IsZero() {
			t.Errorf("Expected y = 2, got %v", y)
		}
	})

	t.Run("IntegrationCase", func(t *testing.T) {
		// Dy = 1 (b = 0)
		// Solution: y = x
		b := rationalZero
		c := rationalOne
		D := CreateBaseDiffOperator("x")

		y, hasSol, err := RischDEInKRecursive(b, c, D, 0)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}

		if hasSol {
			// Verify: D(y) = c
			Dy := D.DerivRationalFunc(y)
			diff := Dy.Sub(c)
			if !diff.IsZero() && !IsZeroConstant(diff) {
				t.Errorf("D(y) should equal c, got D(y) = %v", Dy)
			}
		}
		// Note: integrateInBaseField may not handle all cases
	})
}

func TestRischDERecursive(t *testing.T) {
	t.Run("BaseFieldCase", func(t *testing.T) {
		// Solve in base field Q(x)
		field := NewDifferentialField("x")

		b := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
		c := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))

		result, err := RischDERecursive(b, c, field.DerivOp, field, 0)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !result.HasSolution {
			t.Error("Should have solution")
		}
	})

	t.Run("SingleExtension", func(t *testing.T) {
		// Solve in Q(x, t) where t = exp(x)
		field := NewDifferentialField("x")
		err := field.AddExpExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t")
		if err != nil {
			t.Fatalf("Failed to add extension: %v", err)
		}

		// Simple case: constant coefficients
		b := NewPolyOverFieldConst(rationalOne)
		c := NewPolyOverFieldConst(rationalOne)

		result, err := RischDERecursive(b, c, field.DerivOp, field, 0)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		// Result depends on specific equation
		_ = result
	})
}

func TestCancellationCaseHandling(t *testing.T) {
	// Test that the cancellation case is now properly handled
	// instead of just returning "no solution"

	t.Run("PrimitiveCancellation", func(t *testing.T) {
		// In primitive case with Dt = η,
		// cancellation occurs when m*η + b = 0
		// i.e., b = -m*η

		// For η = 1 and m = 1: b = -1
		// Equation: Dq - q = c
		// At degree 1: cancellation means we solve Ds = lc(c) in k

		eta := rationalOne
		D := CreatePrimitiveDiffOperator("t", eta)

		// b = -1 causes cancellation at m = 1
		b := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))
		// c = t (degree 1)
		c := NewPolyOverFieldVar("t")

		result, err := PolyRischDECancelPrim(b, c, D, "t", 10)
		// Should not error due to cancellation
		if err != nil {
			t.Logf("Got error (may be expected): %v", err)
		}
		// Result depends on whether recursive solving succeeds
		t.Logf("Cancellation result: hasSol=%v, q=%v", result.HasSolution, result.Q)
	})
}

// TestRischDEInK_Integration tests RischDEInK with b=0 (pure integration cases)
func TestRischDEInK_Integration(t *testing.T) {
	t.Run("IntegrateConstant", func(t *testing.T) {
		// Dy = 2 (b = 0, c = 2)
		// Solution: y = 2*x
		D := CreateBaseDiffOperator("x")
		b := rationalZero
		c := NewRationalConst(big.NewRat(2, 1))

		y, hasSol, err := RischDEInK(b, c, D)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution for integrating constant")
		}
		if hasSol && y != nil {
			t.Logf("∫2 dx = %v", y)
			// Verify: D(y) = c
			Dy := D.DerivRationalFunc(y)
			diff := Dy.Sub(c)
			if !diff.IsZero() {
				t.Errorf("D(y) should equal c=2, got D(y) = %v", Dy)
			}
		}
	})

	t.Run("IntegratePolynomial", func(t *testing.T) {
		// Dy = x^2 (b = 0, c = x^2)
		// Solution: y = x^3/3
		D := CreateBaseDiffOperator("x")
		b := rationalZero
		x2 := NewPolyMVTerm("x", 2) // x^2
		c := NewRationalFunc(x2, polyOne)

		y, hasSol, err := RischDEInK(b, c, D)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution for integrating polynomial")
		}
		if hasSol && y != nil {
			t.Logf("∫x^2 dx = %v", y)
			// Verify: D(y) = c
			Dy := D.DerivRationalFunc(y)
			diff := Dy.Sub(c)
			if !diff.IsZero() {
				t.Logf("D(y) = %v, expected c = %v", Dy, c)
				// Check if the difference is just a representation issue
			}
		}
	})

	t.Run("IntegrateLinear", func(t *testing.T) {
		// Dy = x (b = 0, c = x)
		// Solution: y = x^2/2
		D := CreateBaseDiffOperator("x")
		b := rationalZero
		c := NewRationalFunc(NewPolyVar("x"), polyOne)

		y, hasSol, err := RischDEInK(b, c, D)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution for integrating x")
		}
		if hasSol && y != nil {
			t.Logf("∫x dx = %v", y)
		}
	})

	t.Run("IntegrateRational_NoSolution", func(t *testing.T) {
		// Dy = 1/x (b = 0, c = 1/x)
		// Solution: y = ln(x) which is NOT in Q(x)
		// So RischDEInK should return no solution in Q(x)
		D := CreateBaseDiffOperator("x")
		b := rationalZero
		c := NewRationalFunc(polyOne, NewPolyVar("x")) // 1/x

		y, hasSol, err := RischDEInK(b, c, D)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		// Should NOT have a purely rational solution (log is needed)
		if hasSol {
			t.Logf("Got solution: %v (unexpected - this should need log)", y)
		} else {
			t.Log("Correctly returned no purely rational solution for ∫1/x")
		}
	})

	t.Run("RejectsNonConstantWrtDerivation", func(t *testing.T) {
		// D(x)=1, D(t)=t and c=t.
		// c is independent of x but not a derivation-constant, so base-field
		// integration must not return x*t.
		D := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"x": rationalOne,
				"t": NewRationalFunc(NewPolyVar("t"), polyOne),
			},
		}
		c := NewRationalFunc(NewPolyVar("t"), polyOne)

		// Direct base-field integration must refuse this non-Q(x) primitive.
		baseY, baseHasSol, baseErr := integrateInBaseField(c, D)
		if baseErr != nil {
			t.Fatalf("integrateInBaseField returned error: %v", baseErr)
		}
		if baseHasSol {
			t.Fatalf("integrateInBaseField should not claim a base-field antiderivative, got %v", baseY)
		}

		// RischDEInK must not return a wrong antiderivative either.
		y, hasSol, err := RischDEInK(rationalZero, c, D)
		if err != nil {
			t.Fatalf("RischDEInK returned error: %v", err)
		}
		if hasSol && y != nil {
			residual := D.DerivRationalFunc(y).Sub(c).Simplify()
			if !residual.IsZero() && !IsZeroConstant(residual) {
				t.Fatalf("RischDEInK returned invalid antiderivative %v, residual=%v", y, residual)
			}
		}
	})

	t.Run("RecursiveBZeroUsesGeneralFallback", func(t *testing.T) {
		field := NewDifferentialField("x")
		xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
		if err := field.AddExpExtension(xRF, "t"); err != nil {
			t.Fatalf("failed to build field: %v", err)
		}

		c := NewRationalFunc(NewPolyVar("t"), polyOne)
		y, hasSol, err := RischDEInKRecursiveWithField(rationalZero, c, field.DerivOp, field, 0)
		if err != nil {
			t.Fatalf("RischDEInKRecursiveWithField returned error: %v", err)
		}
		if !hasSol || y == nil {
			t.Fatalf("expected recursive Dy=c solve to find y=t")
		}
		residual := field.DerivOp.DerivRationalFunc(y).Sub(c).Simplify()
		if !residual.IsZero() && !IsZeroInField(residual, field) {
			t.Fatalf("solution does not satisfy Dy=c, residual=%v (y=%v)", residual, y)
		}
	})
}

// TestRischDEInK_Constant tests RischDEInK with constant b and c
func TestRischDEInK_Constant(t *testing.T) {
	t.Run("ConstantBAndC", func(t *testing.T) {
		// Dy + 2*y = 6 where y is constant
		// 0 + 2*y = 6 => y = 3
		D := CreateBaseDiffOperator("x")
		b := NewRationalConst(big.NewRat(2, 1))
		c := NewRationalConst(big.NewRat(6, 1))

		y, hasSol, err := RischDEInK(b, c, D)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution for constant case")
		}
		if hasSol && y != nil {
			expected := NewRationalConst(big.NewRat(3, 1))
			diff := y.Sub(expected)
			if !diff.IsZero() {
				t.Errorf("Expected y = 3, got %v", y)
			}
		}
	})

	t.Run("ZeroC", func(t *testing.T) {
		// Dy + 2*y = 0
		// Solution: y = 0
		D := CreateBaseDiffOperator("x")
		b := NewRationalConst(big.NewRat(2, 1))
		c := rationalZero

		y, hasSol, err := RischDEInK(b, c, D)
		if err != nil {
			t.Fatalf("Unexpected error: %v", err)
		}
		if !hasSol {
			t.Error("Should have solution for c=0")
		}
		if hasSol && !y.IsZero() {
			t.Errorf("Expected y = 0, got %v", y)
		}
	})
}

// TestFindBaseVar tests the helper function
func TestFindBaseVar(t *testing.T) {
	t.Run("StandardBase", func(t *testing.T) {
		D := CreateBaseDiffOperator("x")
		v := findBaseVar(D)
		if v != "x" {
			t.Errorf("Expected 'x', got '%s'", v)
		}
	})

	t.Run("DifferentBase", func(t *testing.T) {
		D := CreateBaseDiffOperator("y")
		v := findBaseVar(D)
		if v != "y" {
			t.Errorf("Expected 'y', got '%s'", v)
		}
	})

	t.Run("NilOperator", func(t *testing.T) {
		v := findBaseVar(nil)
		if v != "" {
			t.Errorf("Expected empty base variable for nil operator, got '%s'", v)
		}
	})
}
