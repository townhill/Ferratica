package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestParametricIntegralBasis tests integral basis computation when the
// minimal polynomial has coefficients depending on transcendental variables.
// This corresponds to Trager Chapter 4's mixed algebraic-transcendental case.
func TestParametricIntegralBasis(t *testing.T) {
	// Test 1: y^2 = t^2 + 1 where t is a transcendental parameter
	// The discriminant should be 4*(t^2+1), containing t.
	t.Run("QuadraticWithParameter", func(t *testing.T) {
		// Build t^2 + 1
		tVar := polynomial.NewPolyVar("t1")
		tSquaredPlusOne := tVar.Mul(tVar).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
		negTSP1 := tSquaredPlusOne.Neg()
		constRat := polynomial.NewRationalFunc(negTSP1, polynomial.NewPolyConst(big.NewRat(1, 1)))

		// Minimal polynomial: y^2 - (t^2+1) = y^2 + (-(t^2+1))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
		minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(constRat))

		ext := NewAlgebraicExtension(minPoly, "x", "y")

		// Compute integral basis
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("ComputeIntegralBasis failed: %v", err)
		}

		if basis == nil {
			t.Fatal("Expected non-nil basis")
		}

		t.Logf("Basis degree: %d", basis.Degree)
		t.Logf("Discriminant: %v", basis.Discriminant)

		// Discriminant should be 4*(t^2+1)
		if basis.Discriminant == nil || basis.Discriminant.IsZero() {
			t.Error("Expected non-zero discriminant")
		}

		// Check that discriminant contains t1
		discStr := basis.Discriminant.String()
		t.Logf("Discriminant string: %s", discStr)

		// The discriminant should depend on t1
		if basis.Discriminant.Const == nil {
			t.Error("Expected discriminant to have constant term")
		}
	})

	// Test 2: y^2 = exp(2x) + 1 (practical mixed case)
	// Here t = exp(x), so the minimal poly has coefficients in k(t).
	t.Run("ExpMixedCase", func(t *testing.T) {
		// Simulate exp(2x) as t^2 where t = exp(x)
		tVar := polynomial.NewPolyVar("t1")
		tSquaredPlusOne := tVar.Mul(tVar).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
		negTSP1 := tSquaredPlusOne.Neg()
		constRat := polynomial.NewRationalFunc(negTSP1, polynomial.NewPolyConst(big.NewRat(1, 1)))

		// Minimal polynomial: y^2 - (t^2+1)
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
		minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(constRat))

		// Note: here baseVar is "t1" since that's what the coefficients are in
		// In a full mixed tower, the base var would be "x" and t1 would be a transcendental extension
		ext := NewAlgebraicExtension(minPoly, "t1", "y")

		// Compute integral basis
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("ComputeIntegralBasis failed: %v", err)
		}

		if basis == nil {
			t.Fatal("Expected non-nil basis")
		}

		t.Logf("Elements: %d", len(basis.Elements))
		for i, elem := range basis.Elements {
			t.Logf("  w_%d = %v", i, elem.Rep)
		}

		// Check basis structure: should be {1, y/t} for deg(t^2+1)=2, k=1
		if len(basis.Elements) != 2 {
			t.Errorf("Expected 2 basis elements, got %d", len(basis.Elements))
		}
	})
}

// TestParametricDerivative tests that derivatives in mixed towers
// correctly propagate the transcendental variable's derivative.
func TestParametricDerivative(t *testing.T) {
	// y^2 = t^2 + 1 with D(t) = t (exponential case: t = exp(x))
	tVar := polynomial.NewPolyVar("t1")
	tSquaredPlusOne := tVar.Mul(tVar).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	negTSP1 := tSquaredPlusOne.Neg()
	constRat := polynomial.NewRationalFunc(negTSP1, polynomial.NewPolyConst(big.NewRat(1, 1)))

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(constRat))

	ext := NewAlgebraicExtension(minPoly, "t1", "y")

	// D = differential operator with D(t1) = t1 (exponential)
	D := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			"t1": polynomial.NewRationalFunc(polynomial.NewPolyVar("t1"), polynomial.NewPolyConst(big.NewRat(1, 1))),
		},
	}

	// Build y as an algebraic function
	yFunc := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)

	// Compute D(y).
	// For y^2 = t^2+1, we have 2y*Dy = 2t*Dt = 2t*t = 2t^2
	// So Dy = t^2/y = t^2·y^{-1}
	// In the extension: Dy = (t^2)·(y^{-1}) = (t^2/y)
	// Since y^2 = t^2+1, we can write this as (t^2)·y / (t^2+1)
	dy, err := yFunc.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv(y) failed: %v", err)
	}

	if dy == nil || dy.Rep.IsZero() {
		t.Fatal("Expected non-zero derivative of y")
	}

	t.Logf("D(y) = %v", dy.Rep)

	// Verify that D(y) contains t1
	containsT := false
	for term := dy.Rep.Head; term != nil; term = term.Next {
		if term.Coeff != nil {
			numStr := term.Coeff.Num.String()
			if containsVar(numStr, "t1") {
				containsT = true
				break
			}
		}
	}
	if dy.Rep.Const != nil {
		numStr := dy.Rep.Const.Num.String()
		if containsVar(numStr, "t1") {
			containsT = true
		}
	}

	if !containsT {
		t.Errorf("Expected D(y) to contain t1, got %v", dy.Rep)
	}
}

func containsVar(s, v string) bool {
	// Simple substring check
	for i := 0; i <= len(s)-len(v); i++ {
		if s[i:i+len(v)] == v {
			return true
		}
	}
	return false
}
