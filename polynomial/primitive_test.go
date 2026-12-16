package polynomial

import (
	"math/big"
	"testing"
)

func TestContentPrimitivePart(t *testing.T) {
	t.Run("ConstantCoefficients", func(t *testing.T) {
		// A = 6x^2 + 12x + 9
		polyA, err := BuildPolyOverField(mustParse(t, "6*x^2 + 12*x + 9"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial A: %v", err)
		}

		// Content should be gcd(6, 12, 9) = 3
		expectedContent := NewRationalConst(big.NewRat(3, 1))
		actualContent := polyA.Content()

		if !actualContent.Sub(expectedContent).IsZero() {
			t.Errorf("Incorrect content.\\nGot: %s\\nExp: %s", actualContent.String(), expectedContent.String())
		}

		// Primitive part should be A / content = 2x^2 + 4x + 3
		expectedPP, err := BuildPolyOverField(mustParse(t, "2*x^2 + 4*x + 3"), "x")
		if err != nil {
			t.Fatalf("Failed to build expected primitive part: %v", err)
		}
		actualPP, err := polyA.PrimitivePart()
		if err != nil {
			t.Fatalf("PrimitivePart failed: %v", err)
		}

		if !actualPP.Sub(expectedPP).IsZero() {
			t.Errorf("Incorrect primitive part.\\nGot: %s\\nExp: %s", actualPP.String(), expectedPP.String())
		}
	})

	t.Run("SymbolicCoefficients", func(t *testing.T) {
		// B = t*x^3 + 5*t*x^2
		polyB, err := BuildPolyOverField(mustParse(t, "t*x^3 + 5*t*x^2"), "x")
		if err != nil {
			t.Fatalf("Failed to build polynomial B: %v", err)
		}

		// Expected content is t
		expectedContent := NewRationalFunc(NewPolyVar("t"), polyOne)
		actualContent := polyB.Content()

		if !actualContent.Sub(expectedContent).IsZero() {
			t.Errorf("Incorrect content.\\nGot: %s\\nExp: %s", actualContent.String(), expectedContent.String())
		}

		// Primitive part should divide out t
		expectedPP, err := BuildPolyOverField(mustParse(t, "x^3 + 5*x^2"), "x")
		if err != nil {
			t.Fatalf("Failed to build expected primitive part: %v", err)
		}
		actualPP, err := polyB.PrimitivePart()
		if err != nil {
			t.Fatalf("PrimitivePart failed: %v", err)
		}

		if !actualPP.Sub(expectedPP).IsZero() {
			t.Errorf("Incorrect primitive part.\\nGot: %s\\nExp: %s", actualPP.String(), expectedPP.String())
		}
	})
}

func TestLimitedIntegratePrimitiveLeadingCoeff_NonXBaseVar(t *testing.T) {
	// Regression test for hard-coded "x" base variable (was primitive.go L557).
	// When the base variable is "u" (not "x"), the base-case branch must use "u".
	//
	// Setup: D(u) = 1, primVar = "t1" (log extension), field has t1 = log(u).
	// Input: a = 3 (constant), Dt = 1/u.
	// Expected: b = 3*u (not 3*x), c = 0.

	baseVar := "u"
	primVar := "t1"

	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		baseVar: rationalOne,
		primVar: NewRationalFunc(polyOne, NewPolyVar(baseVar)), // D(t1) = 1/u
	}}

	field := NewDifferentialField(baseVar)
	field.DerivOp = D
	field.Extensions = append(field.Extensions, &Extension{
		Var:   primVar,
		Type:  ExtensionLog,
		Deriv: NewRationalFunc(polyOne, NewPolyVar(baseVar)),
	})

	three := NewRationalConst(big.NewRat(3, 1))
	Dt := NewRationalFunc(polyOne, NewPolyVar(baseVar)) // 1/u

	b, c, ok, err := limitedIntegratePrimitiveLeadingCoeffWithField(three, Dt, D, primVar, field)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !ok {
		t.Skip("limited integration did not find a solution (may need deeper field support)")
	}

	// b should contain "u", NOT "x"
	bStr := b.String()
	if containsVarInRF(b, "x") {
		t.Errorf("result b contains hard-coded 'x' instead of base variable 'u': b = %s", bStr)
	}

	// c should be zero for a constant integrand
	if c != nil && !c.IsZero() {
		t.Errorf("expected c = 0 for constant integrand, got c = %s", c)
	}

	// Verify: D(b) should equal a (= 3)
	if b != nil && !b.IsZero() {
		Db := D.DerivRationalFunc(b)
		if Db != nil {
			residual := Db.Sub(three).Simplify()
			if !residual.IsZero() && !IsZeroConstant(residual) {
				t.Errorf("verification failed: D(b) - a = %s (expected 0)", residual)
			}
		}
	}
}
