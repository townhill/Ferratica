package polynomial

import (
	"math/big"
	"testing"
)

// TestDifferentialBasicOperations tests basic differential operations.
func TestDifferentialBasicOperations(t *testing.T) {
	t.Run("Zero", func(t *testing.T) {
		d := DifferentialZero()
		if !d.IsZero() {
			t.Error("DifferentialZero should be zero")
		}
		if d.String() != "0" {
			t.Errorf("Expected '0', got '%s'", d.String())
		}
	})

	t.Run("SingleTerm", func(t *testing.T) {
		coeff := NewRationalConst(big.NewRat(2, 1))
		d := NewDifferential(coeff, "x")
		if d.IsZero() {
			t.Error("Non-zero differential should not be zero")
		}
		if len(d.Terms) != 1 {
			t.Errorf("Expected 1 term, got %d", len(d.Terms))
		}
	})

	t.Run("Add", func(t *testing.T) {
		d1 := NewDifferential(NewRationalConst(big.NewRat(2, 1)), "x")
		d2 := NewDifferential(NewRationalConst(big.NewRat(3, 1)), "x")
		sum := d1.Add(d2)
		if len(sum.Terms) != 1 {
			t.Errorf("Expected 1 term after combining like terms, got %d", len(sum.Terms))
		}
		// Coefficient should be 5
		expectedCoeff := NewRationalConst(big.NewRat(5, 1))
		if !sum.Terms[0].Coeff.Sub(expectedCoeff).IsZero() {
			t.Errorf("Expected coefficient 5, got %s", sum.Terms[0].Coeff.String())
		}
	})

	t.Run("AddDifferentVariables", func(t *testing.T) {
		d1 := NewDifferential(NewRationalConst(big.NewRat(2, 1)), "x")
		d2 := NewDifferential(NewRationalConst(big.NewRat(3, 1)), "t")
		sum := d1.Add(d2)
		if len(sum.Terms) != 2 {
			t.Errorf("Expected 2 terms for different variables, got %d", len(sum.Terms))
		}
	})

	t.Run("Mul", func(t *testing.T) {
		d := NewDifferential(NewRationalConst(big.NewRat(2, 1)), "x")
		scalar := NewRationalConst(big.NewRat(3, 1))
		product := d.Mul(scalar)
		// Coefficient should be 6
		expectedCoeff := NewRationalConst(big.NewRat(6, 1))
		if !product.Terms[0].Coeff.Sub(expectedCoeff).IsZero() {
			t.Errorf("Expected coefficient 6, got %s", product.Terms[0].Coeff.String())
		}
	})

	t.Run("Neg", func(t *testing.T) {
		d := NewDifferential(NewRationalConst(big.NewRat(2, 1)), "x")
		neg := d.Neg()
		expectedCoeff := NewRationalConst(big.NewRat(-2, 1))
		if !neg.Terms[0].Coeff.Sub(expectedCoeff).IsZero() {
			t.Errorf("Expected coefficient -2, got %s", neg.Terms[0].Coeff.String())
		}
	})
}

// TestDifferentialFieldD tests the D method on DifferentialField.
func TestDifferentialFieldD(t *testing.T) {
	field := NewDifferentialField("x")

	t.Run("d(x)", func(t *testing.T) {
		x := NewRationalFunc(NewPolyVar("x"), polyOne)
		dx := field.D(x)
		if len(dx.Terms) != 1 {
			t.Fatalf("Expected 1 term for d(x), got %d", len(dx.Terms))
		}
		if dx.Terms[0].Variable != "x" {
			t.Errorf("Expected variable 'x', got '%s'", dx.Terms[0].Variable)
		}
		// Coefficient should be 1
		if !dx.Terms[0].Coeff.Sub(rationalOne).IsZero() {
			t.Errorf("Expected coefficient 1 for d(x), got %s", dx.Terms[0].Coeff.String())
		}
	})

	t.Run("d(x^2) = 2x dx", func(t *testing.T) {
		xPoly := NewPolyVar("x")
		x2 := xPoly.Mul(xPoly)
		x2Rat := NewRationalFunc(x2, polyOne)
		dx2 := field.D(x2Rat)
		if len(dx2.Terms) != 1 {
			t.Fatalf("Expected 1 term for d(x²), got %d", len(dx2.Terms))
		}
		// Coefficient should be 2x
		expectedCoeff := NewRationalFunc(xPoly, polyOne).Mul(NewRationalConst(big.NewRat(2, 1)))
		if !dx2.Terms[0].Coeff.Sub(expectedCoeff).IsZero() {
			t.Errorf("Expected coefficient 2x for d(x²), got %s", dx2.Terms[0].Coeff.String())
		}
	})

	t.Run("d(constant) = 0", func(t *testing.T) {
		c := NewRationalConst(big.NewRat(5, 1))
		dc := field.D(c)
		if !dc.IsZero() {
			t.Errorf("Expected d(5) = 0, got %s", dc.String())
		}
	})
}

// TestDifferentialApply tests the universal property Apply method.
func TestDifferentialApply(t *testing.T) {
	field := NewDifferentialField("x")

	t.Run("Apply recovers derivative", func(t *testing.T) {
		// d(x²) should give 2x when applied to the standard derivation
		xPoly := NewPolyVar("x")
		x2 := xPoly.Mul(xPoly)
		x2Rat := NewRationalFunc(x2, polyOne)

		// Get the differential
		dx2 := field.D(x2Rat)

		// Apply the derivation operator
		result := dx2.Apply(field.DerivOp)

		// Should equal 2x
		twoX := NewRationalFunc(xPoly, polyOne).Mul(NewRationalConst(big.NewRat(2, 1)))
		if !result.Sub(twoX).IsZero() {
			t.Errorf("Expected Apply(d(x²)) = 2x, got %s", result.String())
		}
	})
}

// TestDifferentialWithExtensions tests differentials in extended fields.
func TestDifferentialWithExtensions(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add log(x) extension
	err := field.AddLogExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add log(x): %v", err)
	}

	t.Run("d(t1) where t1 = log(x)", func(t *testing.T) {
		t1 := NewRationalFunc(NewPolyVar("t1"), polyOne)
		dt1 := field.D(t1)
		if len(dt1.Terms) != 1 {
			t.Fatalf("Expected 1 term for d(t1), got %d", len(dt1.Terms))
		}
		if dt1.Terms[0].Variable != "t1" {
			t.Errorf("Expected variable 't1', got '%s'", dt1.Terms[0].Variable)
		}
	})

	t.Run("d(x * t1)", func(t *testing.T) {
		xPoly := NewPolyVar("x")
		t1Poly := NewPolyVar("t1")
		xt1 := xPoly.Mul(t1Poly)
		xt1Rat := NewRationalFunc(xt1, polyOne)

		dxt1 := field.D(xt1Rat)
		// d(x * t1) = x * d(t1) + t1 * d(x) = x d(t1) + t1 d(x)
		// So we should have 2 terms
		if len(dxt1.Terms) != 2 {
			t.Errorf("Expected 2 terms for d(x*t1), got %d: %s", len(dxt1.Terms), dxt1.String())
		}
	})
}
