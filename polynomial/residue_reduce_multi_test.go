package polynomial

import (
	"math/big"
	"testing"
)

func TestResidueReduceMultipleFactors(t *testing.T) {
	// Build x^2 / (x^6 + x^3 + 1) - the remainder after polynomial division
	// This tests that ResidueReduce groups terms by residue-resultant factors,
	// not by denominator factors. Here u=x^3 reduces the residue equation to a
	// single quadratic family.

	one := NewRationalConst(big.NewRat(1, 1))

	// x^6
	den := NewPolyOverFieldMonomial("x", one, 6)
	// + x^3
	den = den.Add(NewPolyOverFieldMonomial("x", one, 3))
	// + 1
	den = den.Add(NewPolyOverFieldConst(one))

	// num = x^2 (remainder of x^8 / (x^6 + x^3 + 1))
	num := NewPolyOverFieldMonomial("x", one, 2)

	t.Logf("num = %v", num)
	t.Logf("den = %v (degree %d)", den, den.Degree())

	// Create diff operator D(x) = 1
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyConst(big.NewRat(1, 1))),
		},
	}

	// Call ResidueReduce
	logParts, isElem, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("ResidueReduce failed: %v", err)
	}

	t.Logf("isElementary = %v", isElem)
	t.Logf("Number of LogParts = %d", len(logParts))

	for i, lp := range logParts {
		t.Logf("LogPart %d:", i)
		t.Logf("  CoeffPoly: %v (degree %d)", lp.CoeffPoly, lp.CoeffPoly.Degree())
		t.Logf("  ArgPoly: %v", lp.ArgPoly)
	}

	if len(logParts) != 1 {
		t.Fatalf("Expected 1 residue-resultant LogPart, got %d", len(logParts))
	}
	if logParts[0].CoeffPoly.Degree() != 2 {
		t.Errorf("Expected quadratic residue polynomial, got degree %d", logParts[0].CoeffPoly.Degree())
	}
}

func TestIntegrateMultipleFactors(t *testing.T) {
	// Test full integration: x^8 / (x^6 + x^3 + 1)
	one := NewRationalConst(big.NewRat(1, 1))

	// x^6
	den := NewPolyOverFieldMonomial("x", one, 6)
	den = den.Add(NewPolyOverFieldMonomial("x", one, 3))
	den = den.Add(NewPolyOverFieldConst(one))

	// num = x^8
	num := NewPolyOverFieldMonomial("x", one, 8)

	field := NewDifferentialField("x")

	result, err := Integrate(num, den, field)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}

	t.Logf("IsElementary = %v", result.IsElementary)
	t.Logf("Number of LogParts = %d", len(result.LogParts))

	for i, lp := range result.LogParts {
		t.Logf("LogPart %d:", i)
		t.Logf("  CoeffPoly: %v (degree %d)", lp.CoeffPoly, lp.CoeffPoly.Degree())
		t.Logf("  ArgPoly: %v", lp.ArgPoly)

		// Also test formatting
		formatted := formatLogPartSimple(lp, "x")
		t.Logf("  Formatted: %q", formatted)
	}

	if len(result.LogParts) != 1 {
		t.Fatalf("Expected 1 residue-resultant LogPart, got %d", len(result.LogParts))
	}
	if result.LogParts[0].CoeffPoly.Degree() != 2 {
		t.Errorf("Expected quadratic residue polynomial, got degree %d", result.LogParts[0].CoeffPoly.Degree())
	}
}
