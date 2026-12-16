package polynomial

import (
	"math/big"
	"testing"
)

func TestIsAbsolutelyIrreducible_Linear(t *testing.T) {
	// Linear polynomial: x + 1 is absolutely irreducible
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(NewRationalOne())
	p := x.Add(one)

	isIrred, err := IsAbsolutelyIrreducible(p)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !isIrred {
		t.Error("Expected linear polynomial to be absolutely irreducible")
	}
}

func TestIsAbsolutelyIrreducible_Quadratic(t *testing.T) {
	// Quadratic polynomial: x² + 1 is NOT absolutely irreducible (factors over C)
	x := NewPolyOverFieldVar("x")
	xSq := x.Mul(x)
	one := NewPolyOverFieldConst(NewRationalOne())
	p := xSq.Add(one)

	isIrred, err := IsAbsolutelyIrreducible(p)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if isIrred {
		t.Error("Expected quadratic polynomial to NOT be absolutely irreducible")
	}
}

func TestIsAbsolutelyIrreducible_Constant(t *testing.T) {
	// Constant polynomial: 5 is not considered irreducible
	p := NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1)))

	isIrred, err := IsAbsolutelyIrreducible(p)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if isIrred {
		t.Error("Expected constant polynomial to NOT be irreducible")
	}
}

func TestMinimalFieldForPolynomial_Linear(t *testing.T) {
	// Linear polynomial: needs no extension
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(NewRationalOne())
	p := x.Add(one)

	minPoly, err := MinimalFieldForPolynomial(p)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if minPoly != nil {
		t.Errorf("Expected no minimal polynomial needed for linear, got %v", minPoly)
	}
}

func TestMinimalFieldForPolynomial_QuadraticPerfectSquare(t *testing.T) {
	// x² - 4 = (x-2)(x+2), factors over Q, no extension needed
	x := NewPolyOverFieldVar("x")
	xSq := x.Mul(x)
	four := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))
	p := xSq.Sub(four)

	minPoly, err := MinimalFieldForPolynomial(p)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if minPoly != nil {
		t.Errorf("Expected no minimal polynomial needed for x²-4 (perfect square discriminant), got %v", minPoly)
	}
}

func TestMinimalFieldForPolynomial_QuadraticNeedsSqrt2(t *testing.T) {
	// x² - 2 factors over Q(√2), needs extension with minimal poly t² - 2
	x := NewPolyOverFieldVar("x")
	xSq := x.Mul(x)
	two := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	p := xSq.Sub(two)

	minPoly, err := MinimalFieldForPolynomial(p)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if minPoly == nil {
		t.Fatal("Expected minimal polynomial for x²-2")
	}

	// Should be t² - 8 (discriminant of x²-2 is 0-4*1*(-2) = 8)
	// Actually wait: discriminant for x² + 0x - 2 is b²-4ac = 0 - 4(1)(-2) = 8
	// √8 is not in Q, so we need Q(√8) = Q(2√2)
	if minPoly.Degree() != 2 {
		t.Errorf("Expected degree 2 minimal polynomial, got %d", minPoly.Degree())
	}
}
