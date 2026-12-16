package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestMatrixMul(t *testing.T) {
	// Create a 2x2 matrix
	// [ 1  x ]
	// [ 0  1 ]
	m1 := NewMatrix(2, 2)
	m1.Set(0, 0, polynomial.NewRationalOne())

	xPoly := polynomial.NewPolyVar("x")
	xRat := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	m1.Set(0, 1, xRat)

	m1.Set(1, 0, polynomial.NewRationalZero())
	m1.Set(1, 1, polynomial.NewRationalOne())

	// Create another 2x2 matrix
	// [ 1 -x ]
	// [ 0  1 ]
	m2 := NewMatrix(2, 2)
	m2.Set(0, 0, polynomial.NewRationalOne())

	negXRat := xRat.Neg()
	m2.Set(0, 1, negXRat)

	m2.Set(1, 0, polynomial.NewRationalZero())
	m2.Set(1, 1, polynomial.NewRationalOne())

	// Multiply
	prod := m1.Mul(m2)

	// Expect Identity
	// [ 1  0 ]
	// [ 0  1 ]
	if !prod.Get(0, 0).IsOne() {
		t.Errorf("Expected (0,0) to be 1, got %v", prod.Get(0, 0))
	}
	if !prod.Get(0, 1).IsZero() {
		t.Errorf("Expected (0,1) to be 0, got %v", prod.Get(0, 1))
	}
	if !prod.Get(1, 0).IsZero() {
		t.Errorf("Expected (1,0) to be 0, got %v", prod.Get(1, 0))
	}
	if !prod.Get(1, 1).IsOne() {
		t.Errorf("Expected (1,1) to be 1, got %v", prod.Get(1, 1))
	}
}
