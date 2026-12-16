package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestSqrtTowerAdjoinElemNonBase(t *testing.T) {
	D := newSimpleDiffOp()
	tower, err := NewSqrtTower("x", D)
	if err != nil {
		t.Fatalf("NewSqrtTower failed: %v", err)
	}

	xPoly := polynomial.NewPolyVar("x")
	onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(xPoly, onePoly).Simplify()
	tower, _, err = tower.Adjoin(xRF)
	if err != nil {
		t.Fatalf("Adjoin base delta failed: %v", err)
	}

	// delta2 = 1 + sqrt(x) lives in the existing tower.
	delta2 := NewSqrtTowerElemZero(tower)
	delta2.coeffs[0] = polynomial.NewRationalOne()
	delta2.coeffs[1] = polynomial.NewRationalOne()

	tower2, added, err := tower.AdjoinElem(delta2)
	if err != nil {
		t.Fatalf("AdjoinElem failed: %v", err)
	}
	if !added {
		t.Fatalf("expected AdjoinElem to add a new generator")
	}

	// alpha2^2 should equal delta2 embedded in the new tower.
	alpha2 := NewSqrtTowerElemZero(tower2)
	alpha2.coeffs[2] = polynomial.NewRationalOne()

	sq, err := alpha2.Mul(alpha2)
	if err != nil {
		t.Fatalf("alpha2.Mul failed: %v", err)
	}

	expect := NewSqrtTowerElemZero(tower2)
	expect.coeffs[0] = polynomial.NewRationalOne()
	expect.coeffs[1] = polynomial.NewRationalOne()

	diff, err := sq.Sub(expect)
	if err != nil {
		t.Fatalf("sq.Sub failed: %v", err)
	}
	if !diff.IsZero() {
		t.Fatalf("unexpected square: got %v, want %v", sq, expect)
	}
}
