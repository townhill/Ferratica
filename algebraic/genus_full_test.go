package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestGenusFullQuadratic(t *testing.T) {
	ext := simpleQuadraticExtension()
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed: %v", err)
	}
	g, err := GenusFull(basis)
	if err != nil {
		t.Fatalf("GenusFull errored: %v", err)
	}
	if g != 0 {
		t.Fatalf("expected genus 0, got %d", g)
	}
}

func TestGenusFullCubicRadical(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(min, "x", "y")
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed: %v", err)
	}
	g, err := GenusFull(basis)
	if err != nil {
		t.Fatalf("GenusFull errored: %v", err)
	}
	if g < 0 {
		t.Fatalf("expected non-negative genus, got %d", g)
	}
}
