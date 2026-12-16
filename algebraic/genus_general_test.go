package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestGenusGeneralQuadratic(t *testing.T) {
	// y^2 = x^3 + x has genus 1
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	minConst := polynomial.NewRationalFunc(x3.Add(x).Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	g, err := GenusGeneral(ext)
	if err != nil {
		t.Fatalf("GenusGeneral error: %v", err)
	}
	if g != 1 {
		t.Fatalf("expected genus 1, got %d", g)
	}
}

func TestGenusGeneralSuperelliptic(t *testing.T) {
	// y^3 = x^2 -> n=3, m=2 => genus approx ((3-1)(2-1))/2 =1
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	minConst := polynomial.NewRationalFunc(x2.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	g, err := GenusGeneral(ext)
	if err != nil {
		t.Fatalf("GenusGeneral error: %v", err)
	}
	if g != 1 {
		t.Fatalf("expected genus 1 approximation, got %d", g)
	}
}
