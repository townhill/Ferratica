package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestRationalParameterization_Linear(t *testing.T) {
	// y^2 = x
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	// f = 1/y = y/x
	xRat := polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX := xRat.Inv()
	fRep := polynomial.NewPolyOverFieldMonomial("y", invX, 1)
	f := NewAlgebraicFunction(fRep, ext)

	res, err := integratePolynomialInExtension(f, D)
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	if res == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected non-zero result from rational parameterization")
	}
	if res.RationalPart.Rep.Head == nil || res.RationalPart.Rep.Head.Exp != 1 {
		t.Fatalf("expected linear term in y, got %v", res.RationalPart.Rep)
	}
	expectedCoeff := polynomial.NewRationalConst(big.NewRat(2, 1))
	if !res.RationalPart.Rep.Head.Coeff.Sub(expectedCoeff).IsZero() {
		t.Fatalf("expected coefficient 2, got %v", res.RationalPart.Rep.Head.Coeff)
	}
}

func TestRationalParameterization_Quadratic(t *testing.T) {
	// y^2 = x^2 - 1 (discriminant 4)
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	x2Minus1 := x2.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	minConst := polynomial.NewRationalFunc(x2Minus1.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	params, ok := tryRationalParameterization(ext, nil)
	if !ok {
		t.Fatalf("expected quadratic curve to be parameterizable")
	}

	// f = 1/y = y/(x^2-1)
	x2Minus1Rat := polynomial.NewRationalFunc(x2Minus1.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	coeff := x2Minus1Rat.Inv()
	fRep := polynomial.NewPolyOverFieldMonomial("y", coeff, 1)
	f := NewAlgebraicFunction(fRep, ext)

	res, err := integrateViaRationalParameterization(f, params, D)
	if err != nil {
		t.Fatalf("parameterization integration errored: %v", err)
	}
	// Integral involves logs; ensure we fall back gracefully (nil or zero result is expected).
	if res != nil && res.RationalPart.Rep != nil && !res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected nil or zero result to allow fallback, got %v", res)
	}
}

func TestRationalParameterization_Fallback(t *testing.T) {
	// y^2 = x^3 + x (genus 1)
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	x3PlusX := x3.Add(x)
	minConst := polynomial.NewRationalFunc(x3PlusX.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	if _, ok := tryRationalParameterization(ext, nil); ok {
		t.Fatalf("elliptic curve should not be parameterizable by rational map")
	}
}
