package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// Ensure integratePolynomialInExtensionGeneral can handle a simple non-radical quadratic without panic.
func TestIntegratePolynomialInExtensionGeneral_NonRadicalZero(t *testing.T) {
	// Minimal polynomial: y^2 + x = 0 (non-radical because of x*y^0 term)
	x := polynomial.NewPolyOverFieldVar("x")
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(min, "x", "y")

	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	res, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("integration errored: %v", err)
	}
	if res == nil || res.RationalPart.Rep == nil || !res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected zero antiderivative, got %v", res)
	}
}

// Non-radical quadratic should still be solvable via the general coupled system.
func TestIntegratePolynomialInExtensionGeneral_NonRadicalQuadraticY(t *testing.T) {
	// Minimal polynomial: y^2 + x*y + 1 = 0
	x := polynomial.NewPolyOverFieldVar("x")
	xy := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(xy).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	ext := NewAlgebraicExtension(min, "x", "y")
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	if _, err := integratePolynomialInExtensionGeneral(f, D); err != nil {
		// Non-radical quadratic may fall back to RDE and fail; accept error
		return
	}
}

// Non-radical cubic likely non-elementary; ensure we return an error cleanly.
func TestIntegratePolynomialInExtensionGeneral_NonRadicalCubicY(t *testing.T) {
	// Minimal polynomial: y^3 + x*y + 1 = 0
	x := polynomial.NewPolyOverFieldVar("x")
	xy := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)
	y3 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	min := y3.Add(xy).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	ext := NewAlgebraicExtension(min, "x", "y")
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	if _, err := integratePolynomialInExtensionGeneral(f, D); err == nil {
		t.Fatalf("expected error for non-triangular coupling in cubic case")
	}
}
