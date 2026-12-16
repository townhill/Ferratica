package algebraic

import (
	"ferratica/parser"
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// Regression test: y^2 = 3x^2 + 2 has no rational points (check mod 3),
// so we must NOT attempt rational parameterization.
func TestTryRationalParameterizationRejectsPositiveQuadraticWithoutRationalPoint(t *testing.T) {
	expr := "1/sqrt(3*x^2+2)"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse error: %v", errs)
	}

	builder := polynomial.NewFieldBuilder("x")
	_, _, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction error: %v", err)
	}

	if len(builder.Field.Extensions) != 1 {
		t.Fatalf("expected one algebraic extension, got %d", len(builder.Field.Extensions))
	}

	polyExt := builder.Field.Extensions[0]
	ext := NewAlgebraicExtension(polyExt.MinimalPoly, builder.Field.BaseVar, polyExt.Var)

	// Capture the coefficients to assert on the discriminant path directly.
	Z := ext.MinimalPoly.Const.Neg() // radicand
	a, _ := extractCoeff(Z.Num, ext.BaseVar, 2)
	b, _ := extractCoeff(Z.Num, ext.BaseVar, 1)
	c, _ := extractCoeff(Z.Num, ext.BaseVar, 0)
	delta := new(big.Rat).Mul(b, b)
	fourAC := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c))
	delta.Sub(delta, fourAC)
	sqrtDelta, sqrtOK := sqrtRat(delta)

	if params, ok := tryRationalParameterization(ext, nil); ok {
		t.Fatalf("unexpected rational parameterization accepted for %s with params %+v (a=%s b=%s c=%s delta=%s sqrtOK=%v sqrtDelta=%v)", ext.MinimalPoly, params, a, b, c, delta, sqrtOK, sqrtDelta)
	}
}
