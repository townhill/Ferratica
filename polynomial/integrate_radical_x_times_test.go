package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func testQuadraticRadicalExt() (*DiffOperator, *RadicalExtension, *RationalFunc, *RationalFunc) {
	D := CreateBaseDiffOperator("x")
	xPoly := NewPolyVar("x")
	x := NewRationalFunc(xPoly, polyOne)
	f := NewRationalFunc(polyOne.Sub(xPoly.Mul(xPoly)), polyOne) // 1 - x^2
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: f,
	}
	return D, ext, x, f
}

func TestIntegrateXTimesRadical_AlgebraicAntiderivative(t *testing.T) {
	D, ext, x, f := testQuadraticRadicalExt()

	got, err := integrateXTimesRadical(x, f, D, ext, "x")
	if err != nil {
		t.Fatalf("integrateXTimesRadical returned error: %v", err)
	}
	if got == nil || got.IsZero() {
		t.Fatalf("expected non-zero algebraic antiderivative")
	}

	y := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
	integrand := x.Mul(y).Simplify()
	diff := derivRational(got, D, ext).Sub(integrand).Simplify()
	diff = reducePolyByQuadratic(diff, ext.Var, f).Simplify()
	if !diff.IsZero() && !IsZeroConstant(diff) {
		t.Fatalf("wrong antiderivative: D(result)-integrand = %s", diff.String())
	}
}

func TestIntegrateXTimesRadical_NonAlgebraicTermReturnsStructuredError(t *testing.T) {
	D, ext, _, f := testQuadraticRadicalExt()

	_, err := integrateXTimesRadical(rationalOne, f, D, ext, "x")
	if err == nil {
		t.Fatalf("expected non-algebraic case to return a descriptive error")
	}
	if strings.Contains(err.Error(), "not implemented") {
		t.Fatalf("expected structured mathematical failure, got placeholder error: %v", err)
	}
}

func TestIntegrateXTimesRadical_RejectsNilDerivation(t *testing.T) {
	_, ext, x, f := testQuadraticRadicalExt()
	_, err := integrateXTimesRadical(x, f, nil, ext, "x")
	if err == nil {
		t.Fatalf("expected nil-derivation error")
	}
	if !strings.Contains(err.Error(), "derivation must not be nil") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestIntegrateXTimesRadical_PreservesScale(t *testing.T) {
	D, ext, x, f := testQuadraticRadicalExt()
	scale := NewRationalConst(big.NewRat(7, 3))
	coeff := scale.Mul(x).Simplify()

	got, err := integrateXTimesRadical(coeff, f, D, ext, "x")
	if err != nil {
		t.Fatalf("integrateXTimesRadical returned error: %v", err)
	}

	y := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
	integrand := coeff.Mul(y).Simplify()
	diff := derivRational(got, D, ext).Sub(integrand).Simplify()
	diff = reducePolyByQuadratic(diff, ext.Var, f).Simplify()
	if !diff.IsZero() && !IsZeroConstant(diff) {
		t.Fatalf("scaled antiderivative mismatch: %s", diff.String())
	}
}
