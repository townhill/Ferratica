package polynomial

import (
	"math/big"
	"testing"
)

func TestIsZeroInField_AlgebraicConstant(t *testing.T) {
	field := NewDifferentialField("x")

	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("Failed to add algebraic extension: %v", err)
	}

	a := NewRationalFunc(NewPolyVar(aVar), polyOne)
	expr := a.Mul(a).Sub(NewRationalConst(big.NewRat(2, 1)))
	if !IsZeroInField(expr, field) {
		t.Fatalf("expected %s to be zero in the algebraic field", expr)
	}
	cert := CertifyZeroInField(expr, field)
	if cert.Status != ZeroInFieldZero {
		t.Fatalf("expected certified zero, got %s (%s)", cert.Status, cert.Reason)
	}
}

func TestCertifyZeroInField_BaseNonZero(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	cert := CertifyZeroInField(x, NewDifferentialField("x"))
	if cert.Status != ZeroInFieldNonZero {
		t.Fatalf("expected certified nonzero, got %s (%s)", cert.Status, cert.Reason)
	}
}

func TestCertifyZeroInField_ReductionFailureIsUnknown(t *testing.T) {
	field := NewDifferentialField("x")
	field.Extensions = append(field.Extensions, &Extension{
		Type:        ExtensionAlgebraic,
		MinimalPoly: NewPolyOverFieldConst(rationalOne),
	})

	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	cert := CertifyZeroInField(y, field)
	if cert.Status != ZeroInFieldUnknown {
		t.Fatalf("expected unknown zero status, got %s (%s)", cert.Status, cert.Reason)
	}
	if IsZeroInField(y, field) {
		t.Fatalf("legacy IsZeroInField must not claim zero when certification is unknown")
	}
}

func TestSolveConstantLinearCombinationRF_AlgebraicConstant(t *testing.T) {
	field := NewDifferentialField("x")

	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("Failed to add algebraic extension: %v", err)
	}

	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	a := NewRationalFunc(NewPolyVar(aVar), polyOne)
	target := a.Mul(a).Mul(x)
	basis := []*RationalFunc{x}

	coeffs, ok, err := solveConstantLinearCombinationRF(target, basis, field.DerivOp, field)
	if err != nil {
		t.Fatalf("solveConstantLinearCombinationRF error: %v", err)
	}
	if !ok {
		t.Fatalf("expected a constant-field solution")
	}
	if len(coeffs) != 1 {
		t.Fatalf("expected 1 coefficient, got %d", len(coeffs))
	}
	expected := NewRationalConst(big.NewRat(2, 1))
	if !IsZeroInField(coeffs[0].Sub(expected), field) {
		t.Fatalf("expected coefficient 2, got %s", coeffs[0])
	}
}

func TestRischDEInKRecursiveWithField_AlgebraicConstantZero(t *testing.T) {
	field := NewDifferentialField("x")

	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("Failed to add algebraic extension: %v", err)
	}

	a := NewRationalFunc(NewPolyVar(aVar), polyOne)
	c := a.Mul(a).Sub(NewRationalConst(big.NewRat(2, 1)))

	y, hasSol, err := RischDEInKRecursiveWithField(rationalOne, c, field.DerivOp, field, 0)
	if err != nil {
		t.Fatalf("RischDEInKRecursiveWithField error: %v", err)
	}
	if !hasSol {
		t.Fatalf("expected solution for zero right-hand side in field")
	}

	residual := field.DerivOp.DerivRationalFunc(y).Add(y).Sub(c)
	if !IsZeroInField(residual, field) {
		t.Fatalf("expected residual zero, got %s", residual)
	}
}

func TestConstantMultiplePolyOverFieldWithField_AlgebraicConstantReduction(t *testing.T) {
	field := NewDifferentialField("x")

	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("Failed to add algebraic extension: %v", err)
	}

	two := NewRationalConst(big.NewRat(2, 1))
	a := NewRationalFunc(NewPolyVar(aVar), polyOne)
	aSquared := a.Mul(a)

	left := NewPolyOverFieldMonomial("x", two, 1).Add(NewPolyOverFieldConst(aSquared))
	right := NewPolyOverFieldMonomial("x", two, 1).Add(NewPolyOverFieldConst(two))

	c, ok, err := constantMultiplePolyOverFieldWithField(left, right, field.DerivOp, field)
	if err != nil {
		t.Fatalf("constantMultiplePolyOverFieldWithField error: %v", err)
	}
	if !ok {
		t.Fatalf("expected a constant multiple in algebraic field")
	}
	if !IsZeroInField(c.Sub(rationalOne), field) {
		t.Fatalf("expected multiplier 1, got %s", c)
	}
}
