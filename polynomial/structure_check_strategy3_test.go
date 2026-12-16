package polynomial

import (
	"math/big"
	"testing"
)

func TestStructureTheoremStrategy3_ExpDependsOnExistingExpOperand(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "t1"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	two := NewRationalConst(big.NewRat(2, 1))
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat.Mul(two), "t2"); err == nil {
		t.Fatalf("expected exp(2x) to be rejected as dependent on exp(x), got nil error")
	}
}

func TestStructureTheoremStrategy3_LogOfExistingExpIsDependent(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "t1"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	t1Rat := NewRationalFunc(NewPolyVar("t1"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, t1Rat, "t2"); err == nil {
		t.Fatalf("expected ln(exp(x)) to be rejected as dependent, got nil error")
	}
}

func TestStructureTheoremStrategy3_ExpOfLogPlusBaseIsDependent(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "t1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "t2"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	t1Rat := NewRationalFunc(NewPolyVar("t1"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, t1Rat.Add(xRat), "t3"); err == nil {
		t.Fatalf("expected exp(ln(x)+x) to be rejected as dependent, got nil error")
	}
}

func TestStructureTheoremStrategy3_LogOfProductWithExpIsDependent(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "t1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "t2"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	t2Rat := NewRationalFunc(NewPolyVar("t2"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat.Mul(t2Rat), "t3"); err == nil {
		t.Fatalf("expected ln(x*exp(x)) to be rejected as dependent, got nil error")
	}
}

func TestStructureTheorem_LogProductWithMissingLogIsIndependent(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "t1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}

	one := NewPolyConst(big.NewRat(1, 1))
	xPlusOne := NewPolyVar("x").Add(one)
	xPlusOneRF := NewRationalFunc(xPlusOne, polyOne)
	operand := xRat.Mul(xPlusOneRF)

	if err := df.ConstructElementaryExtension(ExtensionLog, operand, "t2"); err != nil {
		t.Fatalf("expected ln(x*(x+1)) to be independent, got error: %v", err)
	}
}

func TestStructureTheorem_LogProductWithExpOperandDerivativeIsDependent(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "t1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}

	x2 := xRat.Mul(xRat)
	if err := df.ConstructElementaryExtension(ExtensionExp, x2, "t2"); err != nil {
		t.Fatalf("failed to add exp(x^2): %v", err)
	}

	t2Rat := NewRationalFunc(NewPolyVar("t2"), polyOne)
	operand := xRat.Mul(t2Rat)
	if err := df.ConstructElementaryExtension(ExtensionLog, operand, "t3"); err == nil {
		t.Fatalf("expected ln(x*exp(x^2)) to be rejected as dependent, got nil error")
	}
}
