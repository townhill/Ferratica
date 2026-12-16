package polynomial

import (
	"math/big"
	"testing"
)

func TestStructureTheorem_NestedConstantDifference(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "l1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "e0"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	l1Rat := NewRationalFunc(NewPolyVar("l1"), polyOne)
	operand := l1Rat.Add(xRat).Sub(xRat)

	if err := df.ConstructElementaryExtension(ExtensionExp, operand, "e1"); err == nil {
		t.Fatalf("expected exp(ln(x)) formed via nested cancellation to be rejected as dependent")
	}
}

func TestStructureTheorem_NonTrivialLogDependency(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "e1"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "l1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}

	e1Rat := NewRationalFunc(NewPolyVar("e1"), polyOne)
	candidate := e1Rat.Mul(e1Rat).Mul(xRat)

	if err := df.ConstructElementaryExtension(ExtensionLog, candidate, "l2"); err == nil {
		t.Fatalf("expected ln(x*exp(x)^2) to be rejected as dependent")
	}
}

func TestStructureTheorem_ExpWithConstantOffset(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "e1"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	offset := NewRationalConst(big.NewRat(3, 1))
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat.Add(offset), "e2"); err == nil {
		t.Fatalf("expected exp(x+3) to be rejected as dependent on exp(x)")
	}
}

func TestStructureTheorem_MixedTowerDependency(t *testing.T) {
	df := NewDifferentialField("x")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat.Add(NewRationalOne()), "l1"); err != nil {
		t.Fatalf("failed to add ln(x+1): %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionExp, xRat, "e1"); err != nil {
		t.Fatalf("failed to add exp(x): %v", err)
	}

	e1Rat := NewRationalFunc(NewPolyVar("e1"), polyOne)
	candidate := e1Rat.Mul(xRat.Add(NewRationalOne()))

	if err := df.ConstructElementaryExtension(ExtensionLog, candidate, "l2"); err == nil {
		t.Fatalf("expected ln((x+1)*exp(x)) to be rejected as dependent")
	}
}

func TestCheckLogDependency_AllowsLargeIntegerExponent(t *testing.T) {
	df := NewDifferentialField("x")
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "l1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}

	x12 := rationalFuncPow(xRat, 12)
	deps, err := CheckLogDependency(x12, df)
	if err != nil {
		t.Fatalf("CheckLogDependency failed: %v", err)
	}
	if len(deps) == 0 || deps[0] == nil || deps[0].Var != "l1" {
		t.Fatalf("expected dependency on l1 for ln(x^12), got %+v", deps)
	}
}

func TestCheckExpDependency_AllowsLargeIntegerMultipleOfLog(t *testing.T) {
	df := NewDifferentialField("x")
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "l1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}

	l1Rat := NewRationalFunc(NewPolyVar("l1"), polyOne)
	f := l1Rat.Mul(NewRationalConst(big.NewRat(12, 1))).Simplify()
	dep, err := CheckExpDependency(f, df)
	if err != nil {
		t.Fatalf("CheckExpDependency failed: %v", err)
	}
	if dep == nil || dep.Var != "l1" {
		t.Fatalf("expected dependency on l1 for exp(12*ln(x)), got %+v", dep)
	}
}

func TestCheckExpDependency_RejectsAlgebraicConstantCoefficientAsDependency(t *testing.T) {
	df := NewDifferentialField("x")
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)

	a := NewPolyVar("a")
	minPolyMV := a.Mul(a).Sub(NewPolyConst(big.NewRat(2, 1))) // a^2 - 2 = 0
	minPoly := convertPolyMVToPolyOverField(minPolyMV, "a")
	if err := df.AddAlgebraicExtension(minPoly, "a"); err != nil {
		t.Fatalf("failed to add algebraic constant a: %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "l1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}

	aRat := NewRationalFunc(NewPolyVar("a"), polyOne)
	l1Rat := NewRationalFunc(NewPolyVar("l1"), polyOne)
	f := aRat.Mul(l1Rat).Simplify()

	dep, err := CheckExpDependency(f, df)
	if err != nil {
		t.Fatalf("CheckExpDependency failed: %v", err)
	}
	if dep != nil {
		t.Fatalf("expected exp(a*ln(x)) to remain independent for algebraic non-rational a, got %+v", dep)
	}
}

func TestCheckLogDependency_MultiTermCombination(t *testing.T) {
	df := NewDifferentialField("x")
	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat, "l1"); err != nil {
		t.Fatalf("failed to add ln(x): %v", err)
	}
	if err := df.ConstructElementaryExtension(ExtensionLog, xRat.Mul(xRat.Add(NewRationalOne())), "l2"); err != nil {
		t.Fatalf("failed to add ln(x*(x+1)): %v", err)
	}

	// ln(x+1) = ln(x*(x+1)) - ln(x), so this should be dependent on existing logs.
	deps, err := CheckLogDependency(xRat.Add(NewRationalOne()), df)
	if err != nil {
		t.Fatalf("CheckLogDependency failed: %v", err)
	}
	if len(deps) == 0 {
		t.Fatalf("expected dependency for ln(x+1) from existing ln(x) and ln(x*(x+1))")
	}
}
