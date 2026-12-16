package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// TestCheckPrimitiveDependencyNoDeps tests that primitives are independent when no extensions exist.
func TestCheckPrimitiveDependencyNoDeps(t *testing.T) {
	field := NewDifferentialField("x")

	// Dt = 1/x (like log(x))
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	oneOverX := rationalOne.Div(x)

	deps, err := CheckPrimitiveDependency(oneOverX, field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency failed: %v", err)
	}
	if len(deps) > 0 {
		t.Error("Primitive with Dt=1/x should be independent when no extensions exist")
	}
}

// TestCheckPrimitiveDependencyExactDuplicate tests detection of exact duplicate derivatives.
func TestCheckPrimitiveDependencyExactDuplicate(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	oneOverX := rationalOne.Div(x)

	// Add log(x) which has D = 1/x
	err := field.AddLogExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add log(x): %v", err)
	}

	// Check if another primitive with Dt = 1/x is dependent
	deps, err := CheckPrimitiveDependency(oneOverX, field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency failed: %v", err)
	}
	if len(deps) == 0 {
		t.Error("Primitive with Dt=1/x should be dependent on existing log(x)")
	} else if deps[0].Var != "t1" {
		t.Errorf("Expected dependency on t1, got %s", deps[0].Var)
	}
}

// TestCheckPrimitiveDependencyScalarMultiple tests detection of scalar multiple derivatives.
func TestCheckPrimitiveDependencyScalarMultiple(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add log(x) which has D = 1/x
	err := field.AddLogExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add log(x): %v", err)
	}

	// Check if primitive with Dt = 2/x (= 2*D(log(x))) is dependent
	twoOverX := NewRationalConst(big.NewRat(2, 1)).Div(x)
	deps, err := CheckPrimitiveDependency(twoOverX, field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency failed: %v", err)
	}
	if len(deps) == 0 {
		t.Error("Primitive with Dt=2/x should be dependent on existing log(x)")
	}
}

// TestCheckPrimitiveDependencyIndependent tests that unrelated primitives are independent.
func TestCheckPrimitiveDependencyIndependent(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add log(x) which has D = 1/x
	err := field.AddLogExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add log(x): %v", err)
	}

	// Check if primitive with Dt = x (completely different) is independent
	deps, err := CheckPrimitiveDependency(x, field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency failed: %v", err)
	}
	if len(deps) > 0 {
		t.Error("Primitive with Dt=x should be independent from log(x)")
	}
}

// TestAddPrimitiveExtensionRejectsDuplicate tests that AddPrimitiveExtension rejects dependent extensions.
func TestAddPrimitiveExtensionRejectsDuplicate(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	oneOverX := rationalOne.Div(x)

	// Add log(x) which has D = 1/x
	err := field.AddLogExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add log(x): %v", err)
	}

	// Try to add another primitive with D = 1/x - should fail
	err = field.AddPrimitiveExtension(oneOverX, "t2")
	if err == nil {
		t.Error("AddPrimitiveExtension should reject primitive with same derivative as log(x)")
	} else if !strings.Contains(err.Error(), "algebraically dependent") {
		t.Errorf("Expected 'algebraically dependent' error, got: %v", err)
	}
}

// TestBuildStructureTheoremBasisIncludesPrimitive tests that primitives are in the basis.
func TestBuildStructureTheoremBasisIncludesPrimitive(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add a general primitive with D = 1/x²
	xSquared := x.Mul(x)
	oneOverXSq := rationalOne.Div(xSquared)
	err := field.AddPrimitiveExtension(oneOverXSq, "Li")
	if err != nil {
		t.Fatalf("Failed to add primitive: %v", err)
	}

	terms := buildStructureTheoremBasis(field)
	if len(terms) != 1 {
		t.Errorf("Expected 1 basis term for primitive, got %d", len(terms))
	} else {
		if terms[0].ext.Var != "Li" {
			t.Errorf("Expected basis term for Li, got %s", terms[0].ext.Var)
		}
		if terms[0].ext.Type != ExtensionPrimitive {
			t.Errorf("Expected ExtensionPrimitive, got %v", terms[0].ext.Type)
		}
	}
}

// TestRothsteinCavinessSpecialFunctions tests the theorem with special function-like primitives.
func TestRothsteinCavinessSpecialFunctions(t *testing.T) {
	field := NewDifferentialField("x")

	// Simulate Ei(x) with D(Ei) = exp(x)/x
	// First add exp(x)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddExpExtension(x, "E")
	if err != nil {
		t.Fatalf("Failed to add exp(x): %v", err)
	}

	// Now add Ei with D(Ei) = E/x
	E := NewRationalFunc(NewPolyVar("E"), polyOne)
	EiDeriv := E.Div(x)
	err = field.AddPrimitiveExtension(EiDeriv, "Ei")
	if err != nil {
		t.Fatalf("Failed to add Ei: %v", err)
	}

	// Try to add another primitive with D = 2*E/x - should be dependent on Ei
	twoEOverX := NewRationalConst(big.NewRat(2, 1)).Mul(E).Div(x)
	deps, err := CheckPrimitiveDependency(twoEOverX, field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency failed: %v", err)
	}
	if len(deps) == 0 {
		t.Error("Primitive with D=2*exp(x)/x should be dependent on Ei")
	} else {
		found := false
		for _, dep := range deps {
			if dep.Var == "Ei" {
				found = true
				break
			}
		}
		if !found {
			t.Error("Expected dependency on Ei")
		}
	}
}
