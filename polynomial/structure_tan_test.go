package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// TestTanDependencyExactDuplicate tests that tan(x) is detected as dependent when tan(x) already exists.
func TestTanDependencyExactDuplicate(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add tan(x) extension
	_, _, err := field.AddTanExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add tan(x): %v", err)
	}

	// Check if tan(x) is detected as duplicate
	dep, err := CheckTanDependency(x, field)
	if err != nil {
		t.Fatalf("CheckTanDependency failed: %v", err)
	}
	if dep == nil {
		t.Error("tan(x) should be detected as dependent on existing tan(x)")
	} else if dep.Var != "t1" {
		t.Errorf("Expected dependency on t1, got %s", dep.Var)
	}
}

// TestTanDependencyNoDep tests that tan(x) is independent when no tan extensions exist.
func TestTanDependencyNoDep(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// No tan extensions yet
	dep, err := CheckTanDependency(x, field)
	if err != nil {
		t.Fatalf("CheckTanDependency failed: %v", err)
	}
	if dep != nil {
		t.Error("tan(x) should be independent when no tan extensions exist")
	}
}

// TestArctanDependencyDuplicate tests that arctan(x) is dependent when arctan(x) already exists.
func TestArctanDependencyDuplicate(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add arctan(x) extension
	err := field.AddArctanExtension(x, "a1")
	if err != nil {
		t.Fatalf("Failed to add arctan(x): %v", err)
	}

	// Check if arctan(x) is detected as duplicate
	deps, err := CheckArctanDependency(x, field)
	if err != nil {
		t.Fatalf("CheckArctanDependency failed: %v", err)
	}
	if len(deps) == 0 {
		t.Error("arctan(x) should be detected as duplicate")
	} else if deps[0].Var != "a1" {
		t.Errorf("Expected dependency on a1, got %s", deps[0].Var)
	}
}

// TestArctanOfAMultipleIsIndependent: arctan(2*x) is a monomial over Q(x, arctan(x)), and
// arctan(-x) = -arctan(x) and arctan(2*x/(1-x^2)) = 2*arctan(x) + constant are not.
func TestArctanOfAMultipleIsIndependent(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddArctanExtension(x, "a1"); err != nil {
		t.Fatalf("Failed to add arctan(x): %v", err)
	}
	two := NewRationalConst(big.NewRat(2, 1))
	for _, tc := range []struct {
		name      string
		operand   *RationalFunc
		dependent bool
	}{
		{"2*x", x.Mul(two), false},
		{"-3*x", x.Mul(NewRationalConst(big.NewRat(-3, 1))), false},
		{"x/2", x.Div(two), false},
		{"-x", x.Neg(), true},
		{"2*x/(1-x^2)", x.Mul(two).Div(rationalOne.Sub(x.Mul(x))), true},
	} {
		deps, err := CheckArctanDependency(tc.operand, field)
		if err != nil {
			t.Fatalf("arctan(%s): %v", tc.name, err)
		}
		if got := len(deps) > 0; got != tc.dependent {
			t.Errorf("arctan(%s) dependent on arctan(x) = %v, want %v", tc.name, got, tc.dependent)
		}
	}
}

// TestArctanDependencyNoDep tests that arctan(x) is independent when no arctan extensions exist.
func TestArctanDependencyNoDep(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// No arctan extensions yet
	deps, err := CheckArctanDependency(x, field)
	if err != nil {
		t.Fatalf("CheckArctanDependency failed: %v", err)
	}
	if deps != nil {
		t.Error("arctan(x) should be independent when no arctan extensions exist")
	}
}

// TestAddTanExtensionReturnsSubstitutionForDuplicate tests that AddTanExtension returns substitution for exact duplicates.
func TestAddTanExtensionReturnsSubstitutionForDuplicate(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add tan(x) extension
	_, _, err := field.AddTanExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add tan(x): %v", err)
	}

	// Try to add tan(x) again - should return substitution
	subst, extVar, err := field.AddTanExtension(x, "t2")
	if err != nil {
		t.Fatalf("AddTanExtension returned error: %v", err)
	}
	if subst == nil {
		t.Error("Expected substitution for duplicate tan(x), got nil")
	}
	if extVar != "" {
		t.Errorf("Expected empty extVar for substitution, got %s", extVar)
	}
	// Substitution should be equivalent to t1
	if !strings.Contains(subst.String(), "t1") {
		t.Errorf("Substitution should reference t1, got: %s", subst.String())
	}
}

// TestAddArctanExtensionRejectsDuplicate tests that AddArctanExtension rejects duplicates.
func TestAddArctanExtensionRejectsDuplicate(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add arctan(x) extension
	err := field.AddArctanExtension(x, "a1")
	if err != nil {
		t.Fatalf("Failed to add arctan(x): %v", err)
	}

	// Try to add arctan(x) again - should fail
	err = field.AddArctanExtension(x, "a2")
	if err == nil {
		t.Error("AddArctanExtension should reject duplicate arctan(x)")
	} else if !strings.Contains(err.Error(), "algebraically dependent") {
		t.Errorf("Expected 'algebraically dependent' error, got: %v", err)
	}
}

// TestBuildStructureTheoremBasisIncludesTan tests that tan extensions are included in the basis.
func TestBuildStructureTheoremBasisIncludesTan(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add tan(x) extension
	_, _, err := field.AddTanExtension(x, "t1")
	if err != nil {
		t.Fatalf("Failed to add tan(x): %v", err)
	}

	terms := buildStructureTheoremBasis(field)
	if len(terms) != 1 {
		t.Errorf("Expected 1 basis term for tan(x), got %d", len(terms))
	} else {
		if terms[0].ext.Var != "t1" {
			t.Errorf("Expected basis term for t1, got %s", terms[0].ext.Var)
		}
		if terms[0].ext.Type != ExtensionTan {
			t.Errorf("Expected ExtensionTan, got %v", terms[0].ext.Type)
		}
	}
}

// TestBuildStructureTheoremBasisIncludesArctan tests that arctan extensions are included in the basis.
func TestBuildStructureTheoremBasisIncludesArctan(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add arctan(x) extension
	err := field.AddArctanExtension(x, "a1")
	if err != nil {
		t.Fatalf("Failed to add arctan(x): %v", err)
	}

	terms := buildStructureTheoremBasis(field)
	if len(terms) != 1 {
		t.Errorf("Expected 1 basis term for arctan(x), got %d", len(terms))
	} else {
		if terms[0].ext.Var != "a1" {
			t.Errorf("Expected basis term for a1, got %s", terms[0].ext.Var)
		}
		if terms[0].ext.Type != ExtensionArctan {
			t.Errorf("Expected ExtensionArctan, got %v", terms[0].ext.Type)
		}
	}
}

func TestAddTanExtension_ShiftedArgumentUsesAngleAdditionSubstitution(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Seed tan(x).
	if _, _, err := field.AddTanExtension(x, "t1"); err != nil {
		t.Fatalf("Failed to add tan(x): %v", err)
	}

	// tan(x + 3/2) should be rewritten using angle addition:
	// tan(x+c) = (tan(x)+tan(c))/(1-tan(x)tan(c)).
	shiftedArg := x.Add(NewRationalConst(big.NewRat(3, 2)))
	subst, extVar, err := field.AddTanExtension(shiftedArg, "t2")
	if err != nil {
		t.Fatalf("AddTanExtension returned error for shifted arg: %v", err)
	}
	if subst == nil {
		t.Fatalf("expected substitution for tan(x+3/2), got nil")
	}
	if extVar != "" {
		t.Fatalf("expected no new extension variable for shifted substitution, got %q", extVar)
	}
	if !strings.Contains(subst.String(), "t1") {
		t.Fatalf("expected substitution to reference tan(x) witness t1, got %s", subst.String())
	}
}
