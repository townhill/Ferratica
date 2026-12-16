package polynomial

import (
	"testing"
)

func TestHyperbolicSubstitution(t *testing.T) {
	// Create a simple sinh(x) polynomial
	sinhVar := "sinh(x)"
	sinhPoly := NewPolyVar(sinhVar)
	fNum := NewPolyOverFieldConst(NewRationalFunc(sinhPoly, polyOne))
	fDen := NewPolyOverFieldConst(rationalOne)

	field := NewDifferentialField("x")

	t.Logf("Before substitution:")
	t.Logf("  fNum = %s", fNum.String())
	t.Logf("  fNum.Var = %q", fNum.Var)
	t.Logf("  fDen = %s", fDen.String())

	// Check if hyperbolic functions are detected
	hasHyp := hasHyperbolicFunctions(fNum, fDen)
	t.Logf("hasHyperbolicFunctions = %v", hasHyp)

	// Try to rewrite
	newNum, newDen, newField, err := RewriteHyperbolicToExponential(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Rewrite failed: %v", err)
	}

	t.Logf("After substitution:")
	t.Logf("  newNum = %s", newNum.String())
	t.Logf("  newNum.Var = %q", newNum.Var)
	t.Logf("  newDen = %s", newDen.String())
	t.Logf("  newField = %s", newField.String())

	// The result should contain E
	if newNum.Var != "E" && !containsVar(newNum, "E") {
		t.Errorf("Expected newNum to contain E, but got Var=%q", newNum.Var)
	}

	// Check final integrand structure
	t.Logf("  newDen.String() = %s", newDen.String())
	if newDen.Const != nil {
		t.Logf("  newDen.Const.Num = %s", newDen.Const.Num.String())
		t.Logf("  newDen.Const.Den = %s", newDen.Const.Den.String())
	}
	if newNum.Const != nil {
		t.Logf("  newNum.Const.Num = %s", newNum.Const.Num.String())
		t.Logf("  newNum.Const.Den = %s", newNum.Const.Den.String())
	}

	// Check what the full integrand looks like: newNum / newDen
	// For sinh(x), should be (E² - 1)/(2E²)
	t.Logf("Final integrand structure:")
	t.Logf("  Full integrand = (%s) / (%s)", newNum.String(), newDen.String())

	// Verify E is properly represented in the field
	t.Logf("Field extensions:")
	for i, ext := range newField.Extensions {
		t.Logf("  [%d] %s = %s, D(%s) = %s", i, ext.Var, ext.Operand, ext.Var, ext.Deriv)
	}
}

func containsVar(p *PolyOverField, varName string) bool {
	if p == nil {
		return false
	}
	if p.Var == varName {
		return true
	}
	// Check constant
	if p.Const != nil {
		if containsVarInRF(p.Const, varName) {
			return true
		}
	}
	// Check terms
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && containsVarInRF(term.Coeff, varName) {
			return true
		}
	}
	return false
}

func containsVarInRF(r *RationalFunc, varName string) bool {
	if r == nil {
		return false
	}
	return containsVarInPolyMV(r.Num, varName) || containsVarInPolyMV(r.Den, varName)
}

func containsVarInPolyMV(p *PolyMV, varName string) bool {
	if p == nil {
		return false
	}
	return p.Var == varName
}

func TestSinhSquaredSubstitution(t *testing.T) {
	// Build sinh(x)^2 using the builder
	field := NewDifferentialField("x")
	builder := NewFieldBuilder("x")

	// Parse sinh(x)^2 - create a PolyMV with sinh(x) as variable, degree 2
	sinhVar := "sinh(x)"
	// sinh(x)^2 = (sinh(x))^2 with coefficient 1
	sinhPoly := NewPolyVar(sinhVar)       // sinh(x)
	sinhSquared := sinhPoly.Mul(sinhPoly) // sinh(x)^2

	fNum := NewPolyOverFieldConst(NewRationalFunc(sinhSquared, polyOne))
	fDen := NewPolyOverFieldConst(rationalOne)

	t.Logf("Before preprocessing:")
	t.Logf("  fNum = %s", fNum.String())
	t.Logf("  fDen = %s", fDen.String())

	// Check for hyperbolic functions
	hasHyp := hasHyperbolicFunctions(fNum, fDen)
	t.Logf("hasHyperbolicFunctions = %v", hasHyp)

	if !hasHyp {
		t.Fatalf("Expected to detect hyperbolic functions")
	}

	// Rewrite
	newNum, newDen, newField, err := RewriteHyperbolicToExponential(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Rewrite failed: %v", err)
	}

	t.Logf("After preprocessing:")
	t.Logf("  newNum = %s", newNum.String())
	t.Logf("  newNum.Var = %q", newNum.Var)
	t.Logf("  newDen = %s", newDen.String())
	t.Logf("  newField = %s", newField.String())

	// Expected: sinh(x)^2 = ((E - 1/E)/2)^2 = (E^2 - 2 + E^-2)/4
	// Divided by E (from 1/gE factor): (E^2 - 2 + E^-2)/(4E)
	// = (E/4 - 1/(2E) + 1/(4E^3))
	// So integrand should be polynomial in E with terms at degrees 1, -1, -3

	_ = builder
}
