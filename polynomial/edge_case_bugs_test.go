package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// =============================================================================
// Regression: integrateRationalFuncInBaseField must fail closed for non-rational
// base-field antiderivatives (log/arctan parts), never return an incorrect
// partial rational primitive.
// =============================================================================

func TestBug1_IntegrateRationalFuncInBaseField_DropsLogParts(t *testing.T) {
	// Setup: D = d/dx on Q(x)
	D := CreateBaseDiffOperator("x")

	// ∫ 1/x dx = log(x)
	// HermiteReduce(1, x, D) returns gNum=0, gDen=1, aNum=1, aDen=x
	// The function discards aNum/aDen and returns 0.
	oneOverX := NewRationalFunc(polyOne, NewPolyVar("x"))

	result, err := integrateRationalFuncInBaseField(oneOverX, D, "x")
	if err == nil || result != nil {
		t.Fatalf("expected non-rational error for ∫1/x, got result=%v err=%v", result, err)
	}
	if !strings.Contains(err.Error(), "non-rational antiderivative") {
		t.Fatalf("unexpected error for ∫1/x: %v", err)
	}
}

func TestBug1_IntegrateRationalFuncInBaseField_ProperFraction(t *testing.T) {
	// Setup: D = d/dx on Q(x)
	D := CreateBaseDiffOperator("x")

	// ∫ 1/(x²+1) dx = arctan(x)
	// HermiteReduce returns g=0, residual=1/(x²+1) which needs Rothstein-Trager
	x := NewPolyVar("x")
	xSqPlus1 := x.Mul(x).Add(NewPolyConst(big.NewRat(1, 1)))
	oneOverXSqPlus1 := NewRationalFunc(polyOne, xSqPlus1)

	result, err := integrateRationalFuncInBaseField(oneOverXSqPlus1, D, "x")
	if err == nil || result != nil {
		t.Fatalf("expected non-rational error for ∫1/(x²+1), got result=%v err=%v", result, err)
	}
	if !strings.Contains(err.Error(), "non-rational antiderivative") {
		t.Fatalf("unexpected error for ∫1/(x²+1): %v", err)
	}
}

func TestBug1_RadicalIntegration_BaseFieldLogLoss(t *testing.T) {
	// This test shows the bug in context: radicalPolyIntegrateQuadratic calls
	// integrateRationalFuncInBaseField for the constant (y^0) term.
	//
	// For y² = 1 - x², the polynomial p = (1/x) + 0*y has:
	//   constant term = 1/x → needs log(x) → LOST
	//
	// So ∫ (1/x) dx in the radical extension gives 0 instead of log(x).

	D := CreateBaseDiffOperator("x")
	x := NewPolyVar("x")

	// y² = 1 - x²
	f := NewRationalFunc(
		NewPolyConst(big.NewRat(1, 1)).Sub(x.Mul(x)),
		polyOne,
	)

	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: f,
	}

	// Integrand: 1/x (a polynomial in y with constant term 1/x)
	oneOverX := NewRationalFunc(polyOne, x)
	pPoly := NewPolyOverFieldConst(oneOverX)

	result, err := radicalPolyIntegrateQuadratic(pPoly, D, ext, "x")
	if err == nil || result != nil {
		t.Fatalf("expected fail-closed error for non-rational base integral, got result=%v err=%v", result, err)
	}
	if !strings.Contains(err.Error(), "non-rational antiderivative") {
		t.Fatalf("unexpected error: %v", err)
	}
}

// =============================================================================
// Bug 2: limitedIntegrateAlgebraic hard-codes c=0, rejecting valid solutions
//
// When any algebraic extension is present, limitedIntegratePrimitiveLeadingCoeffByRDE
// (primitive.go:723-737) short-circuits to limitedIntegrateAlgebraic, which
// hard-codes c := rationalZero (line 1349). Cases needing nonzero c (where
// a = D(b) + c·Dt with c≠0) are incorrectly reported as "no solution".
// =============================================================================

func TestBug2_LimitedIntegrateAlgebraic_CEqualsZeroShortCircuit(t *testing.T) {
	// Setup: algebraic extension y² = 1 - x²
	// Dt = 1/y (the derivative contribution for arcsin-type extensions)
	//
	// We want to solve: a = D(b) + c·Dt
	// where a = 1/y and Dt = 1/y.
	// Solution: b = 0, c = 1.
	//
	// But limitedIntegrateAlgebraic forces c=0, so it tries to solve:
	// D(b) = 1/y, which has no polynomial solution → false "no solution".

	D := CreateBaseDiffOperator("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	// y² = 1 - x²
	f := NewRationalFunc(
		NewPolyConst(big.NewRat(1, 1)).Sub(x.Mul(x)),
		polyOne,
	)

	// Dt = 1/y
	Dt := NewRationalFunc(polyOne, y)
	// a = 1/y (same as Dt — so solution is b=0, c=1)
	a := NewRationalFunc(polyOne, y)

	// Build minimal polynomial: y² - (1-x²) = 0
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2)
	minPoly.Const = f.Neg()

	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
	}

	field := NewDifferentialField("x")
	field.Extensions = []*Extension{ext}

	b, c, ok, err := limitedIntegrateAlgebraic(a, Dt, D, field, ext, "x")
	if err != nil {
		t.Logf("limitedIntegrateAlgebraic returned error (may be expected): %v", err)
	}

	if !ok {
		t.Errorf("BUG CONFIRMED: limitedIntegrateAlgebraic returned ok=false for a=1/y, Dt=1/y.\n"+
			"The correct solution is b=0, c=1, but the function hard-codes c=0.\n"+
			"b=%v, c=%v", b, c)
	} else if c == nil || c.IsZero() {
		t.Errorf("BUG CONFIRMED: limitedIntegrateAlgebraic returned c=0 for a=1/y, Dt=1/y.\n"+
			"The correct solution requires c=1 but the function forces c=0.\n"+
			"b=%v, c=%v", b, c)
	}
}

// =============================================================================
// Bug 3: findBaseVar fabricates "x" when no D(v)=1 variable exists
//
// findBaseVar (rde_cancel.go:1211) returns "x" as a default when no variable
// in D.VarDeriv has derivative exactly 1. This phantom variable is then used
// to construct polynomials and antiderivatives that don't correspond to any
// field element.
// =============================================================================

func TestBug3_FindBaseVar_FabricatesX_NilDerivation(t *testing.T) {
	// With nil derivation, findBaseVar must not fabricate a variable.
	result := findBaseVar(nil)
	if result != "" {
		t.Errorf("expected empty variable for nil derivation, got %q", result)
	}
}

func TestBug3_FindBaseVar_FabricatesX_NoUnitDerivative(t *testing.T) {
	// Derivation where D(t) = t (exponential-only tower, no D(v)=1 variable)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(NewPolyVar("t"), polyOne), // D(t) = t
		},
	}

	result := findBaseVar(D)
	if result == "x" {
		t.Errorf("BUG CONFIRMED: findBaseVar with D(t)=t returned %q.\n"+
			"No variable has D(v)=1, yet the function fabricated 'x'.\n"+
			"This 'x' doesn't exist in the field tower and will produce incorrect results.", result)
	}
}

func TestBug3_FindBaseVar_FabricatesX_DifferentBaseName(t *testing.T) {
	// Derivation with base variable named "s" instead of "x"
	// D(s) = 1, D(t) = exp(s) = e^s
	s := NewPolyVar("s")
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"s": NewRationalFunc(polyOne, polyOne), // D(s) = 1
			"t": NewRationalFunc(s, polyOne),       // D(t) = s (a proxy)
		},
	}

	result := findBaseVar(D)
	if result != "s" {
		t.Errorf("findBaseVar should return 's' (the variable with D(v)=1), got %q", result)
	}
}

func TestBug3_IntegratePolyMV_PhantomX(t *testing.T) {
	// This shows the downstream impact: integratePolyMV uses findBaseVar
	// and if it gets phantom "x", it integrates with respect to a
	// non-existent variable.

	// Setup: D(t) = t (exponential tower, no base variable with D=1)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(NewPolyVar("t"), polyOne), // D(t) = t
		},
	}

	// Polynomial: 3 (a constant)
	p := NewPolyConst(big.NewRat(3, 1))

	result := integratePolyMV(p, D)

	// Bug: integratePolyMV will compute ∫ 3 dx = 3*x using phantom "x"
	// But "x" doesn't exist in this field tower!
	resultStr := result.String()
	if strings.Contains(resultStr, "x") {
		t.Errorf("BUG CONFIRMED: integratePolyMV(3) with D(t)=t produced %q.\n"+
			"It integrated w.r.t. phantom variable 'x' which doesn't exist in the field tower.\n"+
			"Expected: error or integration with respect to an actual field variable.", resultStr)
	}
}
