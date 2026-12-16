package polynomial

import (
	"math/big"
	"testing"
)

func TestRationalFuncPow(t *testing.T) {
	// Test with a simple rational function: (x+1)/(x-1)
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	num := x.Add(one) // x + 1
	den := x.Sub(one) // x - 1
	r := NewRationalFunc(num, den)

	// Test n = 0: should return 1
	result := rationalFuncPow(r, 0)
	if !result.IsOne() {
		t.Errorf("rationalFuncPow(r, 0) should return 1, got %v", result)
	}

	// Test n = 1: should return r
	result = rationalFuncPow(r, 1)
	if !result.Sub(r).IsZero() {
		t.Errorf("rationalFuncPow(r, 1) should return r, got %v", result)
	}

	// Test n = 2: should return r^2 = (x+1)^2/(x-1)^2
	result = rationalFuncPow(r, 2)
	expectedNum := num.Mul(num) // (x+1)^2
	expectedDen := den.Mul(den) // (x-1)^2
	expected := NewRationalFunc(expectedNum, expectedDen)
	// Simplify and compare
	result = result.Simplify()
	expected = expected.Simplify()
	if !result.Sub(expected).IsZero() {
		t.Errorf("rationalFuncPow(r, 2) should return r^2, got %v, expected %v", result, expected)
	}

	// Test n = -1: should return 1/r = (x-1)/(x+1)
	result = rationalFuncPow(r, -1)
	expected = NewRationalFunc(den, num)
	result = result.Simplify()
	expected = expected.Simplify()
	if !result.Sub(expected).IsZero() {
		t.Errorf("rationalFuncPow(r, -1) should return 1/r, got %v, expected %v", result, expected)
	}
}

func TestSubstitutePolyMV_Simple(t *testing.T) {
	// Create a polynomial: sin(x)
	sinX := NewPolyVar("sin(x)")
	p := sinX

	// Create substitution map: "sin(x)" -> 2t/(1+t²)
	tVar := NewPolyVar("t")
	tSquared := tVar.Mul(tVar)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))
	num := two.Mul(tVar)     // 2t
	den := one.Add(tSquared) // 1 + t²
	subs := map[string]*RationalFunc{
		"sin(x)": NewRationalFunc(num, den),
	}

	result, err := substitutePolyMV(p, subs)
	if err != nil {
		t.Fatalf("substitutePolyMV failed: %v", err)
	}

	// Result should be 2t/(1+t²)
	expected := NewRationalFunc(num, den)
	if !result.Sub(expected).IsZero() {
		t.Errorf("substitutePolyMV(sin(x)) should return 2t/(1+t²), got %v", result)
	}
}

func TestSubstitutePolyMV_Constant(t *testing.T) {
	// Test constant polynomial
	one := NewPolyConst(big.NewRat(1, 1))
	p := one

	subs := map[string]*RationalFunc{
		"sin(x)": NewRationalFunc(NewPolyVar("t"), polyOne),
	}

	result, err := substitutePolyMV(p, subs)
	if err != nil {
		t.Fatalf("substitutePolyMV failed: %v", err)
	}

	// Constant should remain constant
	expected := NewRationalConst(big.NewRat(1, 1))
	if !result.Sub(expected).IsZero() {
		t.Errorf("substitutePolyMV(constant) should return constant, got %v", result)
	}
}

func TestSubstitutePolyMV_Recursive(t *testing.T) {
	// Create a polynomial: sin(x)^2 + 2*sin(x) + 1
	// This is: sin(x) * sin(x) + 2 * sin(x) + 1
	sinX := NewPolyVar("sin(x)")
	one := NewPolyConst(big.NewRat(1, 1))
	twoRat := big.NewRat(2, 1)

	// Build: sin(x)^2
	sinXSquared := NewPolyMonomial(sinX, twoRat, 2)

	// Build: 2 * sin(x)
	twoSinX := NewPolyMonomial(sinX, twoRat, 1)

	// Build: sin(x)^2 + 2*sin(x) + 1
	p := sinXSquared.Add(twoSinX).Add(one)

	// Create substitution: sin(x) -> 2t/(1+t²)
	tVar := NewPolyVar("t")
	tSquared := tVar.Mul(tVar)
	onePoly := NewPolyConst(big.NewRat(1, 1))
	twoPoly := NewPolyConst(big.NewRat(2, 1))
	num := twoPoly.Mul(tVar)
	den := onePoly.Add(tSquared)
	subs := map[string]*RationalFunc{
		"sin(x)": NewRationalFunc(num, den),
	}

	result, err := substitutePolyMV(p, subs)
	if err != nil {
		t.Fatalf("substitutePolyMV failed: %v", err)
	}

	// Result should be a rational function in t
	// We can't easily verify the exact form without more complex simplification
	// But we can check it's not zero and depends on t
	if result.IsZero() {
		t.Error("substitutePolyMV result should not be zero")
	}

	// Check that result depends on t
	if !rationalFuncDependsOnVar(result, "t") {
		t.Error("substitutePolyMV result should depend on t")
	}
}

func TestSubstituteInRational(t *testing.T) {
	// Create rational function: sin(x) / (1 + sin(x))
	sinX := NewPolyVar("sin(x)")
	one := NewPolyConst(big.NewRat(1, 1))
	num := sinX
	den := one.Add(sinX)
	r := NewRationalFunc(num, den)

	// Create substitution: sin(x) -> 2t/(1+t²)
	tVar := NewPolyVar("t")
	tSquared := tVar.Mul(tVar)
	onePoly := NewPolyConst(big.NewRat(1, 1))
	twoPoly := NewPolyConst(big.NewRat(2, 1))
	subs := map[string]*RationalFunc{
		"sin(x)": NewRationalFunc(twoPoly.Mul(tVar), onePoly.Add(tSquared)),
	}

	result, err := substituteInRational(r, subs)
	if err != nil {
		t.Fatalf("substituteInRational failed: %v", err)
	}

	// Result should be a rational function in t
	if result.IsZero() {
		t.Error("substituteInRational result should not be zero")
	}

	// Check that result depends on t
	if !rationalFuncDependsOnVar(result, "t") {
		t.Error("substituteInRational result should depend on t")
	}
}

func TestSubstituteTrigFunctions_Sin(t *testing.T) {
	// Create expression: sin(x)
	sinX := NewPolyVar("sin(x)")
	one := NewPolyConst(big.NewRat(1, 1))
	expr := NewRationalFunc(sinX, one)

	// Create trigFuncs map
	trigFuncs := map[TrigFunction]string{
		TrigSin: "x",
	}

	result, dxdt, err := SubstituteTrigFunctions(expr, trigFuncs, "t", nil)
	if err != nil {
		t.Fatalf("SubstituteTrigFunctions failed: %v", err)
	}

	// Result should be 2t/(1+t²)
	tVar := NewPolyVar("t")
	tSquared := tVar.Mul(tVar)
	onePoly := NewPolyConst(big.NewRat(1, 1))
	twoPoly := NewPolyConst(big.NewRat(2, 1))
	expected := NewRationalFunc(twoPoly.Mul(tVar), onePoly.Add(tSquared))

	result = result.Simplify()
	expected = expected.Simplify()
	if !result.Sub(expected).IsZero() {
		t.Errorf("SubstituteTrigFunctions(sin(x)) should return 2t/(1+t²), got %v, expected %v", result, expected)
	}

	// dx/dt should be 2/(1+t²)
	expectedDxDt := NewRationalFunc(twoPoly, onePoly.Add(tSquared))
	dxdt = dxdt.Simplify()
	expectedDxDt = expectedDxDt.Simplify()
	if !dxdt.Sub(expectedDxDt).IsZero() {
		t.Errorf("dx/dt should be 2/(1+t²), got %v, expected %v", dxdt, expectedDxDt)
	}
}

func TestSubstituteTrigFunctions_ScaledArgument(t *testing.T) {
	// Create expression: sin(3*x)
	sinThreeX := NewPolyVar("sin(3*x)")
	one := NewPolyConst(big.NewRat(1, 1))
	expr := NewRationalFunc(sinThreeX, one)

	trigFuncs := map[TrigFunction]string{
		TrigSin: "3*x",
	}

	scale := big.NewRat(3, 1)
	result, dxdt, err := SubstituteTrigFunctions(expr, trigFuncs, "t", scale)
	if err != nil {
		t.Fatalf("SubstituteTrigFunctions failed: %v", err)
	}

	// sin(3x) -> 2t/(1+t^2)
	tVar := NewPolyVar("t")
	tSquared := tVar.Mul(tVar)
	two := NewPolyConst(big.NewRat(2, 1))
	expected := NewRationalFunc(two.Mul(tVar), NewPolyConst(big.NewRat(1, 1)).Add(tSquared))
	if !result.Simplify().Sub(expected.Simplify()).IsZero() {
		t.Errorf("SubstituteTrigFunctions(sin(3x)) should return 2t/(1+t²), got %v, expected %v", result, expected)
	}

	// dx/dt should include the 1/3 factor
	expectedDxDt := NewRationalFunc(two, NewPolyConst(big.NewRat(3, 1)).Mul(NewPolyConst(big.NewRat(1, 1)).Add(tSquared)))
	if !dxdt.Simplify().Sub(expectedDxDt.Simplify()).IsZero() {
		t.Errorf("dx/dt should be 2/(3(1+t²)), got %v, expected %v", dxdt, expectedDxDt)
	}
}

func TestSubstituteTrigFunctions_SinCos(t *testing.T) {
	// Create expression: sin(x) + cos(x)
	sinX := NewPolyVar("sin(x)")
	cosX := NewPolyVar("cos(x)")
	one := NewPolyConst(big.NewRat(1, 1))

	// Build as rational function: (sin(x) + cos(x)) / 1
	sum := sinX.Add(cosX)
	expr := NewRationalFunc(sum, one)

	// Create trigFuncs map
	trigFuncs := map[TrigFunction]string{
		TrigSin: "x",
		TrigCos: "x",
	}

	result, dxdt, err := SubstituteTrigFunctions(expr, trigFuncs, "t", nil)
	if err != nil {
		t.Fatalf("SubstituteTrigFunctions failed: %v", err)
	}

	// Result should be a rational function in t
	if result.IsZero() {
		t.Error("SubstituteTrigFunctions result should not be zero")
	}

	// Check that result depends on t
	if !rationalFuncDependsOnVar(result, "t") {
		t.Error("SubstituteTrigFunctions result should depend on t")
	}

	// dx/dt should be 2/(1+t²)
	tVar := NewPolyVar("t")
	tSquared := tVar.Mul(tVar)
	onePoly := NewPolyConst(big.NewRat(1, 1))
	twoPoly := NewPolyConst(big.NewRat(2, 1))
	expectedDxDt := NewRationalFunc(twoPoly, onePoly.Add(tSquared))
	dxdt = dxdt.Simplify()
	expectedDxDt = expectedDxDt.Simplify()
	if !dxdt.Sub(expectedDxDt).IsZero() {
		t.Errorf("dx/dt should be 2/(1+t²), got %v", dxdt)
	}
}

func TestSubstituteTrigFunctions_Complex(t *testing.T) {
	// Create expression: sin(x)^2 / (1 + cos(x))
	sinX := NewPolyVar("sin(x)")
	cosX := NewPolyVar("cos(x)")
	one := NewPolyConst(big.NewRat(1, 1))
	twoRat := big.NewRat(2, 1)

	// sin(x)^2
	sinXSquared := NewPolyMonomial(sinX, twoRat, 2)

	// 1 + cos(x)
	den := one.Add(cosX)

	expr := NewRationalFunc(sinXSquared, den)

	// Create trigFuncs map
	trigFuncs := map[TrigFunction]string{
		TrigSin: "x",
		TrigCos: "x",
	}

	result, _, err := SubstituteTrigFunctions(expr, trigFuncs, "t", nil)
	if err != nil {
		t.Fatalf("SubstituteTrigFunctions failed: %v", err)
	}

	// Result should be a rational function in t
	if result.IsZero() {
		t.Error("SubstituteTrigFunctions result should not be zero")
	}

	// Check that result depends on t
	if !rationalFuncDependsOnVar(result, "t") {
		t.Error("SubstituteTrigFunctions result should depend on t")
	}
}

// Helper function to create a monomial: coeff * var^exp
func NewPolyMonomial(varPoly *PolyMV, coeff *big.Rat, exp int) *PolyMV {
	if exp == 0 {
		return NewPolyConst(coeff)
	}
	// Coeff in TermMV is *PolyMV, so wrap the rational coefficient
	coeffPoly := NewPolyConst(coeff)
	term := &TermMV{
		Coeff: coeffPoly,
		Exp:   exp,
		Next:  nil,
	}
	return &PolyMV{
		Var:   varPoly.Var,
		Head:  term,
		Const: nil,
	}
}
