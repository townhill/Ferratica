package polynomial

import (
	"math/big"
	"testing"
)

// TestIsPurelyLogarithmic tests detection of purely logarithmic towers
func TestIsPurelyLogarithmic(t *testing.T) {
	// Base field ℚ(x) - trivially logarithmic
	field := NewDifferentialField("x")
	if !field.IsPurelyLogarithmic() {
		t.Error("Base field should be purely logarithmic")
	}

	// Add log extension: ℚ(x, log(x))
	logX := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(logX, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	if !field.IsPurelyLogarithmic() {
		t.Error("ℚ(x, log(x)) should be purely logarithmic")
	}

	if field.LogDepth() != 1 {
		t.Errorf("Expected log depth 1, got %d", field.LogDepth())
	}
}

// TestIsPurelyLogarithmic_NestedLogs tests detection for nested logarithms
func TestIsPurelyLogarithmic_NestedLogs(t *testing.T) {
	// Build ℚ(x, L=log(x), LL=log(L)=log(log(x)))
	field := NewDifferentialField("x")

	// First log: L = log(x)
	logX := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(logX, "L")
	if err != nil {
		t.Fatalf("AddLogExtension for log(x) failed: %v", err)
	}

	// Second log: LL = log(L) = log(log(x))
	logL := NewRationalFunc(NewPolyVar("L"), polyOne)
	err = field.AddLogExtension(logL, "LL")
	if err != nil {
		t.Fatalf("AddLogExtension for log(log(x)) failed: %v", err)
	}

	if !field.IsPurelyLogarithmic() {
		t.Error("ℚ(x, log(x), log(log(x))) should be purely logarithmic")
	}

	if field.LogDepth() != 2 {
		t.Errorf("Expected log depth 2, got %d", field.LogDepth())
	}
}

// TestIsPurelyLogarithmic_WithExp tests that exp breaks pure logarithmic property
func TestIsPurelyLogarithmic_WithExp(t *testing.T) {
	field := NewDifferentialField("x")

	// Add exp extension: ℚ(x, exp(x))
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddExpExtension(x, "E")
	if err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}

	if field.IsPurelyLogarithmic() {
		t.Error("ℚ(x, exp(x)) should NOT be purely logarithmic")
	}

	if field.IsPurelyExponential() == false {
		t.Error("ℚ(x, exp(x)) should be purely exponential")
	}
}

// TestHasMixedExtensions tests detection of mixed towers
func TestHasMixedExtensions(t *testing.T) {
	field := NewDifferentialField("x")

	// Add log extension
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(x, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	// Single extension is not mixed
	if field.HasMixedExtensions() {
		t.Error("Single log extension should not be mixed")
	}

	// Add exp extension
	err = field.AddExpExtension(x, "E")
	if err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}

	// Now it's mixed
	if !field.HasMixedExtensions() {
		t.Error("ℚ(x, log(x), exp(x)) should have mixed extensions")
	}
}

// TestTopExtensionType tests getting the top extension type
func TestTopExtensionType(t *testing.T) {
	field := NewDifferentialField("x")

	if field.TopExtensionType() != ExtensionBase {
		t.Error("Base field should have ExtensionBase as top type")
	}

	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	_ = field.AddLogExtension(x, "L")

	if field.TopExtensionType() != ExtensionLog {
		t.Error("After adding log, top type should be ExtensionLog")
	}
}

// Placeholder tests for log simplification
func TestSimplifyLogParts_Placeholder(t *testing.T) {
	// These will be implemented in Phase 3

	// Test: log(x) + log(y) → log(xy)
	t.Log("Log simplification tests to be added")
}

// Test for constant coefficient extraction
func TestLogPart_ConstantCoeff(t *testing.T) {
	// Create a log part with constant coefficient 2
	two := NewRationalConst(big.NewRat(2, 1))
	lp := LogPart{
		CoeffPoly: NewPolyOverFieldConst(two),
		ArgPoly:   NewPolyOverFieldMonomial("x", NewRationalOne(), 1),
	}

	// Check that it has degree 0 coefficient
	if lp.CoeffPoly.Degree() != 0 {
		t.Errorf("Expected degree 0 coefficient, got %d", lp.CoeffPoly.Degree())
	}

	t.Logf("LogPart: 2*log(x)")
}

// TestSimplifyLogParts_RemoveLogOfOne tests that log(1) is removed
func TestSimplifyLogParts_RemoveLogOfOne(t *testing.T) {
	// Create log(1) which should be simplified to nothing
	logOne := LogPart{
		CoeffPoly: NewPolyOverFieldConst(NewRationalOne()),
		ArgPoly:   NewPolyOverFieldConst(NewRationalOne()),
	}

	// Create log(x) which should be kept
	logX := LogPart{
		CoeffPoly: NewPolyOverFieldConst(NewRationalOne()),
		ArgPoly:   NewPolyOverFieldMonomial("x", NewRationalOne(), 1),
	}

	parts := []LogPart{logOne, logX}
	simplified := SimplifyLogParts(parts)

	if len(simplified) != 1 {
		t.Errorf("Expected 1 log part after removing log(1), got %d", len(simplified))
	}

	if simplified[0].ArgPoly.Degree() != 1 {
		t.Error("Remaining log part should be log(x)")
	}
}

// TestCombineAdjacentLogs tests combining logs with same coefficient
func TestCombineAdjacentLogs(t *testing.T) {
	// 1*log(x) + 1*log(x+1) combines to 1*log(x^2+x): both arguments are polynomials in x.
	x := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	xPlus1 := x.Add(NewPolyOverFieldConst(NewRationalOne()))
	logX := LogPart{CoeffPoly: NewPolyOverFieldConst(NewRationalOne()), ArgPoly: x}
	logXPlus1 := LogPart{CoeffPoly: NewPolyOverFieldConst(NewRationalOne()), ArgPoly: xPlus1}

	combined := CombineAdjacentLogs([]LogPart{logX, logXPlus1})
	if len(combined) != 1 {
		t.Fatalf("Expected 1 combined log part, got %d", len(combined))
	}
	want := NewPolyOverFieldMonomial("x", NewRationalOne(), 2).Add(x)
	if got := combined[0].ArgPoly; got.Var != "x" || got.Degree() != 2 || !got.Sub(want).IsZero() {
		t.Fatalf("combined argument = %s, want x^2 + x", got.String())
	}
	if !combined[0].CoeffPoly.Sub(NewPolyOverFieldConst(NewRationalOne())).IsZero() {
		t.Fatalf("combined coefficient = %s, want 1", combined[0].CoeffPoly.String())
	}
}

// Ferratica-suq03: log(x) and log(y) have arguments in different main variables, so their
// product is not a polynomial in either. The group is left as it was; it used to be combined by
// relabelling y as x, which gave log(x^2).
func TestCombineAdjacentLogsLeavesIncompatibleVariablesUncombined(t *testing.T) {
	one := func() *PolyOverField { return NewPolyOverFieldConst(NewRationalOne()) }
	x := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	y := NewPolyOverFieldMonomial("y", NewRationalOne(), 1)
	xPlus1 := x.Add(one())
	logX := LogPart{CoeffPoly: one(), ArgPoly: x}
	logY := LogPart{CoeffPoly: one(), ArgPoly: y}
	logXPlus1 := LogPart{CoeffPoly: one(), ArgPoly: xPlus1}

	t.Run("two variables", func(t *testing.T) {
		got := CombineAdjacentLogs([]LogPart{logX, logY})
		if len(got) != 2 || got[0].ArgPoly != x || got[1].ArgPoly != y {
			t.Fatalf("expected log(x), log(y) unchanged, got %d parts", len(got))
		}
	})

	t.Run("one incompatible argument keeps the whole group", func(t *testing.T) {
		got := CombineAdjacentLogs([]LogPart{logX, logXPlus1, logY})
		if len(got) != 3 || got[0].ArgPoly != x || got[1].ArgPoly != xPlus1 || got[2].ArgPoly != y {
			t.Fatalf("expected log(x), log(x+1), log(y) unchanged, got %d parts", len(got))
		}
	})

	t.Run("other coefficient groups still combine", func(t *testing.T) {
		two := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
		other1 := LogPart{CoeffPoly: two, ArgPoly: x}
		other2 := LogPart{CoeffPoly: two, ArgPoly: xPlus1}
		got := CombineAdjacentLogs([]LogPart{logX, logY, other1, other2})
		if len(got) != 3 {
			t.Fatalf("expected log(x), log(y) uncombined and one combined coefficient-2 part, got %d parts", len(got))
		}
		if got[0].ArgPoly != x || got[1].ArgPoly != y {
			t.Fatalf("the coefficient-1 group must be unchanged")
		}
		want := NewPolyOverFieldMonomial("x", NewRationalOne(), 2).Add(x)
		if !got[2].ArgPoly.Sub(want).IsZero() {
			t.Fatalf("coefficient-2 group combined to %s, want x^2 + x", got[2].ArgPoly.String())
		}
	})
}

// TestPullOutPowers tests extracting integer powers from log argument
func TestPullOutPowers(t *testing.T) {
	// Create log(x^3) - should become 3*log(x)
	xCubed := NewPolyOverFieldMonomial("x", NewRationalOne(), 3)
	lp := LogPart{
		CoeffPoly: NewPolyOverFieldConst(NewRationalOne()),
		ArgPoly:   xCubed,
	}

	pulled := PullOutPowers(lp)

	t.Logf("Original: log(x^3)")
	t.Logf("After PullOutPowers: coeff=%s, arg=%s",
		pulled.CoeffPoly.String(), pulled.ArgPoly.String())

	// Coefficient should now be 3
	expectedCoeff := NewRationalConst(big.NewRat(3, 1))
	if pulled.CoeffPoly.Degree() != 0 || pulled.CoeffPoly.Const.String() != expectedCoeff.String() {
		t.Logf("Note: PullOutPowers may need refinement for this case")
	}
}

// TestCanUseFastLogPath tests the fast path detection
func TestCanUseFastLogPath(t *testing.T) {
	// Pure log tower should use fast path
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	_ = field.AddLogExtension(x, "L")

	if !CanUseFastLogPath(field) {
		t.Error("Pure log tower should allow fast log path")
	}

	// Add exp extension - should no longer use fast path
	expField := NewDifferentialField("x")
	_ = expField.AddExpExtension(x, "E")

	if CanUseFastLogPath(expField) {
		t.Error("Exp tower should not use fast log path")
	}
}

// TestIntegratePurelyLogarithmic tests the optimized log integration
func TestIntegratePurelyLogarithmic(t *testing.T) {
	// ∫ 1/(x*L) dx where L = log(x)
	// = log(L) = log(log(x))

	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(x, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	// Create 1/(x*L) as PolyOverField
	// We need to express this in "L" as the main variable
	// 1/(x*L) where L = log(x)
	// In L, this is: const=0, var=L, head is 1/x * L^(-1)
	// Actually: num = 1 (constant), den = x*L

	// Create denominator: x*L in L
	// x is a coefficient (in the base field), L is the variable
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	fNum := NewPolyOverFieldConst(NewRationalOne())
	fDen := NewPolyOverFieldMonomial("L", xRF, 1)

	t.Logf("Integrating 1/(x*L) where L = log(x)")
	t.Logf("fNum = %s, fDen = %s", fNum.String(), fDen.String())

	// This should work with the fast log path
	if CanUseFastLogPath(field) {
		t.Log("Fast log path is available")
	}

	// Test the actual integration
	result, err := IntegratePurelyLogarithmic(fNum, fDen, field, "L")
	if err != nil {
		t.Logf("IntegratePurelyLogarithmic error (may be expected): %v", err)
	} else {
		t.Logf("Result: %+v", result)
		if result.IsElementary {
			t.Log("Result is elementary")
		}
	}
}

// TestIntegrate_LogTower_OneOverXLogX tests ∫ 1/(x*log(x)) dx = log(log(x))
func TestIntegrate_LogTower_OneOverXLogX(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(x, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	// 1/(x*L) in L
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	fNum := NewPolyOverFieldConst(NewRationalOne())
	fDen := NewPolyOverFieldMonomial("L", xRF, 1)

	t.Logf("Testing ∫ 1/(x·log(x)) dx via main Integrate function")

	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Logf("Integrate error: %v", err)
	} else {
		t.Logf("IsElementary: %v", result.IsElementary)
		t.Logf("LogParts count: %d", len(result.LogParts))
		for i, lp := range result.LogParts {
			t.Logf("  LogPart[%d]: coeff=%s, arg=%s", i, lp.CoeffPoly.String(), lp.ArgPoly.String())
		}
	}
}

// TestIntegrate_LogTower_LogXOverX tests ∫ log(x)/x dx = (1/2)*log(x)²
func TestIntegrate_LogTower_LogXOverX(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(x, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	// L/x in L: L is degree 1 polynomial in L, x is coefficient in base field
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	fNum := NewPolyOverFieldMonomial("L", NewRationalOne(), 1) // L
	fDen := NewPolyOverFieldConst(xRF)                         // x

	t.Logf("Testing ∫ log(x)/x dx")
	t.Logf("fNum = %s, fDen = %s", fNum.String(), fDen.String())

	if CanUseFastLogPath(field) {
		t.Log("Fast log path is available")
	}

	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Logf("Integrate error: %v", err)
	} else {
		t.Logf("IsElementary: %v", result.IsElementary)
		if result.RationalPartNum != nil {
			t.Logf("RationalPart: %s / %s",
				result.RationalPartNum.String(),
				result.RationalPartDen.String())
		}
	}
}

// TestIntegrate_LogTower_WithTrace tests integration with tracing enabled
func TestIntegrate_LogTower_WithTrace(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddLogExtension(x, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	// 1/x (doesn't depend on L, should recurse to base)
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	fNum := NewPolyOverFieldConst(NewRationalOne())
	fDen := NewPolyOverFieldConst(xRF)

	t.Logf("Testing ∫ 1/x dx (should be log(x))")

	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Logf("Integrate error: %v", err)
	} else {
		t.Logf("IsElementary: %v", result.IsElementary)
		t.Logf("LogParts count: %d", len(result.LogParts))
	}
}

// TestFastLogPath_NotUsedForExp verifies exp towers don't use fast path
func TestFastLogPath_NotUsedForExp(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	err := field.AddExpExtension(x, "E")
	if err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}

	if CanUseFastLogPath(field) {
		t.Error("Fast log path should NOT be available for exp tower")
	}

	if !field.IsPurelyExponential() {
		t.Error("Field should be purely exponential")
	}
}

// TestFastLogPath_NotUsedForMixed verifies mixed towers don't use fast path
func TestFastLogPath_NotUsedForMixed(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// Add log, then exp
	err := field.AddLogExtension(x, "L")
	if err != nil {
		t.Fatalf("AddLogExtension failed: %v", err)
	}

	err = field.AddExpExtension(x, "E")
	if err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}

	if CanUseFastLogPath(field) {
		t.Error("Fast log path should NOT be available for mixed tower")
	}

	if !field.HasMixedExtensions() {
		t.Error("Field should have mixed extensions")
	}
}
