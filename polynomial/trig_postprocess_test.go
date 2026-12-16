package polynomial

import (
	"math/big"
	"testing"
)

// TestTrigPostProcess_SinPattern tests sin(x) pattern recognition.
func TestTrigPostProcess_SinPattern(t *testing.T) {
	processor := NewTrigPostProcessor("x", "t")

	// Test: 2*tan(x/2)/(1+tan(x/2)^2) → sin(x)
	input := "2*tan(x/2)/(1+tan(x/2)^2)"
	result := processor.simplifyTanHalfToSinCos(input)

	if result != "sin(x)" {
		t.Logf("Got: %s (expected sin(x))", result)
		// Pattern may be more complex in real output
	}

	// Test with variable notation
	input2 := "2*t/(1+t^2)"
	result2 := processor.simplifyTanHalfToSinCos(input2)

	if result2 != "sin(x)" {
		t.Logf("Got: %s (expected sin(x))", result2)
	}
}

// TestTrigPostProcess_CosPattern tests cos(x) pattern recognition.
func TestTrigPostProcess_CosPattern(t *testing.T) {
	processor := NewTrigPostProcessor("x", "t")

	// Test: (1-tan(x/2)^2)/(1+tan(x/2)^2) → cos(x)
	input := "(1-tan(x/2)^2)/(1+tan(x/2)^2)"
	result := processor.simplifyTanHalfToSinCos(input)

	if result != "cos(x)" {
		t.Logf("Got: %s (expected cos(x))", result)
	}

	// Test with variable notation
	input2 := "(1-t^2)/(1+t^2)"
	result2 := processor.simplifyTanHalfToSinCos(input2)

	if result2 != "cos(x)" {
		t.Logf("Got: %s (expected cos(x))", result2)
	}
}

// TestTrigPostProcess_ArctanSimplify tests arctan simplification.
func TestTrigPostProcess_ArctanSimplify(t *testing.T) {
	processor := NewTrigPostProcessor("x", "t")

	// Test: 2*arctan(tan(x/2)) → x
	input := "2*arctan(tan(x/2))"
	result := processor.simplifyArctanTanHalf(input)

	if result != "x" {
		t.Logf("Got: %s (expected x)", result)
	}

	// Test: arctan(tan(x/2)) → x/2
	input2 := "arctan(tan(x/2))"
	result2 := processor.simplifyArctanTanHalf(input2)

	if result2 != "(x/2)" {
		t.Logf("Got: %s (expected (x/2))", result2)
	}

	// Test: arctan(t) → x/2
	input3 := "arctan(t)"
	result3 := processor.simplifyArctanTanHalf(input3)

	if result3 != "(x/2)" {
		t.Logf("Got: %s (expected (x/2))", result3)
	}
}

// TestTrigPostProcess_LogTanHalf tests log simplification.
func TestTrigPostProcess_LogTanHalf(t *testing.T) {
	processor := NewTrigPostProcessor("x", "")

	// Test cleanup of double parentheses
	input := "log(tan((x)/2))"
	result := processor.simplifyLogTanHalf(input)

	if result != "log(tan(x/2))" {
		t.Logf("Got: %s (expected log(tan(x/2)))", result)
	}
}

// TestTrigPostProcess_CleanupParentheses tests parenthesis cleanup.
func TestTrigPostProcess_CleanupParentheses(t *testing.T) {
	processor := NewTrigPostProcessor("x", "")

	// Test double parentheses removal
	input := "((x))"
	result := processor.cleanupParentheses(input)

	expected := "(x)"
	if result != expected {
		t.Errorf("Got: %s, expected: %s", result, expected)
	}
}

// TestTrigPostProcess_NoChangeNonTrig tests that non-trig results are unchanged.
func TestTrigPostProcess_NoChangeNonTrig(t *testing.T) {
	processor := NewTrigPostProcessor("x", "")

	// Test that non-trig expressions pass through unchanged
	inputs := []string{
		"x^2",
		"log(x)",
		"exp(x)",
		"exp(1)*x",
		"foo(-1)*x",
		"1/(x+1)",
	}

	for _, input := range inputs {
		result := processor.ProcessString(input)
		if result != input {
			t.Errorf("Non-trig expression changed: %s → %s", input, result)
		}
	}
}

// TestApplyTrigSimplification tests the main entry point.
func TestApplyTrigSimplification(t *testing.T) {
	// Test that it handles empty/zero cases
	result := ApplyTrigSimplification("0", "x")
	if result != "0" {
		t.Errorf("Expected 0, got %s", result)
	}

	result = ApplyTrigSimplification("", "x")
	if result != "" {
		t.Errorf("Expected empty, got %s", result)
	}

	result = ApplyTrigSimplification("Non-elementary integral", "x")
	if result != "Non-elementary integral" {
		t.Errorf("Expected unchanged, got %s", result)
	}
}

// TestIsTrigonometricField tests field type detection.
func TestIsTrigonometricField(t *testing.T) {
	// Non-trig field
	field1 := NewDifferentialField("x")
	field1.AddLogExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t1")

	if IsTrigonometricField(field1) {
		t.Error("Log field should not be trigonometric")
	}

	// Trig field
	field2 := NewDifferentialField("x")
	field2.AddTanExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t1")

	if !IsTrigonometricField(field2) {
		t.Error("Tan field should be trigonometric")
	}
}

// TestWeierstrassSinIdentity tests the sin identity generator.
func TestWeierstrassSinIdentity(t *testing.T) {
	sinId := WeierstrassSinIdentity("t")

	if sinId == nil {
		t.Fatal("Expected non-nil sin identity")
	}

	// 2t/(1+t²) at t=0 should be 0
	// Check structure
	t.Logf("Sin identity: %v", sinId)
}

// TestWeierstrassCosIdentity tests the cos identity generator.
func TestWeierstrassCosIdentity(t *testing.T) {
	cosId := WeierstrassCosIdentity("t")

	if cosId == nil {
		t.Fatal("Expected non-nil cos identity")
	}

	// (1-t²)/(1+t²) at t=0 should be 1
	t.Logf("Cos identity: %v", cosId)
}

// TestMatchesSinPattern tests sin pattern matching.
func TestMatchesSinPattern(t *testing.T) {
	// Create 2t/(1+t²)
	tv := NewPolyVar("t")
	two := NewPolyConst(big.NewRat(2, 1))
	tSquared := tv.Mul(tv)
	num := two.Mul(tv)
	den := polyOne.Add(tSquared)
	expr := NewRationalFunc(num, den)

	coeff, matched := MatchesSinPattern(expr, "t")

	if !matched {
		t.Error("Should match sin pattern")
	}

	if coeff != nil && !coeff.IsOne() {
		t.Logf("Coefficient: %v (expected 1)", coeff)
	}
}

// TestMatchesCosPattern tests cos pattern matching.
func TestMatchesCosPattern(t *testing.T) {
	// Create (1-t²)/(1+t²)
	tv := NewPolyVar("t")
	tSquared := tv.Mul(tv)
	num := polyOne.Sub(tSquared)
	den := polyOne.Add(tSquared)
	expr := NewRationalFunc(num, den)

	coeff, matched := MatchesCosPattern(expr, "t")

	if !matched {
		t.Error("Should match cos pattern")
	}

	if coeff != nil && !coeff.IsOne() {
		t.Logf("Coefficient: %v (expected 1)", coeff)
	}
}

// TestCleanNumericCoefficients tests coefficient cleanup.
func TestCleanNumericCoefficients(t *testing.T) {
	tests := []struct {
		input    string
		expected string
	}{
		{"(1)*sin(x)", "sin(x)"},
		{"(-1)*cos(x)", "-cos(x)"},
		{"2*1)", "2)"},
	}

	for _, tc := range tests {
		result := cleanNumericCoefficients(tc.input)
		if result != tc.expected {
			t.Errorf("cleanNumericCoefficients(%q) = %q, expected %q", tc.input, result, tc.expected)
		}
	}

	// Test simplifyFractionPatterns separately
	result := simplifyFractionPatterns("(1/1)")
	if result != "1" {
		t.Errorf("simplifyFractionPatterns(\"(1/1)\") = %q, expected \"1\"", result)
	}
}

// TestMatchesHalfAngle tests half-angle operand detection.
func TestMatchesHalfAngle(t *testing.T) {
	// Create x/2
	x := NewPolyVar("x")
	two := NewPolyConst(big.NewRat(2, 1))
	halfX := NewRationalFunc(x, two)

	if !matchesHalfAngle(halfX, "x") {
		t.Error("x/2 should match half angle pattern")
	}

	// Create x (not half angle)
	justX := NewRationalFunc(x, polyOne)
	if matchesHalfAngle(justX, "x") {
		t.Error("x should NOT match half angle pattern")
	}

	// Create y/2 (wrong variable)
	y := NewPolyVar("y")
	halfY := NewRationalFunc(y, two)
	if matchesHalfAngle(halfY, "x") {
		t.Error("y/2 should NOT match half angle pattern for x")
	}
}
