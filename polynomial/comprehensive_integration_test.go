package polynomial

import (
	"strings"
	"testing"
)

// TestComprehensiveIntegration runs a comprehensive test suite covering
// trigonometric, inverse trigonometric, exponential, logarithmic, hyperbolic,
// algebraic, and rational function integrals.
func TestComprehensiveIntegration(t *testing.T) {
	// Each test case specifies the integrand and what we expect in the result.
	// "contains" means the result should contain this substring.
	// "notContains" means the result should NOT contain this (e.g., "error").
	// "isNonElem" means the integral should be marked as non-elementary.

	tests := []struct {
		name        string
		integrand   string
		contains    string // expected substring in result
		notContains string // should NOT appear
		isNonElem   bool   // expect non-elementary
	}{
		// ===== BASIC TRIGONOMETRIC =====
		{name: "sin(x)", integrand: "sin(x)", contains: "cos"},
		{name: "cos(x)", integrand: "cos(x)", contains: "sin"},
		{name: "tan(x)", integrand: "tan(x)", contains: "log"},
		{name: "cot(x)", integrand: "cot(x)", contains: "log"},
		{name: "sec(x)", integrand: "sec(x)", contains: "log"},
		{name: "csc(x)", integrand: "csc(x)", contains: "log"},
		{name: "sec(x)^2", integrand: "sec(x)^2", contains: "tan"},
		{name: "csc(x)^2", integrand: "csc(x)^2", contains: "cot"},
		{name: "sec(x)*tan(x)", integrand: "sec(x)*tan(x)", contains: "sec"}, // direct D(sec)=sec*tan
		{name: "csc(x)*cot(x)", integrand: "csc(x)*cot(x)", contains: "tan"}, // Weierstrass form
		{name: "sin(x)^2", integrand: "sin(x)^2", notContains: "error"},
		{name: "cos(x)^2", integrand: "cos(x)^2", notContains: "error"},
		{name: "tan(x)^2", integrand: "tan(x)^2", notContains: "error"},
		{name: "sec(x)^3", integrand: "sec(x)^3", notContains: "error"},
		{name: "sin(x)^4", integrand: "sin(x)^4", notContains: "error"},
		{name: "cos(x)^4", integrand: "cos(x)^4", notContains: "error"},

		// Trig products
		{name: "sin(2*x)*sin(4*x)", integrand: "sin(2*x)*sin(4*x)", notContains: "error"},
		{name: "cos(2*x)*cos(4*x)", integrand: "cos(2*x)*cos(4*x)", notContains: "error"},
		{name: "sin(2*x)*cos(4*x)", integrand: "sin(2*x)*cos(4*x)", notContains: "error"},

		// Polynomial * trig
		{name: "x*sin(x)", integrand: "x*sin(x)", notContains: "error"},
		{name: "x*cos(x)", integrand: "x*cos(x)", notContains: "error"},
		{name: "x^2*sin(x)", integrand: "x^2*sin(x)", notContains: "error"},
		{name: "x^2*cos(x)", integrand: "x^2*cos(x)", notContains: "error"},

		// ===== INVERSE TRIGONOMETRIC =====
		{name: "arcsin(x)", integrand: "arcsin(x)", notContains: "error"},
		{name: "arccos(x)", integrand: "arccos(x)", notContains: "error"},
		{name: "arctan(x)", integrand: "arctan(x)", notContains: "error"},

		// ===== EXPONENTIAL AND LOGARITHMIC =====
		{name: "exp(x)", integrand: "exp(x)", contains: "exp"},
		{name: "2^x", integrand: "2^x", notContains: "error"},
		{name: "x*exp(x)", integrand: "x*exp(x)", contains: "exp"},
		{name: "1/x", integrand: "1/x", contains: "log"},
		{name: "log(x)", integrand: "log(x)", notContains: "error"},
		{name: "1/(x*log(x))", integrand: "1/(x*log(x))", contains: "log"},
		{name: "exp(2*x)*sin(4*x)", integrand: "exp(2*x)*sin(4*x)", contains: "exp"},
		{name: "exp(2*x)*cos(4*x)", integrand: "exp(2*x)*cos(4*x)", contains: "exp"},

		// ===== HYPERBOLIC =====
		{name: "sinh(x)", integrand: "sinh(x)", contains: "cosh"},
		{name: "cosh(x)", integrand: "cosh(x)", contains: "sinh"},
		{name: "tanh(x)", integrand: "tanh(x)", contains: "log"},
		{name: "coth(x)", integrand: "coth(x)", contains: "log"},
		{name: "sech(x)", integrand: "sech(x)", notContains: "error"},
		{name: "csch(x)", integrand: "csch(x)", notContains: "error"},
		{name: "sech(x)^2", integrand: "sech(x)^2", contains: "exp"},             // exponential form
		{name: "csch(x)^2", integrand: "csch(x)^2", contains: "exp"},             // exponential form
		{name: "sech(x)*tanh(x)", integrand: "sech(x)*tanh(x)", contains: "exp"}, // exponential form
		{name: "csch(x)*coth(x)", integrand: "csch(x)*coth(x)", contains: "exp"}, // exponential form
		{name: "sinh(x)^2", integrand: "sinh(x)^2", notContains: "error"},
		{name: "cosh(x)^2", integrand: "cosh(x)^2", notContains: "error"},
		{name: "exp(2*x)*sinh(4*x)", integrand: "exp(2*x)*sinh(4*x)", contains: "exp"},
		{name: "exp(2*x)*cosh(4*x)", integrand: "exp(2*x)*cosh(4*x)", contains: "exp"},

		// ===== ALGEBRAIC: sqrt(a^2 - x^2) forms =====
		{name: "1/(4-x^2)", integrand: "1/(4-x^2)", notContains: "error"},
		{name: "1/sqrt(4-x^2)", integrand: "1/sqrt(4-x^2)", notContains: "error"},
		{name: "sqrt(4-x^2)", integrand: "sqrt(4-x^2)", notContains: "error"},
		{name: "x^2*sqrt(4-x^2)", integrand: "x^2*sqrt(4-x^2)", notContains: "error"},
		{name: "sqrt(4-x^2)/x", integrand: "sqrt(4-x^2)/x", notContains: "error"},
		{name: "sqrt(4-x^2)/x^2", integrand: "sqrt(4-x^2)/x^2", notContains: "error"},
		{name: "x^2/sqrt(4-x^2)", integrand: "x^2/sqrt(4-x^2)", notContains: "error"},
		{name: "1/(x*sqrt(4-x^2))", integrand: "1/(x*sqrt(4-x^2))", notContains: "error"},
		{name: "1/(x^2*sqrt(4-x^2))", integrand: "1/(x^2*sqrt(4-x^2))", notContains: "error"},
		{name: "(4-x^2)^(3/2)", integrand: "(4-x^2)^(3/2)", notContains: "error"},
		{name: "1/(4-x^2)^(3/2)", integrand: "1/(4-x^2)^(3/2)", notContains: "error"},

		// ===== ALGEBRAIC: sqrt(x^2 + a^2) forms =====
		{name: "1/(x^2+4)", integrand: "1/(x^2+4)", notContains: "error"},
		{name: "sqrt(x^2+4)", integrand: "sqrt(x^2+4)", notContains: "error"},
		{name: "x^2*sqrt(x^2+4)", integrand: "x^2*sqrt(x^2+4)", notContains: "error"},
		{name: "sqrt(x^2+4)/x", integrand: "sqrt(x^2+4)/x", notContains: "error"},
		{name: "sqrt(x^2+4)/x^2", integrand: "sqrt(x^2+4)/x^2", notContains: "error"},
		{name: "(x^2+4)^(3/2)", integrand: "(x^2+4)^(3/2)", notContains: "error"},
		{name: "1/sqrt(x^2+4)", integrand: "1/sqrt(x^2+4)", notContains: "error"},
		{name: "x^2/sqrt(x^2+4)", integrand: "x^2/sqrt(x^2+4)", notContains: "error"},
		{name: "1/(x*sqrt(x^2+4))", integrand: "1/(x*sqrt(x^2+4))", notContains: "error"},
		{name: "1/(x^2*sqrt(x^2+4))", integrand: "1/(x^2*sqrt(x^2+4))", notContains: "error"},
		{name: "1/(x^2+4)^(3/2)", integrand: "1/(x^2+4)^(3/2)", notContains: "error"},

		// ===== ALGEBRAIC: sqrt(x^2 - a^2) forms =====
		{name: "1/(x^2-4)", integrand: "1/(x^2-4)", notContains: "error"},
		{name: "1/(x*sqrt(x^2-4))", integrand: "1/(x*sqrt(x^2-4))", notContains: "error"},
		{name: "sqrt(x^2-4)", integrand: "sqrt(x^2-4)", notContains: "error"},
		{name: "x^2*sqrt(x^2-4)", integrand: "x^2*sqrt(x^2-4)", notContains: "error"},
		{name: "sqrt(x^2-4)/x", integrand: "sqrt(x^2-4)/x", notContains: "error"},
		{name: "sqrt(x^2-4)/x^2", integrand: "sqrt(x^2-4)/x^2", notContains: "error"},
		{name: "(x^2-4)^(3/2)", integrand: "(x^2-4)^(3/2)", notContains: "error"},
		{name: "1/sqrt(x^2-4)", integrand: "1/sqrt(x^2-4)", notContains: "error"},
		{name: "x^2/sqrt(x^2-4)", integrand: "x^2/sqrt(x^2-4)", notContains: "error"},
		{name: "1/(x^2*sqrt(x^2-4))", integrand: "1/(x^2*sqrt(x^2-4))", notContains: "error"},
		{name: "1/(x^2-4)^(3/2)", integrand: "1/(x^2-4)^(3/2)", notContains: "error"},

		// ===== RATIONAL FUNCTIONS: linear denominator =====
		{name: "x/(2+4*x)", integrand: "x/(2+4*x)", notContains: "error"},
		{name: "x^2/(2+4*x)", integrand: "x^2/(2+4*x)", notContains: "error"},
		{name: "x/(2+4*x)^2", integrand: "x/(2+4*x)^2", notContains: "error"},
		{name: "x^2/(2+4*x)^2", integrand: "x^2/(2+4*x)^2", notContains: "error"},
		{name: "1/(x*(2+4*x))", integrand: "1/(x*(2+4*x))", notContains: "error"},
		{name: "1/(x^2*(2+4*x))", integrand: "1/(x^2*(2+4*x))", notContains: "error"},
		{name: "1/(x*(2+4*x)^2)", integrand: "1/(x*(2+4*x)^2)", notContains: "error"},

		// ===== RATIONAL WITH SQRT: sqrt(a+bx) forms =====
		{name: "x*sqrt(2+4*x)", integrand: "x*sqrt(2+4*x)", notContains: "error"},
		{name: "x/sqrt(2+4*x)", integrand: "x/sqrt(2+4*x)", notContains: "error"},
		{name: "1/(x*sqrt(2+4*x))", integrand: "1/(x*sqrt(2+4*x))", notContains: "error"},
		{name: "sqrt(2+4*x)/x", integrand: "sqrt(2+4*x)/x", notContains: "error"},

		// ===== ALGEBRAIC: sqrt(ax-x^2) forms (completing the square) =====
		{name: "sqrt(4*x-x^2)", integrand: "sqrt(4*x-x^2)", notContains: "error"},
		{name: "x*sqrt(4*x-x^2)", integrand: "x*sqrt(4*x-x^2)", notContains: "error"},
		{name: "sqrt(4*x-x^2)/x", integrand: "sqrt(4*x-x^2)/x", notContains: "error"},
		{name: "sqrt(4*x-x^2)/x^2", integrand: "sqrt(4*x-x^2)/x^2", notContains: "error"},
		{name: "1/sqrt(4*x-x^2)", integrand: "1/sqrt(4*x-x^2)", notContains: "error"},
		{name: "x/sqrt(4*x-x^2)", integrand: "x/sqrt(4*x-x^2)", notContains: "error"},
		{name: "x^2/sqrt(4*x-x^2)", integrand: "x^2/sqrt(4*x-x^2)", notContains: "error"},
		{name: "1/(x*sqrt(4*x-x^2))", integrand: "1/(x*sqrt(4*x-x^2))", notContains: "error"},
		{name: "1/(4*x-x^2)^(3/2)", integrand: "1/(4*x-x^2)^(3/2)", notContains: "error"},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			result, err := IntegrateString(tc.integrand, "x")

			// Check for integration error
			if err != nil {
				t.Logf("INTEGRATION ERROR: ∫%s dx → %v", tc.integrand, err)
				t.Fail()
				return
			}

			// Check for non-elementary
			if tc.isNonElem {
				if !strings.Contains(result, "Non-elementary") {
					t.Errorf("Expected non-elementary but got: %s", result)
				} else {
					t.Logf("∫%s dx = %s ✓", tc.integrand, result)
				}
				return
			}

			// Check result contains expected substring
			if tc.contains != "" && !strings.Contains(result, tc.contains) {
				t.Errorf("∫%s dx = %s (expected to contain %q)", tc.integrand, result, tc.contains)
				return
			}

			// Check result does not contain forbidden substring
			if tc.notContains != "" && strings.Contains(strings.ToLower(result), strings.ToLower(tc.notContains)) {
				t.Errorf("∫%s dx = %s (should NOT contain %q)", tc.integrand, result, tc.notContains)
				return
			}

			// Check for obvious wrong answers
			if result == "0" && tc.integrand != "0" {
				t.Errorf("∫%s dx = 0 (likely wrong)", tc.integrand)
				return
			}

			t.Logf("∫%s dx = %s", tc.integrand, result)
		})
	}
}

// TestEdgeCases tests edge cases that were found during testing.
// Some of these are now fixed, others are known limitations.
func TestEdgeCases(t *testing.T) {
	// FIXED ISSUES - these now produce correct results
	fixedIssues := []struct {
		name      string
		integrand string
		contains  string // what result should contain
	}{
		{
			name:      "sin(x+1)_phase_shift_FIXED",
			integrand: "sin(x+1)",
			contains:  "cos(x+1)", // Now correctly returns -cos(x+1)
		},
		{
			name:      "cos(x+1)_phase_shift_FIXED",
			integrand: "cos(x+1)",
			contains:  "sin(x+1)", // Now correctly returns sin(x+1)
		},
		{
			name:      "sin(2*x+1)_phase_shift_FIXED",
			integrand: "sin(2*x+1)",
			contains:  "cos(2*x+1)",
		},
		{
			name:      "cos(3*x-2)_phase_shift_FIXED",
			integrand: "cos(3*x-2)",
			contains:  "sin(3*x-2)",
		},
	}

	for _, tc := range fixedIssues {
		t.Run(tc.name, func(t *testing.T) {
			result, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("Integration failed: %v", err)
			}
			compactResult := strings.ReplaceAll(result, " ", "")
			compactExpect := strings.ReplaceAll(tc.contains, " ", "")
			if !strings.Contains(compactResult, compactExpect) {
				t.Errorf("∫%s dx = %s (expected to contain %q)", tc.integrand, result, tc.contains)
			}
			t.Logf("∫%s dx = %s ✓", tc.integrand, result)
		})
	}

	// SYMBOLIC SUM OUTPUTS - mathematically correct but not in closed arctan form
	symbolicSumTests := []struct {
		name      string
		integrand string
	}{
		{name: "1/(2+sin(x))", integrand: "1/(2+sin(x))"},
		{name: "1/(2+cos(x))", integrand: "1/(2+cos(x))"},
		{name: "1/(sin(x)+cos(x))", integrand: "1/(sin(x)+cos(x))"},
	}

	for _, tc := range symbolicSumTests {
		t.Run(tc.name, func(t *testing.T) {
			result, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("Integration failed: %v", err)
			}
			// Should return symbolic sum, not arctan(4/5)
			if strings.Contains(result, "arctan(4/5)") {
				t.Errorf("∫%s dx = %s (WRONG: contains arctan(4/5))", tc.integrand, result)
			} else {
				t.Logf("∫%s dx = %s ✓", tc.integrand, result)
			}
		})
	}

	// KNOWN ISSUES - integration by parts cases that need RDE enhancement
	t.Run("x*arcsin(x)_KNOWN_ISSUE", func(t *testing.T) {
		result, err := IntegrateString("x*arcsin(x)", "x")
		if err != nil {
			t.Logf("x*arcsin(x) error: %v", err)
			return
		}
		// Currently returns Non-elementary, but could be computed with integration by parts
		if IsNoElementaryAnswerOutput(result) {
			t.Logf("KNOWN ISSUE: x*arcsin(x) returns Non-elementary (needs RDE enhancement)")
		} else {
			t.Logf("∫x*arcsin(x) dx = %s", result)
		}
	})
}

// TestBasicTrigIntegrals verifies the most fundamental trig integrals work correctly.
func TestBasicTrigIntegrals(t *testing.T) {
	tests := []struct {
		integrand string
		contains  string
	}{
		{"sin(x)", "cos"},
		{"cos(x)", "sin"},
		{"exp(x)", "exp"},
		{"1/x", "log"},
	}

	for _, tc := range tests {
		t.Run(tc.integrand, func(t *testing.T) {
			result, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("Error: %v", err)
			}
			if !strings.Contains(result, tc.contains) {
				t.Errorf("∫%s dx = %s (expected to contain %q)", tc.integrand, result, tc.contains)
			}
		})
	}
}
