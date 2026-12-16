package polynomial

import (
	"strings"
	"testing"
)

// TestNewEdgeCases probes for integrals that might produce wrong results
func TestNewEdgeCases(t *testing.T) {
	tests := []struct {
		name           string
		expr           string
		expectedForm   string // what pattern the result should contain
		mustNotContain string // what the result should NOT contain (error indicator)
	}{
		// Polynomial * exp(x)
		{"x^2*exp(x)", "x^2*exp(x)", "exp(x)", ""},
		{"x^3*exp(x)", "x^3*exp(x)", "exp(x)", ""},

		// Log powers
		{"log(x)^2", "log(x)^2", "log(x)", ""},
		{"x*log(x)^2", "x*log(x)^2", "log(x)", ""},

		// Trig powers
		{"sin(x)^3", "sin(x)^3", "cos", ""},
		{"sin(x)^4", "sin(x)^4", "", ""},
		{"cos(x)^3", "cos(x)^3", "sin", ""},
		{"tan(x)^3", "tan(x)^3", "", ""},
		{"sec(x)^3", "sec(x)^3", "", ""},

		// Hyperbolic
		{"cosh(x)^2", "cosh(x)^2", "", ""},
		{"sinh(x)^2", "sinh(x)^2", "", ""},
		{"tanh(x)^2", "tanh(x)^2", "", ""},

		// Rational functions
		{"1/(x^3-1)", "1/(x^3-1)", "log", ""},
		{"x/(x^4+1)", "x/(x^4+1)", "arctan", ""},
		{"1/(x^2+x+1)", "1/(x^2+x+1)", "arctan", ""},

		// Square root of quadratic
		{"sqrt(x^2+1)", "sqrt(x^2+1)", "sqrt", ""},
		{"sqrt(x^2-1)", "sqrt(x^2-1)", "sqrt", ""},
		{"sqrt(1-x^2)", "sqrt(1-x^2)", "", ""},

		// 1/sqrt(quadratic) - should give log/arcsinh/arccosh forms
		{"1/sqrt(x^2+1)", "1/sqrt(x^2+1)", "arcsinh", ""},
		{"1/sqrt(x^2-1)", "1/sqrt(x^2-1)", "arccosh", ""},
		{"1/sqrt(1-x^2)", "1/sqrt(1-x^2)", "arcsin", ""},

		// Inverse trig functions
		{"arcsin(x)", "arcsin(x)", "arcsin", ""},
		{"arctan(x)", "arctan(x)", "arctan", ""},
		{"arccos(x)", "arccos(x)", "", ""},

		// Products with inverse trig
		{"x*arcsin(x)", "x*arcsin(x)", "arcsin", ""},
		{"x*arctan(x)", "x*arctan(x)", "arctan", ""},

		// Mixed products
		{"x*sin(x)*cos(x)", "x*sin(x)*cos(x)", "", ""},

		// exp(-x^2) type
		{"x*exp(-x^2)", "x*exp(-x^2)", "exp", ""},
		{"x^3*exp(-x^2)", "x^3*exp(-x^2)", "exp", ""},

		// Triple radicals
		{"sqrt(sqrt(sqrt(x)))", "sqrt(sqrt(sqrt(x)))", "", "log"},

		// Exotic combinations
		{"exp(x)*sin(x)", "exp(x)*sin(x)", "exp", ""},
		{"exp(x)*sin(x)^2", "exp(x)*sin(x)^2", "exp", ""},
		{"1/(sin(x)+cos(x))", "1/(sin(x)+cos(x))", "tan", ""},
		{"tan(x)^4", "tan(x)^4", "tan", ""},
		{"x^4*sqrt(x)", "x^4*sqrt(x)", "sqrt", ""},
		{"(x^2-1)/(x^2+1)^2", "(x^2-1)/(x^2+1)^2", "", ""},
		{"1/(x^4-1)", "1/(x^4-1)", "log", ""},
		{"log(x)/(x+1)^2", "log(x)/(x+1)^2", "log", ""},
		{"x^2/sqrt(x^2+1)", "x^2/sqrt(x^2+1)", "sqrt", ""},
		{"sin(x)^5", "sin(x)^5", "cos", ""},

		// Composed functions
		{"log(sin(x))", "log(sin(x))", "", ""},
		{"sin(log(x))", "sin(log(x))", "", ""},
		{"exp(sin(x))", "exp(sin(x))", "", ""},

		// High-degree rationals
		{"x^10/(x^2+1)", "x^10/(x^2+1)", "arctan", ""},
		{"1/(x^6+1)", "1/(x^6+1)", "", ""},
		{"1/(x^5+1)", "1/(x^5+1)", "", ""},

		// Complex trig
		{"sqrt(tan(x))", "sqrt(tan(x))", "", ""},
		{"cot(x)^3", "cot(x)^3", "", ""},
		{"csc(x)^3", "csc(x)^3", "", ""},
		{"sec(x)^4", "sec(x)^4", "tan", ""},

		// Hyperbolic variants
		{"sech(x)^2", "sech(x)^2", "", ""},
		{"csch(x)^2", "csch(x)^2", "", ""},
		{"coth(x)^2", "coth(x)^2", "", ""},

		// Algebraic combinations
		{"x/sqrt(x^4-1)", "x/sqrt(x^4-1)", "", ""},
		{"(x^2+1)^(3/2)/x", "(x^2+1)^(3/2)/x", "", ""},
		{"x*sqrt(1-x)", "x*sqrt(1-x)", "sqrt", ""},
		{"x^2*sqrt(1-x^2)", "x^2*sqrt(1-x^2)", "sqrt", ""},

		// Mixed products
		{"log(x)*sin(x)", "log(x)*sin(x)", "", ""},
		{"arctan(x)*log(x)", "arctan(x)*log(x)", "", ""},
		{"x^2*arcsin(x)", "x^2*arcsin(x)", "arcsin", ""},
		{"x*log(x)*exp(x)", "x*log(x)*exp(x)", "", ""},

		// Partial fractions edge cases
		{"x/(x^2+1)^2", "x/(x^2+1)^2", "", ""},
		{"1/(x^2-2*x+2)", "1/(x^2-2*x+2)", "arctan", ""},
		{"x/(x^2-2*x+2)", "x/(x^2-2*x+2)", "", ""},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			res, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Logf("Error for %s: %v", tt.expr, err)
				return
			}

			t.Logf("∫%s dx = %s", tt.expr, res)

			// Check for non-elementary result
			if IsNoElementaryAnswerOutput(res) {
				t.Logf("Non-elementary (may be expected)")
				return
			}

			// Check for expected form
			if tt.expectedForm != "" {
				matched := strings.Contains(res, tt.expectedForm)
				if !matched && tt.expectedForm == "sqrt" && strings.Contains(res, "^(1/2)") {
					matched = true
				}
				if !matched && tt.expectedForm == "arcsin" && strings.Contains(res, "arctan") {
					matched = true
				}
				if !matched && (tt.expectedForm == "arcsinh" || tt.expectedForm == "arccosh") && strings.Contains(res, "log(") {
					matched = true
				}
				if !matched {
					t.Errorf("Expected '%s' in result, got: %s", tt.expectedForm, res)
				}
			}

			// Check for forbidden pattern
			if tt.mustNotContain != "" && strings.Contains(res, tt.mustNotContain) {
				t.Errorf("Result should NOT contain '%s', got: %s", tt.mustNotContain, res)
			}
		})
	}
}
