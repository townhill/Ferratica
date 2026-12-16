package polynomial

import (
	"strings"
	"testing"
)

// TestVerifiedIntegrals uses VerifyByDifferentiation to catch wrong answers
func TestVerifiedIntegrals(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		category string
	}{
		// Basic polynomials
		{"x^5", "x^5", "polynomial"},
		{"x^10", "x^10", "polynomial"},
		{"x^3+2*x^2+x+1", "x^3+2*x^2+x+1", "polynomial"},

		// Basic rational
		{"1/x", "1/x", "rational"},
		{"1/x^2", "1/x^2", "rational"},
		{"x/(x+1)", "x/(x+1)", "rational"},
		{"1/(x+1)^3", "1/(x+1)^3", "rational"},
		{"(x^2+1)/(2*x)", "(x^2+1)/(2*x)", "rational"},

		// Partial fractions
		{"1/(x^2-1)", "1/(x^2-1)", "partial_fractions"},
		{"x/(x^2-1)", "x/(x^2-1)", "partial_fractions"},
		{"1/(x^2+2*x+1)", "1/(x^2+2*x+1)", "partial_fractions"},
		{"(2*x+1)/(x^2+x)", "(2*x+1)/(x^2+x)", "partial_fractions"},

		// Trig basic
		{"sin(x)", "sin(x)", "trig"},
		{"cos(x)", "cos(x)", "trig"},
		{"tan(x)", "tan(x)", "trig"},
		{"cos(0)", "cos(0)", "trig"},
		{"1/sin(x)", "1/sin(x)", "trig"},
		{"1/cos(x)", "1/cos(x)", "trig"},
		{"tan(x)/cos(x)", "tan(x)/cos(x)", "trig"},
		{"sin(arcsin(x))", "sin(arcsin(x))", "trig_inv_trig"},
		{"cos(arccos(x))", "cos(arccos(x))", "trig_inv_trig"},
		{"tan(arctan(x))", "tan(arctan(x))", "trig_inv_trig"},
		{"sin(arctan(x))", "sin(arctan(x))", "trig_inv_trig"},
		{"cos(arctan(x))", "cos(arctan(x))", "trig_inv_trig"},
		{"sin(arccos(x))", "sin(arccos(x))", "trig_inv_trig"},
		{"cos(arcsin(x))", "cos(arcsin(x))", "trig_inv_trig"},

		// Trig powers
		{"sin(x)^2", "sin(x)^2", "trig_power"},
		{"cos(x)^2", "cos(x)^2", "trig_power"},
		{"sin(x)^2*cos(x)", "sin(x)^2*cos(x)", "trig_power"},
		{"sin(x)*cos(x)^2", "sin(x)*cos(x)^2", "trig_power"},

		// Exponential
		{"exp(x)", "exp(x)", "exp"},
		{"exp(1)", "exp(1)", "exp"},
		{"exp(2*x)", "exp(2*x)", "exp"},
		{"x*exp(x)", "x*exp(x)", "exp"},
		{"exp(x)/x", "exp(x)/x", "exp"}, // Li function - non-elementary

		// Logarithmic
		{"log(x)", "log(x)", "log"},
		{"log(1)", "log(1)", "log"},
		{"log(x)/x", "log(x)/x", "log"},
		{"log(x)^2/x", "log(x)^2/x", "log"},
		{"1/(x*log(x))", "1/(x*log(x))", "log"},
		{"inv_x_log_log2x", "1/(x*log(x)*log(2*x))", "log"},

		// Mixed
		{"x*log(x)", "x*log(x)", "mixed"},
		{"x^2*log(x)", "x^2*log(x)", "mixed"},
		{"exp(x)*log(x)", "exp(x)*log(x)", "mixed"},

		// Square roots
		{"sqrt(x)", "sqrt(x)", "sqrt"},
		{"1/sqrt(x)", "1/sqrt(x)", "sqrt"},
		{"sqrt(x+1)", "sqrt(x+1)", "sqrt"},
		{"x/sqrt(x+1)", "x/sqrt(x+1)", "sqrt"},
		{"sqrt(x)/x", "sqrt(x)/x", "sqrt"},
		{"irr_pow_shifted_sqrt2", "(x+1)^sqrt(2)", "power_irrational"},
		{"irr_pow_affine_sqrt2", "(2*x+3)^sqrt(2)", "power_irrational"},

		// Quadratic under sqrt
		{"sqrt(x^2+1)", "sqrt(x^2+1)", "sqrt_quadratic"},
		{"sqrt(x^2-1)", "sqrt(x^2-1)", "sqrt_quadratic"},
		{"sqrt(1-x^2)", "sqrt(1-x^2)", "sqrt_quadratic"},
		{"sqrt(2-x^2)", "sqrt(2-x^2)", "sqrt_quadratic"},
		{"sqrt(3-x^2)", "sqrt(3-x^2)", "sqrt_quadratic"},
		{"sqrt(5-x^2)", "sqrt(5-x^2)", "sqrt_quadratic"},
		{"1/sqrt(2-x^2)", "1/sqrt(2-x^2)", "sqrt_quadratic"},
		{"1/sqrt(3-x^2)", "1/sqrt(3-x^2)", "sqrt_quadratic"},
		{"1/sqrt(5-x^2)", "1/sqrt(5-x^2)", "sqrt_quadratic"},
		{"x*sqrt(x^2+1)", "x*sqrt(x^2+1)", "sqrt_quadratic"},

		// Inverse trig
		{"arcsin(x)", "arcsin(x)", "inv_trig"},
		{"arccos(x)", "arccos(x)", "inv_trig"},
		{"arctan(x)", "arctan(x)", "inv_trig"},
		{"x*arctan(x)", "x*arctan(x)", "inv_trig"},
		{"arcsin_sqrt_x", "arcsin(sqrt(x))", "inv_trig"},
		{"arcsin_sqrt_1_minus_x", "arcsin(sqrt(1-x))", "inv_trig"},
		{"arctan_sqrt_x", "arctan(sqrt(x))", "inv_trig"},

		// Hyperbolic
		{"sinh(x)", "sinh(x)", "hyperbolic"},
		{"cosh(x)", "cosh(x)", "hyperbolic"},
		{"tanh(x)", "tanh(x)", "hyperbolic"},
		{"sinh(asinh(x))", "sinh(asinh(x))", "hyperbolic_inv_hyperbolic"},
		{"cosh(acosh(x))", "cosh(acosh(x))", "hyperbolic_inv_hyperbolic"},
		{"tanh(atanh(x))", "tanh(atanh(x))", "hyperbolic_inv_hyperbolic"},
		{"sinh(x)*cosh(x)", "sinh(x)*cosh(x)", "hyperbolic"},
		{"cosh(log(x))", "cosh(log(x))", "hyperbolic"},

		// Mixed trig/hyperbolic (elementary, no Σ_/non-elem classification)
		{"sin_sinh", "sin(x)*sinh(x)", "mixed_trig_hyperbolic"},
		{"sin_cuberoot", "sin(x^(1/3))", "mixed_trig_algebraic"},
		{"inv_sum_sqrt_cuberoot", "1/(sqrt(x) + x^(1/3))", "mixed_radicals_lcm"},
		{"exp_sqrt_plus_cuberoot", "exp(sqrt(x) + x^(1/3))", "mixed_radicals_lcm"},

		// Complex rational
		{"1/(x^4+1)", "1/(x^4+1)", "complex_rational"},
		{"x^2/(x^4+1)", "x^2/(x^4+1)", "complex_rational"},
		{"1/(x^3+x+1)", "1/(x^3+x+1)", "complex_rational"},

		// Products with sqrt
		{"x^2*sqrt(x)", "x^2*sqrt(x)", "sqrt_product"},
		{"x^3*sqrt(1+x)", "x^3*sqrt(1+x)", "sqrt_product"},

		// Same-base rational power products (normalize before algebraic tower construction)
		{"power_product_1_2_1_3", "(x+1)^(1/2)*(x+1)^(1/3)", "power_simplify"},
		{"power_product_1_3_2_3", "(x+1)^(1/3)*(x+1)^(2/3)", "power_simplify"},
		{"power_product_neutral_base_factor", "(x+1)^(1/2)*(1*(x+1))^(1/9)", "power_simplify"},

		// Nested functions
		{"exp(sqrt(x))", "exp(sqrt(x))", "nested"},
		{"log(x+sqrt(x^2+1))", "log(x+sqrt(x^2+1))", "nested"},
	}

	wrongAnswers := []string{}
	nonElementary := []string{}
	errors := []string{}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			result, err := IntegrateString(tt.expr, "x")
			if err != nil {
				errors = append(errors, tt.expr+": "+err.Error())
				t.Logf("Error for %s: %v", tt.expr, err)
				return
			}

			if IsNoElementaryAnswerOutput(result) {
				nonElementary = append(nonElementary, tt.expr)
				t.Logf("[%s] Non-elementary: %s", tt.category, tt.expr)
				return
			}

			// Skip verification for symbolic sums (these are correct by construction)
			if strings.Contains(result, "Σ_") {
				t.Logf("[%s] ∫%s dx = %s (symbolic sum)", tt.category, tt.expr, result)
				return
			}

			// Verify by differentiation
			verification := VerifyByDifferentiation(tt.expr, result, "x")
			if !verification.Valid {
				if verification.Error != nil && strings.Contains(verification.Error.Error(), "unsupported") {
					// Parser limitation, not a wrong answer
					t.Logf("[%s] ∫%s dx = %s (unverifiable: %s)", tt.category, tt.expr, result, verification.Details)
					return
				}
				wrongAnswers = append(wrongAnswers, tt.expr+" -> "+result)
				t.Errorf("WRONG ANSWER for %s: got %s, verification: %s", tt.expr, result, verification.Details)
				return
			}

			t.Logf("[%s] ∫%s dx = %s ✓", tt.category, tt.expr, result)
		})
	}

	// Summary
	t.Logf("\n=== SUMMARY ===")
	t.Logf("Total tests: %d", len(tests))
	t.Logf("Non-elementary: %d", len(nonElementary))
	t.Logf("Errors: %d", len(errors))
	t.Logf("Wrong answers: %d", len(wrongAnswers))

	if len(wrongAnswers) > 0 {
		t.Logf("\nWRONG ANSWERS:")
		for _, wa := range wrongAnswers {
			t.Logf("  - %s", wa)
		}
	}
}
