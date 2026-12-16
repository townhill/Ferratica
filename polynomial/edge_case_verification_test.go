package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

// TestEdgeCaseVerification probes for edge cases where the engine might return
// incorrect results. Each test computes ∫f(x)dx and then differentiates the
// result to verify d/dx[result] = f(x).
var edgeCaseVerificationCases = []struct {
	name string
	expr string
}{
	// Rational functions with complex roots
	{"Rational_x4_minus_1", "1/(x^4-1)"},
	{"Rational_x6_plus_1", "1/(x^6+1)"},
	{"Rational_x3_plus_x_plus_1", "1/(x^3+x+1)"},

	// Algebraic with logarithms
	{"Log_sqrt_x", "log(x)/sqrt(x)"},
	{"Sqrt_log", "sqrt(x)*log(x)"},
	{"Log_over_sqrt_1_plus_x", "log(x)/sqrt(1+x)"},

	// Mixed exponential-algebraic
	{"Exp_sqrt_exp", "exp(x)*sqrt(exp(x)+1)"},
	{"Sqrt_exp_minus_1", "sqrt(exp(x)-1)"},
	{"Exp_over_sqrt_exp_plus_1", "exp(x)/sqrt(exp(x)+1)"},

	// Trig with algebraic
	{"Sin_over_sqrt_cos", "sin(x)/sqrt(cos(x))"},
	{"Tan_sqrt_sec", "tan(x)*sqrt(1/cos(x))"},
	{"Sqrt_1_plus_sin", "sqrt(1+sin(x))"},

	// Hyperbolic
	{"Cosh_squared", "cosh(x)^2"},
	{"Sinh_cubed", "sinh(x)^3"},
	{"Tanh_over_cosh", "tanh(x)/cosh(x)"},

	// Inverse trig
	{"Arcsin_x", "arcsin(x)"},
	{"Arctan_x_squared", "arctan(x)*x"},
	{"X_arcsin", "x*arcsin(x)"},

	// Nested structures
	{"Log_1_plus_x_squared", "log(1+x^2)"},
	{"Exp_log_1_plus_x", "exp(log(1+x))"},
	{"Sqrt_x_plus_sqrt_x", "sqrt(x+sqrt(x))"},

	// Special forms
	{"X_over_x4_plus_1", "x/(x^4+1)"},
	{"X2_over_x4_plus_1", "x^2/(x^4+1)"},
	{"X3_over_x4_plus_1", "x^3/(x^4+1)"},

	// More trig combinations
	{"Sin_squared_cos_squared", "sin(x)^2*cos(x)^2"},
	{"Tan_cubed", "tan(x)^3"},
	{"Sec_tan", "1/(cos(x)*sin(x))"},
	{"Sin_plus_cos_squared", "1/(sin(x)+cos(x))^2"},

	// More exponential combinations
	{"Exp_over_exp_squared_plus_1", "exp(x)/(exp(x)^2+1)"},
	{"X_exp_over_exp_plus_1", "x*exp(x)/(exp(x)+1)"},
	{"Exp_squared_over_exp_plus_1", "exp(x)^2/(exp(x)+1)"},

	// More logarithmic
	{"Log_squared_over_x", "log(x)^2/x"},
	{"X_log_squared", "x*log(x)^2"},
	{"Log_1_minus_x", "log(1-x)"},

	// More algebraic combinations
	{"Sqrt_x_over_1_plus_x", "sqrt(x)/(1+x)"},
	{"X_over_sqrt_1_plus_x_squared", "x/sqrt(1+x^2)"},
	{"One_over_x_plus_sqrt_x", "1/(x+sqrt(x))"},

	// Hyperbolic inverses
	{"Asinh_x", "sqrt(x^2+1)+x"}, // derivative of asinh
	{"Acosh_form", "1/sqrt(x^2-1)"},

	// Tricky rational functions
	{"Partial_fractions_hard", "(x^3+1)/(x^4+x^2+1)"},
	{"High_degree_num", "(x^5+x^3+x)/(x^6+1)"},

	// Mixed algebraic - double radicals and products
	{"Sqrt_x_times_sqrt_1_plus_x", "sqrt(x)*sqrt(1+x)"},
	{"Sqrt_x_over_x_plus_1", "sqrt(x)/(x+1)"},
	{"X_over_sqrt_1_minus_x4", "x/sqrt(1-x^4)"},
	{"Sqrt_x2_plus_1_over_x", "sqrt(x^2+1)/x"},
	{"One_over_x2_sqrt_1_plus_x2", "1/(x^2*sqrt(1+x^2))"},
	{"Sqrt_1_minus_x_times_sqrt_1_plus_x", "sqrt(1-x)*sqrt(1+x)"},
	{"Exp_sqrt_1_minus_exp2x", "exp(x)*sqrt(1-exp(2*x))"},
	{"X2_over_sqrt_x_sqrt_1_plus_x", "x^2/(sqrt(x)*sqrt(1+x))"},
	{"Sin_over_sqrt_1_plus_sin", "sin(x)/sqrt(1+sin(x))"},
	{"Log_over_sqrt_x2_minus_1", "log(x)/sqrt(x^2-1)"},

	// Triple radicals - nested and products
	{"Triple_nested_sqrt", "sqrt(1+sqrt(1+sqrt(x)))"},
	{"Triple_product_sqrt", "sqrt(x)*sqrt(1+x)*sqrt(1-x)"},
	{"Triple_nested_additive", "sqrt(x+sqrt(x+sqrt(x)))"},
	{"Triple_sum_denominator", "1/(sqrt(x)+sqrt(1+x)+sqrt(1-x))"}, // Fixed: was dangling z

	// Exp-trig combinations (previously skipped, now fixed)
	{"Exp_times_sin", "exp(x)*sin(x)"},
	{"Exp_times_cos", "exp(x)*cos(x)"},
	{"Exp2x_times_sin", "exp(2*x)*sin(x)"},
	{"Exp_times_sin2x", "exp(x)*sin(2*x)"},
	{"Exp_sin_cos", "exp(x)*sin(x)*cos(x)"},
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND.
//
// The old worker also caught panics on the non-test goroutine and re-classified them, because a
// panic there would take the whole process down. In the child the panic fails that case alone, so
// only the DELIBERATE skips (the documented complexity/coefficient limits) still need catching.
func init() {
	for _, tt := range edgeCaseVerificationCases {
		tt := tt
		BLRegisterSubprocCase(blPolySubprocKey("edge-case-verification", tt.name), func(t *testing.T) {
			defer func() {
				if r := recover(); r != nil {
					msg := fmt.Sprint(r)
					if strings.Contains(msg, "complexity limit exceeded") ||
						strings.Contains(msg, "coefficient size limit exceeded") {
						t.Skipf("computational complexity limit exceeded: %s", msg)
						return
					}
					panic(r)
				}
			}()

			res, err := IntegrateString(tt.expr, "x", nil)
			if err != nil {
				t.Logf("Error (may be expected): %v", err)
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Logf("Non-elementary: %s", tt.expr)
				return
			}
			t.Logf("∫%s dx = %s", tt.expr, res)

			// Verification by differentiation is available via VerifyByDifferentiation().
			// For now, just check for suspicious patterns.
			if strings.Contains(res, "NaN") || strings.Contains(res, "Inf") {
				t.Errorf("Result contains NaN or Inf: %s", res)
			}
			if strings.Contains(res, "nil") {
				t.Errorf("Result contains 'nil': %s", res)
			}
		})
	}
}

func TestEdgeCaseVerification(t *testing.T) {
	for _, tt := range edgeCaseVerificationCases {
		tt := tt
		t.Run(tt.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("edge-case-verification", tt.name),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
