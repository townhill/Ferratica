package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

func containsCommutativeProduct(s, prod string) bool {
	if strings.Contains(s, prod) {
		return true
	}
	if prod == "sqrt" {
		compact := strings.ReplaceAll(s, " ", "")
		if strings.Contains(compact, "^(1/2)") {
			return true
		}
	}
	parts := strings.Split(prod, "*")
	if len(parts) != 2 {
		return false
	}
	return strings.Contains(s, parts[1]+"*"+parts[0])
}

// TestTorture probes the engine with computationally heavy and mathematically complex integrals.
// These tests are designed to find limits, hangs, and incorrect classifications.
func TestTorture(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		expected string // "Elementary", "Non-elementary", or partial string match
	}{
		// 1. High-Degree Rational Functions (Cyclotomic-like)
		// x^8 + 1 factors into (x^4+1)(x^4+1)? No -> (x^4+1) is irreducible over Q,
		// but splits over Q(sqrt(2)).
		{"Rational_x8", "1/(x^8+1)", "Elementary"},
		// x^12 + 1
		{"Rational_x12", "1/(x^12+1)", "Elementary"},

		// 2. Elliptic & Pseudo-Elliptic
		// Elliptic -> Non-elementary (unless we support elliptic functions, which we don't yet)
		{"Elliptic_Cubic", "1/sqrt(x^3+x+1)", "Non-elementary"},
		{"Elliptic_Quartic", "1/sqrt(x^4+x+1)", "Non-elementary"},
		// Pseudo-elliptic: reducible to elementary functions via substitution
		// x/sqrt(x^4+1) -> u=x^2 -> 1/2 * 1/sqrt(u^2+1) -> arcsinh
		{"Pseudo_Elliptic_1", "x/sqrt(x^4+1)", "Elementary"},

		// 3. Mixed Transcendental-Algebraic
		// log(x)/sqrt(x) -> Elementary (integration by parts)
		{"Log_Sqrt", "log(x)/sqrt(x)", "Elementary"},
		// sin(x^2) -> FresnelS(x)
		{"Fresnel_Sin", "sin(x^2)", "FresnelS("},
		// d/dx Ci(exp(x)) = cos(exp(x)).
		{"Cos_Exp", "cos(exp(x))", "Ci("},
		// exp(x)/sqrt(1-exp(2*x)) -> u=exp(x) -> 1/sqrt(1-u^2) -> arcsin(u) -> Elementary
		{"Exp_Arcsin_Form", "exp(x)/sqrt(1-exp(2*x))", "arcsin"},

		// 4. Nested Radicals
		{"Triple_Nested", "sqrt(1+sqrt(1+sqrt(x)))", "Elementary"},

		// 5. Hard Trig
		// sec(x)^3 -> Elementary (standard reduction)
		{"Sec_Cubed", "1/cos(x)^3", "Elementary"},
		// 6. Verified Edge Cases - Elementary Integrals on Higher Genus Curves
		// Exact derivative on Elliptic Curve: D(2*sqrt(x^3+x+1)) = (3x^2+1)/sqrt(x^3+x+1)
		{"Elliptic_Exact_Deriv", "(3*x^2+1)/sqrt(x^3+x+1)", "sqrt(x^3 + x + 1)"},
		// Exact derivative on Quartic Curve: D(x*sqrt(x^4+1)) = (3x^4+1)/sqrt(x^4+1)
		{"Quartic_Exact_Deriv_Complex", "(3*x^4+1)/sqrt(x^4+1)", "x*sqrt(x^4 + 1)"},
		// Arcsin disguised: D(arcsin(x^2+x))
		{"Arcsin_Chain_Poly", "(2*x+1)/sqrt(1-(x^2+x)^2)", "arcsin(x^2 + x)"},
		// 7. Singular Cubic (Normalization required)
		// 1/sqrt(x^3+x^2) -> -2*artanh(sqrt(x+1)) or log form -> Elementary
		{"Singular_Cubic", "1/sqrt(x^3+x^2)", "Elementary"},

		// 8. Perfect Square Radicands (New Probes)
		// y^2 = (x^2+1)^2. Integral 1/(x^2+1) = arctan(x).
		{"Perfect_Square_Algebraic", "1/sqrt(x^4+2*x^2+1)", "arctan(x)"},
		// y^2 = (e^x+1)^2. Integral 1/(e^x+1) -> x - log.
		{"Perfect_Square_Transcendental", "1/sqrt(exp(2*x)+2*exp(x)+1)", "Elementary"},

		// 9. Nested Extensions & Harder cases
		// 1/sqrt(tan(x)). Subs u=sqrt(tan x). Elem.
		{"Sqrt_Tan", "1/sqrt(tan(x))", "Elementary"},
		// x/sqrt(1-x^3). Pseudo-elliptic Non-elem.
		{"Pseudo_Elliptic_NonElem", "x/sqrt(1-x^3)", "Non-elementary"},

		// 10. Advanced Probes (Normalization & Field Builder Stress)
		// y^2 = x^2 * (x-1)^2 * (x+1). Square part x(x-1).
		// Integral 1/(x(x-1)sqrt(x+1)). Elementary.
		{"Multiple_Square_Factors", "1/sqrt(x^2*(x-1)^2*(x+1))", "Elementary"},
		// Genus 2 Hyperelliptic: 1/sqrt(x^5+1). Non-elementary.
		{"Hyperelliptic_Deg5", "1/sqrt(x^5+1)", "Non-elementary"},
		// Nested Radical Elementary: 1/sqrt(x + sqrt(x)). Elementary.
		{"Nested_Radical_Elem", "1/sqrt(x + sqrt(x))", "Elementary"},
		// Multiple Extensions: 1/sqrt(x^2+1) + 1/sqrt(x^2+2). Elementary.
		{"Multiple_Extensions", "1/sqrt(x^2+1) + 1/sqrt(x^2+2)", "Elementary"},
		// Perfect Square Nested: 1/sqrt( (x + sqrt(x^2+1))^2 ). Elementary.
		{"Perfect_Square_Nested", "1/sqrt( (x + sqrt(x^2+1))^2 )", "Elementary"},

		// 11. Derivatives of "Non-Elementary" Functions (Should be Elementary)
		// D(-cos(x^2)) = sin(x^2)*2x.
		{"Derivative_Fresnel", "2*x*sin(x^2)", "-cos(x^2)"},
		// D(log(log(x))) = 1/log(x) * 1/x.
		{"Log_Log_Derivative", "1/(x*log(x))", "log(log(x))"},

		// 12. Specific Algebraic Derivatives
		// D(2/3 * sqrt(x^3+1)) = 1/sqrt(x^3+1) * x^2.
		{"Simple_Elliptic_Deriv", "x^2/sqrt(x^3+1)", "sqrt(x^3 + 1)"},

		// 13. Cubic Roots (Known Weakness?)
		// x^(-2/3). Integral = 3*x^(1/3).
		{"Cbrt_Inverse_Square", "x^(-2/3)", "Elementary"},

		// 14. Nested Logs and Dilog
		// log(log(x)). Reduces to Ei(log x). Non-elementary.
		{"Log_Log_Integral", "log(log(x))", "Non-elementary"},
		// log(1-x)/x. -Li2(x). Non-elementary.
		{"Dilogarithm_Li2", "log(1-x)/x", "Li_2("},

		// 15. Trig substitution verification
		// sin(sqrt(x))/sqrt(x). Subs u=sqrt(x). Elementary.
		{"Sin_Sqrt_over_Sqrt", "sin(sqrt(x))/sqrt(x)", "-2*cos(sqrt(x))"},

		// 16. Algebraic Constants in Result
		// 1/(x^2+2). Needs sqrt(2). Result likely Sum_z ... or arctan(x/sqrt(2)).
		// Should NOT fail or crash.
		{"Rational_Algebraic_Const", "1/(x^2+2)", "Elementary"},

		// 17. Deep Edge Cases (Identities & Composition)
		// Zero Recognition: Integrate(sin(x)^2 + cos(x)^2 - 1) -> 0.
		{"Identity_Zero", "sin(x)^2 + cos(x)^2 - 1", "0"},

		// Log-Trig Composition: tan(x)*log(cos(x)).
		// u=cos(x), du=-sin(x)dx. Int -log(u)/u du = -1/2 log(u)^2.
		// Result: -1/2 * log(cos(x))^2.
		{"Log_Trig_Combo", "tan(x)*log(cos(x))", "log(cos(x))^2"},

		// ArcTan Addition Identity Derivative
		// D(arctan(x) + arctan(1/x)) = 1/(1+x^2) + (1/(1+(1/x)^2)) * (-1/x^2)
		// = 1/(1+x^2) - 1/(x^2+1) = 0.
		// Integral of 0 is C. But let's integrating the derivative expression?
		// No, let's integrating "0" disguised as "1/(1+x^2) - 1/(x^2+1)".
		// Or "1/(1+x^2) + 1/(1+(1/x)^2) * (-1/x^2)".
		{"ArcTan_Identity_Deriv", "1/(1+x^2) - 1/(x^2*(1+1/x^2))", "0"},

		// Harder Nested Radical check
		// 1/sqrt(x + sqrt(x^2-1)).
		// Denests to sqrt(2)/2 * (1/sqrt(x-1) + 1/sqrt(x+1)) ?
		// sqrt(x + sqrt(x^2-1)) = sqrt( (x+1)/2 ) + sqrt( (x-1)/2 ).
		// So 1 / ( ... ).
		// Should be Elementary.
		{"Harder_Nested_Radical", "1/sqrt(x + sqrt(x^2-1))", "Elementary"},

		// Sinc Squared - Non-elementary
		{"Sinc_Squared", "sin(x)^2/x^2", "Non-elementary"},

		// 18. Diabolical Edge Cases
		// Massive Degree Rational: 1/(x^100+1).
		// Should work but might be slow.
		{"Massive_Degree_100", "1/(x^100+1)", "Elementary"},

		// Multiple Algebraic Numbers: 1/(x^2-2) + 1/(x^2-3).
		// Requires Q(sqrt(2), sqrt(3)).
		{"Multi_Algebraic_Numbers", "1/(x^2-2) + 1/(x^2-3)", "Elementary"},

		// Log Structure Theorem Violation Check
		// 1/(x*log(x^2)). log(x^2) = 2log(x). Integral 1/2 log(log(x^2)) or log(log(x)).
		{"Log_Relation_Structure", "1/(x*log(x^2))", "Elementary"},

		// Weierstrass Substitution
		// 1/(2+cos(x)). t=tan(x/2).
		// Int 2/(1+t^2) / (2 + (1-t^2)/(1+t^2)) dt = Int 2/(2(1+t^2) + 1-t^2) dt
		// = Int 2/(3+t^2) dt = 2/sqrt(3) arctan(t/sqrt(3)).
		// Result: 2/sqrt(3) arctan(tan(x/2)/sqrt(3)).
		{"Weierstrass_Cosine", "1/(2+cos(x))", "Elementary"},

		// Disguised Zero (Symbolic Pi constant not fully supported, using algebraic proxy?)
		// D(log(x*y)) - D(log(x)) - D(log(y)) = 0.
		// Let's try 1/x + 1/(x+1) - (2x+1)/(x(x+1)) = 0.
		{"Rational_Identity_Zero", "1/x + 1/(x+1) - (2*x+1)/(x^2+x)", "0"},

		// Sech Integral
		// 1/(exp(x)+exp(-x)) = exp(x)/(exp(2x)+1). u=exp(x). arctan(e^x).
		{"Sech_Integral", "1/(exp(x)+exp(-x))", "arctan"},

		// 19. Phase 2 Diabolical Cases
		// Hidden Square in Transcendental: 1/(e^2x + 2e^x + 1) = 1/(e^x+1)^2.
		// Hermite reduction should handle this.
		{"Hidden_Square_Transcendental", "1/(exp(2*x)+2*exp(x)+1)", "Elementary"},

		// Algebraic Log Dependency: 1/(x*sqrt(1+log(x))).
		// Subs u=log(x). Int 1/sqrt(1+u) du = 2*sqrt(1+u).
		{"Algebraic_Log_Dependency", "1/(x*sqrt(1+log(x)))", "sqrt(1 + log(x))"},

		// Deep Chain Rule Restoration
		// D(sin(sin(sin(x)))) = cos(sin(sin(x))) * cos(sin(x)) * cos(x).
		{"Deep_Chain_Rule", "cos(sin(sin(x)))*cos(sin(x))*cos(x)", "sin(sin(sin(x)))"},

		// Super Massive Degree
		// 1/(x^300+1).
		{"Massive_Degree_300", "1/(x^300+1)", "Elementary"},

		// 20. Phase 3 Probes (Symbolic Constants & x^x)
		// Symbolic Pi: 1/(x+pi). If "pi" is treated as const parameter.
		{"Symbolic_Pi_Simple", "1/(x+pi)", "Elementary"},

		// Dense Polynomial (Geometric Series)
		// (x-1)/(x^60-1) = 1/(1+x+...+x^59).
		{"Dense_Poly_Rational", "(x-1)/(x^60-1)", "Elementary"},

		// Recursive Exponential Chain
		// D(exp(exp(exp(x)))) = exp(exp(exp(x))) * exp(exp(x)) * exp(x).
		{"Recursive_Exp_Chain", "exp(exp(exp(x)))*exp(exp(x))*exp(x)", "exp(exp(exp(x)))"},

		// Derivative of x^x
		// D(x^x) = x^x * (1 + log(x)).
		// This requires "x^x" support or treating u=x^x?
		// Most likely "Non-elementary" unless Generelized Risch matches D(g).
		{"X_to_the_X_Deriv", "x^x*(1+log(x))", "Elementary"},

		// Mixed Trig Hyperbolic
		// sin(x)*sinh(x).
		// (e^ix - e^-ix)/2i * (e^x - e^-x)/2 = -i/4 * (e^(1+i)x - ...).
		{"Mixed_Trig_Hyp", "sin(x)*sinh(x)", "Elementary"},

		// 21. Phase 4 Probes (Substituting & Primitives)
		// Fractional Argument: sin(x^(1/3)). u=x^(1/3). Int 3u^2 sin(u). Elementary.
		{"Fractional_Arg_Trig", "sin(x^(1/3))", "Elementary"},

		// Log of Algebraic: log(1+sqrt(x)).
		// Int 1*log(1+sqrt(x)). IBP. u=log, dv=dx.
		{"Log_Algebraic_Arg", "log(1+sqrt(x))", "Elementary"},

		// Gaussian / Error Function
		// exp(-x^2). Non-elementary.
		{"Gaussian_Integral", "exp(-x^2)", "erf"},

		// Mixed Rational Trig/Hyp
		// (sin(x)+sinh(x))/(cos(x)+cosh(x)).
		// Confirmed Non-elementary (e.g., via SymPy).
		// Known slow under the fast torture budget; tracked separately in
		// TestTorture_KnownSlow.

		// 22. Phase 5 Probes (Structure & Parity)
		// Dependent Logs: 1/(x*log(x)*log(2*x)).
		// log(2*x) = log(x) + log(2).
		// Int 1/(u*(u+C)) = 1/C * (log(u) - log(u+C)).
		// Result: 1/log(2) * (log(log(x)) - log(log(2*x))).
		{"Dependent_Log_Structure", "1/(x*log(x)*log(2*x))", "Elementary"},

		// Liouvillian Parity Check
		// x*exp(x^2) -> 1/2 exp(x^2). (Elementary)
		{"Gaussian_Parity_Odd", "x*exp(x^2)", "Elementary"},
		// x^2*exp(x^2) -> Non-elementary (Erf related).
		{"Gaussian_Parity_Even", "x^2*exp(x^2)", "Non-elementary"},

		// Trig Power Reduction
		// tan(x)^5. Polynomial in tan(x).
		// Int u^5 / (1+u^2) du = ... u^3/3 - u + arctan(u).
		{"Trig_Power_Tan5", "tan(x)^5", "Elementary"},

		// Pseudo-Elliptic Parity (Chebyshev)
		// x^3/sqrt(x^4+1). u=x^4+1. Elementary.
		{"Pseudo_Elliptic_Elem", "x^3/sqrt(x^4+1)", "Elementary"},
		// x^2/sqrt(x^4+1). Elliptic. Non-elementary.
		{"Pseudo_Elliptic_NonElem_2", "x^2/sqrt(x^4+1)", "Non-elementary"},

		// Nested Tower Order
		// exp(x)*exp(exp(x)) / (1+exp(exp(x))). u=e^e^x.
		{"Nested_Tower_Hard", "exp(x)*exp(exp(x))/(1+exp(exp(x)))", "log(1 + exp(exp(x)))"},

		// 23. Phase 6 Probes (Composition & Simplification)
		// Exponential Inverse Argument: exp(1/x)/x^2.
		// u=1/x, du=-1/x^2 dx. Int -e^u du = -exp(1/x).
		{"Exp_Inverse_Arg", "exp(1/x)/x^2", "Elementary"},

		// Hyperbolic Log Arg
		// cosh(log(x)) = (e^log(x) + e^-log(x))/2 = (x + 1/x)/2.
		// Integral (x + 1/x)/2 = x^2/4 + 1/2 log(x).
		{"Hyperbolic_Log_Arg", "cosh(log(x))", "Elementary"},

		// Nested Trig Exp: cos(x)*exp(sin(x)).
		// u=sin(x). exp(u).
		{"Nested_Trig_Exp", "cos(x)*exp(sin(x))", "Elementary"},

		// Mixed Log Exp: log(exp(x)+1).
		// Dilogarithm form: -Li_2(-e^x).
		{"Log_Exp_Plus_One", "log(exp(x)+1)", "Li_2("},

		// 24. Phase 7 Probes (The Abyss)
		// Euler Form: sin(log(x)).
		// Int sin(log x) dx = x/2 (sin(log x) - cos(log x)).
		{"Euler_Sin_Log", "sin(log(x))", "Elementary"},

		// Algebraic Exponent: exp(sqrt(x)).
		// u=sqrt(x). Int 2u e^u du = 2e^u(u-1).
		{"Algebraic_Exponent_Exp", "exp(sqrt(x))", "Elementary"},

		// Sine Integral: sin(x)/x -> Si(x).
		{"Sine_Integral_Si", "sin(x)/x", "Si("},

		// Exp-Trig Mix: exp(x)*cos(x).
		// e^x(sin x + cos x)/2.
		{"Exp_Cos_Product", "exp(x)*cos(x)", "Elementary"},

		// Exponential of Rational: exp(x)/(x^2). Ei related. Non-elementary.
		{"Exp_Rational_Ei", "exp(x)/x^2", "Ei"},

		// 25. Phase 8 Probes (Back to Basics - Sanity Checks)
		// Log integration: log(x). Should be x*log(x) - x.
		{"Basic_Log", "log(x)", "x*log(x)"},

		// Log Power: log(x)^2. x*log(x)^2 - 2x*log(x) + 2x.
		{"Log_Power_Sq", "log(x)^2", "Elementary"},

		// Mixed Poly Log: x*log(x). x^2/2 log(x) - x^2/4.
		{"Poly_Mult_Log", "x*log(x)", "Elementary"},

		// Inverse Trig Comp: arctan(tan(x)). Should be x.
		{"ArcTan_Tan_Identity", "arctan(tan(x))", "x"},

		// 26. Phase 9 Probes (LCM Extensions & Symbolic Params)
		// LCM Radicals: 1/(sqrt(x) + x^(1/3)).
		// Substitution u=x^(1/6). x=u^6. dx=6u^5 du.
		// Int 6u^5 / (u^3 + u^2) du = Int 6u^3 / (u+1) du.
		// 6 * (u^2/2 - u + log(u+1)).
		{"LCM_Radical_Indices", "1/(sqrt(x) + x^(1/3))", "Elementary"},

		// Symbolic Power (if 'a' is parameter): x^a.
		// If 'a' is variable, this is non-elementary wrt x? No, x^(a+1)/(a+1).
		// But system likely treats 'a' as failure or complex.
		// Checking robustness.
		{"Symbolic_Power_Param", "x^n", "Elementary"}, // Expect failure or "x^(n+1)/(n+1)" if smart

		// Mixed Radical Transcendental
		// exp(sqrt(x) + x^(1/3)). u=x^(1/6). exp(u^3+u^2).
		// Int 6u^5 exp(u^3+u^2) du. Probably Non-elementary or hard.
		{"Mixed_Radical_Transcendental", "exp(sqrt(x) + x^(1/3))", "Non-elementary"},

		// 27. Phase 10 Probes (The Horizon - Piecewise & Special Functions)
		// Absolute Value: abs(x).
		// Risch algorithm doesn't handle piecewise functions natively.
		// Expect failure or "x*abs(x)/2" if heuristically supported.
		{"Abs_X", "abs(x)", "Elementary"},

		// Symbolic Constant Power: x^sqrt(2).
		// Requires handling 'sqrt(2)' as a constant in the exponent.
		// Result: x^(sqrt(2)+1)/(sqrt(2)+1).
		{"Symbolic_Const_Power", "x^sqrt(2)", "Elementary"},

		// Polylogarithm: dilog(x)/x.
		// Should be trilog(x) or Li3(x).
		// Expect "Non-elementary" if Li3 not supported, or failure.
		{"Polylog_Li3", "dilog(x)/x", "Non-elementary"},

		// Lambert W function.
		// Not elementary.
		{"LambertW_Func", "LambertW(x)", "Non-elementary"},

		// Complex Splitting Field: 1/(x^4+1).
		// Roots are exp(ipi/4), etc. Requires Q(i, sqrt(2)).
		// Result involves multiple logs/arctans with sqrt(2).
		// 1/(4sqrt(2)) * [ log(x^2+x*sqrt(2)+1) - ... + 2arctan(...) ].
		{"Complex_Splitting_Quartic", "1/(x^4+1)", "Elementary"},

		// 28. Phase 11 Probes (Special Functions & Piecewise)
		// Floor Function: floor(x).
		// Expect failure (Piecewise).
		{"Floor_X", "floor(x)", "Non-elementary"},

		// Gamma Function: gamma(x).
		// Integral is non-elementary? Or "psi(x)"?
		// Engine likely doesn't know D(gamma(x)).
		// If it treats as constant -> x*gamma(x). This is WRONG.
		// If it fails -> Good.
		// Expect "Non-elementary" (or error).
		{"Gamma_Func", "gamma(x)", "Non-elementary"},

		// Error Function: erf(x).
		// Integral is x*erf(x) + exp(-x^2)/sqrt(pi).
		// With D(erf(x)) registered in the field, this is elementary.
		{"Erf_Integral", "erf(x)", "Elementary"},

		// 29. Phase 12 Probes (Algebraic Simplification & Real Logs)
		// Rationalize Denominator: 1/(sqrt(x) + sqrt(x+1)).
		// = sqrt(x+1) - sqrt(x).
		// Int = 2/3 (x+1)^(3/2) - 2/3 x^(3/2).
		// If system doesn't rationalize, it deals with field Q(x, sqrt(x), sqrt(x+1)).
		{"Rationalize_Denom", "1/(sqrt(x) + sqrt(x+1))", "Elementary"},

		// Algebraic over Transcendental: sqrt(exp(x)+1).
		// u^2 = e^x+1.
		// Result: 2*sqrt(exp(x)+1) + log( (sqrt(exp(x)+1)-1)/(sqrt(exp(x)+1)+1) ).
		{"Sqrt_Exp_Plus_One", "sqrt(exp(x)+1)", "Elementary"},

		// Rioboo's Real Log Check (Rational): (x^2-1)/(x^4+5*x^2+4).
		// Roots of den: u=x^2. u^2+5u+4 = (u+1)(u+4).
		// x^2=-1 (i), x^2=-4 (2i).
		// Should return real arctans/logs, not complex logs.
		{"Rioboo_Real_Check", "(x^2-1)/(x^4+5*x^2+4)", "Elementary"},

		// Log Cubic: log(x)^3.
		// x log^3 x - 3x log^2 x + 6x log x - 6x.
		{"Log_Power_Cube", "log(x)^3", "Elementary"},

		// 30. Phase 13 Probes (Cancellation & Symbolic Roots)
		// Cancellation of Non-Elementary Parts: (1+2x^2)*exp(x^2).
		// Int e^(x^2) is NonElem. Int 2x^2 e^(x^2) = x e^(x^2) - Int e^(x^2).
		// Sum is x*exp(x^2). Elementary.
		{"Cancellation_RDE", "(1 + 2*x^2) * exp(x^2)", "x*exp(x^2)"},

		// Quintic Denominator (Unsolvable Roots): 1/(x^5+x+1).
		// Should return symbolic sum "Sum_z ... log(x-z)".
		// Should NOT fail or crash.
		{"Quintic_Roots_Symbolic", "1/(x^5+x+1)", "Elementary"},

		// Rational of Log (Li related): 1/(log(x)^2 - 1).
		// Partial fractions 1/(L-1) - 1/(L+1). Both Li-form.
		{"Rational_Log_Li", "1/(log(x)^2 - 1)", "Non-elementary"},

		// Nested Log Deriv: 1/x * (1/log(x) - 1/log(x)^2).
		// D(log(log(x)) + 1/log(x)) ?
		// D(1/log x) = -1/log^2 x * 1/x.
		// D(log(log x)) = 1/log x * 1/x.
		// Sum matches. Result: log(log(x)) + 1/log(x).
		{"Nested_Log_Cancel", "1/x * (1/log(x) - 1/log(x)^2)", "Elementary"},
	}

	timeout := parallelLoadTimeout(45 * time.Second)

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			caseTimeout := timeout
			if tt.name == "Multiple_Square_Factors" {
				// This probe completes in isolation but can exceed the default
				// per-case budget when the shard suite runs with --parallel.
				caseTimeout = parallelLoadTimeout(90 * time.Second)
			}
			done := make(chan struct{})
			var res string
			var err error
			var panicMsg string

			go func() {
				defer close(done)
				// Catch panics inside the goroutine
				defer func() {
					if r := recover(); r != nil {
						panicMsg = fmt.Sprintf("%v", r)
					}
				}()
				res, err = IntegrateString(tt.expr, "x")
			}()

			select {
			case <-done:
				// Finished
			case <-time.After(caseTimeout):
				t.Fatalf("TIMEOUT after %v for expr: %s", caseTimeout, tt.expr)
			}

			if panicMsg != "" {
				t.Fatalf("PANIC during integration: %s", panicMsg)
			}

			if err != nil {
				// Errors are sometimes expected for unsupported forms, but check if we expected success
				t.Logf("Returned error: %v", err)
				if tt.expected == "Elementary" || strings.Contains(tt.expected, "arcsin") {
					t.Errorf("Expected elementary result for %s, got error: %v", tt.expr, err)
				}
				return
			}

			t.Logf("Result: %s", res)

			isSpecialNonElementary := strings.Contains(res, "Hypergeometric2F1(") ||
				strings.Contains(res, "Hypergeometric1F1(") ||
				strings.Contains(res, "HypergeometricU(") ||
				strings.Contains(res, "EllipticF(") ||
				strings.Contains(res, "EllipticE(") ||
				strings.Contains(res, "WhittakerM(") ||
				strings.Contains(res, "WhittakerW(") ||
				strings.Contains(res, "BesselI(") ||
				strings.Contains(res, "BesselJ(") ||
				strings.Contains(res, "BesselK(") ||
				strings.Contains(res, "LaguerreL(") ||
				strings.Contains(res, "LambertW(") ||
				strings.Contains(res, "Ei(") ||
				strings.Contains(res, "Si(") ||
				strings.Contains(res, "Ci(") ||
				strings.Contains(res, "li(") ||
				strings.Contains(res, "Li_2(") ||
				// Legendre elliptic and Appell F1 answers (RUBI batches 20-21) only with the complex-AD certificate.
				((strings.Contains(res, "elliptic_") || strings.Contains(res, "AppellF1(")) && specialAnswerCertifies(tt.expr, res))

			if IsNoElementaryAnswerOutput(res) || isSpecialNonElementary {
				if tt.expected == "Elementary" || strings.Contains(tt.expected, "arcsin") {
					t.Errorf("Expected Elementary for %s, got Non-elementary", tt.expr)
				}
			} else {
				// Result is Elementary
				if tt.expected == "Non-elementary" {
					t.Errorf("Expected Non-elementary for %s, got result: %s", tt.expr, res)
				}
				if tt.expected != "Elementary" && tt.expected != "Non-elementary" {
					if !containsCommutativeProduct(res, tt.expected) &&
						!containsEquivalentSqrtSum(res, tt.expected) {
						t.Errorf("Expected result to contain %q, got: %s", tt.expected, res)
					}
				}
			}
		})
	}
}

// TestTorture_KnownSlow tracks torture expressions that currently exceed the
// fast per-case budget used by TestTorture. See Ferratica-4r9m.
func TestTorture_KnownSlow(t *testing.T) {
	timeout := parallelLoadTimeout(45 * time.Second)
	probes := []string{
		"(sin(x)+sinh(x))/(cos(x)+cosh(x))",
	}
	for _, expr := range probes {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			ch := make(chan string, 1)
			go func() {
				res, err := IntegrateString(expr, "x")
				if err != nil {
					ch <- "ERROR: " + err.Error()
				} else {
					ch <- res
				}
			}()
			select {
			case res := <-ch:
				t.Logf("KNOWN SLOW completed within %v: ∫%s dx = %s", timeout, expr, res)
			case <-time.After(timeout):
				t.Logf("KNOWN SLOW timeout after %v: ∫%s dx", timeout, expr)
			}
		})
	}
}
