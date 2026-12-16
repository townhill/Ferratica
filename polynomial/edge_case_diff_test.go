package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func compactDerivativeString(s string) string {
	return strings.ReplaceAll(strings.TrimSpace(s), " ", "")
}

func matchesAnyDerivativeForm(got string, wants ...string) bool {
	got = compactDerivativeString(got)
	for _, want := range wants {
		if got == compactDerivativeString(want) {
			return true
		}
	}
	return false
}

// TestEdgeCasesDiff keeps the derivative-engine regression families that were
// previously missing from computeDerivative and blocked structural verification.
func TestEdgeCasesDiff(t *testing.T) {
	cases := []struct {
		expr  string
		wants []string
		note  string
	}{
		// 1. Inverse Trigonometric
		{"arcsin(x)", []string{"1/sqrt(1-x^2)"}, "arcsin derivative"},
		{"arccos(x)", []string{"-1/sqrt(1-x^2)", "(-1)/sqrt(1-x^2)"}, "arccos derivative"},
		{"arctan(x)", []string{"1/(1+x^2)"}, "arctan derivative"},
		{"arcsec(x)", []string{"1/(abs(x)*sqrt(x^2-1))"}, "arcsec derivative"},

		// 2. Inverse Hyperbolic
		{"arcsinh(x)", []string{"1/sqrt(x^2+1)", "1/sqrt(1+x^2)"}, "arcsinh derivative"},
		{"arctanh(x)", []string{"1/(1-x^2)"}, "arctanh derivative"},

		// 3. Rational and negative integer exponents
		{"x^(1/2)", []string{"(1/2)*x^(-1/2)", "1/2*x^(-1/2)"}, "rational exponent"},
		{"x^(-1)", []string{"-1*x^(-2)", "(-1)*x^(-2)", "-x^(-2)"}, "negative integer exponent"},

		// 4. Symbolic exponents (u^v form)
		{"x^x", []string{"x^x*(log(x)+1)", "x^x*(1+log(x))"}, "variable base and exponent"},
		{"exp(x)^x", []string{"exp(x)^x*(log(exp(x))+x)", "exp(x)^x*(x+log(exp(x)))"}, "variable base and exponent"},

		// 5. Special functions
		{"erf(x)", []string{"(2/sqrt(pi))*exp(-x^2)", "2/sqrt(pi)*exp(-x^2)"}, "error function"},
		{"abs(x)", []string{"sgn(x)"}, "absolute value"},
		{"Ei(x)", []string{"exp(x)/x", "exp(x)/(x)"}, "exponential integral"},
		{"Li(x)", []string{"1/log(x)"}, "logarithmic integral"},

		// 6. Deep Chain Rule & Mixed
		{"sin(cos(exp(x)))", []string{"-cos(cos(exp(x)))*sin(exp(x))*exp(x)", "-exp(x)*sin(exp(x))*cos(cos(exp(x)))", "((exp(x))*(-sin(exp(x))))*cos(cos(exp(x)))"}, "nested composition"},
		{"sqrt(1 + sqrt(x))", []string{"1/(4*sqrt(x)*sqrt(1+sqrt(x)))", "1/4*x^(-1/2)*(1+sqrt(x))^(-1/2)", "(1/(2*sqrt(x)))/(2*sqrt(1 + sqrt(x)))"}, "nested radicals"},

		// 7. Base Number, Variable Exponent
		{"2^x", []string{"2^x*log(2)", "log(2)*2^x"}, "number base, var exponent"},
		{"10^(2*x)", []string{"2*10^(2*x)*log(10)", "10^(2*x)*log(10)*2", "10^(2*x)*2*log(10)"}, "scaled variable exponent"},

		// 8. Other Special Functions (if supported)
		{"Gamma(x)", []string{"Gamma(x)*digamma(x)"}, "Gamma function"},
		{"digamma(x)", []string{"PolyGamma(1,x)"}, "Digamma function"},
		{"psi(x)", []string{"PolyGamma(1,x)"}, "Psi alias"},
		{"trigamma(x)", []string{"PolyGamma(2,x)"}, "Trigamma function"},
		{"polygamma(2,x)", []string{"PolyGamma(3,x)"}, "PolyGamma function"},
		{"psi(3,x)", []string{"PolyGamma(4,x)"}, "Psi two-argument alias"},
		{"digamma(x^2)", []string{"2*x*PolyGamma(1,x^2)", "(2*x)*PolyGamma(1,x^2)"}, "Digamma chain rule"},
		{"polygamma(a,x)", []string{"PolyGamma(a+1,x)", "PolyGamma(a + 1,x)"}, "symbolic PolyGamma order"},

		// 9. Constants and Multi-variable behavior
		// Note: we differentiate with respect to "x", so y should be treated as constant
		{"x*y + y^2", []string{"y", "1*y+0", "(1)*y"}, "multi-variable with respect to x"},
		{"pi^2", []string{"0"}, "constant symbolic power"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			ast, errs := parser.Parse(tc.expr)
			if len(errs) != 0 || ast == nil {
				t.Fatalf("Failed to parse %s: %v", tc.expr, errs)
			}
			deriv := computeDerivative(ast, "x")
			if deriv == "" {
				t.Fatalf("computeDerivative(%q) returned empty string (expected one of %v) [%s]", tc.expr, tc.wants, tc.note)
			}
			if !matchesAnyDerivativeForm(deriv, tc.wants...) {
				t.Fatalf("computeDerivative(%q) = %q, want one of %v [%s]", tc.expr, deriv, tc.wants, tc.note)
			}
		})
	}
}
