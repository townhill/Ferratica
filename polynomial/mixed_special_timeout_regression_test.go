package polynomial_test

import (
	"strings"
	"testing"

	_ "ferratica/algebraic"
	"ferratica/polynomial"
)

func TestIntegrateString_MixedSpecialFamilies_NoTimeout(t *testing.T) {
	t.Parallel()

	cases := []string{
		"erf(FresnelC(x))",
		"erf(FresnelS(x))",
		"asin(log(x)) * log(asin(x))",
		"asin(log(x)) * log(asin(2*x))",
		"asinh(x)/sqrt(x^3+1)",
		"arcsinh(x)/sqrt(x^3+1)",
		"sin(x)*log(x)",
		"log(x)/sin(x)",
		"x^(1/15)*(1-x)^(1/20)",
		"cos(sin(sin(x)))*cos(sin(x))*cos(x)",
	}

	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			t.Parallel()

			out, err := polynomial.IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
			}
			if expr == "x^(1/15)*(1-x)^(1/20)" {
				if !strings.Contains(out, "IncompleteBeta(") {
					t.Fatalf("IntegrateString(%q) = %q, want IncompleteBeta result", expr, out)
				}
				return
			}
			if expr == "sin(x)*log(x)" {
				if !strings.Contains(out, "Ci(") {
					t.Fatalf("IntegrateString(%q) = %q, want Ci result", expr, out)
				}
				return
			}
			if expr == "cos(sin(sin(x)))*cos(sin(x))*cos(x)" {
				if !strings.Contains(out, "sin(sin(sin(x)))") {
					t.Fatalf("IntegrateString(%q) = %q, want deep chain-rule primitive", expr, out)
				}
				return
			}
			if !polynomial.IsNoElementaryAnswerOutput(out) { // termination is the point; these are declines (undecided)
				t.Fatalf("IntegrateString(%q) = %q, want no elementary antiderivative", expr, out)
			}
		})
	}
}
