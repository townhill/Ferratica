package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestExactLogDerivative_ParameterFieldProportionalDerivative(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		params    []string
	}{
		{
			name:      "cubic-denominator-symbolic-scale",
			integrand: "(3*x^2+2)/(a+s*(x^3+2*x))",
			params:    []string{"a", "s"},
		},
		{
			name:      "quadratic-denominator-algebraic-constant-scale",
			integrand: "x/(a+x^2*sqrt(a))",
			params:    []string{"a"},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("%s: integrate failed: %v", tc.integrand, err)
			}
			got = strings.TrimSpace(got)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("%s: expected elementary logarithmic derivative, got %q", tc.integrand, got)
			}
			if strings.Contains(got, "Σ") || strings.Contains(got, "RootSum") || strings.Contains(got, "y1") {
				t.Fatalf("%s: expected explicit dlog form without RootSum/internal variables, got %q", tc.integrand, got)
			}
			if ver, applicable := verifyByParameterInstantiation(tc.integrand, got, "x"); applicable && ver != nil {
				if !ver.Valid {
					t.Fatalf("%s: result %q failed parameter-instantiation verification: %+v", tc.integrand, got, ver)
				}
				return
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "x", tc.params) {
				t.Fatalf("%s: result %q failed numeric derivative verification", tc.integrand, got)
			}
		})
	}
}

func TestExactLogDerivative_DoesNotStealDependentHyperbolicSubstitutions(t *testing.T) {
	cases := []string{
		"sech(x)^2/(1+tanh(x)^2)",
		"cosh(x)/(1+sinh(x)^2)",
		"cosh(x)/sqrt(sinh(x))",
		"sinh(x)*cosh(x)/(1+sinh(x)^4)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse errors for %q: %v", expr, errs)
			}
			if got, ok := tryIntegrateExactLogDerivative(parsed, "x"); ok {
				t.Fatalf("dependent hyperbolic quotient %q must not be accepted as a constant-coefficient dlog, got %q", expr, got)
			}
		})
	}
}
