package polynomial

import (
	"strings"
	"testing"
)

func Test7qb2_HyperbolicUSubstitutionFamilies(t *testing.T) {
	cases := []string{
		"sech(x)^2/(1+tanh(x)^2)",
		"csch(x)^2/(1+coth(x)^2)",
		"cosh(x)/(1+sinh(x)^2)",
		"sinh(x)/(1+cosh(x)^2)",
		"cosh(x)/sinh(x)",
	}

	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary antiderivative for %q, got %q", expr, got)
			}
			switch expr {
			case "cosh(x)/sinh(x)":
				if !strings.Contains(got, "log(sinh(x))") {
					t.Fatalf("expected log(sinh(x)) form for %q, got %q", expr, got)
				}
			default:
				if !strings.Contains(got, "arctan(") {
					t.Fatalf("expected arctan-form antiderivative for %q, got %q", expr, got)
				}
			}
		})
	}
}
