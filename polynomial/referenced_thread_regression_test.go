package polynomial

import (
	"strings"
	"testing"
)

func TestReferencedThreadAlgebraicRadicalRegressions(t *testing.T) {
	cases := []struct {
		name         string
		expr         string
		wantContains []string
		reject       []string
	}{
		{
			name:         "mixed-variable sqrt denominator",
			expr:         "1/(sqrt(x)*(x+1))",
			wantContains: []string{"2*arctan(sqrt(x))"},
			reject:       []string{"log(0)", "Non-elementary"},
		},
		{
			name:         "negative quadratic inverse sqrt unit circle",
			expr:         "1/sqrt(1-x^2)",
			wantContains: []string{"arcsin(x)"},
			reject:       []string{"arctan(", "Non-elementary"},
		},
		{
			name:         "negative quadratic inverse sqrt scaled circle",
			expr:         "1/sqrt(4-x^2)",
			wantContains: []string{"arcsin(x/2)"},
			reject:       []string{"arctan(", "sqrt(4)", "Non-elementary"},
		},
		{
			name:         "quadratic numerator over positive quadratic radical",
			expr:         "x^2/sqrt(x^2+25)",
			wantContains: []string{"log", "25"},
			reject:       []string{"Non-elementary"},
		},
		{
			name:         "polynomial numerator over negative quadratic radical",
			expr:         "x^2/sqrt(1-x^2)",
			wantContains: []string{"arcsin(x)", "sqrt(1-x^2)"},
			reject:       []string{"arctan(", "Non-elementary"},
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("%s: unexpected error: %v", tc.expr, err)
			}
			compact := strings.ReplaceAll(got, " ", "")
			for _, want := range tc.wantContains {
				if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
					t.Fatalf("%s: expected %q to contain %q", tc.expr, got, want)
				}
			}
			for _, reject := range tc.reject {
				if strings.Contains(compact, strings.ReplaceAll(reject, " ", "")) {
					t.Fatalf("%s: result %q contains rejected fragment %q", tc.expr, got, reject)
				}
			}
			if !verifyAntiderivativeNumeric(tc.expr, got, "x", nil) {
				t.Fatalf("%s: result does not numerically differentiate back to the integrand: %q", tc.expr, got)
			}
		})
	}
}
