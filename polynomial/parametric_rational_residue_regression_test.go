package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateParametricRationalResiduePRSRegression(t *testing.T) {
	tests := []struct {
		expr string
		want []string
	}{
		{
			expr: "x/(x^3-a^3)",
			want: []string{"Σ_{z:", "z^3", "a^3", "log("},
		},
		{
			expr: "1/(x^4-a^4)",
			want: []string{"Σ_{z:", "z^4", "a^12", "log("},
		},
		{
			expr: "1/(x^3-a^3)",
			want: []string{"Σ_{z:", "z^3", "a^6", "log("},
		},
	}
	for _, tc := range tests {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary", tc.expr)
			}
			for _, want := range tc.want {
				if !strings.Contains(got, want) {
					t.Fatalf("IntegrateString(%q) = %q, missing %q", tc.expr, got, want)
				}
			}
		})
	}
}
