package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestComputeDerivative_RefactorRepresentativeRules(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{expr: "x", want: "1"},
		{expr: "y", want: "0"},
		{expr: "sin(x)", want: "cos(x)"},
		{expr: "log(x)", want: "1/(x)"},
		{expr: "x^3", want: "3*x^2"},
		{expr: "exp(x^2)", want: "(2*x)*exp(x^2)"},
		{expr: "x*y", want: "(1)*y"},
		{expr: "x+y", want: "1"},
		{expr: "x-y", want: "1"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) != 0 || parsed == nil {
			t.Fatalf("failed to parse %q: %v", tc.expr, errs)
		}
		got := computeDerivative(parsed, "x")
		if got != tc.want {
			t.Fatalf("computeDerivative(%q) = %q, want %q", tc.expr, got, tc.want)
		}
	}
}
