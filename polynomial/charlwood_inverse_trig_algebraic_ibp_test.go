package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestCharlwoodInverseTrigAlgebraicIBPReportedCases(t *testing.T) {
	cases := []struct {
		name         string
		expr         string
		wantContains []string
	}{
		{
			name: "arcsin_over_one_plus_sqrt_one_minus_x2",
			expr: "arcsin(x)/(1+sqrt(1-x^2))",
			wantContains: []string{
				"arcsin(x)",
				"arcsin(x)^2",
				"log(",
			},
		},
		{
			name: "asinh_log_over_one_minus_x2_three_halves",
			expr: "log(x+sqrt(1+x^2))/(1-x^2)^(3/2)",
			wantContains: []string{
				"log(x+sqrt(1+x^2))",
				"arcsin(x^2)",
			},
		},
		{
			name: "arcsin_over_one_plus_x2_three_halves",
			expr: "arcsin(x)/(1+x^2)^(3/2)",
			wantContains: []string{
				"arcsin(x)",
				"arcsin(x^2)",
			},
		},
		{
			name: "acosh_log_over_one_plus_x2_three_halves",
			expr: "log(x+sqrt(-1+x^2))/(1+x^2)^(3/2)",
			wantContains: []string{
				"log(x+sqrt(-1+x^2))",
				"acosh(x^2)",
			},
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) failed: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary primitive for %q, got %q", tc.expr, got)
			}
			compact := compactCASString(got)
			for _, want := range tc.wantContains {
				if !strings.Contains(compact, compactCASString(want)) {
					t.Fatalf("result for %q did not contain %q:\n%s", tc.expr, want, got)
				}
			}
			for _, internal := range []string{"u1", "u2", "t1", "y1", "y2", "Σ_"} {
				if strings.Contains(got, internal) {
					t.Fatalf("result for %q leaked internal form %q:\n%s", tc.expr, internal, got)
				}
			}
		})
	}
}

func TestQuadraticProductKernelPrimitives(t *testing.T) {
	cases := []struct {
		name     string
		expr     string
		expected string
	}{
		{
			name:     "arcsin_x_squared_kernel",
			expr:     "x/(sqrt(1-x^2)*sqrt(1+x^2))",
			expected: "(1/2)*arcsin(x^2)",
		},
		{
			name:     "acosh_x_squared_kernel",
			expr:     "x/(sqrt(-1+x^2)*sqrt(1+x^2))",
			expected: "(1/2)*acosh(x^2)",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse failed for %q: %v", tc.expr, errs)
			}
			got, ok := tryIntegrateQuadraticProductKernel(parsed, "x")
			if !ok {
				t.Fatalf("quadratic product kernel declined %q", tc.expr)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.expected) {
				t.Fatalf("kernel result not equivalent for %q:\ngot:  %s\nwant: %s", tc.expr, got, tc.expected)
			}
		})
	}
}

func compactCASString(s string) string {
	return strings.Join(strings.Fields(s), "")
}
