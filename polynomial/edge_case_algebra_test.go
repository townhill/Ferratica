package polynomial

import (
	"strings"
	"testing"
)

func TestEdgeCasesApart(t *testing.T) {
	cases := []struct {
		expr string
		want []string
		note string
	}{
		// 1. Repeated Roots
		{"1 / (x^2 * (x-1)^2)", []string{"1/x^2", "2/x", "1/(x-1)^2", "-2/(x-1)"}, "Repeated roots"},

		// 2. Non-proper fractions
		{"x^3 / (x^2 - 1)", []string{"x", "1/(2*(x-1))", "1/(2*(x+1))"}, "Degree num > den"},

		// 3. Irreducible quadratics
		{"1 / (x^3 - 1)", []string{"1/(3*(x-1))", "(-x-2)/(3*(x^2+x+1))"}, "Irreducible quadratic denominator"},

		// 4. Symbolic parameters
		{"1 / (x^2 - a^2)", []string{"(1/(2*a))/(x-a)", "(-1/(2*a))/(x+a)"}, "Symbolic factorization"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := ApartString(tc.expr, "x")
			if err != nil {
				t.Fatalf("ApartString(%q) failed: %v", tc.expr, err)
			}
			for _, term := range tc.want {
				if !strings.Contains(strings.ReplaceAll(got, " ", ""), strings.ReplaceAll(term, " ", "")) {
					t.Errorf("ApartString(%q) = %q, missing expected term %q", tc.expr, got, term)
				}
			}
			t.Logf("PASS: Apart(%q) = %q", tc.expr, got)
		})
	}
}

func TestEdgeCasesDecompose(t *testing.T) {
	cases := []struct {
		expr string
		r    string
		want string
		note string
	}{
		{"x^4 + 2*x^2 + 1", "2", "{g = x^2 + 2*x + 1, h = x^2}", "Bi-quadratic"},
		{"x^6 + x^3 + 1", "2", "{g = x^2 + x + 1, h = x^3}", "Cube composition"},
		{"x^2 + x + 1", "2", "no decomposition", "Prime polynomial"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := DecomposeString(tc.expr, tc.r, "x")
			if err != nil {
				t.Fatalf("DecomposeString(%q, %q) failed: %v", tc.expr, tc.r, err)
			}

			gotClean := strings.ReplaceAll(got, " ", "")
			wantClean := strings.ReplaceAll(tc.want, " ", "")
			if gotClean != wantClean {
				t.Errorf("DecomposeString(...) = %q, want %q", got, tc.want)
			} else {
				t.Logf("PASS: Decompose(%q) = %q", tc.expr, got)
			}
		})
	}
}
