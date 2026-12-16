package polynomial

import (
	"strings"
	"testing"
)

// TestEdgeCasesLimit maps out limitations and uncovered edge cases
// in the limit evaluation engine.
func TestEdgeCasesLimit(t *testing.T) {
	cases := []struct {
		expr  string
		point string
		dir   string
		want  string
		note  string
	}{
		// 1. Classic L'Hôpital & Taylor series equivalence
		{"(x - sin(x)) / x^3", "0", "", "1/6", "L'Hôpital 3 times or series"},
		{"(exp(x) - 1 - x) / x^2", "0", "", "1/2", "Exponential expansion"},
		{"(cos(x) - 1) / x^2", "0", "", "-1/2", "Cosine expansion"},

		// 2. Indeterminate Power Forms (0^0, 1^inf, inf^0)
		{"x^x", "0", "+", "1", "0^0 form"},
		{"(1 + x)^(1/x)", "0", "", "exp(1)", "1^inf form -> e"},
		{"(1 + 1/x)^x", "inf", "", "exp(1)", "1^inf at infinity -> e"},
		{"cos(x)^(1/x^2)", "0", "", "exp(-1/2)", "1^inf with trig -> 1/sqrt(e)"},

		// 3. Essential Singularities & Directional limits
		{"exp(-1/x^2)", "0", "", "0", "essential singularity"},
		{"exp(1/x)", "0", "+", "Infinity", "right-sided essential singularity"},
		{"exp(1/x)", "0", "-", "0", "left-sided essential singularity"},

		// 4. Oscillation, Squeeze, & Asymptotic
		{"sin(1/x)", "0", "", "Does not exist", "bounded oscillation"},
		{"x * sin(1/x)", "0", "", "0", "squeeze theorem"},
		{"sin(x) / x", "inf", "", "0", "squeeze at infinity"},

		// 5. Growth Hierarchy (Inf)
		{"log(x) / x", "inf", "", "0", "log vs poly at infinity"},
		{"x^5 / exp(x)", "inf", "", "0", "poly vs exp at infinity"},

		// 6. Radicals
		{"(sqrt(1+x) - 1) / x", "0", "", "1/2", "radical conjugation"},

		// 7. Special Functions
		{"erf(x) / x", "0", "", "2/sqrt(pi)", "error function limit"},

		// 8. Complex path / Res poles
		{"(x^2 + 1) / (x - i)", "i", "", "2*i", "complex limit"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr+"_at_"+tc.point, func(t *testing.T) {
			got, err := LimitString(tc.expr, "x", tc.point, tc.dir)
			if err != nil {
				t.Fatalf("LimitString(%q, x->%s) failed: %v [%s]", tc.expr, tc.point, err, tc.note)
			}

			// Simple normalization for comparison
			gotClean := strings.ReplaceAll(got, " ", "")
			wantClean := strings.ReplaceAll(tc.want, " ", "")

			if gotClean != wantClean {
				t.Errorf("LimitString(%q, x->%s) = %q, want %q [%s]", tc.expr, tc.point, got, tc.want, tc.note)
			} else {
				t.Logf("PASS: LimitString(%q, x->%s) = %q", tc.expr, tc.point, got)
			}
		})
	}
}
