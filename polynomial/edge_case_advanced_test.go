package polynomial

import (
	"strings"
	"testing"
)

func TestEdgeCasesSeries(t *testing.T) {
	cases := []struct {
		expr  string
		point string
		order string
		want  []string
		note  string
	}{
		// 1. Classic Taylor Series
		{"sin(x)", "0", "5", []string{"x", "-1/6*x^3", "1/120*x^5"}, "Sine expansion"},
		{"exp(x)", "0", "4", []string{"1", "x", "1/2*x^2", "1/6*x^3", "1/24*x^4"}, "Exponential expansion"},

		// 2. Log series
		{"log(1+x)", "0", "4", []string{"x", "-1/2*x^2", "1/3*x^3", "-1/4*x^4"}, "Logarithmic Taylor series"},

		// 3. Laurent Series (Rational)
		{"(x^2 + 1) / (x^3 - x^4)", "0", "1", []string{"1/x^3", "1/x^2", "2/x", "2"}, "Laurent partial fractions/series mix"},

		// 4. Expansion at non-zero point
		{"1/x", "1", "3", []string{"1", "-(x-1)", "(x-1)^2", "-(x-1)^3"}, "Geometric shift"},

		// 5. Transcendental pole fallback / limits
		// exp(x)/x^2 is not purely rational but can we expand it at x=0?
		{"exp(x) / x^2", "0", "2", []string{"1/x^2", "1/x", "1/2"}, "Essential or Laurent-transcendental mixture"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr+"_at_"+tc.point, func(t *testing.T) {
			got, err := SeriesString(tc.expr, "x", tc.point, tc.order)
			if err != nil {
				t.Fatalf("SeriesString(%q, x->%s, O=%s) failed: %v", tc.expr, tc.point, tc.order, err)
			}
			for _, term := range tc.want {
				if !strings.Contains(strings.ReplaceAll(got, " ", ""), strings.ReplaceAll(term, " ", "")) {
					t.Errorf("Series(...) = %q, missing expected term %q", got, term)
				}
			}
			t.Logf("PASS: Series(%q) = %q", tc.expr, got)
		})
	}
}

func TestEdgeCasesGosper(t *testing.T) {
	cases := []struct {
		term string
		want string
		none bool
	}{
		// 1. Classical hypergeometric sums (rational only)
		{"1 / (n*(n+1))", "-1/n", false},
		{"n^2", "1/3*n^3 - 1/2*n^2 + 1/6*n", false},

		// 2. Unsummable terms (no rational antidifference)
		{"1 / n^2", "", true},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.term, func(t *testing.T) {
			got, ok, err := GosperSummationString(tc.term, "n")
			if err != nil {
				t.Fatalf("GosperSummation(%q) failed: %v", tc.term, err)
			}
			if tc.none {
				if ok {
					t.Errorf("GosperSummation(%q) unexpectedly found sum: %q", tc.term, got)
				} else {
					t.Logf("PASS: GosperSummation(%q) correctly proved unsummable", tc.term)
				}
				return
			}
			if !ok {
				t.Errorf("GosperSummation(%q) failed to find sum, want %q", tc.term, tc.want)
				return
			}
			diff, diffErr := SimplifyString("(("+got+")-("+tc.want+"))", "n")
			if diffErr != nil {
				t.Fatalf("failed to compare Gosper outputs semantically: %v", diffErr)
			}
			if strings.TrimSpace(diff) != "0" {
				t.Errorf("GosperSummation(...) = %q, want %q", got, tc.want)
			} else {
				t.Logf("PASS: GosperSummation(%q) = %q", tc.term, got)
			}
		})
	}
}
