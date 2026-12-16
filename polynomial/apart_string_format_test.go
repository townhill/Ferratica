package polynomial

import (
	"strings"
	"testing"
)

func TestApartString_NormalizedDisplayFamilies(t *testing.T) {
	cases := []struct {
		expr string
		want []string
	}{
		{"1 / (x^2 * (x-1)^2)", []string{"1/x^2", "2/x", "1/(x-1)^2", "-2/(x-1)"}},
		{"x^3 / (x^2 - 1)", []string{"x", "1/(2*(x-1))", "1/(2*(x+1))"}},
		{"1 / (x^3 - 1)", []string{"1/(3*(x-1))", "(-x-2)/(3*(x^2+x+1))"}},
		{"1 / (x^2 - a^2)", []string{"(-1/(2*a))/(x+a)", "(1/(2*a))/(x-a)"}},
	}

	for _, tc := range cases {
		got, err := ApartString(tc.expr, "x")
		if err != nil {
			t.Fatalf("ApartString(%q) failed: %v", tc.expr, err)
		}
		gotCompact := strings.ReplaceAll(got, " ", "")
		for _, want := range tc.want {
			wantCompact := strings.ReplaceAll(want, " ", "")
			if !strings.Contains(gotCompact, wantCompact) {
				t.Fatalf("ApartString(%q) = %q, missing expected term %q", tc.expr, got, want)
			}
		}
	}
}

func TestApartStringPreservesConstantEmbedding(t *testing.T) {
	for _, input := range []string{"1/((e+x)*(1+x))", "(1+x)/((pi+x)^2*(2+x))"} {
		got, err := ApartString(input, "x")
		if err != nil {
			t.Fatal(err)
		}
		difference, _, err := parseStandaloneRational("("+got+")-("+input+")", "x")
		if err != nil || difference == nil || !difference.IsZero() {
			t.Fatalf("partial fraction identity lost constants: %s -> %s (%v)", input, got, err)
		}
	}
}
