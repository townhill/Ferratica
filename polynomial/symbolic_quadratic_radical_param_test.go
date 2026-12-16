package polynomial

import (
	"strings"
	"testing"
)

func TestSymbolicQuadraticRadicalParam_ReciprocalFamily(t *testing.T) {
	cases := []struct {
		expr     string
		contains []string
	}{
		{"1/sqrt(a^2-x^2)", []string{"arctan(", "sqrt(a^2 - x^2)"}},
		{"b/sqrt(a^2-x^2)", []string{"b", "arctan(", "sqrt(a^2 - x^2)"}},
		{"1/sqrt((a+b)^2-x^2)", []string{"arctan(", "sqrt((a + b)^2 - x^2)"}},
	}

	for _, tc := range cases {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.expr, err)
		}
		for _, want := range tc.contains {
			if !strings.Contains(got, want) {
				t.Fatalf("%s: result %q missing %q", tc.expr, got, want)
			}
		}
		ver := VerifyByDifferentiation(tc.expr, got, "x")
		if ver == nil || !ver.Valid {
			t.Fatalf("%s: verification failed: %+v", tc.expr, ver)
		}
	}
}

func TestSymbolicQuadraticRadicalParam_SqrtFamily(t *testing.T) {
	cases := []struct {
		expr     string
		contains []string
	}{
		{"sqrt(a^2-x^2)", []string{"sqrt(a^2 - x^2)", "arctan("}},
		{"3*sqrt(a^2-x^2)", []string{"3", "sqrt(a^2 - x^2)", "arctan("}},
		{"sqrt((a+b)^2-x^2)", []string{"sqrt((a + b)^2 - x^2)", "arctan("}},
	}

	for _, tc := range cases {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", tc.expr, err)
		}
		for _, want := range tc.contains {
			if !strings.Contains(got, want) {
				t.Fatalf("%s: result %q missing %q", tc.expr, got, want)
			}
		}
		ver := VerifyByDifferentiation(tc.expr, got, "x")
		if ver == nil || !ver.Valid {
			t.Fatalf("%s: verification failed: %+v", tc.expr, ver)
		}
	}
}
