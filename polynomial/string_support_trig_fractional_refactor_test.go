package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestTryIntegrateTrigOfFractionalPower_RefactorCases(t *testing.T) {
	cases := []struct {
		expr        string
		wantOK      bool
		mustContain []string
	}{
		{
			expr:        "sin(x^(1/2))",
			wantOK:      true,
			mustContain: []string{"sin(x^(1/2))", "cos(x^(1/2))"},
		},
		{
			expr:        "cos(x^(1/3))",
			wantOK:      true,
			mustContain: []string{"sin(x^(1/3))", "cos(x^(1/3))"},
		},
		{
			expr:   "sin(x)",
			wantOK: false,
		},
		{
			expr:   "tan(x^(1/2))",
			wantOK: false,
		},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) != 0 || parsed == nil {
			t.Fatalf("parse failed for %q: %v", tc.expr, errs)
		}
		got, ok := tryIntegrateTrigOfFractionalPower(parsed, "x")
		if ok != tc.wantOK {
			t.Fatalf("tryIntegrateTrigOfFractionalPower(%q) ok=%v, want %v (got=%q)", tc.expr, ok, tc.wantOK, got)
		}
		if !ok {
			continue
		}
		for _, needle := range tc.mustContain {
			if !strings.Contains(got, needle) {
				t.Fatalf("output for %q missing %q: %q", tc.expr, needle, got)
			}
		}
	}
}
