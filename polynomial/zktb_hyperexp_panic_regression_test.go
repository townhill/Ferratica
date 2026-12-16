package polynomial

import (
	"strings"
	"testing"
)

func TestZktb_NoPanicOnSinhCoshQuarticFamilies(t *testing.T) {
	cases := []string{
		"sinh(x)*cosh(x)/(1+sinh(x)^4)",
		"sinh(x)*cosh(x)/(1+cosh(x)^4)",
	}

	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("unexpected panic for %q: %v", expr, r)
				}
			}()

			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary antiderivative for %q, got %q", expr, got)
			}
			if !strings.Contains(got, "arctan(") {
				t.Fatalf("expected arctan-form antiderivative for %q, got %q", expr, got)
			}
		})
	}
}
