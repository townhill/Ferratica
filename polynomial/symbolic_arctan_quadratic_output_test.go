package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_SymbolicQuadraticArctanOutput(t *testing.T) {
	cases := []string{
		"1/(x^2 + a^2)",
		"1/(x^2 + 4*a^2)",
	}

	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.Contains(got, "Σ_{") {
				t.Fatalf("expected real arctan output, got %q", got)
			}
			if !strings.Contains(got, "arctan(") {
				t.Fatalf("expected arctan output, got %q", got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q: %+v (output=%q)", expr, ver, got)
			}
		})
	}
}
