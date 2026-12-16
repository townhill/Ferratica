package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateAffinePlusTanDenominatorDirect(t *testing.T) {
	cases := []struct {
		expr         string
		wantContains string
	}{
		{"1/(2+tan(x))", "log(2*cos(x) + sin(x))"},
		{"2/(1+tan(x))", "log(cos(x) + sin(x))"},
		{"1/(3+tan(2*x+1))", "log(3*cos(2*x + 1) + sin(2*x + 1))"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString failed: %v", err)
			}
			if !strings.Contains(strings.ReplaceAll(got, " ", ""), strings.ReplaceAll(tc.wantContains, " ", "")) {
				t.Fatalf("result %q does not contain %q", got, tc.wantContains)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				if ver == nil {
					t.Fatalf("verification returned nil for %q -> %q", tc.expr, got)
				}
				t.Fatalf("verification failed for %q -> %q: %s", tc.expr, got, ver.Details)
			}
		})
	}
}
