package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_TrigSumOfCubesReciprocalFamilies(t *testing.T) {
	cases := []struct {
		expr       string
		wantTokens []string
	}{
		{
			expr:       "1/(sin(x)^3 + cos(x)^3)",
			wantTokens: []string{"log(", "arctan(", "sin(x) - cos(x)"},
		},
		{
			expr:       "1/(sin(2*x+1)^3 + cos(2*x+1)^3)",
			wantTokens: []string{"log(", "arctan(", "sin(2*x + 1) - cos(2*x + 1)"},
		},
	}

	for _, tc := range cases {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: IntegrateString error: %v", tc.expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: expected elementary antiderivative, got %s", tc.expr, got)
		}
		for _, token := range tc.wantTokens {
			if !strings.Contains(got, token) {
				t.Fatalf("%s: expected result %q to contain %q", tc.expr, got, token)
			}
		}
		if ver := VerifyByDifferentiation(tc.expr, got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("%s: verification failed for %q: %+v", tc.expr, got, ver)
		}
	}
}
