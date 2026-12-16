package polynomial

import (
	"strings"
	"testing"
)

func TestEdgeCasesResidueSum(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      []string
		wantError bool
		errMatch  string
	}{
		// 1. Classic Basel Problem
		{
			"Basel Problem (1/n^2)",
			func() (string, error) { return ResidueSumString("1/n^2", "n") },
			[]string{"(1/6)*pi^2"},
			false,
			"",
		},
		{
			"Alternating zeta 2",
			func() (string, error) { return ResidueSumAltString("1/n^2", "n") },
			[]string{"(-1/12)*pi^2"},
			false,
			"",
		},

		// 2. Reject Odd/Divergent sums
		{
			"Odd harmonic sum rejection",
			func() (string, error) { return ResidueSumString("1/n", "n") },
			nil,
			true,
			"even rational",
		},

		// 3. Complex Non-zero Poles
		{
			"Poles at i, -i",
			func() (string, error) { return ResidueSumString("1/(n^2+1)", "n") },
			// The sum is 1/2 * (pi*coth(pi) - 1). Factor order is formatter-dependent.
			[]string{"(1/2)*", "pi", "coth(pi)", "-(1/2)"},
			false,
			"",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.wantError {
				if err == nil {
					t.Fatalf("expected error containing %q, got success with %q", tc.errMatch, got)
				}
				if !strings.Contains(err.Error(), tc.errMatch) {
					t.Errorf("expected error to contain %q, got %q", tc.errMatch, err.Error())
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}

			gotClean := strings.ReplaceAll(got, " ", "")
			for _, term := range tc.want {
				wantClean := strings.ReplaceAll(term, " ", "")
				if !strings.Contains(gotClean, wantClean) {
					t.Errorf("got %q, want terms containing %q", got, term)
				}
			}
		})
	}
}
