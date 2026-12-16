package polynomial

import (
	"strings"
	"testing"
)

func TestEdgeCasesArgumentPrinciple(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      string
		wantError bool
	}{
		// 1. Basic Multiplicity Check
		{
			"Multiplicity inside disk",
			func() (string, error) { return CountZerosString("(z-0.5)^2", "z", "0", "1") },
			"2",
			false,
		},
		{
			"Cubic multiplicity",
			func() (string, error) { return CountZerosString("z^3", "z", "0", "1") },
			"3",
			false,
		},

		// 2. Meromorphic rational functions
		{
			"Zeros and Poles in unit disk",
			func() (string, error) { return ArgumentPrincipleString("(z-0.5)/(z+0.5)", "z", "0", "1") },
			"{zeros = 1, poles = 1, winding = 0}",
			false,
		},
		{
			"Double pole inside",
			func() (string, error) { return ArgumentPrincipleString("1/z^2", "z", "0", "1") },
			"{zeros = 0, poles = 2, winding = -2}",
			false,
		},

		// 3. Boundary failure cases
		{
			"Root exactly on boundary",
			func() (string, error) { return CountZerosString("z-1", "z", "0", "1") },
			"boundary root detected",
			true, // Should error out
		},

		// 4. Irrational exact roots
		{
			"Exact algebraic roots inside",
			func() (string, error) { return CountZerosString("z^2 - 1/2", "z", "0", "1") },
			"2",
			false,
		},
		{
			"Exact algebraic root outside",
			func() (string, error) { return CountZerosString("z^2 - 2", "z", "0", "1") },
			"0",
			false,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.wantError {
				if err == nil {
					t.Fatalf("expected error containing %q, got success with %q", tc.want, got)
				}
				if !strings.Contains(err.Error(), tc.want) {
					t.Errorf("expected error to contain %q, got %q", tc.want, err.Error())
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Errorf("got %q, want %q", got, tc.want)
			}
		})
	}
}
