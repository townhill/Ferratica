package polynomial

import (
	"strings"
	"testing"
)

func TestEdgeCasesInverseSeries(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      []string
		wantError bool
	}{
		// 1. Classical Reversion (arcsin from sin)
		{
			"Inverse of sin(z)",
			func() (string, error) { return InverseSeriesString("sin(z)", "z", "0", "w", "3") },
			[]string{"w", "1/6*w^3"},
			false,
		},
		{
			"Inverse of exp(z)-1",
			func() (string, error) { return InverseSeriesString("exp(z)-1", "z", "0", "w", "3") },
			[]string{"w", "-1/2*w^2", "1/3*w^3"}, // log(1+w) series
			false,
		},

		// 2. Non-invertible cases
		{
			"Zero derivative fails inversion",
			func() (string, error) { return InverseSeriesString("z^2", "z", "0", "w", "3") },
			nil,
			true,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.wantError {
				if err == nil {
					t.Fatalf("expected error, got success with %q", got)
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

func TestEdgeCasesRouche(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		wantZeros string
		wantError bool
	}{
		// 1. Simple dominance
		{
			"Trivial z^3 dominance",
			func() (string, error) { return DominantTermZerosString("z^3 + z/2", "z", "0", "1") },
			"zeros=3",
			false,
		},
		{
			"Tie fails certification",
			func() (string, error) { return DominantTermZerosString("z^2 + 1", "z", "0", "1") },
			"",
			true, // Lowerbound is exactly 0
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.wantError {
				if err == nil {
					t.Fatalf("expected error, got %q", got)
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			gotClean := strings.ReplaceAll(got, " ", "")
			wantClean := strings.ReplaceAll(tc.wantZeros, " ", "")
			if !strings.Contains(gotClean, wantClean) {
				t.Errorf("got %q, want it to contain %q", got, tc.wantZeros)
			}
		})
	}
}
