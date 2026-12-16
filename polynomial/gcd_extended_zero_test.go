package polynomial

import "testing"

func TestPolyModInverseZeroGCDIsAnError(t *testing.T) {
	zero := NewPolyOverFieldZero()
	x := NewPolyOverFieldVar("x")
	cases := []struct {
		name string
		a, m *PolyOverField
	}{
		{"0 mod 0", zero, zero},
		{"0 mod x", zero, x},
		{"x mod 0", x, zero},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if inv, err := PolyModInverse(tc.a, tc.m); err == nil {
				t.Fatalf("PolyModInverse(%s) = %v, want an error", tc.name, inv)
			}
			if inv, err := polyModInverseWeightBudgeted(tc.a, tc.m, 1<<20); err == nil {
				t.Fatalf("polyModInverseWeightBudgeted(%s) = %v, want an error", tc.name, inv)
			}
		})
	}
}
