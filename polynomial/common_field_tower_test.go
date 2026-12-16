package polynomial

import (
	"math/big"
	"testing"
	"time"
)

// TestBuildSplittingFieldViaTower checks the tower-relative splitting-field construction across
// disjoint, overlapping, and mixed-degree orbit sets: the common-field dimension, root count, and
// (verified inside the builder) that every root satisfies f in K.
func TestBuildSplittingFieldViaTower(t *testing.T) {
	cases := []struct {
		poly            string
		wantDim, wantRt int
	}{
		{"(x^2-2)*(x^2-3)", 4, 4},
		{"(x^2-2)*(x^2-8)", 2, 4}, // overlap: √8 = 2√2
		{"(x^3-2)*(x^2-5)", 12, 5},
		{"x^3-2", 6, 3},
		{"(x^2-2)*(x^3-2)", 12, 5},
	}
	for _, tc := range cases {
		t.Run(tc.poly, func(t *testing.T) {
			f, err := parseStandalonePoly(tc.poly, "x")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			sf, ok, err := BuildSplittingFieldViaTower(f, "x", 4000, time.Time{})
			if err != nil || !ok {
				t.Fatalf("ok=%v err=%v", ok, err)
			}
			if sf.Dim != tc.wantDim {
				t.Errorf("dim = %d, want %d", sf.Dim, tc.wantDim)
			}
			if len(sf.Roots) != tc.wantRt {
				t.Errorf("roots = %d, want %d", len(sf.Roots), tc.wantRt)
			}
		})
	}
}

// TestBuildSplittingFieldViaTower_OverlapDependency confirms a cross-orbit ℚ-dependency survives
// into the common-field coordinates (2√2 = 2·√2 for (x²−2)(x²−8)).
func TestBuildSplittingFieldViaTower_OverlapDependency(t *testing.T) {
	f, err := parseStandalonePoly("(x^2-2)*(x^2-8)", "x")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplittingFieldViaTower(f, "x", 4000, time.Time{})
	if err != nil || !ok {
		t.Fatalf("ok=%v err=%v", ok, err)
	}
	found := false
	for a := range sf.Roots {
		for b := range sf.Roots {
			if a == b {
				continue
			}
			eq := true
			for i := range sf.Roots[a] {
				if sf.Roots[a][i].Cmp(new(big.Rat).Mul(big.NewRat(2, 1), sf.Roots[b][i])) != 0 {
					eq = false
					break
				}
			}
			if eq {
				found = true
			}
		}
	}
	if !found {
		t.Errorf("expected a root r with r = 2·r' in the common-field coordinates")
	}
}
