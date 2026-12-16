package polynomial

import (
	"math/big"
	"testing"
	"time"
)

// TestBuildSplittingFieldViaCompositum checks the compositum-based splitting-field construction:
// the common field dimension, the root count, and that every root satisfies the input in K
// (verified inside the builder) — across disjoint, overlapping, and mixed-degree orbit sets.
func TestBuildSplittingFieldViaCompositum(t *testing.T) {
	cases := []struct {
		poly            string
		wantDim, wantRt int
	}{
		{"(x^2-2)*(x^2-3)", 4, 4},  // disjoint quadratics → Q(√2,√3)
		{"(x^2-2)*(x^2-8)", 2, 4},  // overlap: √8 = 2√2, common field stays Q(√2)
		{"(x^3-2)*(x^2-5)", 12, 5}, // S_3 sextic × Q(√5)
		{"x^4-10*x^2+1", 4, 4},     // already split (√2±√3)
		{"x^3-2", 6, 3},            // single S_3 orbit
	}
	for _, tc := range cases {
		t.Run(tc.poly, func(t *testing.T) {
			f, err := parseStandalonePoly(tc.poly, "x")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			sf, ok, err := BuildSplittingFieldViaCompositum(f, "x", 2000, time.Time{})
			if err != nil || !ok {
				t.Fatalf("ok=%v err=%v", ok, err)
			}
			if sf.Dim != tc.wantDim {
				t.Errorf("dim = %d, want %d", sf.Dim, tc.wantDim)
			}
			if len(sf.Roots) != tc.wantRt {
				t.Errorf("roots = %d, want %d", len(sf.Roots), tc.wantRt)
			}
			for k, r := range sf.Roots {
				if len(r) != sf.Dim {
					t.Errorf("root %d has %d coords, want %d", k, len(r), sf.Dim)
				}
			}
		})
	}
}

// TestBuildSplittingFieldViaCompositum_OverlapDependency verifies that a genuine cross-orbit
// ℚ-dependency survives into the common-field coordinates: for (x²−2)(x²−8) some root equals
// exactly 2× another (2√2 = 2·√2).
func TestBuildSplittingFieldViaCompositum_OverlapDependency(t *testing.T) {
	f, err := parseStandalonePoly("(x^2-2)*(x^2-8)", "x")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplittingFieldViaCompositum(f, "x", 2000, time.Time{})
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
