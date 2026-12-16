package polynomial

import (
	"math/big"
	"testing"
	"time"
)

// Ferratica-qf8ih: tower_prefix_factorization.go.

func qf8ihZPoly(coeffs map[int]int64) *PolyOverField {
	p := NewPolyOverFieldZero()
	for e, c := range coeffs {
		p = p.Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(c, 1)), e))
	}
	return p
}

// The splitting field of a product is the field of its largest orbit when that field already
// contains the other orbit's roots, also past the shifted-norm ceiling.
func TestSplittingFieldTowerSeesRootsPastNormCeilingQf8ih(t *testing.T) {
	rA := qf8ihZPoly(map[int]int64{6: 10976, 3: 49, 0: 1})
	for _, tc := range []struct {
		name  string
		other *PolyOverField
		dim   int
		roots int
	}{
		// 27648 z^6 + 1: all six roots are in the degree-36 field of R_A.
		{"R_B", qf8ihZPoly(map[int]int64{6: 27648, 0: 1}), 36, 12},
		// z^3 + 2: eta = -u1*u2 has eta^3 = -2, so the three roots are in the field too.
		{"z^3+2", qf8ihZPoly(map[int]int64{3: 1, 0: 2}), 36, 9},
	} {
		t.Run(tc.name, func(t *testing.T) {
			sf, ok, err := BuildSplittingFieldViaTower(rA.Mul(tc.other), "z", 100000, time.Time{})
			if err != nil {
				t.Fatal(err)
			}
			if !ok {
				t.Fatalf("declined; want the degree-%d field", tc.dim)
			}
			if sf.Dim != tc.dim || len(sf.Roots) != tc.roots {
				t.Fatalf("dim=%d roots=%d, want %d/%d", sf.Dim, len(sf.Roots), tc.dim, tc.roots)
			}
		})
	}
}

// radicalLevelBinomialRoots on Q(w, c) with w^2+w+1 = 0 and c^3 = 2.
func TestRadicalLevelBinomialRootsQf8ih(t *testing.T) {
	ext := NewNestedAlgebraicExtension()
	ext.AddLevel("a", NewPolyOverFieldMonomial("a", rationalOne, 2).Add(NewPolyOverFieldMonomial("a", rationalOne, 1)).Add(NewPolyOverFieldConst(rationalOne)))
	ext.AddLevel("c", NewPolyOverFieldMonomial("c", rationalOne, 3).Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))))
	sf := splitFieldShellFromExt(ext)
	binomial := func(lead, e int64, deg int) *PolyOverField {
		return NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(lead, 1)), deg).
			Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(e, 1))))
	}
	for _, tc := range []struct {
		name  string
		p     *PolyOverField
		found bool
	}{
		{"z^3-2 (j=1, h=1)", binomial(1, 2, 3), true},
		{"z^3-16 (j=1, h=2)", binomial(1, 16, 3), true},
		{"z^3-4 (j=2, h=1)", binomial(1, 4, 3), true},
		{"z^3-27 (j=0, h=3)", binomial(1, 27, 3), true},
		{"4z^3-27 (27/4 = 27*2/8, j=1)", binomial(4, 27, 3), true},
		{"z^3-3: no root in the field", binomial(1, 3, 3), false},
		{"z^3-6: no root in the field", binomial(1, 6, 3), false},
		{"z^2-2: degree differs from the level's", binomial(1, 2, 2), false},
		{"z^3+z-2: not a binomial", binomial(1, 2, 3).Add(NewPolyOverFieldMonomial("z", rationalOne, 1)), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			linear, ok := sf.radicalLevelBinomialRoots(tc.p)
			if ok != tc.found {
				t.Fatalf("found=%v, want %v", ok, tc.found)
			}
			if !ok {
				return
			}
			if len(linear) != 3 {
				t.Fatalf("%d linear factors, want 3", len(linear))
			}
			seen := map[string]bool{}
			for _, f := range linear {
				root, rok := sf.linearFactorRootCoords(f)
				if !rok {
					t.Fatalf("no root from %v", f)
				}
				val, vok := sf.EvalRationalPolyAtRoot(tc.p, root)
				if !vok || !sf.IsZeroVec(val) {
					t.Fatalf("%v is not a root of %v", f, tc.p)
				}
				seen[coordKey(root)] = true
			}
			if len(seen) != 3 {
				t.Fatalf("%d distinct roots, want 3", len(seen))
			}
		})
	}
}
