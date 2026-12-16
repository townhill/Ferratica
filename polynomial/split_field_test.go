package polynomial

import (
	"math/big"
	"testing"
)

// TestBuildSplitField verifies the exact splitting-field construction: the field dimension,
// the number of roots, and — the key soundness property — that every returned root actually
// satisfies the input polynomial in the common field K (f(root) == 0).
func TestBuildSplitField(t *testing.T) {
	cases := []struct {
		poly            string
		wantDim, wantRt int
		traceNum        int64 // sum of roots = trace = -coeff_{n-1}/lead, as a rational
		traceDen        int64
	}{
		{"x^2-3", 2, 2, 0, 1},
		{"x^2+1", 2, 2, 0, 1},
		{"9*x^2-3*x+1", 2, 2, 1, 3},
		{"57*x^3-76*x^2+22*x-2", 6, 3, 4, 3}, // S_3 sextic; trace 76/57 = 4/3
		{"x^2-2", 2, 2, 0, 1},
		{"(x^2-2)*(x^2-3)", 4, 4, 0, 1}, // compositum Q(√2,√3), dim 4
		{"x^3-2", 6, 3, 0, 1},           // pure cubic, S_3 splitting field dim 6
	}
	for _, tc := range cases {
		t.Run(tc.poly, func(t *testing.T) {
			f, err := parseStandalonePoly(tc.poly, "x")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			sf, ok, err := BuildSplitField(f, "x", 500)
			if err != nil || !ok || sf == nil {
				t.Fatalf("BuildSplitField ok=%v err=%v", ok, err)
			}
			if sf.Dim != tc.wantDim {
				t.Errorf("dim = %d, want %d", sf.Dim, tc.wantDim)
			}
			if len(sf.Roots) != tc.wantRt {
				t.Errorf("roots = %d, want %d", len(sf.Roots), tc.wantRt)
			}
			// Soundness: every root satisfies f in K.
			for i, r := range sf.Roots {
				val, ok := sf.EvalRationalPolyAtRoot(f, r)
				if !ok {
					t.Fatalf("eval root %d failed", i)
				}
				if !sf.IsZeroVec(val) {
					t.Errorf("root %d does NOT satisfy f in K: f(root)=%v", i, ratVecString(val))
				}
			}
			// Trace: sum of roots == trace·1.
			sum := make([]*big.Rat, sf.Dim)
			for i := range sum {
				sum[i] = new(big.Rat)
			}
			for _, r := range sf.Roots {
				for i := range r {
					sum[i].Add(sum[i], r[i])
				}
			}
			wantTrace := sf.scalarVec(big.NewRat(tc.traceNum, tc.traceDen))
			for i := range sum {
				if sum[i].Cmp(wantTrace[i]) != 0 {
					t.Errorf("sum of roots != trace %d/%d: got %v", tc.traceNum, tc.traceDen, ratVecString(sum))
					break
				}
			}
		})
	}
}

// TestBuildSplitField_BudgetDecline confirms a clean typed decline (ok=false, no error/panic)
// when the splitting-field dimension exceeds the budget.
func TestBuildSplitField_BudgetDecline(t *testing.T) {
	f, err := parseStandalonePoly("x^5-7", "x") // splitting field Q(ζ_5, ⁵√7), dim 20
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplitField(f, "x", 8) // budget 8 < 20
	if err != nil {
		t.Fatalf("budget decline must not error: %v", err)
	}
	if ok || sf != nil {
		t.Fatalf("expected ok=false budget decline, got ok=%v", ok)
	}
}

func TestRootsOfPolynomialInField_CubeRootsOfUnity(t *testing.T) {
	one := NewRationalConst(big.NewRat(1, 1))
	residuePolynomial := NewPolyOverFieldMonomial(
		"z",
		NewRationalConst(big.NewRat(27, 1)),
		6,
	).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))
	sf, ok, err := BuildSplitField(residuePolynomial, "z", 100000)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitField: ok=%v err=%v", ok, err)
	}

	unityPolynomial := NewPolyOverFieldMonomial("u", one, 3).
		Sub(NewPolyOverFieldConst(one))
	roots, ok, err := sf.RootsOfPolynomialInField(unityPolynomial, "u")
	if err != nil || !ok {
		t.Fatalf("RootsOfPolynomialInField: ok=%v err=%v", ok, err)
	}
	if len(roots) != 3 {
		t.Fatalf("got %d cube roots of unity, want 3", len(roots))
	}
}

func ratVecString(v []*big.Rat) []string {
	out := make([]string, len(v))
	for i, x := range v {
		out[i] = x.RatString()
	}
	return out
}
