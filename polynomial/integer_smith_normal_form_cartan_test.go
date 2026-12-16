package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-g28a: IntegerSmithNormalForm hung on the D6 Cartan matrix.
//
// euclideanReduceSmithRow/Col swapped whenever |entry| < |pivot|, which is TRUE once the entry has
// been reduced to zero. That swapped the freshly-zeroed row (or column) into the pivot position,
// leaving a zero pivot; the next pass swapped the real pivot back, and the two ping-ponged
// forever. The matrix D stayed tiny throughout -- it was the TRANSFORM matrix U that grew past
// 35000 bits, until a single big.Int multiplication stopped returning.
//
// The Cartan matrices are the natural regression corpus: they are small integer matrices whose
// cokernel P/Q is the centre of the corresponding simply connected compact group, so the expected
// answers are known independently of this implementation.

func cartanMatrixForTest(family string, n int) [][]*big.Int {
	rs, err := newLieRootSystem(family, n)
	if err != nil {
		return nil
	}
	out := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			out[i][j] = big.NewInt(int64(rs.Cartan[i][j]))
		}
	}
	return out
}

func formatTorsionForTest(g AbelianGroupDecomposition) string {
	parts := make([]string, 0, len(g.Torsion))
	for _, t := range g.Torsion {
		if t == nil || t.Cmp(big.NewInt(1)) == 0 {
			continue
		}
		parts = append(parts, "Z/"+t.String())
	}
	if len(parts) == 0 {
		return "trivial"
	}
	return strings.Join(parts, " x ")
}

// TestSmithNormalFormOnCartanMatrices covers every classical family well past the rank that used
// to hang, and pins the cokernel against the known centres.
func TestSmithNormalFormOnCartanMatrices(t *testing.T) {
	cases := []struct {
		family string
		rank   int
		want   string
	}{
		{"A", 1, "Z/2"}, {"A", 2, "Z/3"}, {"A", 4, "Z/5"}, {"A", 7, "Z/8"},
		{"B", 2, "Z/2"}, {"B", 5, "Z/2"}, {"B", 8, "Z/2"},
		{"C", 3, "Z/2"}, {"C", 6, "Z/2"}, {"C", 8, "Z/2"},
		// D_n: order 4 for every n, but the GROUP differs by parity.
		{"D", 4, "Z/2 x Z/2"},
		{"D", 5, "Z/4"},
		{"D", 6, "Z/2 x Z/2"}, // the case that hung
		{"D", 7, "Z/4"},
		{"D", 8, "Z/2 x Z/2"},
		{"D", 9, "Z/4"},
	}
	for _, tc := range cases {
		m := cartanMatrixForTest(tc.family, tc.rank)
		if m == nil {
			t.Fatalf("%s%d: could not build the Cartan matrix", tc.family, tc.rank)
		}
		res, err := IntegerSmithNormalForm(m)
		if err != nil {
			t.Fatalf("%s%d: %v", tc.family, tc.rank, err)
		}
		if got := formatTorsionForTest(res.Cokernel); got != tc.want {
			t.Fatalf("%s%d cokernel = %s, want %s", tc.family, tc.rank, got, tc.want)
		}
		if res.Cokernel.FreeRank != 0 {
			t.Fatalf("%s%d: the Cartan matrix is nonsingular, so P/Q must be finite; got free rank %d",
				tc.family, tc.rank, res.Cokernel.FreeRank)
		}
	}
}

// TestSmithNormalFormTransformStaysSmall guards the actual failure mode. The hang was unbounded
// growth in the TRANSFORM matrices while D stayed small, so a test that only checked D would not
// have caught it. Cartan entries are in {-2,-1,0,2}; a correct reduction keeps the transforms tiny.
func TestSmithNormalFormTransformStaysSmall(t *testing.T) {
	for _, tc := range []struct {
		family string
		rank   int
	}{{"D", 6}, {"D", 7}, {"D", 8}, {"B", 8}, {"A", 7}} {
		res, err := IntegerSmithNormalForm(cartanMatrixForTest(tc.family, tc.rank))
		if err != nil {
			t.Fatalf("%s%d: %v", tc.family, tc.rank, err)
		}
		maxBits := 0
		for _, mat := range [][][]*big.Int{res.DiagonalMatrix, res.LeftTransform, res.RightTransform} {
			for i := range mat {
				for j := range mat[i] {
					if b := mat[i][j].BitLen(); b > maxBits {
						maxBits = b
					}
				}
			}
		}
		// Generous: the observed hang reached tens of thousands of bits.
		if maxBits > 64 {
			t.Fatalf("%s%d: transform entries reached %d bits; the reduction is growing "+
				"coefficients again (g28a)", tc.family, tc.rank, maxBits)
		}
	}
}

// TestSmithNormalFormRectangularAndSingular keeps the non-square and rank-deficient paths covered,
// since the swap condition touched by the fix is shared by all of them.
func TestSmithNormalFormRectangularAndSingular(t *testing.T) {
	mk := func(rows [][]int64) [][]*big.Int {
		out := make([][]*big.Int, len(rows))
		for i, r := range rows {
			out[i] = make([]*big.Int, len(r))
			for j, v := range r {
				out[i][j] = big.NewInt(v)
			}
		}
		return out
	}
	// The cokernel of A: Z^cols -> Z^rows is Z^rows / im(A), so its FREE rank is rows - rank.
	// (Not cols - rank: that is the kernel's rank.)
	cases := []struct {
		name     string
		m        [][]*big.Int
		wantRank int
	}{
		{"2x3 full row rank", mk([][]int64{{2, 4, 4}, {-6, 6, 12}}), 2},
		{"singular 2x2", mk([][]int64{{1, 2}, {2, 4}}), 1},
		{"zero 2x2", mk([][]int64{{0, 0}, {0, 0}}), 0},
		{"identity 3x3", mk([][]int64{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}), 3},
	}
	for _, tc := range cases {
		res, err := IntegerSmithNormalForm(tc.m)
		if err != nil {
			t.Fatalf("%s: %v", tc.name, err)
		}
		if res.Rank != tc.wantRank {
			t.Fatalf("%s: rank %d, want %d", tc.name, res.Rank, tc.wantRank)
		}
		wantFree := len(tc.m) - tc.wantRank
		if res.Cokernel.FreeRank != wantFree {
			t.Fatalf("%s: cokernel free rank %d, want rows-rank = %d",
				tc.name, res.Cokernel.FreeRank, wantFree)
		}
	}
}
