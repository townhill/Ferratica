package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-uq9i: classical Lie algebra representation constructors.
// Fulton-Harris Lectures 15-20 and Hall Ch.7.
//
// Every dimension reported by the implementation comes from the Weyl dimension formula applied to
// the constructed highest weight. The tests check it against INDEPENDENT closed forms (binomial
// coefficients, powers of two), so agreement is a genuine cross-check of two different
// computations rather than a restatement of one.

func lieRepBinomial(n, k int) *big.Int {
	if k < 0 || k > n {
		return big.NewInt(0)
	}
	return new(big.Int).Binomial(int64(n), int64(k))
}

func TestLieStandardRepresentationDimensions(t *testing.T) {
	cases := []struct {
		family, rank string
		wantDim      int
	}{
		{"A", "3", 4}, // sl(4) on k^4
		{"B", "3", 7}, // so(7)
		{"C", "3", 6}, // sp(6)
		{"D", "4", 8}, // so(8)
	}
	for _, tc := range cases {
		got, err := LieStandardRepresentationString(tc.family, tc.rank)
		if err != nil {
			t.Fatalf("%s%s: %v", tc.family, tc.rank, err)
		}
		if !strings.Contains(got, "dim "+itoaForTest(tc.wantDim)) {
			t.Fatalf("%s%s standard: got %q, want dimension %d", tc.family, tc.rank, got, tc.wantDim)
		}
	}
}

// TestLieExteriorPowerMatchesBinomial: for sl_m the exterior powers of the standard module are the
// fundamental representations, so the Weyl dimension must equal C(m,k).
func TestLieExteriorPowerMatchesBinomial(t *testing.T) {
	for _, n := range []int{2, 3, 4, 5} {
		m := n + 1 // sl_m has A_n type with m = n+1
		for k := 1; k < m; k++ {
			got, err := LieExteriorPowerString("A", itoaForTest(n), itoaForTest(k))
			if err != nil {
				t.Fatalf("A%d Lambda^%d: %v", n, k, err)
			}
			want := lieRepBinomial(m, k).String()
			if !strings.Contains(got, "dim "+want) {
				t.Fatalf("A%d Lambda^%d: got %q, want dim C(%d,%d) = %s", n, k, got, m, k, want)
			}
		}
	}
}

// TestLieSymmetricPowerMatchesBinomial: Sym^k of an m-dimensional space has dimension C(m+k-1,k),
// and for sl_m it stays irreducible, so the Weyl dimension must match exactly.
func TestLieSymmetricPowerMatchesBinomial(t *testing.T) {
	for _, n := range []int{2, 3, 4} {
		m := n + 1
		for k := 1; k <= 4; k++ {
			got, err := LieSymmetricPowerString("A", itoaForTest(n), itoaForTest(k))
			if err != nil {
				t.Fatalf("A%d Sym^%d: %v", n, k, err)
			}
			want := lieRepBinomial(m+k-1, k).String()
			if !strings.Contains(got, "dim "+want) {
				t.Fatalf("A%d Sym^%d: got %q, want dim C(%d,%d) = %s", n, k, got, m+k-1, k, want)
			}
		}
	}
}

// TestLieReducibleConstructionsSumToTheFullSpace: for the orthogonal and symplectic families the
// exterior/symmetric powers are reducible, and the reported constituents must account for the
// WHOLE space -- C(m,k) for Lambda^k and C(m+k-1,k) for Sym^k.
func TestLieReducibleConstructionsSumToTheFullSpace(t *testing.T) {
	// Lambda^2 of sp(6): C(6,2) = 15 = 14 + 1.
	got, err := LieExteriorPowerString("C", "3", "2")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "REDUCIBLE") || !strings.Contains(got, "total dim 15") {
		t.Fatalf("Lambda^2 sp(6) must be reducible with total dim C(6,2)=15, got %q", got)
	}
	// Sym^2 of so(7): C(8,2) = 28 = 27 + 1.
	got, err = LieSymmetricPowerString("B", "3", "2")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "REDUCIBLE") || !strings.Contains(got, "total dim 28") {
		t.Fatalf("Sym^2 so(7) must be reducible with total dim C(8,2)=28, got %q", got)
	}
}

// TestLieSpinDimensions: so(2n+1) has one spin module of dimension 2^n; so(2n) has two half-spin
// modules of dimension 2^(n-1).
func TestLieSpinDimensions(t *testing.T) {
	for _, n := range []int{2, 3, 4} {
		got, err := LieSpinRepresentationString("B", itoaForTest(n))
		if err != nil {
			t.Fatalf("B%d: %v", n, err)
		}
		want := new(big.Int).Lsh(big.NewInt(1), uint(n)).String()
		if !strings.Contains(got, "dim "+want) {
			t.Fatalf("B%d spin: got %q, want dim 2^%d = %s", n, got, n, want)
		}
	}
	for _, n := range []int{4, 5} {
		got, err := LieSpinRepresentationString("D", itoaForTest(n))
		if err != nil {
			t.Fatalf("D%d: %v", n, err)
		}
		want := new(big.Int).Lsh(big.NewInt(1), uint(n-1)).String()
		if strings.Count(got, "dim "+want) != 2 {
			t.Fatalf("D%d must have TWO half-spin modules of dim 2^%d = %s, got %q",
				n, n-1, want, got)
		}
	}
	if _, err := LieSpinRepresentationString("A", "3"); err == nil {
		t.Fatalf("spin modules are only defined for B and D; A must be declined")
	}
}

// TestLieDualRepresentation pins the duality rule. The sl(3) standard module is famously NOT
// self-dual, which is what caught a bug where the family letter was read from a field that also
// carries the rank ("A2"), so the label reversal silently never fired.
func TestLieDualRepresentation(t *testing.T) {
	cases := []struct {
		family, rank, weight, wantDual string
		selfDual                       bool
	}{
		{"sl3", "", "[1,0]", "[0, 1]", false}, // standard vs anti-standard
		{"sl3", "", "[0,1]", "[1, 0]", false},
		{"sl3", "", "[1,1]", "[1, 1]", true}, // adjoint is self-dual
		{"sl3", "", "[2,0]", "[0, 2]", false},
		{"C", "3", "[1,0,0]", "[1, 0, 0]", true},            // symplectic modules are self-dual
		{"B", "3", "[1,0,0]", "[1, 0, 0]", true},            // odd orthogonal: w0 = -1
		{"D", "4", "[0,0,1,0]", "[0, 0, 1, 0]", true},       // D even: self-dual
		{"D", "5", "[0,0,0,1,0]", "[0, 0, 0, 0, 1]", false}, // D odd: half-spins are dual
	}
	for _, tc := range cases {
		got, err := LieDualRepresentationString(tc.family, tc.rank, tc.weight)
		if err != nil {
			t.Fatalf("%s%s %s: %v", tc.family, tc.rank, tc.weight, err)
		}
		if !strings.Contains(got, "V"+tc.wantDual) {
			t.Fatalf("%s%s dual of %s: got %q, want %s", tc.family, tc.rank, tc.weight, got, tc.wantDual)
		}
		wantSelf := "self_dual = false"
		if tc.selfDual {
			wantSelf = "self_dual = true"
		}
		if !strings.Contains(got, wantSelf) {
			t.Fatalf("%s%s %s: got %q, want %s", tc.family, tc.rank, tc.weight, got, wantSelf)
		}
	}
}

// TestLieTensorProductDecompositions pins classical decompositions. The implementation already
// refuses to return a decomposition whose dimensions do not sum to the product, so these cases
// also exercise that internal consistency check.
func TestLieTensorProductDecompositions(t *testing.T) {
	cases := []struct {
		family, rank, lambda, mu string
		wantParts                []string
		wantTotal                string
	}{
		// sl(2): V_1 x V_1 = V_2 + V_0 (spin 1/2 tensor spin 1/2 = triplet + singlet).
		{"A", "1", "[1]", "[1]", []string{"V[2](dim 3)", "V[0](dim 1)"}, "4"},
		// sl(2): V_2 x V_1 = V_3 + V_1.
		{"A", "1", "[2]", "[1]", []string{"V[3](dim 4)", "V[1](dim 2)"}, "6"},
		// sl(3): standard x anti-standard = adjoint + trivial (3 x 3bar = 8 + 1).
		{"A", "2", "[1,0]", "[0,1]", []string{"V[1, 1](dim 8)", "V[0, 0](dim 1)"}, "9"},
		// sl(3): 3 x 3 = 6 + 3bar.
		{"A", "2", "[1,0]", "[1,0]", []string{"V[2, 0](dim 6)", "V[0, 1](dim 3)"}, "9"},
	}
	for _, tc := range cases {
		got, err := LieTensorProductString(tc.family, tc.rank, tc.lambda, tc.mu)
		if err != nil {
			t.Fatalf("%s%s %s x %s: %v", tc.family, tc.rank, tc.lambda, tc.mu, err)
		}
		for _, part := range tc.wantParts {
			if !strings.Contains(got, part) {
				t.Fatalf("%s%s %s x %s: got %q, missing %s",
					tc.family, tc.rank, tc.lambda, tc.mu, got, part)
			}
		}
		if !strings.Contains(got, "total dim "+tc.wantTotal) {
			t.Fatalf("%s%s %s x %s: got %q, want total dim %s",
				tc.family, tc.rank, tc.lambda, tc.mu, got, tc.wantTotal)
		}
	}
}

// TestLieTensorProductSelfConsistency runs a sweep and relies on the implementation's own
// dimension-sum check: any decomposition that does not account for the whole product is an error,
// so a clean sweep is evidence across many cases at once.
func TestLieTensorProductSelfConsistency(t *testing.T) {
	cases := []struct{ family, rank, lambda, mu string }{
		{"A", "1", "[3]", "[2]"},
		{"A", "2", "[1,1]", "[1,0]"},
		{"A", "2", "[2,0]", "[0,1]"},
		{"B", "2", "[1,0]", "[1,0]"},
		{"C", "2", "[1,0]", "[1,0]"},
	}
	for _, tc := range cases {
		if _, err := LieTensorProductString(tc.family, tc.rank, tc.lambda, tc.mu); err != nil {
			t.Fatalf("%s%s %s x %s: %v", tc.family, tc.rank, tc.lambda, tc.mu, err)
		}
	}
}

func TestLieSmallRankIsomorphisms(t *testing.T) {
	cases := []struct{ family, rank, want string }{
		{"A", "1", "A1 = sl(2)"},
		{"B", "2", "B2 = so(5) ~ C2 = sp(4)"},
		{"A", "3", "A3 = sl(4) ~ D3 = so(6)"},
		{"A", "5", "no exceptional"},
	}
	for _, tc := range cases {
		got, err := LieSmallRankIsomorphismString(tc.family, tc.rank)
		if err != nil {
			t.Fatalf("%s%s: %v", tc.family, tc.rank, err)
		}
		if !strings.Contains(got, tc.want) {
			t.Fatalf("%s%s: got %q, want %q", tc.family, tc.rank, got, tc.want)
		}
	}
}
