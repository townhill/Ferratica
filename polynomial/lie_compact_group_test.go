package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-ozi7: compact Lie group metadata, Hall Chapters 11-13.
//
// The implementation computes every invariant from the root system or the Cartan matrix. The
// closed forms below are used ONLY here, as independent oracles, so agreement is a cross-check of
// two different computations rather than a restatement of a table.

func lieCompactFactorial(n int) *big.Int {
	out := big.NewInt(1)
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewInt(int64(i)))
	}
	return out
}

// weylOrderClosedForm: |W(A_n)| = (n+1)!, |W(B_n)| = |W(C_n)| = 2^n n!, |W(D_n)| = 2^(n-1) n!.
func weylOrderClosedForm(family string, n int) *big.Int {
	switch family {
	case "A":
		return lieCompactFactorial(n + 1)
	case "B", "C":
		return new(big.Int).Mul(new(big.Int).Lsh(big.NewInt(1), uint(n)), lieCompactFactorial(n))
	case "D":
		return new(big.Int).Mul(new(big.Int).Lsh(big.NewInt(1), uint(n-1)), lieCompactFactorial(n))
	}
	return nil
}

// groupDimensionClosedForm: dim su(n+1) = (n+1)^2-1, dim so(2n+1) = n(2n+1),
// dim sp(n) = n(2n+1), dim so(2n) = n(2n-1).
func groupDimensionClosedForm(family string, n int) int {
	switch family {
	case "A":
		return (n+1)*(n+1) - 1
	case "B":
		return n * (2*n + 1)
	case "C":
		return n * (2*n + 1)
	case "D":
		return n * (2*n - 1)
	}
	return -1
}

func TestLieCompactGroupInvariantsMatchClosedForms(t *testing.T) {
	cases := []struct {
		family string
		rank   int
	}{
		{"A", 1}, {"A", 2}, {"A", 3}, {"A", 4},
		{"B", 2}, {"B", 3}, {"B", 4}, {"B", 5},
		{"C", 2}, {"C", 3}, {"C", 4},
		{"D", 4}, {"D", 5},
	}
	for _, tc := range cases {
		got, err := LieCompactGroupDataString(tc.family, itoaForTest(tc.rank))
		if err != nil {
			t.Fatalf("%s%d: %v", tc.family, tc.rank, err)
		}
		wantW := weylOrderClosedForm(tc.family, tc.rank)
		if !strings.Contains(got, "|W| = "+wantW.String()) {
			t.Fatalf("%s%d: got %q, want |W| = %s", tc.family, tc.rank, got, wantW)
		}
		wantDim := groupDimensionClosedForm(tc.family, tc.rank)
		if !strings.Contains(got, "dim K = rank + #roots = "+itoaForTest(wantDim)) {
			t.Fatalf("%s%d: got %q, want dim K = %d", tc.family, tc.rank, got, wantDim)
		}
		if !strings.Contains(got, "rank = maximal torus dimension = "+itoaForTest(tc.rank)) {
			t.Fatalf("%s%d: maximal torus dimension must equal the rank; got %q", tc.family, tc.rank, got)
		}
	}
}

// TestLieCompactCentersMatchKnownGroups pins Z(K~) = P/Q, computed as the cokernel of the Cartan
// matrix. The D_n cases are the point: the ORDER is 4 for every n, but the GROUP is Z/2 x Z/2 for
// even n and Z/4 for odd n, a distinction the determinant alone cannot make.
func TestLieCompactCentersMatchKnownGroups(t *testing.T) {
	cases := []struct {
		family string
		rank   int
		want   string
	}{
		{"A", 1, "Z/2"}, // Z(SU(2)) = {+-I}
		{"A", 2, "Z/3"}, // Z(SU(3))
		{"A", 3, "Z/4"}, // Z(SU(4))
		{"A", 4, "Z/5"},
		{"B", 3, "Z/2"},       // Z(Spin(7))
		{"C", 3, "Z/2"},       // Z(Sp(3))
		{"D", 4, "Z/2 x Z/2"}, // n even
		{"D", 5, "Z/4"},       // n odd
		{"D", 6, "Z/2 x Z/2"}, // rank 6: the case that used to hang the Smith normal form (g28a)
		{"D", 7, "Z/4"},
	}
	for _, tc := range cases {
		got, err := LieCompactGroupDataString(tc.family, itoaForTest(tc.rank))
		if err != nil {
			t.Fatalf("%s%d: %v", tc.family, tc.rank, err)
		}
		if !strings.Contains(got, "center of the simply connected form = P/Q = "+tc.want) {
			t.Fatalf("%s%d: got %q, want centre %s", tc.family, tc.rank, got, tc.want)
		}
		// pi_1 of the adjoint form is the same group.
		if !strings.Contains(got, "pi_1 of the adjoint form = P/Q = "+tc.want) {
			t.Fatalf("%s%d: pi_1 of the adjoint form must equal P/Q; got %q", tc.family, tc.rank, got)
		}
	}
}

// TestLieAnalyticIntegralitySU2SO3 is the case that gives the notion its meaning: half-integer
// spin representations of SU(2) do not descend to SO(3) = SU(2)/{+-I}.
//
// In A_1 Dynkin labels, [k] corresponds to spin k/2. Odd k (half-integer spin) lies in the weight
// lattice P but not in the root lattice Q, so it is analytically integral for the simply connected
// form and not for the adjoint form.
func TestLieAnalyticIntegralitySU2SO3(t *testing.T) {
	for k := 1; k <= 6; k++ {
		label := "[" + itoaForTest(k) + "]"
		sc, err := LieAnalyticIntegralityString("A", "1", "simply_connected", label)
		if err != nil {
			t.Fatalf("sc %s: %v", label, err)
		}
		if !strings.Contains(sc, "is analytically integral for the simply connected form") {
			t.Fatalf("every integral weight is analytically integral for SU(2); got %q", sc)
		}
		adj, err := LieAnalyticIntegralityString("A", "1", "adjoint", label)
		if err != nil {
			t.Fatalf("adjoint %s: %v", label, err)
		}
		wantDescends := k%2 == 0
		descends := strings.Contains(adj, "IS analytically integral for the adjoint form")
		if descends != wantDescends {
			t.Fatalf("spin %d/2 descends to SO(3) = %v, want %v (odd Dynkin label = half-integer "+
				"spin must NOT descend); got %q", k, descends, wantDescends, adj)
		}
	}
	if _, err := LieAnalyticIntegralityString("A", "1", "bogus", "[1]"); err == nil {
		t.Fatalf("an unknown compact form must be rejected")
	}
}

// TestLieCharacterOrthogonality: the implementation computes <chi_l, chi_m> as the multiplicity of
// the trivial module in V(l) tensor V(m)*, and ERRORS if the result is not the Kronecker delta
// that Hall Ch.12 requires -- so a clean sweep is a real check of the character theory, not a
// restatement of it.
func TestLieCharacterOrthogonality(t *testing.T) {
	cases := []struct{ family, rank, lambda, mu string }{
		{"A", "1", "[1]", "[1]"},
		{"A", "1", "[1]", "[2]"},
		{"A", "1", "[2]", "[2]"},
		{"A", "2", "[1,0]", "[1,0]"},
		{"A", "2", "[1,0]", "[0,1]"},
		{"A", "2", "[1,1]", "[1,1]"},
		{"B", "2", "[1,0]", "[0,1]"},
	}
	for _, tc := range cases {
		got, err := LieCharacterOrthogonalityString(tc.family, tc.rank, tc.lambda, tc.mu)
		if err != nil {
			t.Fatalf("%s%s <%s,%s>: %v", tc.family, tc.rank, tc.lambda, tc.mu, err)
		}
		want := "= 0 "
		if tc.lambda == tc.mu {
			want = "= 1 "
		}
		if !strings.Contains(got, want) {
			t.Fatalf("%s%s <%s,%s>: got %q, want inner product %s",
				tc.family, tc.rank, tc.lambda, tc.mu, got, strings.TrimSpace(want))
		}
	}
}

func TestLieFundamentalGroups(t *testing.T) {
	cases := []struct{ group, n, want string }{
		{"SU", "3", "pi_1(SU(3)) = trivial"},
		{"U", "3", "pi_1(U(3)) = Z"},
		{"SO", "2", "pi_1(SO(2)) = Z"},
		{"SO", "3", "pi_1(SO(3)) = Z/2"},
		{"SO", "7", "pi_1(SO(7)) = Z/2"},
		{"Sp", "3", "pi_1(Sp(3)) = trivial"},
		{"Spin", "7", "pi_1(Spin(7)) = trivial"},
	}
	for _, tc := range cases {
		got, err := LieFundamentalGroupString(tc.group, tc.n)
		if err != nil {
			t.Fatalf("%s(%s): %v", tc.group, tc.n, err)
		}
		if !strings.Contains(got, tc.want) {
			t.Fatalf("%s(%s): got %q, want %q", tc.group, tc.n, got, tc.want)
		}
	}
	if _, err := LieFundamentalGroupString("nope", "3"); err == nil {
		t.Fatalf("unknown compact group must be rejected")
	}
}

func TestLieMaximalTorusAndWeylIntegralFormula(t *testing.T) {
	// dim K/T = #roots, since dim K = rank + #roots and dim T = rank.
	got, err := LieMaximalTorusString("A", "2")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "dim T = rank = 2") || !strings.Contains(got, "dim K/T = 6") {
		t.Fatalf("A2: got %q, want dim T = 2 and dim K/T = 6 (the number of roots)", got)
	}
	// The integral formula must carry the computed |W| for this group, not a placeholder.
	got, err = LieWeylIntegralFormulaString("A", "2")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "(1/6)") {
		t.Fatalf("A2 Weyl integral formula must use |W| = 6; got %q", got)
	}
	ord, err := LieWeylGroupOrderString("B", "3")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(ord, "|W| = 48") {
		t.Fatalf("B3: got %q, want |W| = 48 = 2^3 * 3!", ord)
	}
}
