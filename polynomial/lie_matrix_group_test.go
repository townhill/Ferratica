package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-hu6w: matrix Lie group / Lie algebra layer, Hall Chapters 1-3.

func mustMatrix(t *testing.T, raw string) [][]*big.Rat {
	t.Helper()
	m, err := lieParseRationalMatrix(raw)
	if err != nil {
		t.Fatalf("parsing %q: %v", raw, err)
	}
	return m
}

func TestLieClassicalGroupMembership(t *testing.T) {
	cases := []struct {
		group, matrix string
		want          bool
	}{
		// A 90-degree rotation is orthogonal with determinant 1.
		{"so", "[[0,-1],[1,0]]", true},
		{"o", "[[0,-1],[1,0]]", true},
		// A reflection is orthogonal but has determinant -1, so it is in O(2) and not SO(2).
		{"o", "[[1,0],[0,-1]]", true},
		{"so", "[[1,0],[0,-1]]", false},
		// A shear has determinant 1 but is not orthogonal.
		{"sl", "[[1,1],[0,1]]", true},
		{"o", "[[1,1],[0,1]]", false},
		{"gl", "[[1,1],[0,1]]", true},
		// Singular matrices are in no group.
		{"gl", "[[1,1],[1,1]]", false},
		{"sl", "[[2,0],[0,2]]", false}, // det 4
		// Sp(2) = SL(2): A^T Omega A = Omega reduces to det A = 1 in dimension 2.
		{"sp", "[[1,1],[0,1]]", true},
		{"sp", "[[2,0],[0,2]]", false},
	}
	for _, tc := range cases {
		got, err := LieMatrixGroupMembershipString(tc.group, tc.matrix)
		if err != nil {
			t.Fatalf("%s %s: %v", tc.group, tc.matrix, err)
		}
		isYes := strings.HasPrefix(got, "yes")
		if isYes != tc.want {
			t.Fatalf("%s membership of %s: got %q, want yes=%v", tc.group, tc.matrix, got, tc.want)
		}
	}
}

func TestLieAlgebraMembership(t *testing.T) {
	cases := []struct {
		group, matrix string
		want          bool
	}{
		{"sl", "[[1,0],[0,-1]]", true}, // trace 0
		{"sl", "[[1,0],[0,1]]", false}, // trace 2
		{"so", "[[0,1],[-1,0]]", true}, // antisymmetric
		{"so", "[[0,1],[1,0]]", false}, // symmetric
		{"gl", "[[5,7],[1,2]]", true},  // gl has no condition
		{"sp", "[[1,0],[0,-1]]", true}, // sp(2) = sl(2)
		{"sp", "[[1,0],[0,1]]", false},
	}
	for _, tc := range cases {
		got, err := LieMatrixAlgebraMembershipString(tc.group, tc.matrix)
		if err != nil {
			t.Fatalf("%s %s: %v", tc.group, tc.matrix, err)
		}
		if strings.HasPrefix(got, "yes") != tc.want {
			t.Fatalf("%s algebra membership of %s: got %q, want yes=%v",
				tc.group, tc.matrix, got, tc.want)
		}
	}
}

// TestLieTangentAlgebraDimensions pins the standard dimensions. The basis is computed as the
// nullspace of the defining conditions, so agreeing with these closed forms is a genuine check
// on the constraint systems rather than a restatement of a table.
func TestLieTangentAlgebraDimensions(t *testing.T) {
	cases := []struct {
		group string
		n     int
		want  int
	}{
		{"gl", 2, 4}, // n^2
		{"gl", 3, 9},
		{"sl", 2, 3}, // n^2 - 1
		{"sl", 3, 8},
		{"so", 2, 1}, // n(n-1)/2
		{"so", 3, 3},
		{"so", 4, 6},
		{"o", 3, 3},
		{"sp", 1, 3},  // Sp(2): n(2n+1) with n=1
		{"sp", 2, 10}, // Sp(4): n(2n+1) with n=2
	}
	for _, tc := range cases {
		got, err := LieTangentAlgebraString(tc.group, itoaForTest(tc.n))
		if err != nil {
			t.Fatalf("%s(%d): %v", tc.group, tc.n, err)
		}
		if !strings.Contains(got, "= "+itoaForTest(tc.want)+";") {
			t.Fatalf("%s parameter %d: got %q, want dimension %d", tc.group, tc.n, got, tc.want)
		}
	}
}

// TestLieTangentAlgebraIsClosedUnderBracket is the structural check: a computed tangent space is
// only a LIE algebra if it is closed under the commutator. Every basis element must also satisfy
// the group's own algebra condition.
func TestLieTangentAlgebraIsClosedUnderBracket(t *testing.T) {
	groups := lieClassicalGroups()
	cases := []struct {
		key string
		n   int
	}{
		{"sl", 2}, {"sl", 3}, {"so", 3}, {"so", 4}, {"sp", 1}, {"sp", 2}, {"gl", 2},
	}
	for _, tc := range cases {
		g := groups[tc.key]
		m := g.size(tc.n)
		constraints := g.algebraConstraints(m)
		var vecs [][]*big.Rat
		if len(constraints) == 0 {
			vecs = lieWholeBasis(m * m)
		} else {
			vecs = lieRationalNullspaceBasis(constraints)
		}
		mats := make([][][]*big.Rat, 0, len(vecs))
		for _, v := range vecs {
			mat := lieZeroMatrix(m, m)
			for idx, val := range v {
				mat[idx/m][idx%m] = new(big.Rat).Set(val)
			}
			mats = append(mats, mat)
		}
		flat := make([][]*big.Rat, 0, len(mats))
		for _, mm := range mats {
			flat = append(flat, lieFlattenMatrix(mm))
		}

		for i, mi := range mats {
			if ok, why := g.inAlgebra(mi); !ok {
				t.Fatalf("%s(%d) basis element %d fails its own algebra condition: %s",
					g.name, m, i, why)
			}
			for j := i + 1; j < len(mats); j++ {
				br := lieMatrixBracket(mi, mats[j])
				if ok, why := g.inAlgebra(br); !ok {
					t.Fatalf("%s(%d): [B%d,B%d] leaves the algebra: %s", g.name, m, i, j, why)
				}
				if _, ok := lieSolveInSpan(flat, lieFlattenMatrix(br)); !ok {
					t.Fatalf("%s(%d): [B%d,B%d] is not in the span of the computed basis",
						g.name, m, i, j)
				}
			}
		}
	}
}

func TestLieMatrixAdjointAndBracket(t *testing.T) {
	// Ad_g(X) = g X g^{-1}. With g = [[0,-1],[1,0]] (rotation by 90 degrees) and
	// X = [[1,0],[0,-1]], by hand g X = [[0,1],[1,0]], g^{-1} = [[0,1],[-1,0]], so
	// Ad_g(X) = [[0,1],[1,0]]*[[0,1],[-1,0]] = [[-1,0],[0,1]].
	got, err := LieMatrixAdjointString("[[0,-1],[1,0]]", "[[1,0],[0,-1]]")
	if err != nil {
		t.Fatalf("adjoint: %v", err)
	}
	if got != "[[-1, 0], [0, 1]]" {
		t.Fatalf("Ad_g(X) = %s, want [[-1, 0], [0, 1]]", got)
	}

	// [X,Y] for X=[[0,1],[0,0]], Y=[[0,0],[1,0]] is [[1,0],[0,-1]] (the sl(2) relation [e,f]=h).
	br, err := LieMatrixBracketString("[[0,1],[0,0]]", "[[0,0],[1,0]]")
	if err != nil {
		t.Fatalf("bracket: %v", err)
	}
	if br != "[[1, 0], [0, -1]]" {
		t.Fatalf("[e,f] = %s, want [[1, 0], [0, -1]]", br)
	}

	// Ad_g preserves the bracket: Ad_g([X,Y]) = [Ad_g X, Ad_g Y].
	g := mustMatrix(t, "[[1,1],[0,1]]")
	x := mustMatrix(t, "[[0,1],[0,0]]")
	y := mustMatrix(t, "[[0,0],[1,0]]")
	inv, ok := lieMatrixInverse(g)
	if !ok {
		t.Fatalf("g must be invertible")
	}
	ad := func(m [][]*big.Rat) [][]*big.Rat { return lieMatrixMul(lieMatrixMul(g, m), inv) }
	if !lieMatrixEqual(ad(lieMatrixBracket(x, y)), lieMatrixBracket(ad(x), ad(y))) {
		t.Fatalf("Ad_g is not a Lie algebra homomorphism on this pair")
	}
}

func TestLieMatrixExponentialMetadata(t *testing.T) {
	// X = [[0,1],[0,0]] is nilpotent of index 2, so e^X = I + X = [[1,1],[0,1]] exactly.
	got, err := LieMatrixExponentialMetadataString("[[0,1],[0,0]]")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "nilpotent of index 2") {
		t.Fatalf("expected nilpotency index 2, got %q", got)
	}
	if !strings.Contains(got, "[[1, 1], [0, 1]]") {
		t.Fatalf("expected exact e^X = [[1,1],[0,1]], got %q", got)
	}
	if !strings.Contains(got, "det(e^X) = e^(tr X) = 1") {
		t.Fatalf("trace is 0 so det(e^X) must be reported as 1, got %q", got)
	}

	// A non-nilpotent matrix must be reported as such, not silently approximated.
	got, err = LieMatrixExponentialMetadataString("[[1,0],[0,1]]")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "not nilpotent") {
		t.Fatalf("identity is not nilpotent; got %q", got)
	}
	if !strings.Contains(got, "det(e^X) = e^(2)") {
		t.Fatalf("trace 2 must give det(e^X) = e^2, got %q", got)
	}
}

func TestLieOneParameterSubgroup(t *testing.T) {
	// An antisymmetric traceless matrix generates a subgroup of SO(2) and SL(2).
	got, err := LieOneParameterSubgroupString("[[0,1],[-1,0]]")
	if err != nil {
		t.Fatalf("%v", err)
	}
	for _, want := range []string{"SO(2)", "SL(2)", "O(2)"} {
		if !strings.Contains(strings.Split(got, "; not in")[0], want) {
			t.Fatalf("expected the subgroup to lie in %s; got %q", want, got)
		}
	}
	// A symmetric traceless matrix is in sl(2) but not so(2).
	got, err = LieOneParameterSubgroupString("[[1,0],[0,-1]]")
	if err != nil {
		t.Fatalf("%v", err)
	}
	inPart := strings.Split(got, "; not in")[0]
	if !strings.Contains(inPart, "SL(2)") {
		t.Fatalf("traceless matrix must generate a subgroup of SL(2); got %q", got)
	}
	if strings.Contains(inPart, "SO(2)") {
		t.Fatalf("a symmetric matrix is not in so(2); got %q", got)
	}
}

func TestLieHomomorphismCheck(t *testing.T) {
	// The identity map on the sl(2) basis {e,f,h} is a homomorphism.
	basis := "[[0,1],[0,0]]; [[0,0],[1,0]]; [[1,0],[0,-1]]"
	got, err := LieHomomorphismCheckString(basis, basis)
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.HasPrefix(got, "yes") {
		t.Fatalf("the identity map must be a homomorphism, got %q", got)
	}

	// Scaling every image by 2 is NOT a homomorphism: phi([X,Y]) = 2[X,Y] but
	// [phi X, phi Y] = 4[X,Y], and these differ because [X,Y] is nonzero on this basis.
	scaled := "[[0,2],[0,0]]; [[0,0],[2,0]]; [[2,0],[0,-2]]"
	got, err = LieHomomorphismCheckString(basis, scaled)
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.HasPrefix(got, "no") {
		t.Fatalf("doubling the images must break the bracket identity, got %q", got)
	}
}

func TestLieGroupErrorsAreExplicit(t *testing.T) {
	// Unitary groups need complex conjugation and must be declined, not silently mishandled.
	if _, err := LieMatrixGroupMembershipString("u", "[[1,0],[0,1]]"); err == nil {
		t.Fatalf("U(n) must be declined explicitly")
	} else if !strings.Contains(err.Error(), "complex conjugation") {
		t.Fatalf("the decline should say why, got %v", err)
	}
	if _, err := LieMatrixGroupMembershipString("nope", "[[1]]"); err == nil {
		t.Fatalf("unknown group must error")
	}
	if _, err := LieMatrixGroupMembershipString("gl", "[[1,2],[3]]"); err == nil {
		t.Fatalf("ragged matrix must error")
	}
	if _, err := LieMatrixGroupMembershipString("gl", "[[1,2,3],[4,5,6]]"); err == nil {
		t.Fatalf("non-square matrix must error")
	}
}

func itoaForTest(n int) string {
	if n == 0 {
		return "0"
	}
	neg := n < 0
	if neg {
		n = -n
	}
	var b []byte
	for n > 0 {
		b = append([]byte{byte('0' + n%10)}, b...)
		n /= 10
	}
	if neg {
		return "-" + string(b)
	}
	return string(b)
}
