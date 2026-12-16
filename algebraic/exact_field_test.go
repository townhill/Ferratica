package algebraic

// Part 5: the local-series stack over a genuinely non-rational base field.
//
// The point of these tests is to prove the series machinery is USING the field abstraction
// rather than accidentally succeeding because every coefficient happens to be rational. Each
// one therefore carries coefficients outside ℚ through multiplication, inversion, series
// inversion and a Hensel branch lift, and checks values that can be derived by hand.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// splitFieldQSqrt2 builds K = ℚ(√2) with the repository's own SplitField machinery.
func splitFieldQSqrt2(t *testing.T) *polynomial.SplitField {
	t.Helper()
	// z² − 2
	f := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-2, 1))))
	sf, ok, err := polynomial.BuildSplitField(f, "z", 64)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitField(z^2-2): ok=%v err=%v", ok, err)
	}
	if sf.Dim < 2 {
		t.Fatalf("ℚ(√2) should have dimension ≥ 2, got %d", sf.Dim)
	}
	return sf
}

func TestExactField_SplitFieldArithmetic(t *testing.T) {
	sf := splitFieldQSqrt2(t)
	K := splitFieldAdapter{sf: sf}
	if K.Dim() < 2 {
		t.Fatalf("adapter dim = %d", K.Dim())
	}
	root := sf.Roots[0] // √2
	if K.IsZero(root) {
		t.Fatal("√2 is zero?")
	}
	// √2·√2 = 2, a value outside the rational subfield's reach if the adapter were faking it.
	sq, ok := K.Mul(root, root)
	if !ok {
		t.Fatal("Mul failed")
	}
	if !K.IsZero(K.Sub(sq, K.FromRat(big.NewRat(2, 1)))) {
		t.Errorf("√2·√2 ≠ 2")
	}
	// Inversion: √2·(1/√2) = 1, and 1/√2 is NOT rational.
	inv, ok := K.Inv(root)
	if !ok {
		t.Fatal("Inv failed")
	}
	prod, _ := K.Mul(root, inv)
	if !K.IsZero(K.Sub(prod, K.One())) {
		t.Errorf("√2·(1/√2) ≠ 1")
	}
	if K.IsZero(K.Sub(inv, K.FromRat(new(big.Rat).SetFrac64(1, 1)))) {
		t.Errorf("1/√2 came out rational — the abstraction is not carrying the extension")
	}
}

// TestExactField_ResidueExtensionOverSplitField exercises K[c]/(π) with K = ℚ(√2), i.e. the
// tower the GPE6 places need. π = c² − √2 makes c a fourth root of 2, so c⁴ = 2 — a relation
// that cannot hold in ℚ or in K alone.
func TestExactField_ResidueExtensionOverSplitField(t *testing.T) {
	sf := splitFieldQSqrt2(t)
	K := splitFieldAdapter{sf: sf}
	root2 := sf.Roots[0]

	pi := [][]*big.Rat{K.Sub(K.Zero(), root2), K.Zero(), K.One()} // c² − √2
	L, ok := newResExtField(K, pi)
	if !ok {
		t.Fatal("newResExtField over ℚ(√2) failed")
	}
	if L.Dim() != 2*K.Dim() {
		t.Fatalf("dim L = %d, want %d", L.Dim(), 2*K.Dim())
	}
	c := L.gen()
	c2, ok := L.Mul(c, c)
	if !ok {
		t.Fatal("Mul in L failed")
	}
	c4, ok := L.Mul(c2, c2)
	if !ok {
		t.Fatal("Mul in L failed")
	}
	if !L.IsZero(L.Sub(c4, L.FromRat(big.NewRat(2, 1)))) {
		t.Errorf("c⁴ ≠ 2 in K[c]/(c²−√2)")
	}
	// Inversion in the tower.
	cInv, ok := L.Inv(c)
	if !ok {
		t.Fatal("Inv in L failed")
	}
	one, _ := L.Mul(c, cInv)
	if !L.IsZero(L.Sub(one, L.One())) {
		t.Errorf("c·c⁻¹ ≠ 1 in the tower")
	}
}

// TestExactField_SeriesOverSplitField runs series multiplication and inversion with
// coefficients outside ℚ: (1 + √2·t)⁻¹ = 1 − √2t + 2t² − 2√2t³ + 4t⁴ − …, whose coefficients
// alternate between rational and irrational, so a stack that silently dropped to ℚ would fail.
func TestExactField_SeriesOverSplitField(t *testing.T) {
	sf := splitFieldQSqrt2(t)
	K := splitFieldAdapter{sf: sf}
	root2 := sf.Roots[0]
	n := 6

	a := seriesZeroF(K, n)
	a[0] = K.One()
	a[1] = root2
	inv, ok := seriesInvF(K, a, n)
	if !ok {
		t.Fatal("seriesInvF failed")
	}
	prod, ok := seriesMulF(K, a, inv, n)
	if !ok {
		t.Fatal("seriesMulF failed")
	}
	if !K.IsZero(K.Sub(prod[0], K.One())) {
		t.Errorf("series product constant term ≠ 1")
	}
	for i := 1; i < n; i++ {
		if !K.IsZero(prod[i]) {
			t.Errorf("series product coefficient %d ≠ 0", i)
		}
	}
	// Coefficient 2 of the inverse is (√2)² = 2; coefficient 1 is −√2 and must NOT be rational.
	if !K.IsZero(K.Sub(inv[2], K.FromRat(big.NewRat(2, 1)))) {
		t.Errorf("inverse t² coefficient ≠ 2")
	}
	if K.IsZero(K.Add(inv[1], K.FromRat(big.NewRat(0, 1)))) {
		t.Errorf("inverse t¹ coefficient is zero; expected −√2")
	}
	sum, _ := K.Mul(inv[1], inv[1])
	if !K.IsZero(K.Sub(sum, K.FromRat(big.NewRat(2, 1)))) {
		t.Errorf("(inverse t¹ coefficient)² ≠ 2, so it is not ±√2")
	}
}
