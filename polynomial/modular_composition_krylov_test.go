package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

func TestFastModularCompositionModP_AgreesWithHorner(t *testing.T) {
	p := big.NewInt(101)
	modulus := polyModPFromInts(p, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1)
	rng := rand.New(rand.NewSource(42))

	for trial := 0; trial < 8; trial++ {
		g := randomPolyModPWithBound(rng, p, modulus.Degree())
		h := randomPolyModPWithBound(rng, p, modulus.Degree())

		got, err := FastModularCompositionModP(g, h, modulus)
		if err != nil {
			t.Fatalf("fast modular composition failed: %v", err)
		}
		want, err := composeModPHorner(g, h, modulus)
		if err != nil {
			t.Fatalf("horner composition failed: %v", err)
		}
		if !polyModPEqual(got, want) {
			t.Fatalf("composition mismatch\ngot : %v\nwant: %v", got.Coeffs, want.Coeffs)
		}
	}
}

func TestFrobeniusViaCompositionMatchesPowMod(t *testing.T) {
	p := big.NewInt(5)
	f := polyModPFromInts(p, 2, 1, 0, 0, 0, 1) // x^5 + x + 2
	x := polyModPFromInts(p, 0, 1)
	xp, err := x.PowMod(p, f)
	if err != nil {
		t.Fatalf("x^p mod f failed: %v", err)
	}

	rng := rand.New(rand.NewSource(7))
	for i := 0; i < 10; i++ {
		h := randomPolyModPWithBound(rng, p, f.Degree())
		viaComp, err := h.ComposeMod(xp, f)
		if err != nil {
			t.Fatalf("compose frobenius failed: %v", err)
		}
		viaPow, err := h.PowMod(p, f)
		if err != nil {
			t.Fatalf("powmod frobenius failed: %v", err)
		}
		if !polyModPEqual(viaComp, viaPow) {
			t.Fatalf("frobenius mismatch for h=%v", h.Coeffs)
		}
	}
}

func TestMinimalPolynomialSequenceModP_ConstantSequence(t *testing.T) {
	p := big.NewInt(5)
	seq := []*big.Int{
		big.NewInt(1), big.NewInt(1), big.NewInt(1), big.NewInt(1),
		big.NewInt(1), big.NewInt(1), big.NewInt(1), big.NewInt(1),
	}
	m, err := MinimalPolynomialSequenceModP(seq, 4, p)
	if err != nil {
		t.Fatalf("MinimalPolynomialSequenceModP failed: %v", err)
	}
	// x - 1 over F_5 -> coefficients [4, 1]
	want := polyModPFromInts(p, 4, 1)
	if !polyModPEqual(m, want) {
		t.Fatalf("unexpected minimal polynomial: got %v, want %v", m.Coeffs, want.Coeffs)
	}
}

func TestMinimalPolynomialKrylovModP_AnnihilatesAndIsMinimal(t *testing.T) {
	p := big.NewInt(5)
	A := [][]*big.Int{
		{big.NewInt(1), big.NewInt(4), big.NewInt(4)},
		{big.NewInt(4), big.NewInt(0), big.NewInt(3)},
		{big.NewInt(1), big.NewInt(2), big.NewInt(4)},
	}
	b := []*big.Int{big.NewInt(3), big.NewInt(1), big.NewInt(2)}

	m, err := MinimalPolynomialKrylovModP(A, b, p)
	if err != nil {
		t.Fatalf("MinimalPolynomialKrylovModP failed: %v", err)
	}
	if m.Degree() <= 0 {
		t.Fatalf("expected non-constant minimal polynomial, got degree %d", m.Degree())
	}

	val, err := EvaluatePolynomialAtMatrixVectorModP(m, A, b, p)
	if err != nil {
		t.Fatalf("evaluation failed: %v", err)
	}
	if !isZeroVectorModP(val) {
		t.Fatalf("returned polynomial does not annihilate Krylov vector sequence")
	}

	// Verify minimality by brute force: no monic polynomial of smaller degree
	// should annihilate b under A.
	for d := 0; d < m.Degree(); d++ {
		count := 1
		for i := 0; i < d; i++ {
			count *= int(p.Int64())
		}
		for mask := 0; mask < count; mask++ {
			coeffs := make([]*big.Int, d+1)
			tmp := mask
			for i := 0; i < d; i++ {
				coeffs[i] = big.NewInt(int64(tmp % int(p.Int64())))
				tmp /= int(p.Int64())
			}
			coeffs[d] = big.NewInt(1) // monic
			candidate := NewPolyModP(coeffs, p)
			v, evalErr := EvaluatePolynomialAtMatrixVectorModP(candidate, A, b, p)
			if evalErr != nil {
				t.Fatalf("candidate evaluation failed: %v", evalErr)
			}
			if isZeroVectorModP(v) {
				t.Fatalf("found smaller annihilating polynomial degree=%d coeffs=%v (returned degree=%d)", d, coeffs, m.Degree())
			}
		}
	}
}

func randomPolyModPWithBound(rng *rand.Rand, p *big.Int, degreeBound int) *PolyModP {
	coeffs := make([]*big.Int, degreeBound)
	for i := 0; i < degreeBound; i++ {
		coeffs[i] = new(big.Int).Rand(rng, p)
	}
	return NewPolyModP(coeffs, p)
}

func polyModPFromInts(p *big.Int, coeffs ...int64) *PolyModP {
	intCoeffs := make([]*big.Int, len(coeffs))
	for i, c := range coeffs {
		intCoeffs[i] = big.NewInt(c)
	}
	return NewPolyModP(intCoeffs, p)
}

func polyModPEqual(a, b *PolyModP) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.P.Cmp(b.P) != 0 {
		return false
	}
	if a.Degree() != b.Degree() {
		return false
	}
	for i := 0; i <= a.Degree(); i++ {
		ac := polyModPCoeffAt(a, i)
		bc := polyModPCoeffAt(b, i)
		if ac.Cmp(bc) != 0 {
			return false
		}
	}
	return true
}
