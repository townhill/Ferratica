package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

func TestMulIntCoeffAdaptive_MatchesSchoolbook(t *testing.T) {
	rng := rand.New(rand.NewSource(42))
	for iter := 0; iter < 40; iter++ {
		a := randomIntCoeffSlice(rng, 64+rng.Intn(16), 500)
		b := randomIntCoeffSlice(rng, 64+rng.Intn(16), 500)

		got := mulIntCoeffAdaptive(a, b)
		want := mulIntCoeffSchoolbook(a, b)
		if !intCoeffSlicesEqual(got, want) {
			t.Fatalf("adaptive int multiplication mismatch at iter=%d", iter)
		}
	}
}

func TestPolyModPMul_KaratsubaMatchesSchoolbook(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	p := big.NewInt(101)

	for iter := 0; iter < 30; iter++ {
		aCoeffs := randomModPCoeffSlice(rng, 64+rng.Intn(16), p)
		bCoeffs := randomModPCoeffSlice(rng, 64+rng.Intn(16), p)

		a := NewPolyModP(aCoeffs, p)
		b := NewPolyModP(bCoeffs, p)
		got, err := a.Mul(b)
		if err != nil {
			t.Fatalf("PolyModP.Mul returned error: %v", err)
		}

		want := NewPolyModP(mulModPCoeffSchoolbook(a.Coeffs, b.Coeffs, p), p)
		if !polyModPEqualKaratsuba(got, want) {
			t.Fatalf("PolyModP karatsuba mismatch at iter=%d", iter)
		}
	}
}

func randomIntCoeffSlice(rng *rand.Rand, n int, bound int64) []*big.Int {
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		v := rng.Int63n(2*bound+1) - bound
		out[i] = big.NewInt(v)
	}
	// Ensure a non-zero leading coefficient.
	if out[n-1].Sign() == 0 {
		out[n-1] = big.NewInt(1)
	}
	return out
}

func randomModPCoeffSlice(rng *rand.Rand, n int, p *big.Int) []*big.Int {
	out := make([]*big.Int, n)
	pi := p.Int64()
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(rng.Int63n(pi))
	}
	if out[n-1].Sign() == 0 {
		out[n-1] = big.NewInt(1)
	}
	return out
}

func intCoeffSlicesEqual(a, b []*big.Int) bool {
	a = trimCoeffZeros(cloneIntCoeffSlice(a))
	b = trimCoeffZeros(cloneIntCoeffSlice(b))
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

func cloneIntCoeffSlice(src []*big.Int) []*big.Int {
	out := make([]*big.Int, len(src))
	for i := range src {
		if src[i] == nil {
			out[i] = big.NewInt(0)
		} else {
			out[i] = new(big.Int).Set(src[i])
		}
	}
	return out
}

func polyModPEqualKaratsuba(a, b *PolyModP) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.P.Cmp(b.P) != 0 {
		return false
	}
	na := NewPolyModP(a.Coeffs, a.P)
	nb := NewPolyModP(b.Coeffs, b.P)
	if len(na.Coeffs) != len(nb.Coeffs) {
		return false
	}
	for i := range na.Coeffs {
		if na.Coeffs[i].Cmp(nb.Coeffs[i]) != 0 {
			return false
		}
	}
	return true
}
