package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

func TestNTTConvolutionModP_MatchesSchoolbook(t *testing.T) {
	p := big.NewInt(998244353)
	rng := rand.New(rand.NewSource(123))

	for iter := 0; iter < 12; iter++ {
		a := randomModPCoeffSlice(rng, 90+rng.Intn(30), p)
		b := randomModPCoeffSlice(rng, 90+rng.Intn(30), p)

		got, ok := nttConvolutionModP(a, b, p)
		if !ok {
			t.Fatalf("nttConvolutionModP reported unsupported for 998244353")
		}
		want := mulModPCoeffSchoolbook(a, b, p)
		if !intCoeffSlicesEqual(got, want) {
			t.Fatalf("ntt convolution mismatch at iter=%d", iter)
		}
	}
}

func TestNegativeWrappedConvolutionModP_MatchesFoldedSchoolbook(t *testing.T) {
	p := big.NewInt(998244353)
	rng := rand.New(rand.NewSource(456))
	n := 64

	a := randomModPCoeffSlice(rng, n, p)
	b := randomModPCoeffSlice(rng, n, p)

	got, ok := negativeWrappedConvolutionModP(a, b, n, p)
	if !ok {
		t.Fatalf("negativeWrappedConvolutionModP returned unsupported")
	}

	full := mulModPCoeffSchoolbook(a, b, p)
	want := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		want[i] = big.NewInt(0)
		if i < len(full) {
			want[i].Add(want[i], full[i])
		}
		if i+n < len(full) {
			want[i].Sub(want[i], full[i+n])
		}
		want[i].Mod(want[i], p)
	}
	want = trimCoeffZerosModP(want, p)

	if !intCoeffSlicesEqual(got, want) {
		t.Fatalf("negative wrapped convolution mismatch")
	}
}

func TestCyclicConvolutionModP_MatchesFoldedSchoolbook(t *testing.T) {
	p := big.NewInt(998244353)
	rng := rand.New(rand.NewSource(789))
	n := 64

	a := randomModPCoeffSlice(rng, n, p)
	b := randomModPCoeffSlice(rng, n, p)

	got, ok := cyclicConvolutionModP(a, b, n, p)
	if !ok {
		t.Fatalf("cyclicConvolutionModP returned unsupported")
	}

	full := mulModPCoeffSchoolbook(a, b, p)
	want := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		want[i] = big.NewInt(0)
		if i < len(full) {
			want[i].Add(want[i], full[i])
		}
		if i+n < len(full) {
			want[i].Add(want[i], full[i+n])
		}
		want[i].Mod(want[i], p)
	}
	want = trimCoeffZerosModP(want, p)

	if !intCoeffSlicesEqual(got, want) {
		t.Fatalf("cyclic wrapped convolution mismatch")
	}
}

func TestMulIntCoeffSchonhage_MatchesSchoolbook(t *testing.T) {
	rng := rand.New(rand.NewSource(999))

	for iter := 0; iter < 8; iter++ {
		a := randomIntCoeffSlice(rng, 170+rng.Intn(20), 1_000_000)
		b := randomIntCoeffSlice(rng, 170+rng.Intn(20), 1_000_000)

		got, ok := mulIntCoeffSchonhage(a, b)
		if !ok {
			t.Fatalf("mulIntCoeffSchonhage unsupported at iter=%d", iter)
		}
		want := mulIntCoeffSchoolbook(a, b)
		if !intCoeffSlicesEqual(got, want) {
			t.Fatalf("schonhage backend mismatch at iter=%d", iter)
		}
	}
}

func TestMulModPCoeffAdaptive_UsesFFTPathOnFriendlyPrime(t *testing.T) {
	p := big.NewInt(998244353)
	rng := rand.New(rand.NewSource(321))
	a := randomModPCoeffSlice(rng, 220, p)
	b := randomModPCoeffSlice(rng, 220, p)

	got := mulModPCoeffAdaptive(a, b, p)
	want := mulModPCoeffSchoolbook(a, b, p)
	if !intCoeffSlicesEqual(got, want) {
		t.Fatalf("adaptive mod-p multiplication mismatch on FFT-friendly prime")
	}
}

func TestMontgomeryContext_MulMatchesClassicalMod(t *testing.T) {
	p := big.NewInt(998244353)
	mc, ok := NewMontgomeryContext(p)
	if !ok || mc == nil {
		t.Fatalf("expected valid Montgomery context for odd prime modulus")
	}

	rng := rand.New(rand.NewSource(2468))
	for i := 0; i < 100; i++ {
		a := big.NewInt(rng.Int63())
		b := big.NewInt(rng.Int63())
		got := mc.Mul(a, b)
		want := new(big.Int).Mul(a, b)
		want.Mod(want, p)
		if got.Cmp(want) != 0 {
			t.Fatalf("montgomery mul mismatch at iter=%d: got=%s want=%s", i, got.String(), want.String())
		}
	}
}
