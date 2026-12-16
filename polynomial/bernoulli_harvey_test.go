package polynomial

import (
	"math/big"
	"testing"
)

func TestBernoulliDenominatorVonStaudtClausen(t *testing.T) {
	tests := []struct {
		k    int
		want string
	}{
		{0, "1"},
		{2, "6"},
		{4, "30"},
		{10, "66"},
	}
	for _, tc := range tests {
		got, err := bernoulliDenominatorVonStaudtClausen(tc.k)
		if err != nil {
			t.Fatalf("bernoulliDenominatorVonStaudtClausen(%d) error: %v", tc.k, err)
		}
		if got.String() != tc.want {
			t.Fatalf("bernoulliDenominatorVonStaudtClausen(%d) = %s, want %s", tc.k, got.String(), tc.want)
		}
	}
}

func TestBernoulliModPrimeEven_KummerReduction_AgreesWithExact(t *testing.T) {
	// Choose k > p-3 so Kummer reduction is required, but with p-1 ∤ k so the mod-p
	// reduction is well-defined.
	const k uint64 = 100
	const p uint64 = 29 // p-1=28 does not divide 100

	got, err := bernoulliModPrimeEven(k, p)
	if err != nil {
		t.Fatalf("bernoulliModPrimeEven(%d,%d) error: %v", k, p, err)
	}

	exact, err := BernoulliNumber(int(k))
	if err != nil {
		t.Fatalf("BernoulliNumber(%d) error: %v", k, err)
	}
	want := ratModPrime(exact, p)
	if got != want {
		t.Fatalf("bernoulliModPrimeEven(%d,%d) = %d, want %d", k, p, got, want)
	}
}

func TestBernoulliHarveyEven_MatchesRecurrence_Moderate(t *testing.T) {
	// This is large enough to exercise the multimodular reconstruction while still
	// being fast enough for tests.
	const n = 100

	got, err := bernoulliHarveyEven(n)
	if err != nil {
		t.Fatalf("bernoulliHarveyEven(%d) error: %v", n, err)
	}
	want, err := BernoulliNumber(n) // recurrence backend for n < threshold
	if err != nil {
		t.Fatalf("BernoulliNumber(%d) error: %v", n, err)
	}
	if got.Cmp(want) != 0 {
		t.Fatalf("bernoulliHarveyEven(%d) mismatch\n got: %s\nwant: %s", n, got.RatString(), want.RatString())
	}
}

func ratModPrime(r *big.Rat, p uint64) uint64 {
	if r == nil {
		return 0
	}
	pBig := new(big.Int).SetUint64(p)
	num := new(big.Int).Mod(new(big.Int).Set(r.Num()), pBig)
	den := new(big.Int).Mod(new(big.Int).Set(r.Denom()), pBig)
	inv := new(big.Int).ModInverse(den, pBig)
	if inv == nil {
		return 0
	}
	out := new(big.Int).Mul(num, inv)
	out.Mod(out, pBig)
	return out.Uint64()
}
