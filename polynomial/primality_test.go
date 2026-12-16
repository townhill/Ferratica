package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestIsPrimeMCAWithMethod_Uint64Deterministic(t *testing.T) {
	cases := []struct {
		n    uint64
		want bool
	}{
		{0, false},
		{1, false},
		{2, true},
		{3, true},
		{4, false},
		{97, true},
		{221, false},
		{2147483647, true},
	}

	for _, tc := range cases {
		n := new(big.Int).SetUint64(tc.n)
		got, deterministic, _ := IsPrimeMCAWithMethod(n)
		if !deterministic {
			t.Fatalf("expected deterministic path for uint64 n=%d", tc.n)
		}
		if got != tc.want {
			t.Fatalf("unexpected primality for n=%d: got=%v want=%v", tc.n, got, tc.want)
		}
	}
}

func TestIsPrimeMCAWithMethod_BigProbabilistic(t *testing.T) {
	primeN, _ := new(big.Int).SetString("618970019642690137449562111", 10) // 2^89 - 1 (prime)
	compN := new(big.Int).Mul(primeN, big.NewInt(21))

	gotPrime, deterministicPrime, _ := IsPrimeMCAWithMethod(primeN)
	if deterministicPrime {
		t.Fatalf("expected probabilistic path for big integer")
	}
	if !gotPrime {
		t.Fatalf("expected probable-prime verdict for big prime")
	}

	gotComp, _, _ := IsPrimeMCAWithMethod(compN)
	if gotComp {
		t.Fatalf("expected composite verdict for big composite")
	}
}

func TestIsPrimeString(t *testing.T) {
	out, err := IsPrimeString("2147483647")
	if err != nil {
		t.Fatalf("IsPrimeString returned error: %v", err)
	}
	if !strings.HasPrefix(out, "true") {
		t.Fatalf("unexpected isprime output: %q", out)
	}

	out, err = IsPrimeString("2147483645")
	if err != nil {
		t.Fatalf("IsPrimeString returned error: %v", err)
	}
	if !strings.HasPrefix(out, "false") {
		t.Fatalf("unexpected isprime output: %q", out)
	}
}
