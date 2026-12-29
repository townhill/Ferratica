package polynomial

import (
	"math/big"
	"testing"
)

// GF(p) arithmetic behind the residue criterion at evaluation points (residue_points_mod_p.go).

const testPrime61 = uint64(1)<<61 - 1

func TestResidueCharPolyModWord(t *testing.T) {
	p := testPrime61
	half := invModWord(2, p)
	quarter := mulModWord(half, half, p)
	// d = t^2 + 1, a = 1, b = d' = 2t: a/b = -t/2 modulo d, with characteristic polynomial z^2 + 1/4.
	char, ok := residueCharPolyModWord([]uint64{1}, []uint64{0, 2}, []uint64{1, 0, 1}, p)
	if !ok || len(char) != 3 || char[0] != quarter || char[1] != 0 || char[2] != 1 {
		t.Fatalf("1/(2t) modulo t^2+1: %v %v, want z^2 + 1/4", char, ok)
	}
	// A non-monic d: 3t^2 + 3 has the same residues for a = 3.
	char, ok = residueCharPolyModWord([]uint64{3}, []uint64{0, 6}, []uint64{3, 0, 3}, p)
	if !ok || char[0] != quarter || char[1] != 0 || char[2] != 1 {
		t.Fatalf("3/(6t) modulo 3t^2+3: %v %v, want z^2 + 1/4", char, ok)
	}
	// d = (t-1)(t-2)(t-3), b = d', a = d' + (t-2)(t-3): residues 2, 1, 1, so (z-2)(z-1)^2 = z^3 - 4z^2 + 5z - 2.
	d := []uint64{p - 6, 11, p - 6, 1}
	dd := []uint64{11, p - 12, 3}
	a := []uint64{17, p - 17, 4}
	char, ok = residueCharPolyModWord(a, dd, d, p)
	want := []uint64{p - 2, 5, p - 4, 1}
	if !ok || len(char) != 4 {
		t.Fatalf("three simple poles: %v %v", char, ok)
	}
	for i := range want {
		if char[i] != want[i] {
			t.Fatalf("three simple poles: coefficient %d is %d, want %d", i, char[i], want[i])
		}
	}
	// b = t - 1 is not invertible modulo t^2 - 1.
	if _, ok := residueCharPolyModWord([]uint64{1}, []uint64{p - 1, 1}, []uint64{p - 1, 0, 1}, p); ok {
		t.Fatal("a zero divisor was inverted")
	}
	// A constant d has no residues.
	if _, ok := residueCharPolyModWord([]uint64{1}, []uint64{1}, []uint64{5}, p); ok {
		t.Fatal("a constant modulus was accepted")
	}
}

func TestRootOfModWordAndPrimes(t *testing.T) {
	primes := residuePrimes([]int{2, 3, 4, 6}, 3)
	if len(primes) != 3 {
		t.Fatalf("got %d primes", len(primes))
	}
	for _, p := range primes {
		if p%4 != 3 || (p-1)%3 == 0 || !new(big.Int).SetUint64(p).ProbablyPrime(20) {
			t.Fatalf("%d is not a prime = 3 (mod 4) with 3 not dividing p-1", p)
		}
		for _, n := range []int{2, 3, 4, 6} {
			for _, r := range []uint64{2, 5, 12345678901} {
				a := powModWord(r, uint64(n), p)
				root, ok := rootOfModWord(a, n, p)
				if !ok || powModWord(root, uint64(n), p) != a {
					t.Fatalf("p=%d: no %d-th root of %d^%d", p, n, r, n)
				}
			}
		}
		// -1 is not a square for p = 3 (mod 4); it is a cube.
		if _, ok := rootOfModWord(p-1, 2, p); ok {
			t.Fatalf("p=%d: -1 has a square root", p)
		}
		if root, ok := rootOfModWord(p-1, 3, p); !ok || powModWord(root, 3, p) != p-1 {
			t.Fatalf("p=%d: -1 has no cube root", p)
		}
		if _, ok := rootOfModWord(0, 2, p); ok {
			t.Fatal("a ramified point was accepted")
		}
	}
	// 2^61 - 1 has 3 | p - 1, so it is not offered for a cube root.
	for _, p := range residuePrimes([]int{3}, 2) {
		if p == testPrime61 {
			t.Fatal("2^61-1 was offered for a cube root")
		}
	}
}

func TestRationalFromResidueAndCRT(t *testing.T) {
	primes := residuePrimes([]int{2}, 2)
	m := new(big.Int).SetUint64(primes[0])
	for _, want := range []*big.Rat{big.NewRat(22, 7), big.NewRat(-3, 5), big.NewRat(0, 1), big.NewRat(1, 4), big.NewRat(-123456, 7919)} {
		c := new(big.Int).Mul(want.Num(), new(big.Int).ModInverse(want.Denom(), m))
		c.Mod(c, m)
		if got := rationalFromResidue(c, m); got == nil || got.Cmp(want) != 0 {
			t.Fatalf("reconstruction of %v gave %v", want, got)
		}
	}
	// The number is too large for the modulus: no fraction within the bound, or a different one.
	big1 := new(big.Rat).SetFrac(new(big.Int).Lsh(big.NewInt(1), 40), big.NewInt(3))
	c := new(big.Int).Mul(big1.Num(), new(big.Int).ModInverse(big1.Denom(), m))
	c.Mod(c, m)
	if got := rationalFromResidue(c, m); got != nil && got.Cmp(big1) == 0 {
		t.Fatalf("2^40/3 was reconstructed modulo %v, beyond the bound sqrt(m/2)", m)
	}
	// With a second prime it fits.
	m2 := new(big.Int).Mul(m, new(big.Int).SetUint64(primes[1]))
	c1 := new(big.Int).Mod(c, m)
	c2 := new(big.Int).Mul(big1.Num(), new(big.Int).ModInverse(big1.Denom(), new(big.Int).SetUint64(primes[1])))
	c2.Mod(c2, new(big.Int).SetUint64(primes[1]))
	joined := crtWord(c1, m, c2.Uint64(), primes[1])
	if got := rationalFromResidue(joined, m2); got == nil || got.Cmp(big1) != 0 {
		t.Fatalf("2^40/3 modulo two primes gave %v", got)
	}
}

func TestEvalModWord(t *testing.T) {
	p := testPrime61
	r := mustParseRational(t, "(x^2 + 3*x*s - 1/2)/(x - s)")
	values := map[string]uint64{"x": 7, "s": 3}
	got, ok := evalRationalFuncModWord(r, values, p)
	// (49 + 63 - 1/2)/4 = 223/8
	want := mulModWord(223, invModWord(8, p), p)
	if !ok || got != want {
		t.Fatalf("evaluation gave %d %v, want %d", got, ok, want)
	}
	if _, ok := evalRationalFuncModWord(r, map[string]uint64{"x": 7}, p); ok {
		t.Fatal("a symbol without a value was evaluated")
	}
	if _, ok := evalRationalFuncModWord(r, map[string]uint64{"x": 3, "s": 3}, p); ok {
		t.Fatal("a pole was evaluated")
	}
	f := NewPolyOverFieldMonomial("t", mustParseRational(t, "x + 1"), 2).Add(NewPolyOverFieldConst(mustParseRational(t, "s/x")))
	coeffs, ok := evalPolyOverFieldModWord(f, values, p)
	if !ok || len(coeffs) != 3 || coeffs[2] != 8 || coeffs[1] != 0 || coeffs[0] != mulModWord(3, invModWord(7, p), p) {
		t.Fatalf("polynomial evaluation gave %v %v", coeffs, ok)
	}
}
