package modular

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// boxSolutions returns, by brute force, the canonical fractions r/t with |r| <= n, 1 <= t <= n,
// gcd(r, t) = 1 and r ≡ t·x (mod m) (t is then invertible modulo m).
func boxSolutions(x, m, n int64) []*big.Rat {
	var out []*big.Rat
	for t := int64(1); t <= n; t++ {
		for r := -n; r <= n; r++ {
			if gcd64(abs64(r), t) != 1 || ((r-t*x)%m+m)%m != 0 {
				continue
			}
			out = append(out, big.NewRat(r, t))
		}
	}
	return out
}

func gcd64(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func abs64(a int64) int64 {
	if a < 0 {
		return -a
	}
	return a
}

// TestRatReconExhaustive checks ratRecon against brute force for every residue of small moduli:
// it returns the unique box solution when there is one and nil otherwise (MCA Thm 5.26 with
// 2N² < M).
func TestRatReconExhaustive(t *testing.T) {
	sc := new(scratch)
	for m := int64(2); m <= 400; m++ {
		M := big.NewInt(m)
		N := farey(M)
		n := N.Int64()
		if 2*n*n >= m || 2*(n+1)*(n+1) < m {
			t.Fatalf("farey(%d) = %d is not the largest N with 2N² < M", m, n)
		}
		for x := int64(0); x < m; x++ {
			want := boxSolutions(x, m, n)
			if len(want) > 1 {
				t.Fatalf("m=%d x=%d: %d box solutions %v; uniqueness fails", m, x, len(want), want)
			}
			got := ratRecon(big.NewInt(x), M, N, sc)
			viaD, _ := reconstructCoeff(big.NewInt(x), M, N, big.NewInt(1), sc)
			switch {
			case len(want) == 0 && (got != nil || viaD != nil):
				t.Fatalf("m=%d x=%d: got %v / %v, want no solution", m, x, got, viaD)
			case len(want) == 1 && (got == nil || got.Cmp(want[0]) != 0 || viaD == nil || viaD.Cmp(want[0]) != 0):
				t.Fatalf("m=%d x=%d: got %v / %v, want %v", m, x, got, viaD, want[0])
			}
		}
	}
}

// TestRatReconUniquenessBound: in a box one larger than farey's N, some residues have two
// solutions, so the bound 2N² < M cannot be relaxed. MCA Example 5.27 (i) is one: 12 ≡ −5/2 ≡ 7/3
// (mod 29); both lie in the box N = 7 (2·7² > 29), and farey(29) = 3 admits neither.
func TestRatReconUniquenessBound(t *testing.T) {
	if got := boxSolutions(12, 29, 7); len(got) < 2 {
		t.Fatalf("expected two solutions for 12 mod 29 in the box 7, got %v", got)
	}
	if got := ratRecon(big.NewInt(12), big.NewInt(29), farey(big.NewInt(29)), new(scratch)); got != nil {
		t.Fatalf("12 mod 29 reconstructed as %v; no fraction fits the box 3", got)
	}
	found := 0
	for m := int64(5); m <= 200; m++ {
		n := farey(big.NewInt(m)).Int64() + 1
		for x := int64(0); x < m; x++ {
			if len(boxSolutions(x, m, n)) > 1 {
				found++
			}
		}
	}
	if found == 0 {
		t.Fatal("no modulus showed two solutions in the box N+1")
	}
}

func randomPrimeProduct(rng *rand.Rand, k int) *big.Int {
	m := big.NewInt(1)
	used := map[uint32]bool{}
	for len(used) < k {
		p := uint32(1<<30) | rng.Uint32N(1<<30) | 1
		if !used[p] && isPrime32(uint64(p)) {
			used[p] = true
			m.Mul(m, big.NewInt(int64(p)))
		}
	}
	return m
}

// residue returns a·b⁻¹ mod m.
func residue(q *big.Rat, m *big.Int) *big.Int {
	x := new(big.Int).ModInverse(q.Denom(), m)
	x.Mul(x, q.Num())
	return x.Mod(x, m)
}

// TestRatReconRoundTrip: random fractions come back once M exceeds 2·max(|a|, b)²; when M is too
// small the answer is never the fraction itself and is a genuine box solution if it is anything.
func TestRatReconRoundTrip(t *testing.T) {
	rng := rand.New(rand.NewPCG(3, 4))
	sc := new(scratch)
	fixed := []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(-7, 3), big.NewRat(5, 1<<20)}
	for i := 0; i < 2000; i++ {
		var q *big.Rat
		if i < len(fixed) {
			q = fixed[i]
		} else {
			q = new(big.Rat).SetFrac(randInt(rng, 1+rng.IntN(300), true), randInt(rng, 1+rng.IntN(300), false))
		}
		size := max(q.Num().BitLen(), q.Denom().BitLen())
		for k := 1; k <= 25; k++ {
			m := randomPrimeProduct(rng, k)
			n := farey(m)
			got := ratRecon(residue(q, m), m, n, sc)
			fits := new(big.Int).Abs(q.Num()).Cmp(n) <= 0 && q.Denom().Cmp(n) <= 0
			switch {
			case fits && (got == nil || got.Cmp(q) != 0):
				t.Fatalf("%v mod a %d-bit M: got %v", q, m.BitLen(), got)
			case !fits && got != nil:
				if got.Cmp(q) == 0 {
					t.Fatalf("%v (%d bits) reconstructed from a %d-bit M, outside the box", q, size, m.BitLen())
				}
				if residue(got, m).Cmp(residue(q, m)) != 0 || new(big.Int).Abs(got.Num()).Cmp(n) > 0 || got.Denom().Cmp(n) > 0 {
					t.Fatalf("%v mod %v: %v is not a box solution", q, m, got)
				}
			}
			if fits && k > 1 && 2*size+2 < m.BitLen()-31 {
				break // larger moduli add nothing
			}
		}
	}
}

func randInt(rng *rand.Rand, bits int, signed bool) *big.Int {
	x := new(big.Int)
	for x.Sign() == 0 {
		words := make([]big.Word, (bits+63)/64)
		for i := range words {
			words[i] = big.Word(rng.Uint64())
		}
		x.SetBits(words)
		x.Rsh(x, uint(len(words)*64-bits))
	}
	if signed && rng.IntN(2) == 0 {
		x.Neg(x)
	}
	return x
}

// TestReconstructCommonDenominator: through the element's common denominator d, a coefficient
// whose denominator divides d comes back as soon as its scaled numerator fits, even when d itself
// is far larger than N, where Thm 5.26 alone must fail. A coefficient whose denominator has
// nothing to do with d falls through to Thm 5.26.
func TestReconstructCommonDenominator(t *testing.T) {
	rng := rand.New(rand.NewPCG(5, 6))
	sc := new(scratch)
	m := randomPrimeProduct(rng, 8) // about 248 bits
	n := farey(m)
	for i := 0; i < 500; i++ {
		d := coprimeTo(rng, m, 200)
		f := big.NewInt(1 + rng.Int64N(1000)) // the coefficient's denominator is d/f
		den := new(big.Int).Quo(d, f)
		if new(big.Int).Mul(den, f).Cmp(d) != 0 {
			d.Mul(den, f)
		}
		q := new(big.Rat).SetFrac(randInt(rng, 100, true), den)
		got, viaD := reconstructCoeff(residue(q, m), m, n, d, sc)
		if got == nil || got.Cmp(q) != 0 || !viaD {
			t.Fatalf("%v with d of %d bits: got %v (via d %v)", q, d.BitLen(), got, viaD)
		}
		if plain := ratRecon(residue(q, m), m, n, sc); plain != nil && plain.Cmp(q) == 0 {
			t.Fatalf("%v: Thm 5.26 alone reconstructed a denominator of %d bits from %d-bit M", q, q.Denom().BitLen(), m.BitLen())
		}
		b := big.NewRat(rng.Int64N(1000)+1, rng.Int64N(999)+2)
		if got, _ = reconstructCoeff(residue(b, m), m, n, d, sc); got == nil || got.Cmp(b) != 0 {
			t.Fatalf("%v with an unrelated d: got %v", b, got)
		}
	}
}

// TestReconstructShortcutStructured: a value a/b inside the box whose scaled form a·d/b = R/S
// has a small S and |R| outside the box, from just above N up to m/2, must still come back right.
// Just above N is where Thm 5.26 run on y = x·d accepts a wrong fraction (the true one is just
// outside its box), which is why the shortcut takes only S = 1 (see reconstructCoeff).
func TestReconstructShortcutStructured(t *testing.T) {
	rng := rand.New(rand.NewPCG(7, 8))
	sc := new(scratch)
	for i := 0; i < 4000; i++ {
		m := randomPrimeProduct(rng, 2+rng.IntN(20))
		n := farey(m)
		nb, mb := n.BitLen(), m.BitLen()
		if nb < 12 {
			continue
		}
		s := coprimeTo(rng, m, 1+rng.IntN(8)) // the part of b that d lacks
		b0 := coprimeTo(rng, m, 1+rng.IntN(nb-10))
		a := randInt(rng, 1+rng.IntN(nb-1), true)
		// d = b0·f, so a·d/b = a·f/s; choose |a·f| from just above N (half the time) up to m/2.
		rb := nb + 1 + rng.IntN(8)
		if rng.IntN(2) == 0 {
			rb = nb + 1 + rng.IntN(max(1, mb-nb-2))
		}
		f := coprimeTo(rng, m, max(1, rb-a.BitLen()))
		d := new(big.Int).Mul(b0, f)
		q := new(big.Rat).SetFrac(a, new(big.Int).Mul(b0, s))
		if q.Num().CmpAbs(n) > 0 || q.Denom().Cmp(n) > 0 {
			continue
		}
		got, _ := reconstructCoeff(residue(q, m), m, n, d, sc)
		if got == nil || got.Cmp(q) != 0 {
			t.Fatalf("%v (in the box, N = %v) with d = %v, m = %v: got %v", q, n, d, m, got)
		}
	}
}

// coprimeTo returns a random positive integer of the given bit length coprime to m.
func coprimeTo(rng *rand.Rand, m *big.Int, bits int) *big.Int {
	one := big.NewInt(1)
	for {
		x := randInt(rng, bits, false)
		if new(big.Int).GCD(nil, nil, x, m).Cmp(one) == 0 {
			return x
		}
	}
}

func TestIsPrime32(t *testing.T) {
	rng := rand.New(rand.NewPCG(8, 9))
	check := func(n uint64) {
		if got, want := isPrime32(n), new(big.Int).SetUint64(n).ProbablyPrime(0); got != want {
			t.Fatalf("isPrime32(%d) = %v, want %v", n, got, want)
		}
	}
	for n := uint64(0); n < 100000; n++ {
		check(n)
	}
	for i := 0; i < 200000; i++ {
		check(uint64(rng.Uint32()))
	}
	for _, n := range []uint64{2147483647, 4294967291, 3215031751, 2152302898747 % (1 << 32), 1<<31 + 11} {
		check(n)
	}
}

func TestModWords(t *testing.T) {
	rng := rand.New(rand.NewPCG(10, 11))
	for i := 0; i < 2000; i++ {
		x := randInt(rng, 1+rng.IntN(2000), true)
		p := uint64(rng.Uint32N(maxPrime-1) + 2)
		want := new(big.Int).Mod(x, new(big.Int).SetUint64(p)).Uint64()
		if got := modInt(x, p); got != want {
			t.Fatalf("%v mod %d = %d, want %d", x, p, got, want)
		}
	}
}
