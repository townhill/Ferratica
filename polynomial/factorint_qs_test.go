package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
)

func mustBig(t *testing.T, s string) *big.Int {
	t.Helper()
	n, ok := new(big.Int).SetString(s, 10)
	if !ok {
		t.Fatalf("bad integer %q", s)
	}
	return n
}

// checkFactorization verifies what FactorIntMCA promises, independently of how it got there: the
// factors are distinct probable primes in increasing order and multiply back to n.
func checkFactorization(t *testing.T, n *big.Int, factors []IntFactor) {
	t.Helper()
	product := big.NewInt(1)
	for i, f := range factors {
		if !f.Prime.ProbablyPrime(30) {
			t.Errorf("factor %s of %s is not prime", f.Prime, n)
		}
		if i > 0 && factors[i-1].Prime.Cmp(f.Prime) >= 0 {
			t.Errorf("factors of %s are not strictly increasing at %s", n, f.Prime)
		}
		product.Mul(product, new(big.Int).Exp(f.Prime, big.NewInt(int64(f.Exp)), nil))
	}
	if product.Cmp(n) != 0 {
		t.Errorf("factors of %s multiply to %s", n, product)
	}
}

// Products of two primes of equal size: no method that depends on the smallest factor splits
// the larger ones. The 60-digit number is the casbench case, which FactorIntMCA used to give up
// on after ten seconds.
func TestFactorIntBalancedSemiprimes(t *testing.T) {
	cases := []struct{ name, p, q string }{
		{"20 digits", "1231223099", "1566112783"},
		{"22 digits", "49386738883", "87501922621"},
		{"26 digits", "1701844808263", "6229286151037"},
		{"30 digits", "424383484258049", "466944670983601"},
		{"40 digits", "26178161811943906931", "58296478575000344531"},
		{"50 digits", "5069958200883915050983561", "8454951321407678353952359"},
		{"60 digits", "650655447295098801102272374367", "972033825117160941379425504503"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p, q := mustBig(t, tc.p), mustBig(t, tc.q)
			n := new(big.Int).Mul(p, q)
			factors, err := FactorIntMCA(n)
			if err != nil {
				t.Fatalf("FactorIntMCA(%s): %v", n, err)
			}
			checkFactorization(t, n, factors)
			if len(factors) != 2 || factors[0].Prime.Cmp(p) != 0 || factors[1].Prime.Cmp(q) != 0 ||
				factors[0].Exp != 1 || factors[1].Exp != 1 {
				t.Fatalf("FactorIntMCA(%s) = %s, want %s * %s", n, formatIntFactorization(factors), p, q)
			}
		})
	}
}

func TestFactorIntShapes(t *testing.T) {
	cases := []struct {
		name, n, want string
	}{
		{"large prime", "10000000000000000000000000000000000000121", "10000000000000000000000000000000000000121"},
		{"60-digit prime", "100000000000000000000000000000000000000000000000000000000019",
			"100000000000000000000000000000000000000000000000000000000019"},
		{"prime power", "1000000028000000294000001372000002401", "1000000007^4"},
		{"square of a large prime", "1000000000000000000000014000000000000000000000049", "1000000000000000000000007^2"},
		{"cube of a 20-digit prime", "1000000000000000015300000000000000078030000000000000132651",
			"10000000000000000051^3"},
		{"power of a semiprime", "", ""}, // filled in below
		{"many small factors and one large", "", "2^10 * 3^7 * 5^4 * 7 * 11 * 13 * 10007 * 1000003 * 632459103267572196107100983861"},
		{"three large primes", "", "1000003 * 999999999989 * 1000000000039 * 10000000000000000051"},
		{"negative", "-1000000016000000063", "-1 * 1000000007 * 1000000009"},
	}
	p, q := mustBig(t, "424383484258049"), mustBig(t, "466944670983601")
	sq := new(big.Int).Mul(p, q)
	sq.Mul(sq, sq)
	cases[5].n, cases[5].want = sq.String(), p.String()+"^2 * "+q.String()+"^2"
	big1 := new(big.Int).Mul(big.NewInt(1024*2187*625*7*11*13), big.NewInt(10007*1000003))
	big1.Mul(big1, mustBig(t, "632459103267572196107100983861"))
	cases[6].n = big1.String()
	big2 := new(big.Int).Mul(big.NewInt(1000003), big.NewInt(999999999989))
	big2.Mul(big2, big.NewInt(1000000000039))
	big2.Mul(big2, mustBig(t, "10000000000000000051"))
	cases[7].n = big2.String()

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			n := mustBig(t, tc.n)
			factors, err := FactorIntMCA(n)
			if err != nil {
				t.Fatalf("FactorIntMCA(%s): %v", n, err)
			}
			if got := formatIntFactorization(factors); got != tc.want {
				t.Fatalf("FactorIntMCA(%s) = %s, want %s", n, got, tc.want)
			}
		})
	}
}

// The sieve itself, on every size from its lower bound up: the polynomial selection has to work
// with a factor base of a few dozen primes as well as with thousands.
func TestQuadraticSieveAcrossSizes(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	randomPrime := func(bitLen int) *big.Int {
		for {
			p := new(big.Int).Rand(rng, new(big.Int).Lsh(big.NewInt(1), uint(bitLen-1)))
			p.SetBit(p, bitLen-1, 1)
			p.SetBit(p, 0, 1)
			if p.ProbablyPrime(20) {
				return p
			}
		}
	}
	for bitLen := qsMinBits; bitLen <= 150; bitLen += 2 {
		half := bitLen / 2
		// Balanced, and with factors of unequal size.
		for _, pBits := range []int{half, half - 6} {
			p, q := randomPrime(pBits), randomPrime(bitLen-pBits)
			if p.Cmp(q) == 0 {
				continue
			}
			n := new(big.Int).Mul(p, q)
			if n.BitLen() < qsMinBits {
				continue
			}
			d := quadraticSieveFactor(n)
			if d == nil {
				t.Fatalf("quadraticSieveFactor(%s = %s * %s) found no factor", n, p, q)
			}
			if d.Cmp(p) != 0 && d.Cmp(q) != 0 {
				t.Fatalf("quadraticSieveFactor(%s) = %s, want %s or %s", n, d, p, q)
			}
		}
	}
	// Three prime factors: any proper divisor will do.
	n := new(big.Int).Mul(randomPrime(40), randomPrime(41))
	n.Mul(n, randomPrime(42))
	d := quadraticSieveFactor(n)
	if d == nil || d.Cmp(big.NewInt(1)) <= 0 || d.Cmp(n) >= 0 || new(big.Int).Mod(n, d).Sign() != 0 {
		t.Fatalf("quadraticSieveFactor(%s) = %v, not a proper divisor", n, d)
	}
}

// Outside its range the sieve declines; it does not guess.
func TestQuadraticSieveDeclines(t *testing.T) {
	small := big.NewInt(1000003 * 1000033)
	if d := quadraticSieveFactor(small); d != nil {
		t.Errorf("quadraticSieveFactor(%s) = %s below qsMinBits, want nil", small, d)
	}
	huge := new(big.Int).Lsh(big.NewInt(1), qsMaxBits+1)
	huge.Add(huge, big.NewInt(1))
	if d := quadraticSieveFactor(huge); d != nil {
		t.Errorf("quadraticSieveFactor above qsMaxBits = %s, want nil", d)
	}
	if d := quadraticSieveFactor(new(big.Int).Lsh(big.NewInt(3), 100)); d != nil {
		t.Errorf("quadraticSieveFactor of an even number = %s, want nil", d)
	}
}

func TestSqrtModPrimeWord(t *testing.T) {
	for _, p := range []uint32{3, 5, 7, 13, 17, 97, 193, 257, 7681, 65537, 2147483647} {
		limit := p
		if limit > 400 {
			limit = 400
		}
		for a := uint32(0); a < limit; a++ {
			residue := a == 0 || powModUint64(uint64(a), uint64(p-1)/2, uint64(p)) == 1
			r, ok := sqrtModPrimeWord(a, p)
			if ok != residue {
				t.Fatalf("sqrtModPrimeWord(%d, %d) ok = %v, want %v", a, p, ok, residue)
			}
			if ok && uint64(r)*uint64(r)%uint64(p) != uint64(a%p) {
				t.Fatalf("sqrtModPrimeWord(%d, %d) = %d, whose square is not %d", a, p, r, a)
			}
		}
	}
}

func TestQSWordHelpers(t *testing.T) {
	n := mustBig(t, "632459103267572196107100983820469021721602147490918660274601")
	for _, p := range []uint32{3, 8, 97, 65537, 2147483647, 4294967291} {
		want := new(big.Int).Mod(n, big.NewInt(int64(p))).Uint64()
		if got := bigModWord(n, p); uint64(got) != want {
			t.Errorf("bigModWord(n, %d) = %d, want %d", p, got, want)
		}
	}
	if got := bigModWord(new(big.Int), 97); got != 0 {
		t.Errorf("bigModWord(0, 97) = %d", got)
	}
	for _, p := range []uint32{3, 5, 97, 65537, 2147483647} {
		for a := uint32(1); a < 60 && a < p; a++ {
			if inv := modInverseWord(a, p); uint64(inv)*uint64(a)%uint64(p) != 1 {
				t.Fatalf("modInverseWord(%d, %d) = %d", a, p, inv)
			}
		}
	}
	for _, tc := range []struct {
		n    string
		root string
		k    int
	}{
		{"8", "2", 3}, {"64", "2", 6}, {"1000000014000000049", "1000000007", 2},
		{"7", "", 0}, {"1", "", 0}, {"1000000007", "", 0}, {"72", "", 0},
	} {
		r, k := bigPerfectPower(mustBig(t, tc.n))
		if k != tc.k || (k > 0 && r.String() != tc.root) {
			t.Errorf("bigPerfectPower(%s) = (%v, %d), want (%s, %d)", tc.n, r, k, tc.root, tc.k)
		}
	}
}
