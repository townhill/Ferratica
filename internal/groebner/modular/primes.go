package modular

import (
	"fmt"
	"math/big"
	"math/bits"
	"math/rand/v2"
)

// Word-sized arithmetic modulo a prime p < 2^31. Every residue is kept in [0, p), so a product of
// two residues fits in 64 bits.

const (
	randomPrimeLow  = 1 << 30 // random primes are drawn from (2^30, 2^31)
	randomPrimeHigh = 1 << 31
	maxPrime        = 1<<31 - 1 // the largest modulus the Solver contract allows
)

// modWords returns the magnitude whose little-endian words are ws, reduced modulo p (p < 2^31).
// The words are consumed 32 bits at a time so that every partial value stays below 2^63.
func modWords(ws []big.Word, p uint64) uint64 {
	var r uint64
	for i := len(ws) - 1; i >= 0; i-- {
		w := uint64(ws[i])
		if bits.UintSize == 64 {
			r = (r<<32 | w>>32) % p
		}
		r = (r<<32 | w&0xffffffff) % p
	}
	return r
}

// modInt returns x mod p in [0, p) for any sign of x.
func modInt(x *big.Int, p uint64) uint64 {
	r := modWords(x.Bits(), p)
	if x.Sign() < 0 && r != 0 {
		r = p - r
	}
	return r
}

// invMod returns a^-1 mod p for 0 < a < p with gcd(a, p) = 1, by the extended Euclidean algorithm.
func invMod(a, p uint64) uint64 {
	r0, r1 := int64(p), int64(a)
	t0, t1 := int64(0), int64(1)
	for r1 != 0 {
		q := r0 / r1
		r0, r1 = r1, r0-q*r1
		t0, t1 = t1, t0-q*t1
	}
	if t0 < 0 {
		t0 += int64(p)
	}
	return uint64(t0)
}

func powMod(a, e, p uint64) uint64 {
	r := uint64(1)
	a %= p
	for ; e > 0; e >>= 1 {
		if e&1 == 1 {
			r = r * a % p
		}
		a = a * a % p
	}
	return r
}

// isPrime32 decides primality of n < 2^32 by the strong-pseudoprime test to the bases 2, 7 and 61,
// which has no composite exception below 4,759,123,141 (G. Jaeschke, On strong pseudoprimes to
// several bases, Math. Comp. 61 (1993), 915-926; this is not a CLAUDE.md §2 source, and the test
// suite cross-checks it against math/big's ProbablyPrime(0), which is exact below 2^64).
func isPrime32(n uint64) bool {
	if n < 2 {
		return false
	}
	for _, q := range [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} {
		if n%q == 0 {
			return n == q
		}
	}
	d, s := n-1, 0
	for d%2 == 0 {
		d /= 2
		s++
	}
	for _, a := range [...]uint64{2, 7, 61} {
		x := powMod(a, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		composite := true
		for i := 1; i < s && composite; i++ {
			x = x * x % n
			composite = x != n-1
		}
		if composite {
			return false
		}
	}
	return true
}

// primeSource yields distinct primes: from Options.Primes if set, otherwise uniformly random
// primes in (2^30, 2^31).
type primeSource struct {
	next func() uint32
	rng  *rand.Rand
	used map[uint32]struct{}
}

func newPrimeSource(next func() uint32) *primeSource {
	s := &primeSource{next: next, used: make(map[uint32]struct{})}
	if next == nil {
		s.rng = rand.New(rand.NewPCG(rand.Uint64(), rand.Uint64()))
	}
	return s
}

// draw returns a prime never returned before. A supplied prime must lie in [2, 2^31) and must not
// repeat: the CRT needs pairwise coprime moduli (MCA §5.4), so a repeat is an error, not a skip.
func (s *primeSource) draw() (uint32, error) {
	if s.next != nil {
		p := s.next()
		if p < 2 || p > maxPrime || !isPrime32(uint64(p)) {
			return 0, fmt.Errorf("modular: Options.Primes yielded %d, which is not a prime in [2, 2^31)", p)
		}
		if _, dup := s.used[p]; dup {
			return 0, fmt.Errorf("modular: Options.Primes yielded %d twice", p)
		}
		s.used[p] = struct{}{}
		return p, nil
	}
	for {
		p := uint32(randomPrimeLow) | s.rng.Uint32N(randomPrimeLow) | 1
		if _, dup := s.used[p]; dup || !isPrime32(uint64(p)) {
			continue
		}
		s.used[p] = struct{}{}
		return p, nil
	}
}
