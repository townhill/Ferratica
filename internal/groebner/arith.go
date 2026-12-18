package groebner

import "errors"

// Arithmetic in GF(p) for a word-sized prime p < 2^31.

// maxPrime is the exclusive upper bound on the modulus: with p < 2^31 every product of two
// residues is below 2^62, which the delayed reduction of the dense accumulator relies on.
const maxPrime = 1 << 31

var errModulus = errors.New("groebner: the modulus must be a prime p with 2 <= p < 2^31")

// isPrime decides primality of n < 2^32 by the deterministic Miller-Rabin test with the bases
// 2, 7 and 61, which has no pseudoprime below 4,759,123,141 (Jaeschke 1993).
func isPrime(n uint32) bool {
	if n < 2 {
		return false
	}
	for _, q := range []uint32{2, 3, 5, 7, 11, 13, 61} {
		if n%q == 0 {
			return n == q
		}
	}
	d, s := uint64(n-1), 0
	for d%2 == 0 {
		d /= 2
		s++
	}
	m := uint64(n)
	for _, a := range []uint64{2, 7, 61} {
		if !millerRabinRound(a%m, d, s, m) {
			return false
		}
	}
	return true
}

// millerRabinRound reports whether the odd n = m passes the strong-probable-prime test to base
// a, with m - 1 = d * 2^s and d odd.
func millerRabinRound(a, d uint64, s int, m uint64) bool {
	x := powMod(a, d, m)
	if x == 1 || x == m-1 {
		return true
	}
	for r := 1; r < s; r++ {
		x = x * x % m
		if x == m-1 {
			return true
		}
	}
	return false
}

// powMod returns a^e mod m for m < 2^32.
func powMod(a, e, m uint64) uint64 {
	r := uint64(1) % m
	a %= m
	for ; e > 0; e >>= 1 {
		if e&1 == 1 {
			r = r * a % m
		}
		a = a * a % m
	}
	return r
}

// invMod returns the inverse of a modulo p, for 0 < a < p, by the extended Euclidean
// algorithm on machine words.
func invMod(a, p uint32) uint32 {
	r0, r1 := int64(p), int64(a)
	s0, s1 := int64(0), int64(1)
	for r1 != 0 {
		q := r0 / r1
		r0, r1 = r1, r0-q*r1
		s0, s1 = s1, s0-q*s1
	}
	if s0 < 0 {
		s0 += int64(p)
	}
	return uint32(s0)
}

// accumulatorBias returns K = p^2 * floor(2^63 / p^2), a multiple of p^2 in [2^62, 2^63].
//
// The dense accumulators of the reduction keep every entry below 2^63. Adding one product of two
// residues (below p^2 < 2^62) leaves an entry below 2^63 + 2^62 < 2^64; when the sum reaches
// 2^63, subtracting K brings it back below 2^63 without changing its class modulo p. So the
// reduction modulo p is delayed until an entry is read.
func accumulatorBias(p uint32) uint64 {
	pp := uint64(p) * uint64(p)
	return pp * ((1 << 63) / pp)
}

// addMul returns acc + m*c with the overflow guard of accumulatorBias: acc < 2^63 and
// m, c < p < 2^31 give a result below 2^63 again. The guard is branch-free: y>>63 is 1 exactly
// when y reached 2^63, and -(y>>63) is then the all-ones mask.
func addMul(acc, m, c, bias uint64) uint64 {
	y := acc + m*c
	return y - bias&-(y>>63)
}
