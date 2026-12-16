package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/bits"
)

// This file implements the multimodular Bernoulli algorithm described in:
//
//   David Harvey, "A multimodular algorithm for computing Bernoulli numbers",
//   13 Oct 2008 (see repo root PDF: "Harvey Modula Bernoulli alogorithm.pdf").
//
// Core ideas:
//   - Compute B_k (mod p) for many primes p where B_k is a p-adic integer
//     (i.e. p-1 ∤ k), using Harvey Algorithm 1 (for reduced index) plus Kummer.
//   - Use CRT to reconstruct B_k modulo M, then recover the exact numerator N_k
//     given the exact denominator D_k (von Staudt–Clausen).
//   - Guard correctness by verifying the reconstructed rational against a few
//     additional random primes (cheap, and prevents any bound/rounding mishaps).

// bernoulliHarveyEven computes B_n exactly for even n >= 0 using Harvey's
// multimodular method. For odd n>1 use BernoulliNumber().
func bernoulliHarveyEven(n int) (*big.Rat, error) {
	if n < 0 {
		return nil, fmt.Errorf("bernoulli index must be non-negative")
	}
	if n == 0 {
		return big.NewRat(1, 1), nil
	}
	if n == 2 {
		return big.NewRat(1, 6), nil
	}
	if n%2 == 1 {
		return nil, fmt.Errorf("harvey bernoulli backend requires even n")
	}

	D, err := bernoulliDenominatorVonStaudtClausen(n)
	if err != nil {
		return nil, err
	}

	targetBits := bernoulliHarveyTargetModulusBits(n, D)

	// Sequential CRT reconstruction of R ≡ B_n (mod M), with M a product of primes
	// p where p-1 ∤ n (so B_n is a p-adic integer and reduction mod p makes sense).
	M := big.NewInt(1)
	R := big.NewInt(0)

	var p uint64 = 3
	for {
		p = nextPrimeUint64(p)
		if p < 5 {
			continue
		}
		// Skip primes dividing the Bernoulli denominator (p-1 | n). Those primes
		// are exactly the von Staudt–Clausen primes and do not admit a mod-p value.
		if (uint64(n) % (p - 1)) == 0 {
			continue
		}

		rp, err := bernoulliModPrimeEven(uint64(n), p)
		if err != nil {
			return nil, err
		}

		pBig := new(big.Int).SetUint64(p)
		rBig := new(big.Int).SetUint64(rp)
		newR, err := crtCombine(R, M, rBig, pBig)
		if err != nil {
			return nil, err
		}
		R = newR
		M.Mul(M, pBig)

		// Once M is large enough, recover numerator and verify.
		if M.BitLen() < targetBits {
			continue
		}

		cand, err := bernoulliRecoverCandidateFromCRT(uint64(n), D, R, M)
		if err != nil {
			return nil, err
		}

		ok, err := bernoulliVerifyCandidateModPrimes(cand, uint64(n), p, 5)
		if err != nil {
			return nil, err
		}
		if ok {
			return cand, nil
		}
		// Otherwise continue accumulating primes until the candidate stabilizes
		// and verifies. This is extremely rare but makes the reconstruction robust.
	}
}

func bernoulliRecoverCandidateFromCRT(n uint64, D, R, M *big.Int) (*big.Rat, error) {
	if D == nil || D.Sign() <= 0 || R == nil || M == nil || M.Sign() <= 0 {
		return nil, fmt.Errorf("invalid CRT state for bernoulli reconstruction")
	}
	// N' = D * R (mod M)
	Nprime := new(big.Int).Mul(D, R)
	Nprime.Mod(Nprime, M)

	// Use the known sign of Bernoulli numbers:
	// B_k has sign (-1)^(k/2 + 1) for even k >= 2, i.e.:
	//   k ≡ 2 (mod 4)  => B_k > 0
	//   k ≡ 0 (mod 4)  => B_k < 0
	N := new(big.Int).Set(Nprime)
	if n%4 != 2 {
		N.Sub(Nprime, M)
	}
	return new(big.Rat).SetFrac(N, D), nil
}

func bernoulliVerifyCandidateModPrimes(candidate *big.Rat, n uint64, startPrime uint64, checks int) (bool, error) {
	if candidate == nil {
		return false, fmt.Errorf("nil bernoulli candidate")
	}
	if checks <= 0 {
		return true, nil
	}

	N := candidate.Num()
	D := candidate.Denom()
	if N == nil || D == nil || D.Sign() == 0 {
		return false, fmt.Errorf("invalid bernoulli candidate rational")
	}

	p := startPrime
	verified := 0
	for verified < checks {
		p = nextPrimeUint64(p)
		if p < 5 {
			continue
		}
		if (n % (p - 1)) == 0 {
			continue
		}

		// Compute candidate mod p: N * D^{-1} (mod p)
		pBig := new(big.Int).SetUint64(p)
		Nmod := new(big.Int).Mod(new(big.Int).Set(N), pBig)
		Dmod := new(big.Int).Mod(new(big.Int).Set(D), pBig)
		inv := new(big.Int).ModInverse(Dmod, pBig)
		if inv == nil {
			// Should not happen for p-1 ∤ n, but skip defensively.
			continue
		}
		candMod := new(big.Int).Mul(Nmod, inv)
		candMod.Mod(candMod, pBig)

		want, err := bernoulliModPrimeEven(n, p)
		if err != nil {
			return false, err
		}
		if candMod.Uint64() != want {
			return false, nil
		}
		verified++
	}
	return true, nil
}

// bernoulliHarveyTargetModulusBits returns a conservative target bit length for
// the CRT modulus M such that M > 2*|N_k| with high confidence.
//
// Harvey Algorithm 2 uses:
//
//	β = ceil((k+0.5) log2 k - 4.094k + 2.470 + log2 D_k)
//
// and targets M > 2^{β+1}. We compute that bound and then add a small safety
// margin in bits; final correctness is gated by modular verification anyway.
func bernoulliHarveyTargetModulusBits(k int, D *big.Int) int {
	if k < 4 || D == nil || D.Sign() <= 0 {
		return 256
	}
	kf := float64(k)
	log2k := math.Log2(kf)
	log2D := float64(D.BitLen()) // conservative: log2 D <= BitLen(D)

	// β from Harvey Algorithm 2 (page 4), using the same constants.
	beta := (kf+0.5)*log2k - 4.094*kf + 2.470 + log2D
	if beta < 0 {
		beta = 0
	}

	// Target bits for M: β+1, plus a small margin to absorb float rounding.
	target := int(math.Ceil(beta)) + 1
	const marginBits = 64
	return target + marginBits
}

// bernoulliDenominatorVonStaudtClausen computes the exact denominator D_k of B_k
// for even k, using the von Staudt–Clausen theorem:
//
//	D_k = ∏_{p prime, (p-1) | k} p.
//
// For k even, this includes p=2 and p=3 always.
func bernoulliDenominatorVonStaudtClausen(k int) (*big.Int, error) {
	if k < 0 {
		return nil, fmt.Errorf("bernoulli index must be non-negative")
	}
	if k == 0 {
		return big.NewInt(1), nil
	}
	if k%2 == 1 {
		return big.NewInt(1), nil
	}
	// Enumerate divisors d of k and test p=d+1 for primality.
	divs := divisorsUint64(uint64(k))
	D := big.NewInt(1)
	seen := map[uint64]struct{}{}
	for _, d := range divs {
		p := d + 1
		if p < 2 {
			continue
		}
		if _, ok := seen[p]; ok {
			continue
		}
		if isPrimeUint64(p) {
			seen[p] = struct{}{}
			D.Mul(D, new(big.Int).SetUint64(p))
		}
	}
	return D, nil
}

// bernoulliModPrimeEven computes B_k modulo an odd prime p, for even k, in the
// sense of Z/pZ, assuming p-1 ∤ k (so B_k is a p-adic integer).
//
// If k >= p, it reduces using Kummer's congruence (Harvey p.5):
//
//	B_k / k ≡ B_m / m (mod p), where m = k mod (p-1) and m != 0.
func bernoulliModPrimeEven(k uint64, p uint64) (uint64, error) {
	if p < 5 || !isPrimeUint64(p) {
		return 0, fmt.Errorf("invalid prime p=%d", p)
	}
	if k == 0 {
		return 1 % p, nil
	}
	if k%2 == 1 {
		// For odd k>1 Bernoulli number is 0, but k is even in normal use.
		return 0, nil
	}
	if (k % (p - 1)) == 0 {
		return 0, fmt.Errorf("B_%d is not defined modulo p=%d (p-1 divides k)", k, p)
	}

	m := k % (p - 1)
	if m == 0 {
		return 0, fmt.Errorf("unexpected Kummer reduction residue m=0 for k=%d p=%d", k, p)
	}
	// Ensure 2 <= m <= p-3 and m even. Since k even and p-1 even, m is even.
	if m < 2 || m > p-3 || (m%2) == 1 {
		return 0, fmt.Errorf("invalid reduced index m=%d for k=%d p=%d", m, k, p)
	}

	bm, err := bernoulliReducedIndexModPrime(uint64(m), p)
	if err != nil {
		return 0, err
	}

	// Scale by k/m (mod p).
	kModP := k % p
	invM := powModUint64(m%p, p-2, p)
	scale := mulModUint64(kModP, invM, p)
	return mulModUint64(scale, bm, p), nil
}

// bernoulliReducedIndexModPrime computes B_k (mod p) for an even index k with
// 2 <= k <= p-3. It tries Harvey's faster c=1/2 specialisation (paper §4, eq.7),
// and falls back to Algorithm 1 when the specialisation is not applicable.
func bernoulliReducedIndexModPrime(k uint64, p uint64) (uint64, error) {
	if k < 2 || k > p-3 || (k%2) == 1 {
		return 0, fmt.Errorf("invalid reduced index k=%d for p=%d", k, p)
	}
	if v, ok, err := bernoulliHalfSpecialisationModPrime(k, p); err != nil {
		return 0, err
	} else if ok {
		return v, nil
	}
	return bernoulliAlg1ModPrime(k, p)
}

// bernoulliAlg1ModPrime implements Harvey Algorithm 1 (page 3) for computing
// B_k mod p when p is prime, k is even, and 2 <= k <= p-3.
func bernoulliAlg1ModPrime(k uint64, p uint64) (uint64, error) {
	if p < 5 || !isPrimeUint64(p) {
		return 0, fmt.Errorf("invalid prime p=%d", p)
	}
	if k < 2 || k > p-3 || (k%2) == 1 {
		return 0, fmt.Errorf("invalid k=%d for Harvey Algorithm 1 with p=%d", k, p)
	}

	g, err := primitiveRootModPrime(p)
	if err != nil {
		return 0, err
	}

	// r = g^(k-1) (mod p)
	r := powModUint64(g, k-1, p)

	// u = (g - 1)/2 (mod p)
	inv2 := (p + 1) / 2
	u := mulModUint64(subModUint64(g%p, 1, p), inv2%p, p)

	var S uint64 = 0
	var X uint64 = 1
	var Y uint64 = r

	half := (p - 1) / 2
	for i := uint64(1); i <= half; i++ {
		hi, lo := bits.Mul64(g, X)
		q, rem := bits.Div64(hi, lo, p) // q = floor(gX/p), rem = gX mod p

		term := subModUint64(u, q%p, p) // (u - q) mod p
		S = addModUint64(S, mulModUint64(term, Y, p), p)

		X = rem
		Y = mulModUint64(r, Y, p)
	}

	den := subModUint64(1%p, powModUint64(g, k, p), p) // 1 - g^k
	if den == 0 {
		return 0, fmt.Errorf("unexpected zero denominator in Harvey Algorithm 1 (p=%d k=%d)", p, k)
	}
	invDen := powModUint64(den, p-2, p)

	twoK := addModUint64(k%p, k%p, p)
	num := mulModUint64(twoK, S, p)
	return mulModUint64(num, invDen, p), nil
}

// bernoulliHalfSpecialisationModPrime implements the c = 1/2 performance path
// sketched in Harvey §4, using equation (7) on page 7.
//
// It returns (value, true, nil) on success, (0, false, nil) when the
// specialisation is not applicable (notably when 2^k ≡ 1 (mod p)), and
// (0, false, err) on unexpected failure.
func bernoulliHalfSpecialisationModPrime(k uint64, p uint64) (uint64, bool, error) {
	// This specialisation does not work if 2^k ≡ 1 (mod p) (Harvey p.6).
	pow2k := powModUint64(2%p, k, p)
	if pow2k == 1 {
		return 0, false, nil
	}

	// Compute the multiplicative order n of 2 mod p, then n' and m' as in eq. (6).
	nOrder, err := multiplicativeOrderModPrime(2%p, p)
	if err != nil {
		return 0, false, err
	}
	if nOrder == 0 {
		return 0, false, nil
	}
	nPrime := nOrder
	if nPrime%2 == 0 {
		nPrime /= 2
	}
	if nPrime == 0 {
		return 0, false, nil
	}
	half := (p - 1) / 2
	if half%nPrime != 0 {
		// Should not happen; indicates an internal order computation error.
		return 0, false, fmt.Errorf("invalid decomposition for p=%d: (p-1)/2 not divisible by n'=%d", p, nPrime)
	}
	mPrime := half / nPrime

	g, err := primitiveRootModPrime(p)
	if err != nil {
		return 0, false, err
	}

	// Outer and inner bases.
	gKm1 := powModUint64(g, k-1, p)      // g^(k-1)
	twoKm1 := powModUint64(2%p, k-1, p)  // 2^(k-1)
	inv2k := powModUint64(pow2k, p-2, p) // 2^(-k)

	// Coefficient: k / (2(2^{-k} - 1))  (eq. 7).
	denCoeff := mulModUint64(2%p, subModUint64(inv2k, 1%p, p), p)
	if denCoeff == 0 {
		return 0, false, nil
	}
	invDenCoeff := powModUint64(denCoeff, p-2, p)
	coeff := mulModUint64(k%p, invDenCoeff, p)

	var sum uint64 = 0
	var outerWeight uint64 = 1 // (g^(k-1))^i
	var gi uint64 = 1          // g^i
	halfP := (p - 1) / 2
	for i := uint64(0); i < mPrime; i++ {
		var inner uint64 = 0
		var powWeight uint64 = 1 // (2^(k-1))^j
		s := gi
		for j := uint64(0); j < nPrime; j++ {
			// f(s) = +1 if 0 < s < p/2, else -1 (Harvey p.7)
			if s <= halfP {
				inner = addModUint64(inner, powWeight, p)
			} else {
				inner = subModUint64(inner, powWeight, p)
			}
			// s <- 2*s mod p (fast path: branchy add/sub avoids overflow)
			if s < p-s {
				s = s + s
			} else {
				s = s + s - p
			}
			// powWeight <- powWeight * 2^(k-1)
			powWeight = mulModUint64(powWeight, twoKm1, p)
		}
		sum = addModUint64(sum, mulModUint64(outerWeight, inner, p), p)

		gi = mulModUint64(gi, g, p)
		outerWeight = mulModUint64(outerWeight, gKm1, p)
	}

	return mulModUint64(coeff, sum, p), true, nil
}

func multiplicativeOrderModPrime(a, p uint64) (uint64, error) {
	if p < 2 || !isPrimeUint64(p) {
		return 0, fmt.Errorf("invalid prime p=%d", p)
	}
	if a%p == 0 {
		return 0, fmt.Errorf("order undefined for a≡0 (mod p)")
	}
	// The order divides p-1.
	order := p - 1
	factors := distinctPrimeFactorsUint64(order)
	for _, q := range factors {
		for order%q == 0 && powModUint64(a%p, order/q, p) == 1 {
			order /= q
		}
	}
	return order, nil
}

func primitiveRootModPrime(p uint64) (uint64, error) {
	if p < 3 || !isPrimeUint64(p) {
		return 0, fmt.Errorf("invalid prime p=%d", p)
	}
	if p == 2 {
		return 1, nil
	}
	phi := p - 1
	factors := distinctPrimeFactorsUint64(phi)
	for g := uint64(2); g < p; g++ {
		ok := true
		for _, q := range factors {
			if powModUint64(g, phi/q, p) == 1 {
				ok = false
				break
			}
		}
		if ok {
			return g, nil
		}
	}
	return 0, fmt.Errorf("failed to find primitive root mod p=%d", p)
}

func distinctPrimeFactorsUint64(n uint64) []uint64 {
	if n < 2 {
		return nil
	}
	factors := make([]uint64, 0, 8)
	if n%2 == 0 {
		factors = append(factors, 2)
		for n%2 == 0 {
			n /= 2
		}
	}
	for f := uint64(3); f*f <= n; f += 2 {
		if n%f != 0 {
			continue
		}
		factors = append(factors, f)
		for n%f == 0 {
			n /= f
		}
	}
	if n > 1 {
		factors = append(factors, n)
	}
	return factors
}

func divisorsUint64(n uint64) []uint64 {
	if n == 0 {
		return []uint64{0}
	}
	// Trial division factorization; n here is the Bernoulli index, not huge in
	// typical CAS usage. For very large indices, this can be swapped out for a
	// faster factor backend.
	factors := make([]struct {
		p uint64
		e int
	}, 0, 16)
	rem := n
	if rem%2 == 0 {
		e := 0
		for rem%2 == 0 {
			rem /= 2
			e++
		}
		factors = append(factors, struct {
			p uint64
			e int
		}{2, e})
	}
	for f := uint64(3); f*f <= rem; f += 2 {
		if rem%f != 0 {
			continue
		}
		e := 0
		for rem%f == 0 {
			rem /= f
			e++
		}
		factors = append(factors, struct {
			p uint64
			e int
		}{f, e})
	}
	if rem > 1 {
		factors = append(factors, struct {
			p uint64
			e int
		}{rem, 1})
	}

	divs := []uint64{1}
	for _, fe := range factors {
		base := fe.p
		exp := fe.e
		cur := make([]uint64, 0, len(divs)*(exp+1))
		pow := uint64(1)
		for i := 0; i <= exp; i++ {
			for _, d := range divs {
				cur = append(cur, d*pow)
			}
			pow *= base
		}
		divs = cur
	}
	return divs
}

func nextPrimeUint64(n uint64) uint64 {
	if n < 2 {
		return 2
	}
	if n == 2 {
		return 3
	}
	// Ensure we start from an odd candidate.
	if n%2 == 0 {
		n++
	} else {
		n += 2
	}
	for !isPrimeUint64(n) {
		n += 2
	}
	return n
}

// isPrimeUint64 is deterministic for uint64 inputs using a fixed-base
// Miller-Rabin test valid for 64-bit integers.
func isPrimeUint64(n uint64) bool {
	if n < 2 {
		return false
	}
	// Small primes.
	small := [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
	for _, p := range small {
		if n == p {
			return true
		}
		if n%p == 0 {
			return n == p
		}
	}
	// Write n-1 = d * 2^s with d odd.
	d := n - 1
	s := 0
	for d%2 == 0 {
		d >>= 1
		s++
	}

	// Deterministic bases for testing 64-bit integers.
	// See: https://miller-rabin.appspot.com/ (well-known 7-base set for uint64).
	bases := [...]uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022}
	for _, a := range bases {
		if a%n == 0 {
			continue
		}
		x := powModUint64(a%n, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		composite := true
		for r := 1; r < s; r++ {
			x = mulModUint64(x, x, n)
			if x == n-1 {
				composite = false
				break
			}
		}
		if composite {
			return false
		}
	}
	return true
}

func powModUint64(a, e, mod uint64) uint64 {
	if mod == 1 {
		return 0
	}
	res := uint64(1) % mod
	base := a % mod
	exp := e
	for exp > 0 {
		if exp&1 == 1 {
			res = mulModUint64(res, base, mod)
		}
		exp >>= 1
		if exp > 0 {
			base = mulModUint64(base, base, mod)
		}
	}
	return res
}

func mulModUint64(a, b, mod uint64) uint64 {
	hi, lo := bits.Mul64(a%mod, b%mod)
	_, rem := bits.Div64(hi, lo, mod)
	return rem
}

func addModUint64(a, b, mod uint64) uint64 {
	// Safe for all uint64 without relying on overflow behaviour.
	if a >= mod {
		a %= mod
	}
	if b >= mod {
		b %= mod
	}
	if a >= mod-b {
		return a - (mod - b)
	}
	return a + b
}

func subModUint64(a, b, mod uint64) uint64 {
	if a >= mod {
		a %= mod
	}
	if b >= mod {
		b %= mod
	}
	if a >= b {
		return a - b
	}
	return a + (mod - b)
}
