package polynomial

import (
	"encoding/binary"
	"math"
	"math/big"
	"math/bits"
	"math/rand"
	"sort"
)

// Self-initialising quadratic sieve (SIQS) with one large prime.
//
// The cheap methods of factorint.go (trial division, Pollard p-1, Pollard rho, Fermat) cost by
// the size of the SMALLEST prime factor, so they cannot split a product of two large primes. The
// quadratic sieve costs by the size of the number itself.
//
// Method. Sources: C. Pomerance, "The quadratic sieve factoring algorithm", EUROCRYPT '84, LNCS
// 209 (1985), 169-182; R. D. Silverman, "The multiple polynomial quadratic sieve", Math. Comp. 48
// (1987), 329-339; S. Contini, "Factoring integers with the self-initializing quadratic sieve",
// M.A. thesis, Univ. of Georgia (1997); R. Crandall, C. Pomerance, "Prime Numbers: A
// Computational Perspective", 2nd ed. (2005), Sec. 6.1. None of them is in the repository; the
// algorithm below is the standard one they describe.
//
//   - Multiplier (Knuth-Schroeppel): sieve kN for a small squarefree k that makes many small
//     primes quadratic residues.
//   - Factor base: 2 and the odd primes p with (kN/p) != -1, each with t_p, t_p^2 = kN (mod p).
//   - Polynomials: a = q_1...q_s, a product of factor-base primes near sqrt(2kN)/M, and
//     b = +-B_1 +- ... +- B_s with B_i = (a/q_i) * (t_{q_i} * (a/q_i)^{-1} mod q_i), so that
//     b^2 = kN (mod a). Then (a*x + b)^2 - kN = a * g(x) with g(x) = a*x^2 + 2*b*x + c,
//     c = (b^2 - kN)/a, and |g| <= about M*sqrt(kN/2) on [-M, M). The 2^(s-1) values of b are
//     visited in Gray-code order, so that moving to the next one changes each sieve root by
//     +-2*B_v/a (mod p), a precomputed number.
//   - Sieve: add log p at the two roots of g mod p; where the sum is close to log|g(x)|, g(x) is
//     factored by trial division. A cofactor below the large-prime bound is a partial relation;
//     two partials with the same large prime combine into a full one.
//   - Linear algebra over GF(2) on the exponent vectors gives X^2 = Y^2 (mod N), and
//     gcd(X - Y, N) is a proper factor for at least half of the dependencies when N is odd and
//     not a prime power.
//
// The result is never taken on trust: quadraticSieveFactor returns d only after checking
// 1 < d < N and d | N, and FactorIntMCA multiplies the final factorization back together. A
// failure (nil) therefore only makes the caller report that it could not split N.

// qsMinBits and qsMaxBits bound the inputs sent to the sieve.
//
// Below qsMinBits Pollard rho always finishes first. qsMaxBits is a CLAUDE.md §7 override, a
// running-time guardrail and not a limit of the mathematics: the sieve's cost grows
// subexponentially with the size of N (on one core about 0.3 s at 50 digits, 2 s at 60, 10 s at
// 65 and 30 s at 70), and FactorIntMCA is also called from inside the integrator, where a
// factorization that runs for hours is worse than one that declines. Above
// the bound FactorIntMCA reports that it failed to split the composite, as it did for every such
// number before the sieve existed. A complete treatment would add the double large prime
// variation and block Lanczos, or the number field sieve, and take a time limit from the caller.
const (
	qsMinBits = 64
	qsMaxBits = 240 // 72 decimal digits, about a minute
)

type qsParams struct {
	fbSize int     // factor-base size, the prime 2 included
	m      int     // the sieve interval is [-m, m)
	lpMult float64 // large-prime bound = lpMult * largest factor-base prime
}

// qsParamTable gives the parameters by bit length of kN, interpolated linearly in between.
var qsParamTable = []struct {
	bits   int
	fbSize int
	m      int
	lpMult float64
}{
	{64, 70, 8192, 20},
	{80, 110, 8192, 25},
	{100, 200, 16384, 30},
	{128, 450, 16384, 40},
	{160, 1100, 32768, 40},
	{183, 2000, 32768, 40},
	{200, 3000, 32768, 50},
	{215, 5000, 65536, 50},
	{233, 9000, 65536, 80},
	{250, 20000, 98304, 100},
	{270, 40000, 131072, 100},
}

func qsChooseParams(bitLen int) qsParams {
	t := qsParamTable
	if bitLen <= t[0].bits {
		return qsParams{t[0].fbSize, t[0].m, t[0].lpMult}
	}
	for i := 1; i < len(t); i++ {
		if bitLen <= t[i].bits {
			f := float64(bitLen-t[i-1].bits) / float64(t[i].bits-t[i-1].bits)
			return qsParams{
				fbSize: t[i-1].fbSize + int(f*float64(t[i].fbSize-t[i-1].fbSize)),
				m:      t[i].m,
				lpMult: t[i-1].lpMult + f*(t[i].lpMult-t[i-1].lpMult),
			}
		}
	}
	last := t[len(t)-1]
	return qsParams{last.fbSize, last.m, last.lpMult}
}

// bigModWord returns x mod p for x >= 0, without allocating.
func bigModWord(x *big.Int, p uint32) uint32 {
	var r uint64
	words := x.Bits()
	if bits.UintSize == 64 {
		for i := len(words) - 1; i >= 0; i-- {
			_, r = bits.Div64(r, uint64(words[i]), uint64(p))
		}
		return uint32(r)
	}
	for i := len(words) - 1; i >= 0; i-- {
		r = (r<<32 | uint64(words[i])) % uint64(p)
	}
	return uint32(r)
}

// modInverseWord returns a^{-1} mod p for a prime p and a not divisible by p.
func modInverseWord(a, p uint32) uint32 {
	r0, r1 := int64(p), int64(a%p)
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

// sqrtModPrimeWord returns t with t^2 = a (mod p) for an odd prime p, by Tonelli-Shanks; ok is
// false when a is a non-residue. a = 0 gives t = 0.
func sqrtModPrimeWord(a, p uint32) (uint32, bool) {
	a %= p
	if a == 0 {
		return 0, true
	}
	P, A := uint64(p), uint64(a)
	if powModUint64(A, (P-1)/2, P) != 1 {
		return 0, false
	}
	if p%4 == 3 {
		return uint32(powModUint64(A, (P+1)/4, P)), true
	}
	q, s := P-1, 0
	for q%2 == 0 {
		q /= 2
		s++
	}
	z := uint64(2)
	for powModUint64(z, (P-1)/2, P) != P-1 {
		z++
	}
	m := s
	c := powModUint64(z, q, P)
	t := powModUint64(A, q, P)
	r := powModUint64(A, (q+1)/2, P)
	for t != 1 {
		i, t2 := 0, t
		for t2 != 1 {
			t2 = t2 * t2 % P
			i++
			if i == m {
				return 0, false
			}
		}
		b := c
		for j := 0; j < m-i-1; j++ {
			b = b * b % P
		}
		m = i
		c = b * b % P
		t = t * c % P
		r = r * b % P
	}
	return uint32(r), true
}

// bigPerfectPower returns (r, k) with n = r^k and k >= 2 as large as possible, or (nil, 0).
func bigPerfectPower(n *big.Int) (*big.Int, int) {
	if n.Sign() <= 0 || n.BitLen() < 3 {
		return nil, 0
	}
	for k := n.BitLen(); k >= 2; k-- {
		if r, ok := constantIntegerRoot(n, k); ok && r.Cmp(big.NewInt(1)) > 0 {
			return r, k
		}
	}
	return nil, 0
}

// qsMultiplier picks the Knuth-Schroeppel multiplier of n.
func qsMultiplier(n *big.Int) uint32 {
	candidates := []uint32{1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30,
		31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47, 51, 53, 55, 57, 58, 59, 61, 62, 65, 66, 67,
		69, 70, 71, 73}
	primes := smallPrimesUpTo(2000)
	n8 := bigModWord(n, 8)
	best, bestScore := uint32(1), math.Inf(-1)
	for _, k := range candidates {
		score := -0.5 * math.Log(float64(k))
		switch (n8 * (k % 8)) % 8 {
		case 1:
			score += 2 * math.Ln2
		case 5:
			score += math.Ln2
		case 3, 7:
			score += 0.5 * math.Ln2
		}
		for _, pi := range primes[1:] {
			p := uint32(pi)
			r := uint32(uint64(bigModWord(n, p)) * uint64(k%p) % uint64(p))
			lp := math.Log(float64(p))
			if r == 0 {
				score += lp / float64(p)
			} else if powModUint64(uint64(r), uint64(p-1)/2, uint64(p)) == 1 {
				score += 2 * lp / float64(p-1)
			}
		}
		if score > bestScore {
			best, bestScore = k, score
		}
	}
	return best
}

// qsRelation is X^2 = (-1)^e0 * prod p_j^e_j * lp^2 (mod N): cols lists the columns (0 for the
// sign, j+1 for the j-th factor-base prime) with multiplicity, and lp is nil or the large prime
// shared by the two partial relations that were multiplied together.
type qsRelation struct {
	x    *big.Int
	cols []int32
	lp   *big.Int
}

type qsState struct {
	n, kn  *big.Int
	par    qsParams
	fbP    []uint32 // fbP[0] = 2
	fbT    []uint32 // sqrt(kN) mod p
	fbLog  []uint8
	lpMax  uint64
	rng    *rand.Rand
	usedA  map[string]bool
	sieve  []uint8
	thresh uint8
	// first factor-base index that is sieved
	sieveFrom int

	// the current polynomial
	a, b, c *big.Int
	aIdx    []int
	bTerms  []*big.Int
	bSign   []int
	bainv2  [][]uint32
	r1, r2  []int32 // roots in sieve coordinates (x + m) mod p; -1 when p | a

	relations []*qsRelation
	partials  map[uint64]*qsRelation
	// counters, for tuning and tests
	polys, candidates int
}

// quadraticSieveFactor returns a proper factor of n, or nil. n must be odd, composite and not a
// perfect power. It should have no small prime factor (FactorIntMCA removes those below 20000
// first), though a wrong assumption can only make the sieve fail, never return a non-factor.
func quadraticSieveFactor(n *big.Int) *big.Int {
	if n == nil || n.Sign() <= 0 || n.Bit(0) == 0 || n.BitLen() < qsMinBits || n.BitLen() > qsMaxBits {
		return nil
	}
	d, _ := quadraticSieveRun(n)
	return d
}

func quadraticSieveRun(n *big.Int) (*big.Int, *qsState) {
	k := qsMultiplier(n)
	st := &qsState{n: n, kn: new(big.Int).Mul(n, big.NewInt(int64(k)))}
	st.par = qsChooseParams(st.kn.BitLen())
	// Deterministic: the same input always takes the same path.
	st.rng = rand.New(rand.NewSource(int64(bigModWord(n, 2147483647)) + 1))
	st.usedA = map[string]bool{}
	st.partials = map[uint64]*qsRelation{}
	st.buildFactorBase()

	target := len(st.fbP) + 1 + 48 // columns + surplus dependencies
	for round := 0; round < 4; round++ {
		for len(st.relations) < target {
			if !st.nextA() {
				return nil, st
			}
			st.sievePolynomial()
			for i := 1; i < 1<<(len(st.aIdx)-1) && len(st.relations) < target; i++ {
				st.nextB(i)
				st.sievePolynomial()
			}
		}
		if d := st.solve(); d != nil {
			return d, st
		}
		// Every dependency gave a trivial gcd (probability about 2^-48 for a valid input):
		// collect more relations and try again.
		target += 64
	}
	return nil, st
}

func (st *qsState) buildFactorBase() {
	bound := int64(4 * st.par.fbSize * (bits.Len(uint(st.par.fbSize)) + 2))
	for {
		st.fbP, st.fbT = []uint32{2}, []uint32{1}
		for _, pi := range smallPrimesUpTo(bound)[1:] {
			p := uint32(pi)
			if t, ok := sqrtModPrimeWord(bigModWord(st.kn, p), p); ok {
				st.fbP = append(st.fbP, p)
				st.fbT = append(st.fbT, t)
				if len(st.fbP) == st.par.fbSize {
					break
				}
			}
		}
		if len(st.fbP) == st.par.fbSize {
			break
		}
		bound *= 2
	}
	nfb := len(st.fbP)
	maxP := float64(st.fbP[nfb-1])
	lp := st.par.lpMult * maxP
	if lp > maxP*maxP {
		lp = maxP * maxP // a cofactor below maxP^2 with no factor-base divisor is prime
	}
	st.lpMax = uint64(lp)

	// log2 |g| is about log2(m) + (bits(kN) - 1)/2 at the ends and the centre of the interval.
	// Candidates are the positions where the sieved logs reach that minus the large prime and a
	// slack for what is not sieved (2, the smallest primes, prime powers, the primes of a).
	gBits := math.Log2(float64(st.par.m)) + float64(st.kn.BitLen()-1)/2
	want := gBits - math.Log2(float64(st.lpMax)) - qsSlackBits
	scale := 1.0
	if want > 100 {
		scale = 100 / want
	}
	if want < 8 {
		want = 8
	}
	st.thresh = uint8(want * scale)
	st.fbLog = make([]uint8, nfb)
	for j, p := range st.fbP {
		l := math.Round(math.Log2(float64(p)) * scale)
		if l < 1 {
			l = 1
		}
		st.fbLog[j] = uint8(l)
	}
	// Small primes hit many positions and say little; they are left to the slack.
	st.sieveFrom = 1
	for st.sieveFrom < nfb-1 && st.fbP[st.sieveFrom] < qsSmallPrimeBound {
		st.sieveFrom++
	}
	st.sieve = make([]uint8, 2*st.par.m)
	st.r1 = make([]int32, nfb)
	st.r2 = make([]int32, nfb)
}

// Tuning constants: only the running time depends on them.
const (
	qsSlackBits       = 12.0
	qsSmallPrimeBound = 30
)

// nextA chooses a new leading coefficient a = q_1...q_s near sqrt(2kN)/m and sets up the first
// polynomial with it. It returns false when no new a can be found.
func (st *qsState) nextA() bool {
	nfb := len(st.fbP)
	// log2 of the ideal a.
	ideal := new(big.Int).Lsh(st.kn, 1)
	ideal.Sqrt(ideal)
	ideal.Quo(ideal, big.NewInt(int64(st.par.m)))
	idealF, _ := new(big.Float).SetInt(ideal).Float64()
	lt := math.Log2(idealF)

	// The primes of a should be neither tiny (g has only one root modulo each, so the sieve
	// loses them) nor near the top of the factor base.
	qCap := math.Min(4000, float64(st.fbP[nfb*3/4]))
	s := 2
	for lt/float64(s) > math.Log2(qCap) {
		s++
	}
	qIdeal := math.Pow(2, lt/float64(s))
	mid := sort.Search(nfb, func(i int) bool { return float64(st.fbP[i]) >= qIdeal })
	w := nfb / 8
	if w < s+4 {
		w = s + 4
	}
	lo, hi := mid-w, mid+w
	if lo < 2 {
		lo = 2
	}
	if hi > nfb-1 {
		hi = nfb - 1
	}
	usable := func(j int) bool { return j >= 2 && j < nfb && st.fbT[j] != 0 }
	pool := 0
	for j := lo; j <= hi; j++ {
		if usable(j) {
			pool++
		}
	}
	if pool < s+1 {
		return false
	}

	var best []int
	bestErr := math.Inf(1)
	for attempt := 0; attempt < 400; attempt++ {
		chosen := make([]int, 0, s)
		logProd := 0.0
		for len(chosen) < s-1 {
			j := lo + st.rng.Intn(hi-lo+1)
			if !usable(j) || containsInt(chosen, j) {
				continue
			}
			chosen = append(chosen, j)
			logProd += math.Log2(float64(st.fbP[j]))
		}
		// The last prime is the one that brings the product closest to the ideal.
		wantLast := math.Pow(2, lt-logProd)
		j := sort.Search(nfb, func(i int) bool { return float64(st.fbP[i]) >= wantLast })
		lastOK := false
		for d := 0; d < nfb && !lastOK; d++ {
			for _, cand := range []int{j + d, j - d} {
				if usable(cand) && !containsInt(chosen, cand) {
					j, lastOK = cand, true
					break
				}
			}
		}
		if !lastOK {
			continue
		}
		logA := logProd + math.Log2(float64(st.fbP[j]))
		chosen = append(chosen, j)
		sort.Ints(chosen)
		if st.usedA[intsKey(chosen)] {
			continue
		}
		if errBits := math.Abs(logA - lt); errBits < bestErr {
			best, bestErr = chosen, errBits
		}
		if bestErr < 0.2 && attempt >= 20 {
			break
		}
	}
	if best == nil || bestErr > 3 {
		return false
	}
	st.usedA[intsKey(best)] = true
	st.aIdx = best

	st.a = big.NewInt(1)
	for _, j := range best {
		st.a.Mul(st.a, big.NewInt(int64(st.fbP[j])))
	}
	st.bTerms = st.bTerms[:0]
	st.bSign = st.bSign[:0]
	st.b = new(big.Int)
	for _, j := range best {
		q := st.fbP[j]
		aq := new(big.Int).Quo(st.a, big.NewInt(int64(q)))
		gamma := uint64(st.fbT[j]) * uint64(modInverseWord(bigModWord(aq, q), q)) % uint64(q)
		if gamma > uint64(q)/2 {
			gamma = uint64(q) - gamma
		}
		term := aq.Mul(aq, new(big.Int).SetUint64(gamma))
		st.bTerms = append(st.bTerms, term)
		st.bSign = append(st.bSign, 1)
		st.b.Add(st.b, term)
	}
	st.setC()

	for len(st.bainv2) < len(best) {
		st.bainv2 = append(st.bainv2, make([]uint32, nfb))
	}
	m := uint64(st.par.m)
	for j := 1; j < nfb; j++ {
		p := st.fbP[j]
		amod := bigModWord(st.a, p)
		if amod == 0 {
			st.r1[j], st.r2[j] = -1, -1
			continue
		}
		ai := uint64(modInverseWord(amod, p))
		P := uint64(p)
		for i, term := range st.bTerms {
			st.bainv2[i][j] = uint32(2 * uint64(bigModWord(term, p)) % P * ai % P)
		}
		bmod := uint64(bigModWord(st.b, p))
		t := uint64(st.fbT[j])
		// x = a^{-1} * (+-t - b) (mod p), shifted by m.
		st.r1[j] = int32((ai*((t+P-bmod)%P) + m) % P)
		st.r2[j] = int32((ai*((2*P-t-bmod)%P) + m) % P)
	}
	return true
}

func (st *qsState) setC() {
	c := new(big.Int).Mul(st.b, st.b)
	c.Sub(c, st.kn)
	st.c = c.Quo(c, st.a) // exact: b^2 = kN (mod a)
}

// nextB moves to the i-th polynomial of the current a (i >= 1) in Gray-code order.
func (st *qsState) nextB(i int) {
	v := bits.TrailingZeros(uint(i))
	twice := new(big.Int).Lsh(st.bTerms[v], 1)
	delta := st.bainv2[v]
	up := st.bSign[v] > 0 // b decreases by 2*B_v, so each root increases by 2*B_v/a
	if up {
		st.b.Sub(st.b, twice)
		st.bSign[v] = -1
	} else {
		st.b.Add(st.b, twice)
		st.bSign[v] = 1
	}
	st.setC()
	for j := 1; j < len(st.fbP); j++ {
		if st.r1[j] < 0 {
			continue
		}
		p, d := int32(st.fbP[j]), int32(delta[j])
		if !up {
			d = p - d
		}
		r := st.r1[j] + d
		if r >= p {
			r -= p
		}
		st.r1[j] = r
		r = st.r2[j] + d
		if r >= p {
			r -= p
		}
		st.r2[j] = r
	}
}

// sievePolynomial sieves g over [-m, m) and turns the smooth values into relations.
func (st *qsState) sievePolynomial() {
	st.polys++
	sv := st.sieve
	length := int32(len(sv))
	// Start so that a position reaching the threshold has its top bit set.
	fill := uint8(128) - st.thresh
	for i := range sv {
		sv[i] = fill
	}
	for j := st.sieveFrom; j < len(st.fbP); j++ {
		r1 := st.r1[j]
		if r1 < 0 {
			continue
		}
		p, lg := int32(st.fbP[j]), st.fbLog[j]
		for i := r1; i < length; i += p {
			sv[i] += lg
		}
		if r2 := st.r2[j]; r2 != r1 {
			for i := r2; i < length; i += p {
				sv[i] += lg
			}
		}
	}
	const top = 0x8080808080808080
	for off := 0; off+8 <= len(sv); off += 8 {
		if binary.LittleEndian.Uint64(sv[off:])&top == 0 {
			continue
		}
		for i := off; i < off+8; i++ {
			if sv[i]&0x80 != 0 {
				st.tryCandidate(i)
			}
		}
	}
}

// tryCandidate factors g(x) at sieve position pos over the factor base.
func (st *qsState) tryCandidate(pos int) {
	st.candidates++
	x := big.NewInt(int64(pos - st.par.m))
	// g = (a*x + 2*b)*x + c
	g := new(big.Int).Mul(st.a, x)
	g.Add(g, st.b)
	bigX := new(big.Int).Set(g) // a*x + b
	g.Add(g, st.b)
	g.Mul(g, x)
	g.Add(g, st.c)
	if g.Sign() == 0 {
		return
	}
	cols := make([]int32, 0, 32)
	if g.Sign() < 0 {
		cols = append(cols, 0)
		g.Neg(g)
	}
	if tz := g.TrailingZeroBits(); tz > 0 {
		g.Rsh(g, tz)
		for i := uint(0); i < tz; i++ {
			cols = append(cols, 1)
		}
	}
	rem, pBig := new(big.Int), new(big.Int)
	var small uint64 // g once it fits a word
	isSmall := false
	for j := 1; j < len(st.fbP); j++ {
		p := st.fbP[j]
		if r1 := st.r1[j]; r1 >= 0 {
			// p does not divide a, so p | g(x) exactly at the two roots.
			pm := int32(uint32(pos) % p)
			if pm != r1 && pm != st.r2[j] {
				continue
			}
		}
		for {
			if !isSmall && g.IsUint64() {
				small, isSmall = g.Uint64(), true
			}
			if isSmall {
				if small%uint64(p) != 0 {
					break
				}
				small /= uint64(p)
			} else {
				pBig.SetUint64(uint64(p))
				q, r := new(big.Int).QuoRem(g, pBig, rem)
				if r.Sign() != 0 {
					break
				}
				g = q
			}
			cols = append(cols, int32(j+1))
		}
	}
	if !isSmall {
		if !g.IsUint64() {
			return
		}
		small = g.Uint64()
	}
	if small != 1 && small >= st.lpMax {
		return
	}
	// (a*x + b)^2 = a * g(x) (mod kN): the primes of a enter once more.
	for _, j := range st.aIdx {
		cols = append(cols, int32(j+1))
	}
	bigX.Mod(bigX, st.n)
	rel := &qsRelation{x: bigX, cols: cols}
	if small == 1 {
		st.relations = append(st.relations, rel)
		return
	}
	other, seen := st.partials[small]
	if !seen {
		st.partials[small] = rel
		return
	}
	if other.x.Cmp(rel.x) == 0 {
		return
	}
	combined := &qsRelation{
		x:    new(big.Int).Mul(other.x, rel.x),
		cols: append(append(make([]int32, 0, len(cols)+len(other.cols)), other.cols...), cols...),
		lp:   new(big.Int).SetUint64(small),
	}
	combined.x.Mod(combined.x, st.n)
	st.relations = append(st.relations, combined)
}

// solve finds the dependencies among the exponent vectors modulo 2 and returns the first proper
// factor they give, or nil.
func (st *qsState) solve() *big.Int {
	rows, ncols := len(st.relations), len(st.fbP)+1
	w, h := (ncols+63)/64, (rows+63)/64
	mat := make([][]uint64, rows)
	for i, rel := range st.relations {
		row := make([]uint64, w+h)
		for _, c := range rel.cols {
			row[c/64] ^= 1 << (uint(c) % 64)
		}
		row[w+i/64] |= 1 << (uint(i) % 64) // which relations were added into this row
		mat[i] = row
	}
	pivot := make([]bool, rows)
	for c := 0; c < ncols; c++ {
		word, bit := c/64, uint64(1)<<(uint(c)%64)
		pr := -1
		for i := 0; i < rows; i++ {
			if !pivot[i] && mat[i][word]&bit != 0 {
				pr = i
				break
			}
		}
		if pr < 0 {
			continue
		}
		pivot[pr] = true
		prow := mat[pr]
		for i := 0; i < rows; i++ {
			if i == pr || mat[i][word]&bit == 0 {
				continue
			}
			row := mat[i]
			for k := word; k < len(row); k++ {
				row[k] ^= prow[k]
			}
		}
	}

	exps := make([]int, ncols)
	x, y, g, pBig := new(big.Int), new(big.Int), new(big.Int), new(big.Int)
	for i := 0; i < rows; i++ {
		if pivot[i] {
			continue
		}
		for c := range exps {
			exps[c] = 0
		}
		x.SetInt64(1)
		y.SetInt64(1)
		for r := 0; r < rows; r++ {
			if mat[i][w+r/64]&(1<<(uint(r)%64)) == 0 {
				continue
			}
			rel := st.relations[r]
			x.Mul(x, rel.x)
			x.Mod(x, st.n)
			if rel.lp != nil {
				y.Mul(y, rel.lp)
				y.Mod(y, st.n)
			}
			for _, c := range rel.cols {
				exps[c]++
			}
		}
		square := exps[0]%2 == 0
		for c := 1; c < ncols && square; c++ {
			if exps[c]%2 != 0 {
				square = false
			} else if exps[c] > 0 {
				pBig.SetUint64(uint64(st.fbP[c-1]))
				pBig.Exp(pBig, big.NewInt(int64(exps[c]/2)), st.n)
				y.Mul(y, pBig)
				y.Mod(y, st.n)
			}
		}
		if !square {
			continue // cannot happen; a guard against a wrong elimination
		}
		g.Sub(x, y)
		g.GCD(nil, nil, g.Abs(g), st.n)
		if g.Cmp(big.NewInt(1)) > 0 && g.Cmp(st.n) < 0 && new(big.Int).Mod(st.n, g).Sign() == 0 {
			return new(big.Int).Set(g)
		}
	}
	return nil
}

func containsInt(xs []int, v int) bool {
	for _, x := range xs {
		if x == v {
			return true
		}
	}
	return false
}

func intsKey(xs []int) string {
	buf := make([]byte, 0, 4*len(xs))
	for _, x := range xs {
		buf = binary.LittleEndian.AppendUint32(buf, uint32(x))
	}
	return string(buf)
}
