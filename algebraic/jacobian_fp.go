// algebraic/jacobian_fp.go
//
// The J(F_p) reduction kernel (plan: the z8bf-completing certificate build). The goal is a
// SOUND non-elementarity certificate via Trager Ch.6 §6.2 Thm 6.4/Cor 6.5 good reduction: the
// prime-to-p part of a torsion order divides #J(F_p) at every good prime p,
// so two primes of different characteristic pin (and, combined, recover a proven multiple
// of) the exact order, each candidate tested directly by l·[D] = 0 over the residue field.
// That argument needs the EXACT group order #J(F_p) — not a Weil UPPER bound (√p+1)^{2g},
// which is mathematically meaningless to combine by GCD across primes as if the bounds were
// exact orders (the removed `weilBoundEstimate` did exactly this, and returned 1 for
// y^2 = x^5-x, a genus-2 curve with rational (Z/2)^3 torsion — see Ferratica-bgvg).
//
// This file provides the exact order #J(F_p):
//   - genus1JacobianOrderModP: for a genus-1 superelliptic curve y^D = M(x), by direct point
//     counting. For a smooth projective geometrically-connected genus-1 curve C/F_p with a
//     rational point, Pic^0(C) ≅ C, so #J(F_p) = #C(F_p) — a fact special to genus 1 (for
//     higher genus #Pic^0 = #Jac ≠ #C). The count is (# affine F_p-points) + (# F_p-rational
//     places at infinity).
//   - hyperellipticJacobianOrderModP: for a genus-g hyperelliptic curve y^2 = f(x) of any
//     genus g >= 1, via the L-polynomial reconstructed from point counts #C(F_{p^k}) for
//     k = 1..g (Stichtenoth, Algebraic Function Fields and Codes, Thm 5.1.15/Cor
//     5.1.16-5.1.17: h = #Pic^0 = L(1)). This supersedes genus1JacobianOrderModP for the
//     D=2 case and is the only exact-order function used by the ClassGroupBound torsion
//     machinery in class_group_bounds.go now that weilBoundEstimate/gcd-of-upper-limits has
//     been removed entirely.
//
// Scope of genus1JacobianOrderModP: gcd(D, deg M) = 1, i.e. the place x = ∞ is totally
// ramified and contributes exactly ONE rational point at infinity. This covers every genus-1
// curve in the R1 corpus (y^3 = x^2+1 and y^3 = (x^2+1)^2 both have gcd(3, deg M) = 1). The
// gcd(D, deg M) > 1 infinity structure (several places, residue-degree/F_p-rationality
// depending on the leading coefficient) is a typed not-supported until a curve needs it —
// returning a wrong count would poison the certificate, so we decline instead.
package algebraic

import (
	"fmt"
	"math/big"
	"sync"

	"ferratica/polynomial"
)

// genus1JacobianOrderModP returns #J(F_p) = #C(F_p) for the genus-1 curve y^D = M(x) at a
// prime p of good reduction, by exact point counting. ok=false means unsupported in this
// stage (gcd(D, deg M) != 1, leading coefficient vanishing mod p / degree drop, a
// coefficient denominator divisible by p, p too small, or D <= 1) — never a wrong count.
func genus1JacobianOrderModP(radicand *polynomial.PolyMV, xVar string, D int, p int64) (int64, bool) {
	if radicand == nil || D <= 1 || p < 2 {
		return 0, false
	}
	coeffs, m, ok := integerCoeffsModP(radicand, xVar, p)
	if !ok {
		return 0, false
	}
	if m < 1 {
		return 0, false // degree dropped mod p (or constant): bad/degenerate reduction
	}
	if gcdInt(D, m) != 1 {
		return 0, false // multi-place infinity structure not supported in this stage
	}

	affine := int64(0)
	for x0 := int64(0); x0 < p; x0++ {
		c := evalCoeffsModP(coeffs, x0, p)
		affine += countDthRootsModP(c, int64(D), p)
	}
	// Single totally-ramified rational place at infinity (gcd(D, deg M) = 1).
	return affine + 1, true
}

// integerCoeffsModP reduces a univariate (in xVar) polynomial with rational-constant
// coefficients to a coefficient slice mod p (index = exponent), returning the degree. ok is
// false if any coefficient denominator is divisible by p (so the reduction is ill-defined),
// or the polynomial is not univariate-constant-coefficient in xVar.
func integerCoeffsModP(radicand *polynomial.PolyMV, xVar string, p int64) (coeffs []int64, deg int, ok bool) {
	if radicand == nil {
		return nil, 0, false
	}
	pBig := big.NewInt(p)
	terms := map[int]*big.Rat{}
	maxExp := 0

	add := func(exp int, c *big.Rat) {
		if c == nil || c.Sign() == 0 {
			return
		}
		if exp > maxExp {
			maxExp = exp
		}
		if cur, found := terms[exp]; found {
			terms[exp] = new(big.Rat).Add(cur, c)
		} else {
			terms[exp] = new(big.Rat).Set(c)
		}
	}

	// Constant polynomial.
	if radicand.Var == "" {
		if radicand.Const == nil {
			return nil, 0, false
		}
		add(0, radicand.Const)
	} else if radicand.Var == xVar {
		for t := radicand.Head; t != nil; t = t.Next {
			if t.Coeff == nil {
				continue
			}
			// The coefficient must be a bare rational constant.
			if t.Coeff.Var != "" || t.Coeff.Const == nil {
				if t.Coeff.Var != "" {
					return nil, 0, false
				}
			}
			if t.Coeff.Const == nil {
				return nil, 0, false
			}
			add(t.Exp, t.Coeff.Const)
		}
		if radicand.Const != nil {
			add(0, radicand.Const)
		}
	} else {
		return nil, 0, false
	}

	coeffs = make([]int64, maxExp+1)
	for exp, c := range terms {
		num := new(big.Int).Set(c.Num())
		den := new(big.Int).Set(c.Denom())
		denMod := new(big.Int).Mod(den, pBig)
		if denMod.Sign() == 0 {
			return nil, 0, false // denominator divisible by p: ill-defined reduction
		}
		inv := new(big.Int).ModInverse(denMod, pBig)
		if inv == nil {
			return nil, 0, false
		}
		v := new(big.Int).Mod(num, pBig)
		v.Mul(v, inv)
		v.Mod(v, pBig)
		coeffs[exp] = v.Int64()
	}

	// Effective degree mod p (leading coefficient may have vanished).
	deg = -1
	for i := len(coeffs) - 1; i >= 0; i-- {
		if coeffs[i] != 0 {
			deg = i
			break
		}
	}
	if deg < 0 {
		return coeffs, 0, true // zero polynomial mod p
	}
	// A degree drop relative to the Q-degree signals bad reduction; require the top
	// coefficient (Q-degree maxExp) to survive so the infinity structure is unchanged.
	if deg != maxExp {
		return nil, 0, false
	}
	return coeffs, deg, true
}

// evalCoeffsModP evaluates Σ coeffs[i] x0^i mod p (Horner).
func evalCoeffsModP(coeffs []int64, x0, p int64) int64 {
	acc := int64(0)
	for i := len(coeffs) - 1; i >= 0; i-- {
		acc = (acc*x0 + coeffs[i]) % p
	}
	if acc < 0 {
		acc += p
	}
	return acc
}

// countDthRootsModP returns #{ y in F_p : y^D = c }.
func countDthRootsModP(c, D, p int64) int64 {
	count := int64(0)
	for y := int64(0); y < p; y++ {
		if powModInt(y, D, p) == (c%p+p)%p {
			count++
		}
	}
	return count
}

// powModInt computes base^exp mod p for exp >= 0.
func powModInt(base, exp, p int64) int64 {
	if p == 1 {
		return 0
	}
	result := int64(1)
	base %= p
	if base < 0 {
		base += p
	}
	for exp > 0 {
		if exp&1 == 1 {
			result = (result * base) % p
		}
		exp >>= 1
		base = (base * base) % p
	}
	return result
}

// ---------------------------------------------------------------------------------------
// Exact #J(F_p) for a genus-g hyperelliptic curve, by L-polynomial reconstruction.
//
// Source: Trager, Integration of Algebraic Functions, Ch.6 §6.2 Thm 6.4/Cor 6.5 (good
// reduction preserves the prime-to-p part of torsion; two good primes of different
// characteristic recover the full order) combined with Stichtenoth, Algebraic Function
// Fields and Codes, Thm 5.1.15/Cor 5.1.16-5.1.17 (h = #Pic^0(C/F_q) = L(1), the L-polynomial
// evaluated at 1).
// ---------------------------------------------------------------------------------------

// hyperellipticJacobianOrderModP returns the EXACT #J(F_p) = #Pic^0(C)(F_p) for the smooth
// hyperelliptic curve y^2 = f(x) of genus `genus` (radicand degree d in {2g+1, 2g+2}) at an
// odd prime p of good reduction, by reconstructing the L-polynomial from point counts.
//
// Method: for k = 1..genus, count N_k = #C(F_{p^k}) directly (affine points via the Legendre
// symbol in F_{p^k}, plus the rational points at infinity), form the power sums
// s_k = p^k + 1 - N_k of the Frobenius eigenvalues, recover the elementary symmetric
// functions e_i via Newton's identities, set a_i = (-1)^i e_i for i = 0..g and extend by the
// functional equation a_{2g-i} = p^{g-i} a_i for i = 0..g-1, then h = #Pic^0 = L(1) =
// sum_{i=0}^{2g} a_i.
//
// ok=false (NEVER a wrong count -- CLAUDE.md §4/§5) when: p is even or < 3; the radicand
// does not reduce mod p to a genuine degree-(2g+1 or 2g+2) polynomial (bad coefficient
// denominator, or the leading coefficient/degree drops mod p -- both already rejected by
// integerCoeffsModP, reused here); f mod p is not squarefree, i.e. gcd(f, f') != 1 in
// F_p[x] (bad/wildly-ramified reduction); a Newton's-identity division comes out inexact
// (a correctness guard -- for a genuine curve this is always exact, so an inexact result
// means something upstream is wrong and we must decline, never round); the reconstructed h
// fails the Hasse-Weil interval check (a second, independent correctness guard); or the
// performance guardrail below fires.
//
// PERFORMANCE GUARDRAIL (CLAUDE.md §7 explicit override, Ferratica-bgvg): if
// p^genus > 1<<22 this declines rather than enumerating F_{p^genus} point-by-point. What is
// INCOMPLETE: the point count is done by brute-force enumeration of every element of
// F_{p^k} for k up to genus, which is O(p^genus) field operations -- about a second at the
// bound with the int64 enumeration (hyperellipticAffineCountFpk), intractable beyond. What the
// CORRECT version would do: count points without enumerating the field, e.g. via a
// Kedlaya-style p-adic cohomology computation of the zeta function, which is polynomial in
// log(p) and g instead of exponential in g. This guardrail only ever DECLINES (ok=false); it never
// returns an approximate or truncated count.
func hyperellipticJacobianOrderModP(radicand *polynomial.PolyMV, xVar string, genus int, p int64) (*big.Int, bool) {
	if radicand == nil || genus < 1 || p < 3 || p%2 == 0 {
		return nil, false
	}
	key := fmt.Sprintf("%s|%s|%d|%d", radicand.String(), xVar, genus, p)
	hyperellipticClassNumberCache.mu.Lock()
	if e, hit := hyperellipticClassNumberCache.m[key]; hit {
		hyperellipticClassNumberCache.mu.Unlock()
		if !e.ok {
			return nil, false
		}
		return new(big.Int).Set(e.h), true
	}
	hyperellipticClassNumberCache.mu.Unlock()
	h, ok := hyperellipticJacobianOrderModPUncached(radicand, xVar, genus, p)
	hyperellipticClassNumberCache.mu.Lock()
	if len(hyperellipticClassNumberCache.m) >= hyperellipticClassNumberCacheMax {
		hyperellipticClassNumberCache.m = map[string]hyperellipticClassNumberEntry{}
	}
	e := hyperellipticClassNumberEntry{ok: ok}
	if ok {
		e.h = new(big.Int).Set(h)
	}
	hyperellipticClassNumberCache.m[key] = e
	hyperellipticClassNumberCache.mu.Unlock()
	return h, ok
}

// hyperellipticClassNumberCache memoizes hyperellipticJacobianOrderModP, a deterministic function
// of (radicand, xVar, genus, p). The torsion log part's order bound and the finite-place orbit
// certificate reduce the same curve at the same primes, often more than once per integrand (the
// core re-runs on the same remainder). Bounded: the map is cleared when it reaches
// hyperellipticClassNumberCacheMax entries.
var hyperellipticClassNumberCache = struct {
	mu sync.Mutex
	m  map[string]hyperellipticClassNumberEntry
}{m: map[string]hyperellipticClassNumberEntry{}}

const maxJacobianPointFieldSize = 1 << 22
const hyperellipticClassNumberCacheMax = 4096

type hyperellipticClassNumberEntry struct {
	h  *big.Int
	ok bool
}

// irreducibleModPForPointCount returns a monic irreducible polynomial of degree k over F_p, the
// modulus of F_{p^k} for the point count. For k <= 3 a polynomial is irreducible iff it has no
// root in F_p, so an int64 search over x^k + a·x + b (b = 1, 2, ..., then a) finds one directly.
// One exists for every odd p: x^2 − n for a non-residue n, and for k = 3 a Tschirnhaus shift
// removes the x^2 term of any irreducible cubic when p ≠ 3, while x^3 + 2x + 1 has no root mod 3.
// For k >= 4 use the exhaustive irreducibility search with nonzero constant term.
func irreducibleModPForPointCount(p int64, k int) (*polynomial.PolyModP, bool) {
	pBig := big.NewInt(p)
	toPoly := func(c []int64) *polynomial.PolyModP {
		bc := make([]*big.Int, len(c))
		for i, v := range c {
			bc[i] = big.NewInt(v)
		}
		return polynomial.NewPolyModP(bc, pBig)
	}
	switch k {
	case 1:
		return toPoly([]int64{0, 1}), true
	case 2, 3:
		for b := int64(1); b < p; b++ {
			for a := int64(0); a < p; a++ {
				c := make([]int64, k+1)
				c[0], c[1], c[k] = b, a, 1
				hasRoot := false
				for x := int64(0); x < p && !hasRoot; x++ {
					hasRoot = evalCoeffsModP(c, x, p) == 0
				}
				if !hasRoot {
					return toPoly(c), true
				}
			}
		}
		return nil, false
	}
	mPoly, err := polynomial.GenerateIrreducibleModP(pBig, k)
	if err != nil || mPoly == nil {
		return nil, false
	}
	return mPoly, true
}

// hyperellipticJacobianOrderModPUncached is hyperellipticJacobianOrderModP without the cache.
func hyperellipticJacobianOrderModPUncached(radicand *polynomial.PolyMV, xVar string, genus int, p int64) (*big.Int, bool) {
	if radicand == nil || genus < 1 || p < 3 || p%2 == 0 {
		return nil, false
	}

	coeffs, d, ok := integerCoeffsModP(radicand, xVar, p)
	if !ok || (d != 2*genus+1 && d != 2*genus+2) {
		return nil, false
	}

	if !isSquarefreeModP(coeffs, p) {
		return nil, false // bad reduction: f mod p has a repeated root
	}

	pBig := big.NewInt(p)
	pg := new(big.Int).Exp(pBig, big.NewInt(int64(genus)), nil)
	if pg.Cmp(big.NewInt(maxJacobianPointFieldSize)) > 0 {
		return nil, false // performance guardrail, see doc comment above
	}

	lc := coeffs[d] // guaranteed nonzero mod p (integerCoeffsModP requires deg == Q-degree)
	dOdd := d%2 == 1

	// N_k = #C(F_{p^k}) for k = 1..genus.
	Ns := make([]*big.Int, genus+1)
	for k := 1; k <= genus; k++ {
		mPoly, okI := irreducibleModPForPointCount(p, k)
		if !okI {
			return nil, false
		}

		// chi_k(a) = a^((p^k-1)/2) in {0, 1, -1}.
		exponent := new(big.Int).Exp(pBig, big.NewInt(int64(k)), nil)
		exponent.Sub(exponent, big.NewInt(1))
		exponent.Div(exponent, big.NewInt(2))

		affineCount, okA := hyperellipticAffineCountFpk(coeffs, mPoly, p)
		if !okA {
			return nil, false
		}
		affine := big.NewInt(affineCount)

		var infk *big.Int
		if dOdd {
			infk = big.NewInt(1)
		} else {
			// inf_k = 1 + chi_k(lc(f)); lc lies in F_p, so for even k this is always 2
			// (a^((p^k-1)/2) = 1 for every nonzero a in F_p when k is even), matching the
			// two rational points at infinity a smooth even-degree model always has there.
			lcElem := polynomial.NewPolyModP([]*big.Int{big.NewInt(lc)}, pBig)
			chi, chiOk := legendreSymbolInGF(lcElem, mPoly, exponent)
			if !chiOk {
				return nil, false
			}
			infk = big.NewInt(int64(1 + chi))
		}

		Ns[k] = new(big.Int).Add(affine, infk)
	}

	return jacobianOrderFromPointCounts(Ns, p)
}

// Stichtenoth Thm 5.1.15 and Cor 5.1.16–17 apply to the smooth
// projective curve independently of its particular radical model.
func jacobianOrderFromPointCounts(Ns []*big.Int, p int64) (*big.Int, bool) {
	genus := len(Ns) - 1
	pBig := big.NewInt(p)
	// Power sums s_k = p^k + 1 - N_k.
	s := make([]*big.Int, genus+1)
	for k := 1; k <= genus; k++ {
		pk := new(big.Int).Exp(pBig, big.NewInt(int64(k)), nil)
		sk := new(big.Int).Add(pk, big.NewInt(1))
		sk.Sub(sk, Ns[k])
		s[k] = sk
	}

	// Newton's identities: i*e_i = sum_{j=1}^{i} (-1)^(j-1) e_{i-j} s_j, e_0 = 1.
	e := make([]*big.Int, genus+1)
	e[0] = big.NewInt(1)
	for i := 1; i <= genus; i++ {
		sum := big.NewInt(0)
		for j := 1; j <= i; j++ {
			term := new(big.Int).Mul(e[i-j], s[j])
			if (j-1)%2 == 1 {
				term.Neg(term)
			}
			sum.Add(sum, term)
		}
		iBig := big.NewInt(int64(i))
		rem := new(big.Int).Mod(sum, iBig)
		if rem.Sign() != 0 {
			return nil, false // exact-division correctness guard (CLAUDE.md §4): never round
		}
		e[i] = new(big.Int).Div(sum, iBig)
	}

	// a_i = (-1)^i e_i for i = 0..g; a_{2g-i} = p^(g-i) a_i for i = 0..g-1 (functional
	// equation of the L-polynomial).
	a := make([]*big.Int, 2*genus+1)
	for i := 0; i <= genus; i++ {
		ai := new(big.Int).Set(e[i])
		if i%2 == 1 {
			ai.Neg(ai)
		}
		a[i] = ai
	}
	for i := 0; i < genus; i++ {
		pPow := new(big.Int).Exp(pBig, big.NewInt(int64(genus-i)), nil)
		a[2*genus-i] = new(big.Int).Mul(pPow, a[i])
	}

	h := big.NewInt(0)
	for i := 0; i <= 2*genus; i++ {
		h.Add(h, a[i])
	}

	if !hasseWeilIntervalOK(h, p, genus) {
		return nil, false // internal consistency guard: never return a wrong count
	}

	return h, true
}

// hyperellipticAffineCountFpk returns the number of affine points of y^2 = f(x) over
// F_{p^k} = F_p[t]/(mu), mu = mPoly monic irreducible of degree k: the sum over a in F_{p^k} of
// 1 + chi(f(a)), chi the quadratic character of F_{p^k} (chi(0) = 0, chi(b) = 1 for a nonzero
// square, −1 otherwise). It is the count Horner evaluation in PolyModP followed by
// legendreSymbolInGF gives (b^((p^k-1)/2) = ±1 according as b is a square), computed in int64
// arithmetic on coefficient vectors, with two changes of method and none of mathematics:
//
//   - chi is a table: one pass squares every element of F_{p^k} and marks the results;
//   - f(a) is evaluated by forward differences along the F_p-digit a_0. For fixed higher digits c,
//     g(s) = f(c + s) has degree d = deg f in s, so with D_j = Δ^j g(s), g(s+1) is reached by the
//     d additions D_j ← D_j + D_{j+1} (j = 0..d−1), and Δ^d g is constant. These identities hold
//     over any commutative ring, so in characteristic p as well, including p <= d.
//
// Every product of two reduced coefficients is below p^2 < 2^62. About 200-350 times faster than the
// big.Int path (0.2-0.4 µs per element instead of 73; genus 2 at p = 101 took 0.73 s, genus 3 at
// p = 53 took 30 s), which matters because the finite-place orbit
// certificate and the torsion order bound call this at several primes per integrand
// (Ferratica-89ww follow-up). ok=false when mu is not monic of degree k >= 1 or the field
// has more than 2^24 elements.
func hyperellipticAffineCountFpk(coeffs []int64, mPoly *polynomial.PolyModP, p int64) (int64, bool) {
	return radicalAffineCountFpk(coeffs, mPoly, p, 2)
}

// For n-th powers the nonzero fibres of the power map all have
// cardinality gcd(n,p^k−1), by cyclicity of the multiplicative group.
func radicalAffineCountFpk(coeffs []int64, mPoly *polynomial.PolyModP, p int64, n int) (int64, bool) {
	if n < 2 {
		return 0, false
	}
	if mPoly == nil || len(mPoly.Coeffs) < 2 || p < 3 || len(coeffs) == 0 {
		return 0, false
	}
	k := len(mPoly.Coeffs) - 1
	mu := make([]int64, k+1)
	for i, c := range mPoly.Coeffs {
		if c == nil || !c.IsInt64() {
			return 0, false
		}
		mu[i] = modFp(c.Int64(), p)
	}
	if mu[k] != 1 {
		return 0, false
	}
	total := int64(1)
	for i := 0; i < k; i++ {
		if total > (1<<24)/p {
			return 0, false
		}
		total *= p
	}
	negMu := make([]int64, k) // p − mu[j], so the reduction only adds
	for j := 0; j < k; j++ {
		negMu[j] = modFp(-mu[j], p)
	}
	prod := make([]int64, 2*k-1)
	// mulInto sets dst = a*b mod mu; dst may alias a or b (the product is formed in prod first).
	// Coefficients are reduced, so a sum of at most 2k products stays below 2k·p^2 < 2^63.
	mulInto := func(dst, a, b []int64) {
		for i := range prod {
			prod[i] = 0
		}
		for i := 0; i < k; i++ {
			if a[i] == 0 {
				continue
			}
			for j := 0; j < k; j++ {
				prod[i+j] += a[i] * b[j]
			}
		}
		for i := 2*k - 2; i >= k; i-- {
			c := prod[i] % p
			if c == 0 {
				continue
			}
			for j := 0; j < k; j++ {
				prod[i-k+j] = prod[i-k+j]%p + c*negMu[j]
			}
		}
		for i := 0; i < k; i++ {
			dst[i] = prod[i] % p
		}
	}
	index := func(v []int64) int64 {
		var idx int64
		for i := k - 1; i >= 0; i-- {
			idx = idx*p + v[i]
		}
		return idx
	}
	// increment advances the base-p digits of v (digit 0 fastest), the enumeration order of index.
	increment := func(v []int64, from int) {
		for i := from; i < k; i++ {
			v[i]++
			if v[i] < p {
				return
			}
			v[i] = 0
		}
	}

	// The n-th powers are the same as the r-th powers for r=gcd(n,p^k−1).
	r := gcdInt(n, int(total-1))
	if r == 1 {
		return total, true
	}
	powers := make([]bool, total)
	b, power := make([]int64, k), make([]int64, k)
	for idx := int64(0); idx < total; idx++ {
		copy(power, b)
		for j := 1; j < r; j++ {
			mulInto(power, power, b)
		}
		powers[index(power)] = true
		increment(b, 0)
	}

	d := len(coeffs) - 1
	diffs := make([][]int64, d+1)
	for j := range diffs {
		diffs[j] = make([]int64, k)
	}
	pt := make([]int64, k)
	val := make([]int64, k)
	high := make([]int64, k) // the higher digits c, with high[0] = 0
	var count int64
	for blocks := total / p; blocks > 0; blocks-- {
		// g(s) = f(c + s) at s = 0..d by Horner, then the difference table in place.
		copy(pt, high)
		for s := 0; s <= d; s++ {
			for i := range val {
				val[i] = 0
			}
			for i := d; i >= 0; i-- {
				mulInto(val, val, pt)
				val[0] = (val[0] + coeffs[i]) % p
			}
			copy(diffs[s], val)
			pt[0] = (pt[0] + 1) % p
		}
		for j := 1; j <= d; j++ {
			for s := d; s >= j; s-- {
				for i := 0; i < k; i++ {
					v := diffs[s][i] - diffs[s-1][i]
					if v < 0 {
						v += p
					}
					diffs[s][i] = v
				}
			}
		}
		for s := int64(0); s < p; s++ {
			v := diffs[0]
			zero := true
			for _, c := range v {
				if c != 0 {
					zero = false
					break
				}
			}
			switch {
			case zero:
				count++ // chi(0) = 0: the single point (a, 0)
			case powers[index(v)]:
				count += int64(r)
			}
			for j := 0; j < d; j++ {
				dj, dn := diffs[j], diffs[j+1]
				for i := 0; i < k; i++ {
					w := dj[i] + dn[i]
					if w >= p {
						w -= p
					}
					dj[i] = w
				}
			}
		}
		increment(high, 1)
	}
	return count, true
}

// isSquarefreeModP reports whether f = sum coeffs[i] x^i is squarefree in F_p[x], i.e.
// gcd(f, f') = 1. coeffs is indexed by exponent (as returned by integerCoeffsModP); f' is
// computed by the usual term-by-term rule f'[i] = (i+1)*coeffs[i+1] mod p. If f' happens to
// reduce to the zero polynomial (possible in positive characteristic), GCD(f, 0) = f (up to
// scaling), which has positive degree since deg(f) >= 3 here -- correctly reported as "not
// squarefree" (this is exactly the kind of inseparable/wildly-ramified reduction good
// reduction must exclude).
func isSquarefreeModP(coeffs []int64, p int64) bool {
	d := len(coeffs) - 1
	if d <= 0 {
		return false
	}
	pBig := big.NewInt(p)

	fCoeffs := make([]*big.Int, d+1)
	for i, c := range coeffs {
		fCoeffs[i] = big.NewInt(c)
	}
	fPoly := polynomial.NewPolyModP(fCoeffs, pBig)

	fPrimeCoeffs := make([]*big.Int, d) // exponents 0..d-1
	for i := 0; i < d; i++ {
		term := new(big.Int).Mul(big.NewInt(int64(i+1)), big.NewInt(coeffs[i+1]))
		term.Mod(term, pBig)
		fPrimeCoeffs[i] = term
	}
	fPrimePoly := polynomial.NewPolyModP(fPrimeCoeffs, pBig)

	g, err := fPoly.GCD(fPrimePoly)
	if err != nil {
		return false
	}
	return g.Degree() == 0
}

// legendreSymbolInGF computes chi(a) = a^exponent reduced mod m, for exponent = (p^k-1)/2,
// and reports it as {0, 1, -1}: 0 if a = 0, else +-1 (a^((p^k-1)/2) is always a square root
// of 1 in a field, and the only square roots of 1 in a field are +-1, both of which lie in
// the prime subfield F_p, i.e. come back as a degree-0 element mod m). A non-constant or
// zero PowMod result for nonzero a would mean the field/modulus setup is broken, so that
// case reports ok=false rather than guessing.
func legendreSymbolInGF(a, m *polynomial.PolyModP, exponent *big.Int) (int, bool) {
	if a.IsZero() {
		return 0, true
	}
	res, err := a.PowMod(exponent, m)
	if err != nil {
		return 0, false
	}
	if res.IsZero() || res.Degree() != 0 {
		return 0, false
	}
	if res.Coeffs[0].Cmp(big.NewInt(1)) == 0 {
		return 1, true
	}
	return -1, true
}

// The endpoints (sqrt(p) ± 1)^(2g) are A ± B sqrt(p).
// Check (h − A)² <= p B² using integer arithmetic throughout.
func hasseWeilIntervalOK(h *big.Int, p int64, g int) bool {
	a, b := big.NewInt(1), new(big.Int)
	prime := big.NewInt(p)
	for i := 0; i < 2*g; i++ {
		a, b = new(big.Int).Add(a, new(big.Int).Mul(prime, b)), new(big.Int).Add(a, b)
	}
	delta := new(big.Int).Sub(h, a)
	delta.Mul(delta, delta)
	b.Mul(b, b)
	return delta.Cmp(b.Mul(b, prime)) <= 0
}
