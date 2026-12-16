package algebraic

import (
	"fmt"
	"math"
	"math/big"

	"ferratica/polynomial"
)

// Phase 6G: certified non-torsion of the infinity divisor [∞₊−∞₋] on y² = q(x).
//
// Setting (the Davenport variant of Trager's example): h has all finite residues zero and EXACT
// nonzero rational residues ±r at the two places at infinity. By Liouville, if h were elementary
// its log arguments' divisors would be supported on the residue places {∞₊, ∞₋}, i.e. each
// div(vᵢ) = kᵢ·(∞₊−∞₋) — so [∞₊−∞₋] would be torsion in the Jacobian. The certificate proves it
// is NOT:
//
//   - Over F_p(x) (good odd prime: disc(q)·lc(q) ≠ 0 mod p and lc(q) a square mod p, so the two
//     infinity places stay rational and distinct) the continued fraction of √q is always
//     periodic, and the degree m_p of the fundamental polynomial-Pell solution A²−q·B²=c is the
//     exact order of [∞₊−∞₋] in Jac(F_p).
//   - Reduction at a good prime is injective on prime-to-p torsion, so a ℚ-torsion class of
//     order m has order (prime-to-p part of m) mod p. Two good primes with INCOMPATIBLE orders
//     (twoPrimeOrdersForceNonTorsion) therefore force non-torsion.
//
// Non-torsion + nonzero infinity residues ⟹ no elementary integral — a PROVED verdict.
type InfinityDivisorNonTorsionCertificate struct {
	Residues        []*big.Rat // the exact infinity-place residues (nonzero, summing to 0)
	PrimeP, PrimeQ  int64
	OrderP, OrderQ  int64 // orders of [∞₊−∞₋] in Jac(F_p), Jac(F_q) (fundamental Pell degrees)
	Description     string
	SourceCitations []string
}

// certifyInfinityDivisorNonTorsion attempts the proof for a quadratic tower whose reduced
// differential h has zero finite residues (established by the caller's code path). ok=false is a
// typed decline (unsupported shape, unverifiable residues, or compatible orders — compatible
// orders alone NEVER certify anything).
func certifyInfinityDivisorNonTorsion(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) (*InfinityDivisorNonTorsionCertificate, bool) {
	if h == nil || h.Rep == nil || h.Rep.IsZero() ||
		basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || D == nil {
		return nil, false
	}
	ext := basis.Extension
	if ext.MinimalPoly.Degree() != 2 {
		return nil, false
	}
	// The residues below are those of h·dx, the integrand's differential only under D = d/dx with
	// every other symbol constant (Ferratica-pasar: see CertifyFirstSecondKindObstruction).
	if _, ok := infinitePlaceReductionDerivationOK(h, ext, D); !ok {
		return nil, false
	}
	q, okQ := extensionRadicand(ext)
	if !okQ {
		return nil, false
	}
	qCoeffs, okC := univariateRatCoeffs(q, ext.BaseVar)
	if !okC || len(qCoeffs) < 5 || (len(qCoeffs)-1)%2 != 0 {
		return nil, false
	}

	// EXACT infinity residues via Laurent series at the two rational places at infinity
	// (the general Puiseux-at-infinity machinery does not yet cover models where y has a pole
	// at infinity, i.e. deg q ≥ 3; for even-degree q with square leading coefficient the
	// normalization s = t²·y, x = 1/t gives s² = q̃(t) with s(0) = ±√lc — two rational
	// unramified places, and the residue is the t⁻¹ coefficient of h(1/t, s/t²)·(−1/t²)dt).
	residues, okRes := quarticInfinityResidues(h, qCoeffs, ext)
	if !okRes || len(residues) != 2 {
		return nil, false
	}
	sum := new(big.Rat).Add(residues[0], residues[1])
	if residues[0].Sign() == 0 || residues[1].Sign() == 0 || sum.Sign() != 0 {
		return nil, false // need nonzero residues that cancel (degree-0 divisor)
	}

	primeP, orderP, primeQ, orderQ, okIncompat := infinityDivisorIncompatibleOrders(qCoeffs)
	if !okIncompat {
		return nil, false // compatible orders: no verdict (never certify from compatibility alone)
	}
	return &InfinityDivisorNonTorsionCertificate{
		Residues: residues,
		PrimeP:   primeP, OrderP: orderP,
		PrimeQ: primeQ, OrderQ: orderQ,
		Description: fmt.Sprintf(
			"[∞₊−∞₋] has order %d in Jac(F_%d) and %d in Jac(F_%d) (fundamental mod-p Pell degrees) — incompatible for any common torsion order, so the class is NON-torsion over ℚ; with the exact nonzero infinity residues every candidate log argument would need a torsion multiple of [∞₊−∞₋], hence the integral is NOT elementary",
			orderP, primeP, orderQ, primeQ),
		SourceCitations: []string{
			"Trager/images/Chapter 6/page_280.png: good reduction decides principality/torsion of the residue divisor",
			"Abel/Chebyshev: the fundamental polynomial Pell degree over F_p(x) is the order of [∞₊−∞₋] in Jac(F_p)",
			"reduction at a good prime is injective on prime-to-p torsion (two-prime order incompatibility)",
		},
	}, true
}

// infinityDivisorIncompatibleOrders returns two good primes at which [inf+ - inf-] on y^2 = q has
// incompatible orders (twoPrimeOrdersForceNonTorsion), which proves the class non-torsion.
func infinityDivisorIncompatibleOrders(qCoeffs []*big.Rat) (p, ordP, q, ordQ int64, ok bool) {
	// Orders of [∞₊−∞₋] mod good primes via the mod-p polynomial Pell degree.
	type primeOrder struct{ p, m int64 }
	var orders []primeOrder
	for _, pr := range []int64{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43} {
		m, okM := infinityDivisorOrderModP(qCoeffs, pr)
		if !okM {
			continue
		}
		orders = append(orders, primeOrder{pr, m})
		if len(orders) >= 6 {
			break
		}
	}
	for i := 0; i < len(orders); i++ {
		for j := i + 1; j < len(orders); j++ {
			if twoPrimeOrdersForceNonTorsion(orders[i].m, orders[i].p, orders[j].m, orders[j].p) {
				return orders[i].p, orders[i].m, orders[j].p, orders[j].m, true
			}
		}
	}
	return 0, 0, 0, 0, false
}

// certifyRadicandInfinityNonTorsion proves [inf+ - inf-] non-torsion on y^2 = q, q in Q[x] given by
// coefficients low to high, squarefree of even degree >= 4, from two incompatible mod-p orders.
// ok=false is "no verdict". The parametric route no longer calls this: polynomial's
// decideParametricInfinityTorsion computes the candidate order N itself and, when the mod-p
// orders are compatible, decides by the Pell equation over K. This stays as the standalone
// two-prime certificate over Q.
func certifyRadicandInfinityNonTorsion(qCoeffs []*big.Rat) (string, bool) {
	p, orderP, q, orderQ, ok := infinityDivisorIncompatibleOrders(qCoeffs)
	if !ok {
		return "", false
	}
	return fmt.Sprintf(
		"[∞₊−∞₋] has order %d in Jac(F_%d) and %d in Jac(F_%d), incompatible for any common torsion order (Trager Thm 6.4 / Cor 6.5), so the class is non-torsion",
		orderP, p, orderQ, q), true
}

func init() {
	// The complete parametric decision (polynomial.decideParametricInfinityTorsion) needs the
	// order of [inf+ - inf-] in Jac(F_p) at each good prime; polynomial cannot import algebraic.
	polynomial.RegisterInfinityDivisorOrderModP(infinityDivisorOrderModP)
}

// infinityDivisorOrderModP computes the order of [∞₊−∞₋] in Jac(F_p) for y² = q(x): the degree
// of the fundamental solution of A² − q·B² = const over F_p[x], found by the (always periodic)
// continued fraction of √q. ok=false when p is a bad prime for this model (disc or leading
// coefficient vanishes mod p, or lc is a non-residue so the infinity places are not F_p-rational).
func infinityDivisorOrderModP(qCoeffs []*big.Rat, p int64) (int64, bool) {
	// The true degree of q over ℚ, found BEFORE reduction: the highest index with a nonzero
	// coefficient (qCoeffs may carry nil/zero entries above the actual leading term).
	origDeg := -1
	for i := len(qCoeffs) - 1; i >= 0; i-- {
		if qCoeffs[i] != nil && qCoeffs[i].Sign() != 0 {
			origDeg = i
			break
		}
	}
	g, ok := reduceRatCoeffsModP(qCoeffs, p)
	if !ok {
		return 0, false
	}
	// reduceRatCoeffsModP trims trailing zero coefficients, so when p | lc(q) the trim silently
	// drops the (vanishing) leading term and this would otherwise compute the order on a
	// LOWER-degree, DIFFERENT curve — soundness bug. A good prime must preserve deg(q); reject
	// any prime that doesn't.
	if origDeg < 0 || len(g)-1 != origDeg {
		return 0, false
	}
	n := len(g) - 1
	if n < 4 || n%2 != 0 {
		return 0, false
	}
	if !modpIsSquarefree(g, p) {
		return 0, false
	}
	sqrtLead, okS := modpSqrt(g[n], p)
	if !okS {
		return 0, false // infinity places not F_p-rational at this prime
	}

	// Partial square root a0 of g: the unique monic-in-structure polynomial of degree n/2 with
	// deg(g − a0²) < n/2 and lead(a0) = sqrtLead.
	a0, okA := modpPartialSqrt(g, sqrtLead, p)
	if !okA {
		return 0, false
	}

	// Continued fraction of √g over F_p[x] (always periodic; the fundamental Pell solution's
	// degree is the class order). The order of [∞₊−∞₋] divides |Jac(F_p)|, and by the Weil
	// bound |Jac(F_p)| ≤ (√p+1)^(2g) for the genus g = n/2 − 1 hyperelliptic curve y² = g(x)
	// (n = deg g); the continued fraction needs at most that many steps to reach the
	// fundamental solution. Clamp to a hard cap so a bad estimate can't run away.
	P := []int64{}
	Q := []int64{1}
	a := append([]int64(nil), a0...)
	hPrev, hPrev2 := []int64{1}, []int64{}
	kPrev, kPrev2 := []int64{}, []int64{1}
	const maxIterHardCap = int64(1) << 20
	gen := n/2 - 1
	maxIter := maxIterHardCap
	if weil := math.Pow(math.Sqrt(float64(p))+1, float64(2*gen)); weil < float64(maxIterHardCap) {
		maxIter = int64(math.Ceil(weil)) + 64
		if maxIter > maxIterHardCap {
			maxIter = maxIterHardCap
		}
	}
	for iter := int64(0); iter < maxIter; iter++ {
		hh := modpAdd(modpMul(a, hPrev, p), hPrev2, p)
		kk := modpAdd(modpMul(a, kPrev, p), kPrev2, p)

		Pn := modpSub(modpMul(a, Q, p), P, p)
		numQ := modpSub(g, modpMul(Pn, Pn, p), p)
		Qn, rem, okD := modpDivMod(numQ, Q, p)
		if !okD || len(rem) != 0 || len(Qn) == 0 {
			return 0, false
		}
		if len(Qn) == 1 { // deg 0: fundamental solution reached
			cc := modpSub(modpMul(hh, hh, p), modpMul(g, modpMul(kk, kk, p), p), p)
			if len(cc) != 1 {
				return 0, false
			}
			return int64(len(hh) - 1), true
		}
		hPrev2, hPrev = hPrev, hh
		kPrev2, kPrev = kPrev, kk
		P, Q = Pn, Qn
		var okA2 bool
		a, _, okA2 = modpDivMod(modpAdd(a0, P, p), Q, p)
		if !okA2 || len(a) == 0 {
			return 0, false
		}
	}
	return 0, false
}

// ---- dense univariate polynomials over F_p (index i = coeff of x^i, trimmed, len 0 = zero) ----

func modpTrim(a []int64) []int64 {
	for len(a) > 0 && a[len(a)-1] == 0 {
		a = a[:len(a)-1]
	}
	return a
}

func modpAdd(a, b []int64, p int64) []int64 {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]int64, n)
	for i := range out {
		var av, bv int64
		if i < len(a) {
			av = a[i]
		}
		if i < len(b) {
			bv = b[i]
		}
		out[i] = (av + bv) % p
	}
	return modpTrim(out)
}

func modpSub(a, b []int64, p int64) []int64 {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]int64, n)
	for i := range out {
		var av, bv int64
		if i < len(a) {
			av = a[i]
		}
		if i < len(b) {
			bv = b[i]
		}
		out[i] = ((av-bv)%p + p) % p
	}
	return modpTrim(out)
}

func modpMul(a, b []int64, p int64) []int64 {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]int64, len(a)+len(b)-1)
	for i, av := range a {
		if av == 0 {
			continue
		}
		for j, bv := range b {
			out[i+j] = (out[i+j] + av*bv) % p
		}
	}
	return modpTrim(out)
}

func modpInv(a, p int64) (int64, bool) {
	a = ((a % p) + p) % p
	if a == 0 {
		return 0, false
	}
	// Fermat.
	res := int64(1)
	base := a
	e := p - 2
	for e > 0 {
		if e&1 == 1 {
			res = res * base % p
		}
		base = base * base % p
		e >>= 1
	}
	return res, true
}

func modpDivMod(a, b []int64, p int64) (quo, rem []int64, ok bool) {
	b = modpTrim(append([]int64(nil), b...))
	if len(b) == 0 {
		return nil, nil, false
	}
	inv, okI := modpInv(b[len(b)-1], p)
	if !okI {
		return nil, nil, false
	}
	rem = append([]int64(nil), a...)
	rem = modpTrim(rem)
	if len(rem) < len(b) {
		return nil, rem, true
	}
	quo = make([]int64, len(rem)-len(b)+1)
	for len(rem) >= len(b) {
		d := len(rem) - len(b)
		c := rem[len(rem)-1] * inv % p
		quo[d] = c
		for i := range b {
			rem[d+i] = ((rem[d+i]-c*b[i])%p + p) % p
		}
		rem = modpTrim(rem)
	}
	return modpTrim(quo), rem, true
}

func modpSqrt(a, p int64) (int64, bool) {
	a = ((a % p) + p) % p
	if a == 0 {
		return 0, true
	}
	for r := int64(1); r < p; r++ {
		if r*r%p == a {
			return r, true
		}
	}
	return 0, false
}

func modpIsSquarefree(g []int64, p int64) bool {
	// gcd(g, g') constant.
	der := make([]int64, 0, len(g)-1)
	for i := 1; i < len(g); i++ {
		der = append(der, g[i]*int64(i)%p)
	}
	a := append([]int64(nil), g...)
	b := modpTrim(der)
	for len(b) > 0 {
		_, r, ok := modpDivMod(a, b, p)
		if !ok {
			return false
		}
		a, b = b, r
	}
	return len(a) == 1
}

// modpPartialSqrt computes a0 with deg(g − a0²) < deg(g)/2 and lead(a0) = sqrtLead: matching
// the coefficient of x^(half+k) in a0² for k = half−1 … 0, where the unknown a0[k] appears only
// through the pair (half, k) (all other index pairs (i, e−i) with i,j ≤ half satisfy i,j > k).
func modpPartialSqrt(g []int64, sqrtLead, p int64) ([]int64, bool) {
	n := len(g) - 1
	half := n / 2
	a0 := make([]int64, half+1)
	a0[half] = sqrtLead % p
	inv2l, ok := modpInv(2*sqrtLead%p, p)
	if !ok {
		return nil, false
	}
	for k := half - 1; k >= 0; k-- {
		e := half + k
		var acc int64
		for i := e - half; i <= half; i++ {
			j := e - i
			if i == half || j == half { // the pairs containing the unknown a0[k]
				continue
			}
			acc = (acc + a0[i]*a0[j]) % p
		}
		var gv int64
		if e < len(g) {
			gv = g[e]
		}
		diff := ((gv-acc)%p + p) % p
		a0[k] = diff * inv2l % p
	}
	return modpTrim(a0), true
}

func reduceRatCoeffsModP(coeffs []*big.Rat, p int64) ([]int64, bool) {
	out := make([]int64, len(coeffs))
	bp := big.NewInt(p)
	for i, c := range coeffs {
		if c == nil {
			continue
		}
		den := new(big.Int).Mod(c.Denom(), bp)
		if den.Sign() == 0 {
			return nil, false
		}
		denInv := new(big.Int).ModInverse(den, bp)
		if denInv == nil {
			return nil, false
		}
		num := new(big.Int).Mod(c.Num(), bp)
		v := new(big.Int).Mul(num, denInv)
		v.Mod(v, bp)
		out[i] = v.Int64()
	}
	return modpTrim(out), true
}

// ---- exact Laurent series at t=0 over ℚ (coeffs[i] = coefficient of t^(offset+i)) ----

type laurentSeries struct {
	offset int
	coeffs []*big.Rat // dense, length = precision
}

func seriesFromPolyReciprocal(pol []*big.Rat, prec int) laurentSeries {
	// p(1/t) = Σ pol[i]·t^(−i) = t^(−deg)·Σ pol[deg−j]·t^j.
	deg := len(pol) - 1
	for deg > 0 && (pol[deg] == nil || pol[deg].Sign() == 0) {
		deg--
	}
	c := make([]*big.Rat, prec)
	for j := range c {
		c[j] = big.NewRat(0, 1)
		if k := deg - j; k >= 0 && k < len(pol) && pol[k] != nil {
			c[j] = new(big.Rat).Set(pol[k])
		}
	}
	return laurentSeries{offset: -deg, coeffs: c}
}

func seriesMul(a, b laurentSeries, prec int) laurentSeries {
	out := laurentSeries{offset: a.offset + b.offset, coeffs: make([]*big.Rat, prec)}
	for i := range out.coeffs {
		out.coeffs[i] = big.NewRat(0, 1)
	}
	for i, av := range a.coeffs {
		if i >= prec || av == nil || av.Sign() == 0 {
			continue
		}
		for j, bv := range b.coeffs {
			if i+j >= prec || bv == nil || bv.Sign() == 0 {
				continue
			}
			out.coeffs[i+j].Add(out.coeffs[i+j], new(big.Rat).Mul(av, bv))
		}
	}
	return out
}

func seriesAdd(a, b laurentSeries, prec int) laurentSeries {
	off := a.offset
	if b.offset < off {
		off = b.offset
	}
	out := laurentSeries{offset: off, coeffs: make([]*big.Rat, prec)}
	for i := range out.coeffs {
		out.coeffs[i] = big.NewRat(0, 1)
		if k := i + off - a.offset; k >= 0 && k < len(a.coeffs) && a.coeffs[k] != nil {
			out.coeffs[i].Add(out.coeffs[i], a.coeffs[k])
		}
		if k := i + off - b.offset; k >= 0 && k < len(b.coeffs) && b.coeffs[k] != nil {
			out.coeffs[i].Add(out.coeffs[i], b.coeffs[k])
		}
	}
	return out
}

// seriesInv inverts a series whose leading coefficient is nonzero.
func seriesInv(a laurentSeries, prec int) (laurentSeries, bool) {
	// Normalize so the first stored coefficient is the leading one.
	lead := -1
	for i, av := range a.coeffs {
		if av != nil && av.Sign() != 0 {
			lead = i
			break
		}
	}
	if lead == -1 {
		return laurentSeries{}, false
	}
	// a = t^(offset+lead)·u(t), u(0) ≠ 0; invert u by the standard recurrence.
	u := a.coeffs[lead:]
	inv := make([]*big.Rat, prec)
	u0inv := new(big.Rat).Inv(u[0])
	inv[0] = u0inv
	for n := 1; n < prec; n++ {
		acc := new(big.Rat)
		for k := 1; k <= n && k < len(u); k++ {
			if u[k] == nil || u[k].Sign() == 0 || inv[n-k] == nil {
				continue
			}
			acc.Add(acc, new(big.Rat).Mul(u[k], inv[n-k]))
		}
		inv[n] = new(big.Rat).Neg(acc.Mul(acc, u0inv))
	}
	return laurentSeries{offset: -(a.offset + lead), coeffs: inv}, true
}

// seriesSqrtUnit computes the square root of a unit power series (offset 0, a(0) a nonzero
// rational square), choosing the branch with s(0) = sign·√a(0).
func seriesSqrtUnit(a laurentSeries, sign int, prec int) (laurentSeries, bool) {
	if a.offset != 0 || len(a.coeffs) == 0 || a.coeffs[0] == nil || a.coeffs[0].Sign() <= 0 {
		return laurentSeries{}, false
	}
	s0 := ratSqrtExact(a.coeffs[0])
	if s0 == nil {
		return laurentSeries{}, false
	}
	if sign < 0 {
		s0 = new(big.Rat).Neg(s0)
	}
	s := make([]*big.Rat, prec)
	s[0] = s0
	inv2s0 := new(big.Rat).Inv(new(big.Rat).Mul(big.NewRat(2, 1), s0))
	for n := 1; n < prec; n++ {
		// a_n = Σ_{k=0..n} s_k·s_{n−k} ⇒ s_n = (a_n − Σ_{k=1..n−1} s_k·s_{n−k}) / (2·s_0).
		acc := new(big.Rat)
		for k := 1; k < n; k++ {
			acc.Add(acc, new(big.Rat).Mul(s[k], s[n-k]))
		}
		an := big.NewRat(0, 1)
		if n < len(a.coeffs) && a.coeffs[n] != nil {
			an = a.coeffs[n]
		}
		diff := new(big.Rat).Sub(an, acc)
		s[n] = diff.Mul(diff, inv2s0)
	}
	return laurentSeries{offset: 0, coeffs: s}, true
}

func ratSqrtExact(r *big.Rat) *big.Rat {
	if r == nil || r.Sign() < 0 {
		return nil
	}
	num := new(big.Int).Sqrt(r.Num())
	den := new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(num, num).Cmp(r.Num()) != 0 || new(big.Int).Mul(den, den).Cmp(r.Denom()) != 0 {
		return nil
	}
	return new(big.Rat).SetFrac(num, den)
}

func (l laurentSeries) coeffAt(exp int) *big.Rat {
	k := exp - l.offset
	if k < 0 || k >= len(l.coeffs) || l.coeffs[k] == nil {
		return big.NewRat(0, 1)
	}
	return l.coeffs[k]
}

// quarticInfinityResidues computes the exact residues of h·dx at the two rational places at
// infinity of y² = q(x) (deg q even, lc a rational square): with x = 1/t, y = s/t^(deg/2),
// s² = t^deg·q(1/t) =: q̃(t) (q̃(0) = lc), the residue on each branch s(0) = ±√lc is the t⁻¹
// coefficient of [Σᵢ cᵢ(1/t)·(s/t^(deg/2))^i]·(−1/t²)dt, where h = Σᵢ cᵢ(x)·yⁱ.
func quarticInfinityResidues(h *AlgebraicFunction, qCoeffs []*big.Rat, ext *AlgebraicExtension) ([]*big.Rat, bool) {
	degQ := len(qCoeffs) - 1
	half := degQ / 2
	// Precision: enough terms to see t^{-1} after all offsets; bound by coefficient degrees.
	prec := 8
	type coeffData struct {
		exp int
		num []*big.Rat
		den []*big.Rat
	}
	var coeffs []coeffData
	addCoeff := func(rf *polynomial.RationalFunc, exp int) bool {
		if rf == nil || rf.IsZero() {
			return true
		}
		num, okN := univariateRatCoeffs(rf.Num, ext.BaseVar)
		den, okD := univariateRatCoeffs(rf.Den, ext.BaseVar)
		if !okN || !okD {
			return false
		}
		if len(num) > prec-2 {
			prec = len(num) + 2
		}
		if len(den) > prec-2 {
			prec = len(den) + 2
		}
		coeffs = append(coeffs, coeffData{exp: exp, num: num, den: den})
		return true
	}
	if h.Rep.Const != nil && !h.Rep.Const.IsZero() {
		if !addCoeff(h.Rep.Const, 0) {
			return nil, false
		}
	}
	for term := h.Rep.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		if !addCoeff(term.Coeff, term.Exp) {
			return nil, false
		}
	}
	if len(coeffs) == 0 {
		return nil, false
	}
	prec += 2*half + degQ + 4

	// q̃(t) = t^deg·q(1/t) as a unit power series (offset 0 after shifting).
	qt := seriesFromPolyReciprocal(qCoeffs, prec)
	qt.offset += degQ // multiply by t^deg
	if qt.offset != 0 {
		return nil, false
	}

	out := make([]*big.Rat, 0, 2)
	for _, sign := range []int{1, -1} {
		sSeries, okS := seriesSqrtUnit(qt, sign, prec)
		if !okS {
			return nil, false
		}
		ySeries := sSeries
		ySeries.offset -= half // y = s/t^half

		total := laurentSeries{offset: 0, coeffs: make([]*big.Rat, prec)}
		for i := range total.coeffs {
			total.coeffs[i] = big.NewRat(0, 1)
		}
		for _, cd := range coeffs {
			numS := seriesFromPolyReciprocal(cd.num, prec)
			denS := seriesFromPolyReciprocal(cd.den, prec)
			denInv, okI := seriesInv(denS, prec)
			if !okI {
				return nil, false
			}
			cs := seriesMul(numS, denInv, prec)
			term := cs
			for k := 0; k < cd.exp; k++ {
				term = seriesMul(term, ySeries, prec)
			}
			total = seriesAdd(total, term, prec)
		}
		// h·dx = total·(−1/t²)dt ⇒ residue = −(coefficient of t^1 in total).
		res := new(big.Rat).Neg(total.coeffAt(1))
		out = append(out, res)
	}
	return out, true
}
