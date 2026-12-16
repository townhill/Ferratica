package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Certified non-torsion of a FINITE pole-place divisor [P₊−P₋] on the genus-1 model y² = x⁴ + A.
//
// Why this exists. Trager's elementarity decision for an algebraic integrand reduces, at genus 1,
// to a torsion question in the Jacobian: writing the residues in a ℚ-basis, each associated
// divisor must be torsion, or no elementary primitive exists. The pipeline currently answers that
// question by BUILDING the splitting field of the residue polynomial over K
// (CertifyCommonResidueLatticeOverK → BuildSplitFieldComplete). For
// x/((10+x³+6√3)·√(1+x⁴)) that means splitting a degree-6 R(z) over ℚ(√3) — up to degree 1440 —
// and it does not finish in 60 minutes (measured, no output, Ferratica-5qyf).
//
// The torsion question does not need the splitting field. Reduction at a good prime is INJECTIVE
// on prime-to-p torsion, so a class that is torsion over the number field has, mod p, an order
// determined by its global order. Two good primes whose orders cannot come from one global order
// therefore PROVE non-torsion. That is the same argument certifyInfinityDivisorNonTorsion already
// uses for [∞₊−∞₋]; this file supplies the finite-place analogue, and reuses its decision
// predicate twoPrimeOrdersForceNonTorsion verbatim.
//
// Measured on the target above: orders 10 (p=13), 6 (p=23), 6 (p=37), 10 (p=59), 26 (p=61),
// 58 (p=109), 66 (p=131), 30 (p=157) — 26 incompatible pairs, verdict in milliseconds. It agrees
// with an independent exact computation in ℚ(√3, √(29+16√3)): the naive height of n·[P₊−P₋] grows
// 13→34→151→639→2585→10341→41586→166568→666515 bits under repeated doubling, i.e. ×4 each time,
// so the canonical height is positive and the class is non-torsion.
//
// SCOPE (§7 explicit override — partial by construction, and it DECLINES rather than guessing).
// Restricted to radicands of the shape x⁴ + A, because that is the family with a closed-form
// Weierstrass reduction wired here:
//
//	y² = x⁴ + A   ≅   E: Y² = X³ − 4A·X     via   X = 2(y + x²),  Y = 4x(y + x²)
//
// (Check: Y² = 16x²(y+x²)² and X³ − 4AX = 8(y+x²)³ − 8A(y+x²) = 8(y+x²)[(y+x²)² − A]; with
// y² = x⁴+A, (y+x²)² − A = 2x²(y+x²), so the right side is 16x²(y+x²)². ✓)
//
// A general quartic needs the classical reduction through a rational point, and a general
// superelliptic model needs Jacobian arithmetic rather than the chord–tangent law; neither is
// implemented here. Callers outside the supported shape get ok=false, never a verdict.
//
// ANY HYPERELLIPTIC CURVE (Ferratica-89ww follow-up). finitePlaceCurve below measures the
// same order on y² = M(x) for every squarefree M ∈ Q[x] of degree ≥ 3, without a Weierstrass map:
// the order of [P̄₊ − P̄₋] in Cl⁰(F_p(x, y)) is the least divisor d of the class number h = L(1)
// (Stichtenoth Thm 5.1.15, printed p.193; hyperellipticJacobianOrderModP) with d·(P̄₊ − P̄₋)
// principal, decided by the exact F_p Riemann-Roch test of the torsion log part
// (fpAntiInvariantClassOrder, quadratic_torsion_order_bound.go) on the single linear branch block
// (x − x̄₀, ȳ₀). Good reduction in Trager's sense (Ch.6 printed p.282): p odd, M p-integral of the
// same degree and squarefree mod p, so y² = M̄ is absolutely irreducible of the same genus. The
// x⁴ + A shape keeps the Weierstrass kernel above, whose orders the general test reproduces
// (TestFpAntiInvariantClassOrder_AgreesWithQuarticKernel).
//
// SOUNDNESS NOTE for callers. Non-torsion of ONE place-pair divisor is not by itself a
// non-elementarity proof. Trager's criterion makes each divisor in a ℚ-basis decomposition of the
// residue divisor torsion; that forces the place-pair divisor [P₊−P₋] to be torsion only when its
// residue r lies OUTSIDE the ℚ-span of the residues at every other place, the places over
// x = ∞ included. That is never automatic, not even with a single pole pair, and this file does
// NOT assume it: the caller must establish it before turning a non-torsion result into a verdict
// — see the Hensel isolation witness in finite_place_orbit_certificate.go
// (Ferratica-89ww).

// finitePlaceNonTorsionCertificate records a proof that [P₊−P₋] is non-torsion.
type finitePlaceNonTorsionCertificate struct {
	RadicandConst   int64 // A in y² = x⁴ + A
	PrimeP, PrimeQ  int64
	OrderP, OrderQ  int64
	Description     string
	SourceCitations []string
}

// quarticFinitePlaceOrderModP returns the order of [P₊−P₋] in Jac(F_p) ≅ E(F_p) for y² = x⁴ + A
// at the finite place with x-coordinate x0 mod p.
//
// ok=false is a typed decline: p too small, bad reduction (A ≡ 0, so the quartic is not
// squarefree), the place lying over a branch point (x0⁴ + A ≡ 0, where P₊ = P₋ and the divisor is
// zero rather than a genuine pair), or the two places not being F_p-rational (x0⁴ + A a
// non-residue, so they are conjugate over F_p² and this int64 kernel does not represent them).
func quarticFinitePlaceOrderModP(A, x0, p int64) (int64, bool) {
	if p < 5 {
		return 0, false
	}
	A = modFp(A, p)
	if A == 0 {
		return 0, false // y² = x⁴ has a singular reduction
	}
	x0 = modFp(x0, p)
	x2 := modFp(x0*x0, p)
	rad := modFp(modFp(x2*x2, p)+A, p)
	if rad == 0 {
		return 0, false // branch place: P₊ = P₋
	}
	y0, okS := modpSqrt(rad, p)
	if !okS {
		return 0, false // places not F_p-rational
	}

	// E: Y² = X³ + aX + b with a = -4A, b = 0.
	a := modFp(-4*A, p)
	b := int64(0)

	toE := func(y int64) ecPointFp {
		t := modFp(y+x2, p)
		return ecPointFp{x: modFp(2*t, p), y: modFp(4*modFp(x0*t, p), p)}
	}
	Pp := toE(y0)
	Pm := toE(modFp(-y0, p))
	if !ecIsOnCurveFp(Pp, a, b, p) || !ecIsOnCurveFp(Pm, a, b, p) {
		return 0, false // transformation precondition violated; never guess
	}

	// [P₊−P₋] as a point of E(F_p).
	Dcl := ecAddFp(Pp, ecNegFp(Pm, p), a, p)
	if Dcl.isInf() {
		return 1, true // principal: order 1
	}

	N := weierstrassOrderModP(a, b, p)
	if N <= 0 {
		return 0, false
	}
	// The order divides N; strip each prime factor of N while the multiple still vanishes.
	ord := N
	for _, q := range distinctPrimeFactorsInt64(N) {
		for ord%q == 0 && ecScalarMulFp(ord/q, Dcl, a, p).isInf() {
			ord /= q
		}
	}
	if !ecScalarMulFp(ord, Dcl, a, p).isInf() {
		return 0, false // internal inconsistency; decline rather than report a wrong order
	}
	return ord, true
}

// finitePlaceCurve is the curve model of the finite-place certificate: y² = M(x) with M ∈ Q[x]
// squarefree of degree ≥ 3, i.e. genus ≥ 1 (genus 0 has no non-torsion class, see
// quadraticTorsionClassOrderBound). quartic marks M = x⁴ + A with A ∈ Z, which keeps the
// Weierstrass kernel quarticFinitePlaceOrderModP.
type finitePlaceCurve struct {
	M     *polynomial.PolyMV
	xVar  string
	degM  int
	genus int
	// lc is the leading coefficient of M; for even deg M it decides the places over x = ∞
	// (SOUNDNESS (d) in finite_place_orbit_certificate.go).
	lc       *big.Rat
	quartic  bool
	quarticA int64
}

// finitePlaceCurveModel recognises y² = M(x), M ∈ Q[x] squarefree of degree ≥ 3, from a degree-2
// pure binomial extension. M squarefree makes K[x][y] the integral closure (basis {1, y}).
func finitePlaceCurveModel(ext *AlgebraicExtension) (finitePlaceCurve, bool) {
	var none finitePlaceCurve
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return none, false
	}
	rad, ok := extensionRadicand(ext)
	if !ok || rad == nil || !hyperellipticRadicandSquarefree(ext) {
		return none, false
	}
	coeffs, ok := univariateRatCoeffs(rad, ext.BaseVar)
	if !ok || len(coeffs) < 4 || coeffs[len(coeffs)-1] == nil || coeffs[len(coeffs)-1].Sign() == 0 {
		return none, false
	}
	degM := len(coeffs) - 1
	c := finitePlaceCurve{
		M: rad, xVar: ext.BaseVar, degM: degM, genus: (degM - 1) / 2,
		lc: new(big.Rat).Set(coeffs[degM]),
	}
	if A, okQ := quarticRadicandConstant(ext); okQ {
		c.quartic, c.quarticA = true, A
	}
	return c, true
}

// finitePlaceCurveMaxClassNumberWork bounds p^genus for the class-number computation of the general
// kernel: hyperellipticJacobianOrderModP enumerates F_{p^k} for k <= genus, so a prime above the
// bound is SKIPPED (a scan budget, CLAUDE.md §7: skipping a prime only loses information, it never
// changes a verdict). 2^20 is genus 2 up to p = 1024, genus 3 up to p = 101 and genus 4 up to
// p = 32, a count of at most about 0.3 s with the int64 enumeration. The genus-3 row
// 1/((x−1)·√(x⁷+1)) needs p = 41 and 97 (orders 21 and 49).
const finitePlaceCurveMaxClassNumberWork = 1 << 20

// finitePlaceCurveAtPrime is the reduction of the curve at one prime: the order kernel for its
// F_p-rational place pairs, and whether the class number was computed (the caller's attempt budget).
type finitePlaceCurveAtPrime struct {
	curve finitePlaceCurve
	p     int64
	m     []int64 // M̄ (general kernel)
	h     int64   // class number, computed on the first order request
	state int8    // general kernel: 0 h not yet computed, 1 computed, -1 unavailable
}

// classNumberComputed reports that the reduction paid for a class number.
func (r *finitePlaceCurveAtPrime) classNumberComputed() bool { return r.state != 0 }

// order returns the order of [P̄₊ − P̄₋] at the F_p-rational place pair over x̄₀. ok=false: x̄₀ is a
// branch point of the reduction, the places are not F_p-rational, the class number is unavailable,
// or the order exceeds the F_p test's row budget. The cheap place checks come first, so a prime
// whose places are not F_p-rational never computes h.
func (r *finitePlaceCurveAtPrime) order(x0 int64) (int64, bool) {
	p := r.p
	if r.curve.quartic {
		return quarticFinitePlaceOrderModP(r.curve.quarticA, x0, p)
	}
	x0 = modFp(x0, p)
	rad := evalCoeffsModP(r.m, x0, p)
	if rad == 0 {
		return 0, false // branch point: P̄₊ = P̄₋
	}
	y0, ok := modpSqrt(rad, p)
	if !ok {
		return 0, false // the places are conjugate over F_p², not F_p-rational
	}
	if r.state == 0 {
		r.state = -1
		hBig, okH := hyperellipticJacobianOrderModP(r.curve.M, r.curve.xVar, r.curve.genus, p)
		if okH && hBig != nil && hBig.IsInt64() && hBig.Sign() > 0 {
			r.h, r.state = hBig.Int64(), 1
		}
	}
	if r.state != 1 {
		return 0, false
	}
	block := fpBranchBlock{q: []int64{modFp(-x0, p), 1}, r: []int64{y0}}
	return fpAntiInvariantClassOrder(r.m, []fpBranchBlock{block}, 1, r.h, p)
}

// atPrime prepares the reduction of the curve at p. nil: p is not a prime of good reduction for the
// kernel (Trager printed p.282: p odd, M p-integral of the same degree and squarefree mod p), or it
// exceeds the class-number work bound.
func (c finitePlaceCurve) atPrime(p int64) *finitePlaceCurveAtPrime {
	if c.quartic {
		return &finitePlaceCurveAtPrime{curve: c, p: p}
	}
	if c.M == nil || c.genus < 1 || p < 3 || p%2 == 0 {
		return nil
	}
	work := int64(1)
	for i := 0; i < c.genus; i++ {
		if work > finitePlaceCurveMaxClassNumberWork/p {
			return nil
		}
		work *= p
	}
	m, degM, ok := integerCoeffsModP(c.M, c.xVar, p)
	if !ok || degM != c.degM || len(m) != degM+1 || m[degM] == 0 || !modpIsSquarefree(m, p) {
		return nil
	}
	return &finitePlaceCurveAtPrime{curve: c, p: p, m: m}
}

// distinctPrimeFactorsInt64 returns the distinct prime factors of n > 0.
func distinctPrimeFactorsInt64(n int64) []int64 {
	var out []int64
	for d := int64(2); d*d <= n; d++ {
		if n%d == 0 {
			out = append(out, d)
			for n%d == 0 {
				n /= d
			}
		}
	}
	if n > 1 {
		out = append(out, n)
	}
	return out
}

// certifyFinitePlaceDivisorNonTorsion proves [P₊−P₋] non-torsion for y² = x⁴ + A at a finite place
// whose reduction mod p is supplied by xAt. xAt reports the place's x-coordinate in F_p, or
// ok=false when p is unusable for it (for instance when the constant field does not split at p, so
// the pole polynomial has no F_p-rational root). Keeping the pole reduction in the caller is what
// lets this kernel stay free of any assumption about how the constant field is represented.
//
// ok=false is a decline, never a verdict: compatible orders alone certify nothing.
func certifyFinitePlaceDivisorNonTorsion(
	A int64,
	xAt func(p int64) (int64, bool),
	primes []int64,
	maxOrders int,
) (*finitePlaceNonTorsionCertificate, bool) {
	if xAt == nil || maxOrders < 2 {
		return nil, false
	}
	type primeOrder struct{ p, m int64 }
	var orders []primeOrder
	for _, p := range primes {
		x0, okX := xAt(p)
		if !okX {
			continue
		}
		m, okM := quarticFinitePlaceOrderModP(A, x0, p)
		if !okM {
			continue
		}
		orders = append(orders, primeOrder{p, m})
		if len(orders) >= maxOrders {
			break
		}
	}
	for i := 0; i < len(orders); i++ {
		for j := i + 1; j < len(orders); j++ {
			if twoPrimeOrdersForceNonTorsion(orders[i].m, orders[i].p, orders[j].m, orders[j].p) {
				return &finitePlaceNonTorsionCertificate{
					RadicandConst: A,
					PrimeP:        orders[i].p, OrderP: orders[i].m,
					PrimeQ: orders[j].p, OrderQ: orders[j].m,
					Description: fmt.Sprintf(
						"[P₊−P₋] at the finite pole place has order %d in Jac(F_%d) and %d in Jac(F_%d) on y² = x⁴ + %d — incompatible for any single global torsion order, since reduction at a good prime is injective on prime-to-p torsion, so the class is NON-torsion",
						orders[i].m, orders[i].p, orders[j].m, orders[j].p, A),
					SourceCitations: []string{
						"Trager/images/Chapter 6/page_280.png: good reduction decides principality/torsion of the residue divisor",
						"reduction at a good prime is injective on prime-to-p torsion (two-prime order incompatibility)",
						"y² = x⁴ + A ≅ Y² = X³ − 4AX via X = 2(y+x²), Y = 4x(y+x²)",
					},
				}, true
			}
		}
	}
	return nil, false
}

// smallOddPrimesForReduction is the default scan for the two-prime certificate. It is a scan, not a
// bound on anything mathematical: each prime is either usable (xAt and the order both succeed) or
// skipped, and only an INCOMPATIBLE pair ever produces a verdict.
func smallOddPrimesForReduction(limit int64) []int64 {
	if limit < 5 {
		return nil
	}
	sieve := make([]bool, limit+1)
	for i := range sieve {
		sieve[i] = true
	}
	sieve[0], sieve[1] = false, false
	for i := int64(2); i*i <= limit; i++ {
		if sieve[i] {
			for j := i * i; j <= limit; j += i {
				sieve[j] = false
			}
		}
	}
	var out []int64
	for i := int64(5); i <= limit; i++ {
		if sieve[i] {
			out = append(out, i)
		}
	}
	return out
}
