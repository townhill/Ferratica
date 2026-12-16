// algebraic/mixed_divisor_torsion.go
//
// Torsion of a degree-zero divisor class on the mixed-case curve y^n = g over k = Q(params)
// (Bronstein 1990, Props 1.16-1.17 pp.129-130 and Prop 2.13 p.142: the log part needs some
// n_i > 0 with n_i·D_i principal, or a proof that none exists).
//
// ROUTES.
//
//   - Principal D: order 1 (mixed_divisor_principality.go).
//   - Genus 0 (with k the full constant field): every degree-0 divisor is principal (Riemann's
//     theorem, Stichtenoth Thm 1.5.17, p.31), so the first route always answers.
//   - Genus 1, y^2 = cubic, support on places of degree one or whole fibers: the elliptic route
//     below decides the order completely.
//   - For squarefree radical curves use the Jacobian orders of two
//     good reductions (mixed_jacobian_order.go). If the point count or
//     specialization is unavailable, or the radicand has repeated roots,
//     keep the positive-only search. Exhaustion proves nothing.
//
// THE ELLIPTIC ROUTE (Silverman, The Arithmetic of Elliptic Curves, 2nd ed.):
//
//  1. y^2 = aθ^3 + bθ^2 + cθ + e becomes Y^2 = X^3 + A·X + B by X = aθ + b/3, Y = a·y, with
//     A = ac − b^2/3, B = 2b^3/27 − abc/3 + a^2·e; the place at infinity (totally ramified,
//     degree one) is O. A divisor D of degree 0 supported on places of degree one is principal iff
//     Σ [n_P]P = O (Cor III.3.5, p.63, over the algebraic closure; Stichtenoth Thm 3.6.3(f)
//     brings principality back to k, whose full constant field is k by Cor 3.7.4). A whole fiber
//     over P is div(P(θ)) + 2·deg P·O, so it contributes O. Hence the order of [D] is the order
//     of Q = Σ [n_P]P in E(k).
//  2. Specialize the parameters to integers x0 where A, B and Q are regular and
//     Δ(x0) = 4A^3 + 27B^2 ≠ 0. For one parameter this is the reduction at the discrete valuation
//     x − x0 of k, whose completion Q((x − x0)) has residue field Q of characteristic 0; for
//     several it is a composite of such reductions (Trager §6.3, p.284). The model is integral
//     with unit discriminant, so the reduction is good (Remark VII.1.1, p.186), reduction is a
//     homomorphism (Prop VII.2.1, p.187), and it is injective on E(K)[m] for every m prime to the
//     residue characteristic 0, i.e. on all torsion (Prop VII.3.1(b), p.192). So if Q has finite
//     order N, Q0 = Q(x0) ∈ E0(Q) has order exactly N.
//  3. Reduce Q0 at two primes p ≠ q >= 5 of good reduction where Q0 is integral, with orders
//     o_p, o_q in E0(F_p), E0(F_q). Prop VII.3.1(b) again (now over Q_p) gives
//     ord(Q0) = o_p·p^i = o_q·q^j when Q0 is torsion (Bronstein Prop 1.17; Silverman
//     Example VII.3.3.2 is the same two-prime argument). This has at most one solution N. No
//     solution proves Q0, hence Q, of infinite order.
//  4. Otherwise Q has finite order iff [N]Q = O in E(k), checked by exact group law over k
//     (Group Law Algorithm III.2.3, pp.53-54). If [N]Q ≠ O, Q has infinite order: a finite order
//     would equal ord(Q0) = N. If [N]Q = O, the order is N, and the generator of N·D comes from the
//     exact Riemann-Roch computation, verified exactly.
package algebraic

import (
	"fmt"
	"math/big"
	"sort"

	"ferratica/polynomial"
)

// MixedTorsionSearchBound caps the positive-only search for a principal multiple outside the
// good-reduction routes. CLAUDE.md §7 override: a budget, not a bound on torsion orders; exhausting it is
// an undecided verdict.
const MixedTorsionSearchBound = 12

// MixedTorsionStatus is the outcome of DecideTorsion.
type MixedTorsionStatus int

const (
	// MixedTorsionUndecided is a decline: no verdict.
	MixedTorsionUndecided MixedTorsionStatus = iota
	// MixedTorsionFinite means Order·D = div(Generator) and no smaller positive multiple is principal.
	MixedTorsionFinite
	// MixedTorsionInfinite means no positive multiple of D is principal (proved).
	MixedTorsionInfinite
)

func (s MixedTorsionStatus) String() string {
	switch s {
	case MixedTorsionFinite:
		return "finite order"
	case MixedTorsionInfinite:
		return "infinite order"
	default:
		return "undecided"
	}
}

// MixedTorsionResult is the verdict of DecideTorsion. The specialization, primes and reduced
// orders record the certificate of an elliptic-route decision.
type MixedTorsionResult struct {
	Status         MixedTorsionStatus
	Order          int
	Generator      *AlgebraicFunction
	Reason         string
	Specialization map[string]*big.Rat
	Primes         [2]int64
	ReducedOrders  [2]int64
}

// DecideTorsion decides whether some positive multiple of the degree-zero divisor D is principal.
func (c *MixedRadicalCurve) DecideTorsion(groups []MixedPlaceGroup) (*MixedTorsionResult, error) {
	D, err := c.resolveDivisor(groups)
	if err != nil {
		return nil, err
	}
	if D.degree != 0 {
		return nil, fmt.Errorf("%w: deg D = %d", ErrMixedDivisorNonzeroDegree, D.degree)
	}
	first, err := c.decidePrincipalResolved(D)
	if err != nil {
		return nil, err
	}
	switch first.Status {
	case MixedPrincipal:
		return &MixedTorsionResult{Status: MixedTorsionFinite, Order: 1, Generator: first.Generator,
			Reason: "D is principal"}, nil
	case MixedPrincipalityUndecided:
		return &MixedTorsionResult{Status: MixedTorsionUndecided, Reason: first.Reason}, nil
	}
	if c.genus == 1 && c.n == 2 && c.delta == 3 {
		res, decided, err := c.ellipticTorsion(D)
		if err != nil {
			return nil, err
		}
		if decided {
			return res, nil
		}
	}
	if res, decided, err := c.jacobianTorsion(D); decided || err != nil {
		return res, err
	}
	if res, decided, err := c.fibreTorsion(D); decided || err != nil {
		return res, err
	}
	return c.searchPrincipalMultiple(D, 2, MixedTorsionSearchBound)
}

func (c *MixedRadicalCurve) searchPrincipalMultiple(D *mxDivisor, from, to int) (*MixedTorsionResult, error) {
	for k := from; k <= to; k++ {
		res, err := c.decidePrincipalResolved(D.scaled(k))
		if err != nil {
			return nil, err
		}
		switch res.Status {
		case MixedPrincipal:
			return &MixedTorsionResult{Status: MixedTorsionFinite, Order: k, Generator: res.Generator,
				Reason: fmt.Sprintf("%d·D is principal and no smaller positive multiple is", k)}, nil
		case MixedPrincipalityUndecided:
			return &MixedTorsionResult{Status: MixedTorsionUndecided,
				Reason: fmt.Sprintf("principality of %d·D undecided: %s", k, res.Reason)}, nil
		}
	}
	return &MixedTorsionResult{Status: MixedTorsionUndecided,
		Reason: fmt.Sprintf("no multiple k·D with k <= %d is principal; search budget exhausted "+
			"(CLAUDE.md §7), not a proof of infinite order", to)}, nil
}

// mxECPoint is a point of Y^2 = X^3 + A·X + B over k, or O.
type mxECPoint struct {
	X, Y *polynomial.RationalFunc
	inf  bool
}

func mxECAdd(P, Q mxECPoint, A *polynomial.RationalFunc) mxECPoint {
	if P.inf {
		return Q
	}
	if Q.inf {
		return P
	}
	var lam *polynomial.RationalFunc
	if mxRFEqual(P.X, Q.X) {
		if mxRFZero(P.Y.Add(Q.Y)) {
			return mxECPoint{inf: true}
		}
		// Same X and Y ≠ −Y': Q = P (characteristic 0), tangent slope.
		num := P.X.Mul(P.X).Mul(mxRatConst(3)).Add(A)
		lam = num.Div(P.Y.Mul(mxRatConst(2)))
	} else {
		lam = Q.Y.Sub(P.Y).Div(Q.X.Sub(P.X))
	}
	x3 := lam.Mul(lam).Sub(P.X).Sub(Q.X)
	y3 := lam.Mul(P.X.Sub(x3)).Sub(P.Y)
	return mxECPoint{X: x3, Y: y3}
}

func mxECNeg(P mxECPoint) mxECPoint {
	if P.inf {
		return P
	}
	return mxECPoint{X: P.X, Y: P.Y.Neg()}
}

func mxECMul(k int64, P mxECPoint, A *polynomial.RationalFunc) mxECPoint {
	if k < 0 {
		k, P = -k, mxECNeg(P)
	}
	acc := mxECPoint{inf: true}
	for ; k > 0; k >>= 1 {
		if k&1 == 1 {
			acc = mxECAdd(acc, P, A)
		}
		P = mxECAdd(P, P, A)
	}
	return acc
}

// ellipticModel is y^2 = g(θ), deg g = 3, in short Weierstrass form.
type ellipticModel struct {
	a, b *polynomial.RationalFunc // θ-coefficients a = lc(g), b = coefficient of θ^2
	A, B *polynomial.RationalFunc
}

func (c *MixedRadicalCurve) ellipticModel() ellipticModel {
	a, b, cc, e := mxAt(c.g, 3), mxAt(c.g, 2), mxAt(c.g, 1), mxAt(c.g, 0)
	third := polynomial.NewRationalConst(big.NewRat(1, 3))
	A := a.Mul(cc).Sub(b.Mul(b).Mul(third))
	B := b.Mul(b).Mul(b).Mul(polynomial.NewRationalConst(big.NewRat(2, 27))).
		Sub(a.Mul(b).Mul(cc).Mul(third)).Add(a.Mul(a).Mul(e))
	return ellipticModel{a: a, b: b, A: A, B: B}
}

func (m ellipticModel) point(theta0, y0 *polynomial.RationalFunc) mxECPoint {
	third := polynomial.NewRationalConst(big.NewRat(1, 3))
	return mxECPoint{X: m.a.Mul(theta0).Add(m.b.Mul(third)), Y: m.a.Mul(y0)}
}

// ellipticSum maps D to Q = Σ [n_P]P; ok=false when D has a place of degree > 1 that is not
// part of a whole fiber.
func (c *MixedRadicalCurve) ellipticSum(D *mxDivisor, m ellipticModel) (mxECPoint, bool, string) {
	Q := mxECPoint{inf: true}
	for _, row := range D.finite {
		for _, grp := range row {
			if grp.coeff == 0 {
				continue
			}
			if grp.kind == mxUnramified && (grp.phi == nil || mxYDeg(grp.phi) == c.n) {
				continue // a whole fiber is div(P(θ)) + 2·deg P·O: class O
			}
			if mxDeg(grp.P) != 1 || (grp.kind == mxUnramified && mxYDeg(grp.phi) != 1) {
				return Q, false, "a place of degree > 1 that is not a whole fiber"
			}
			theta0 := mxAt(grp.P, 0).Neg()
			y0 := polynomial.NewRationalZero()
			if grp.kind == mxUnramified {
				y0 = mxAt(grp.phi[0], 0).Neg()
			}
			Q = mxECAdd(Q, mxECMul(int64(grp.coeff), m.point(theta0, y0), m.A), m.A)
		}
	}
	return Q, true, ""
}

// ellipticTorsion is the genus-1 route; decided=false declines to the bounded search.
func (c *MixedRadicalCurve) ellipticTorsion(D *mxDivisor) (*MixedTorsionResult, bool, error) {
	model := c.ellipticModel()
	Q, ok, why := c.ellipticSum(D, model)
	if !ok {
		return &MixedTorsionResult{Reason: why}, false, nil
	}
	if Q.inf {
		return &MixedTorsionResult{Status: MixedTorsionUndecided,
			Reason: "internal inconsistency: Σ[n_P]P = O but L(-D) computed as zero"}, true, nil
	}
	spec, A0, B0, Q0, ok := mxSpecializeElliptic(model, Q)
	if !ok {
		return &MixedTorsionResult{Reason: "no good specialization of the parameters found"}, false, nil
	}
	cert := &MixedTorsionResult{Specialization: spec}
	primes, orders, ok := mxTwoPrimeOrders(A0, B0, Q0)
	if !ok {
		return &MixedTorsionResult{Reason: "no two good primes found"}, false, nil
	}
	cert.Primes, cert.ReducedOrders = primes, orders
	N, compatible := mxTwoPrimeCandidate(orders[0], primes[0], orders[1], primes[1])
	if !compatible {
		cert.Status = MixedTorsionInfinite
		cert.Reason = fmt.Sprintf("orders %d mod %d and %d mod %d admit no common torsion order "+
			"(Silverman Prop VII.3.1(b))", orders[0], primes[0], orders[1], primes[1])
		return cert, true, nil
	}
	if !mxECMul(N, Q0, polynomial.NewRationalConst(A0)).inf {
		cert.Status = MixedTorsionInfinite
		cert.Reason = fmt.Sprintf("the specialized point has infinite order: [%d]Q0 ≠ O, and %d is the only "+
			"order compatible with the reductions", N, N)
		return cert, true, nil
	}
	if !mxECMul(N, Q, model.A).inf {
		cert.Status = MixedTorsionInfinite
		cert.Reason = fmt.Sprintf("[%d]Q ≠ O over k, and %d is the only order a torsion Q could have", N, N)
		return cert, true, nil
	}
	res, err := c.decidePrincipalResolved(D.scaled(int(N)))
	if err != nil {
		return nil, false, err
	}
	if res.Status != MixedPrincipal {
		cert.Status = MixedTorsionUndecided
		cert.Reason = fmt.Sprintf("internal inconsistency: [%d]Q = O but %d·D not found principal: %s", N, N, res.Reason)
		return cert, true, nil
	}
	cert.Status, cert.Order, cert.Generator = MixedTorsionFinite, int(N), res.Generator
	cert.Reason = fmt.Sprintf("Q has order %d in E(k)", N)
	return cert, true, nil
}

// mxSpecializationCandidates are the integer values tried for each parameter.
var mxSpecializationCandidates = []int64{2, 3, 5, 7, 11, 13, -2, -3, -5, -7, 17, 19}

// mxSpecializeElliptic substitutes integers for the parameters so that A, B and Q are regular and
// the discriminant does not vanish.
func mxSpecializeElliptic(m ellipticModel, Q mxECPoint) (map[string]*big.Rat, *big.Rat, *big.Rat, mxECPoint, bool) {
	vars := map[string]bool{}
	for _, r := range []*polynomial.RationalFunc{m.A, m.B, Q.X, Q.Y} {
		for v := range polyMVVars(r.Num) {
			vars[v] = true
		}
		for v := range polyMVVars(r.Den) {
			vars[v] = true
		}
	}
	names := make([]string, 0, len(vars))
	for v := range vars {
		names = append(names, v)
	}
	sort.Strings(names)
	const maxTries = 400
	idx := make([]int, len(names))
	for try := 0; try < maxTries; try++ {
		subs := map[string]*polynomial.RationalFunc{}
		spec := map[string]*big.Rat{}
		for i, v := range names {
			val := big.NewRat(mxSpecializationCandidates[idx[i]], 1)
			subs[v] = polynomial.NewRationalConst(val)
			spec[v] = val
		}
		if A0, B0, Q0, ok := mxEvalElliptic(m, Q, subs); ok {
			return spec, A0, B0, Q0, true
		}
		// advance the odometer
		k := 0
		for ; k < len(idx); k++ {
			idx[k]++
			if idx[k] < len(mxSpecializationCandidates) {
				break
			}
			idx[k] = 0
		}
		if k == len(idx) {
			break
		}
	}
	return nil, nil, nil, mxECPoint{}, false
}

func mxEvalElliptic(m ellipticModel, Q mxECPoint, subs map[string]*polynomial.RationalFunc) (*big.Rat, *big.Rat, mxECPoint, bool) {
	eval := func(r *polynomial.RationalFunc) (*big.Rat, bool) {
		v, err := substituteRationalWithMap(r, subs)
		if err != nil {
			return nil, false
		}
		return mxRFRat(v)
	}
	A0, ok1 := eval(m.A)
	B0, ok2 := eval(m.B)
	X0, ok3 := eval(Q.X)
	Y0, ok4 := eval(Q.Y)
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return nil, nil, mxECPoint{}, false
	}
	disc := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(A0, new(big.Rat).Mul(A0, A0)))
	disc.Add(disc, new(big.Rat).Mul(big.NewRat(27, 1), new(big.Rat).Mul(B0, B0)))
	if disc.Sign() == 0 {
		return nil, nil, mxECPoint{}, false
	}
	return A0, B0, mxECPoint{X: polynomial.NewRationalConst(X0), Y: polynomial.NewRationalConst(Y0)}, true
}

// mxRatModP reduces r modulo p; ok=false when p divides the denominator.
func mxRatModP(r *big.Rat, p int64) (int64, bool) {
	bp := big.NewInt(p)
	den := new(big.Int).Mod(r.Denom(), bp)
	if den.Sign() == 0 {
		return 0, false
	}
	inv := new(big.Int).ModInverse(den, bp)
	v := new(big.Int).Mod(r.Num(), bp)
	v.Mul(v, inv).Mod(v, bp)
	return v.Int64(), true
}

func mxIsPrime(p int64) bool {
	if p < 2 {
		return false
	}
	for d := int64(2); d*d <= p; d++ {
		if p%d == 0 {
			return false
		}
	}
	return true
}

// mxTwoPrimeOrders finds two primes p < q, both >= 5, of good reduction for
// Y^2 = X^3 + A0·X + B0 at which Q0 is integral, and the orders of Q0 there.
func mxTwoPrimeOrders(A0, B0 *big.Rat, Q0 mxECPoint) ([2]int64, [2]int64, bool) {
	X0, okX := mxRFRat(Q0.X)
	Y0, okY := mxRFRat(Q0.Y)
	if !okX || !okY {
		return [2]int64{}, [2]int64{}, false
	}
	var primes, orders [2]int64
	found := 0
	for p := int64(5); p < 2000 && found < 2; p++ {
		if !mxIsPrime(p) {
			continue
		}
		a, ok1 := mxRatModP(A0, p)
		b, ok2 := mxRatModP(B0, p)
		x, ok3 := mxRatModP(X0, p)
		y, ok4 := mxRatModP(Y0, p)
		if !ok1 || !ok2 || !ok3 || !ok4 {
			continue
		}
		if modFp(4*modFp(a*modFp(a*a, p), p)+27*modFp(b*b, p), p) == 0 {
			continue // bad reduction
		}
		ord, ok := ecPointOrderFp(ecPointFp{x: x, y: y}, a, b, p)
		if !ok {
			continue
		}
		primes[found], orders[found] = p, ord
		found++
	}
	return primes, orders, found == 2
}

// mxTwoPrimeCandidate returns the unique N with N = oP·p^i = oQ·q^j (i, j >= 0), or ok=false when
// none exists. Writing oP = p^α·q^β·r1 and oQ = p^γ·q^δ·r2 (r1, r2 prime to pq), a solution
// needs r1 = r2, γ >= α and β >= δ, and is then N = oP·p^(γ−α).
func mxTwoPrimeCandidate(oP, p, oQ, q int64) (int64, bool) {
	if oP <= 0 || oQ <= 0 || p == q {
		return 0, false
	}
	split := func(v int64) (int, int, int64) {
		a, b := 0, 0
		for v%p == 0 {
			v /= p
			a++
		}
		for v%q == 0 {
			v /= q
			b++
		}
		return a, b, v
	}
	alpha, beta, r1 := split(oP)
	gamma, delta, r2 := split(oQ)
	if r1 != r2 || gamma < alpha || beta < delta {
		return 0, false
	}
	N := oP
	for i := alpha; i < gamma; i++ {
		N *= p
	}
	return N, true
}

// fibreTorsion obtains an annihilator without enumerating a large
// finite field. Write d=deg g. Suppose P=θ−a and g−g(a)=lc(g) P^d.
// Over the algebraic closure, each point A=(a,b) with b^n=g(a)≠0
// has div(y−b)=d A−(y)_∞. This follows by taking the product over b:
// the other n−1 factors are units at A. Thus d kills all degree-zero
// combinations of those points, also with a uniform infinity part
// since y has the same order at every infinity. The argument is
// independent of splitting over k. Check the minimal order and recover
// a generator by Riemann–Roch over k on the divisors of d.
func (c *MixedRadicalCurve) fibreTorsion(D *mxDivisor) (*MixedTorsionResult, bool, error) {
	if !c.regular || c.delta < 2 || !D.canScale(c.delta) {
		return nil, false, nil
	}
	for _, g := range D.infinite {
		if g.coeff != D.infinite[0].coeff {
			return nil, false, nil
		}
	}
	support := false
	for _, row := range D.finite {
		for _, g := range row {
			if g.coeff == 0 {
				continue
			}
			if g.kind != mxUnramified || mxDeg(g.P) != 1 {
				return nil, false, nil
			}
			value := mxMod(c.g, g.P)
			if mxDeg(value) != 0 || !mxIsZero(mxMod(mxSub(c.g, value), mxPow(g.P, c.delta))) {
				return nil, false, nil
			}
			support = true
		}
	}
	if !support {
		return nil, false, nil
	}
	for _, m := range divisorsInt64(int64(c.delta)) {
		if m == 1 {
			continue
		}
		test, err := c.decidePrincipalResolved(D.scaled(int(m)))
		if err != nil {
			return nil, false, err
		}
		if test.Status == MixedPrincipal {
			return &MixedTorsionResult{Status: MixedTorsionFinite, Order: int(m), Generator: test.Generator,
				Reason: fmt.Sprintf("the divisors of y−b on the support show that the order divides %d. The least principal multiple is %d", c.delta, m)}, true, nil
		}
		if test.Status != MixedNotPrincipal {
			return nil, false, nil
		}
	}
	// An inconsistent bound cannot provide a negative certificate.
	return nil, false, nil
}
