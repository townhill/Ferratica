package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Trager Ch.6, Thm 6.4 and Cor 6.5 (printed pp.283–284). At a good
// reduction to F_p the prime-to-p part of any torsion order N divides
// h_p = #Jac(F_p). For each prime l != p,q take the smaller valuation
// of h_p and h_q. For l=p use h_q alone and for l=q use h_p alone.
// Taking just gcd(h_p,h_q) could discard genuine p- or q-torsion.
func mixedJacobianBound(hp, hq *big.Int, p, q int64) *big.Int {
	common := new(big.Int).GCD(nil, nil, hp, hq)
	b := new(big.Int).Set(common)
	for _, pair := range []struct {
		prime int64
		order *big.Int
	}{{p, hq}, {q, hp}} {
		l := big.NewInt(pair.prime)
		extra := new(big.Int).Quo(pair.order, common)
		for new(big.Int).Mod(extra, l).Sign() == 0 {
			b.Mul(b, l)
			extra.Quo(extra, l)
		}
	}
	return b
}

// We specialize the smooth curve, not a divisor formula. Every torsion
// section of its Jacobian specializes injectively at good characteristic
// zero places, even if a particular formula for its support has a pole.
// Evaluate parameters one at a time. A nonzero final leading coefficient
// and discriminant imply that neither vanished at any intermediate step.
// All principality tests are back over the original function field.
func (c *MixedRadicalCurve) jacobianTorsion(D *mxDivisor) (*MixedTorsionResult, bool, error) {
	if c.genus < 1 || !c.regular || !c.F.coprime(c.g, mxDerivative(c.g)) {
		return nil, false, nil
	}
	// If fewer than two eligible characteristics fit the point
	// counter, changing the specialization cannot help.
	eligible := 0
	for q := int64(3); eligible < 2; q += 2 {
		if !mxIsPrime(q) || int64(c.n)%q == 0 || !c.F.primeHasDegreeOneValuation(q) {
			continue
		}
		if new(big.Int).Exp(big.NewInt(q), big.NewInt(int64(c.genus)), nil).Cmp(big.NewInt(maxJacobianPointFieldSize)) > 0 {
			return nil, false, nil
		}
		eligible++
	}
	// Smooth affine model, with the normalized places at infinity.
	// Use the existing exact point counter. Its field-size guard and
	// unavailable specializations pass control to the normalized counter.
	for j := range mxSpecializationCandidates {
		if j > 0 && len(c.params) == 0 {
			break
		}
		spec, g, valid := c.specializedRadicand(j)
		if !valid {
			continue
		}
		var p int64
		var hp *big.Int
		for q := int64(3); ; q += 2 {
			if !mxIsPrime(q) {
				continue
			}
			if new(big.Int).Exp(big.NewInt(q), big.NewInt(int64(c.genus)), nil).Cmp(big.NewInt(maxJacobianPointFieldSize)) > 0 {
				break
			}
			// Over a number field of constants the reduction is by a valuation with residue
			// field F_q (mixed_divisor_field.go; Trager Ch.6 §6.3, p.284).
			if !c.F.primeHasDegreeOneValuation(q) {
				continue
			}
			hq, ok := c.jacobianOrderModP(g, q)
			if !ok || hq.Sign() <= 0 {
				continue
			}
			if hp == nil {
				p, hp = q, hq
				continue
			}
			b := mixedJacobianBound(hp, hq, p, q)
			// Over a number field of constants each principality test below is an elimination in
			// k_E, far dearer than a point count, so further primes are spent on the bound first.
			further := ""
			if c.F != nil {
				b, further = c.refineJacobianBound(g, b, [2]int64{p, q}, [2]*big.Int{hp, hq})
				var across string
				b, across = c.refineJacobianBoundAcross(j, b)
				further += across
			}
			if !b.IsInt64() || int64(int(b.Int64())) != b.Int64() {
				continue
			}
			reason := fmt.Sprintf("Trager Thm 6.4, Cor 6.5: at %v the Jacobian orders %s mod %d and %s mod %d%s force any torsion order to divide %s%s", spec, hp, p, hq, q, further, b, c.F.reductionNote())
			result := &MixedTorsionResult{Specialization: spec, Primes: [2]int64{p, q}, Reason: reason}
			// Divisors are sorted. The first principal one is the order.
			// Unknown is never counted as a proof of non-principality.
			for _, m := range divisorsInt64(b.Int64()) {
				if m == 1 {
					continue
				} // already proved non-principal
				if !D.canScale(int(m)) {
					return nil, false, nil
				}
				scaled := D.scaled(int(m))
				test, err := c.decidePrincipalResolved(scaled)
				if err != nil {
					return nil, false, err
				}
				if test.Status != MixedPrincipal && test.Status != MixedNotPrincipal {
					return nil, false, nil
				}
				if test.Status == MixedPrincipal {
					result.Status, result.Order, result.Generator = MixedTorsionFinite, int(m), test.Generator
					result.Reason += fmt.Sprintf("; first principal multiple %d", m)
					return result, true, nil
				}
			}
			result.Status = MixedTorsionInfinite
			result.Reason += "; none of the divisors gives a principal multiple in the original field"
			return result, true, nil
		}
	}
	return nil, false, nil
}

// specializedRadicand substitutes the j-th candidates for the parameters. It returns the
// specialization and the radicand as a polynomial in θ; ok=false when a coefficient is undefined
// there, the degree drops, or the specialized radicand is not squarefree.
func (c *MixedRadicalCurve) specializedRadicand(j int) (map[string]*big.Rat, *polynomial.PolyMV, bool) {
	spec := map[string]*big.Rat{}
	for i, v := range c.params {
		spec[v] = big.NewRat(mxSpecializationCandidates[(j+i)%len(mxSpecializationCandidates)], 1)
	}
	t := polynomial.NewPolyVar(c.thetaVar)
	g := polynomial.NewPolyConst(new(big.Rat))
	specialized := make(mxPoly, c.delta+1)
	for i := c.delta; i >= 0; i-- {
		a, why := parametricEvalRationalFunc(c.g[i], spec)
		if why != "" || (i == c.delta && a.Sign() == 0) {
			return nil, nil, false
		}
		specialized[i] = polynomial.NewRationalConst(a)
		g = g.Mul(t).Add(polynomial.NewPolyConst(a))
	}
	if !c.F.coprime(specialized, mxDerivative(specialized)) {
		return nil, nil, false
	}
	return spec, g, true
}

// mixedJacobianFurtherPrimes bounds the primes refineJacobianBound adds to the first two.
const mixedJacobianFurtherPrimes = 4

// mixedJacobianFurtherSpecializations bounds the specializations refineJacobianBoundAcross adds
// to the first.
const mixedJacobianFurtherSpecializations = 3

// refineJacobianBoundAcross intersects the bound b of the specialization `first` with the bounds
// at further specializations of the parameters, until it is 1 or
// mixedJacobianFurtherSpecializations of them are spent. The torsion of the Jacobian over k
// injects at EVERY specialization with good reduction, as at the first (Trager Thm 6.4: the
// residue field has characteristic 0), so a torsion order divides the bound of each one. One
// specialization can be unlucky: y² = θ³ + x²θ² − 3 has the point (−1, 0) of order 2 at x = 2,
// and none over Q(x).
func (c *MixedRadicalCurve) refineJacobianBoundAcross(first int, b *big.Int) (*big.Int, string) {
	one := big.NewInt(1)
	note := ""
	if len(c.params) == 0 {
		return b, note
	}
	used := 0
	for j := first + 1; j < len(mxSpecializationCandidates) && used < mixedJacobianFurtherSpecializations && b.Cmp(one) > 0; j++ {
		spec, g, valid := c.specializedRadicand(j)
		if !valid {
			continue
		}
		var primes [2]int64
		var orders [2]*big.Int
		found := 0
		for q := int64(3); found < 2; q += 2 {
			if !mxIsPrime(q) {
				continue
			}
			if new(big.Int).Exp(big.NewInt(q), big.NewInt(int64(c.genus)), nil).Cmp(big.NewInt(maxJacobianPointFieldSize)) > 0 {
				break
			}
			if !c.F.primeHasDegreeOneValuation(q) {
				continue
			}
			hq, ok := c.jacobianOrderModP(g, q)
			if !ok || hq.Sign() <= 0 {
				continue
			}
			primes[found], orders[found] = q, hq
			found++
		}
		if found < 2 {
			continue
		}
		used++
		bj, further := c.refineJacobianBound(g, mixedJacobianBound(orders[0], orders[1], primes[0], primes[1]), primes, orders)
		b = new(big.Int).GCD(nil, nil, b, bj)
		note += fmt.Sprintf("; at %v %s mod %d and %s mod %d%s", spec, orders[0], primes[0], orders[1], primes[1], further)
	}
	return b, note
}

// refineJacobianBound intersects the bound of the primes p, q with the bounds of the pairs
// (p, r) and (q, r) for further good primes r, until it is 1 or mixedJacobianFurtherPrimes
// primes are spent. A torsion order divides mixedJacobianBound of EVERY pair of good primes, so
// it divides their gcd. It returns the bound and the orders used, for the certificate.
func (c *MixedRadicalCurve) refineJacobianBound(g *polynomial.PolyMV, b *big.Int, primes [2]int64, orders [2]*big.Int) (*big.Int, string) {
	one := big.NewInt(1)
	note := ""
	used := 0
	for r := primes[1] + 2; used < mixedJacobianFurtherPrimes && b.Cmp(one) > 0; r += 2 {
		if !mxIsPrime(r) {
			continue
		}
		if new(big.Int).Exp(big.NewInt(r), big.NewInt(int64(c.genus)), nil).Cmp(big.NewInt(maxJacobianPointFieldSize)) > 0 {
			break
		}
		if !c.F.primeHasDegreeOneValuation(r) {
			continue
		}
		hr, ok := c.jacobianOrderModP(g, r)
		if !ok || hr.Sign() <= 0 {
			continue
		}
		used++
		for i := range primes {
			b = new(big.Int).GCD(nil, nil, b, mixedJacobianBound(orders[i], hr, primes[i], r))
		}
		note += fmt.Sprintf(", %s mod %d", hr, r)
	}
	return b, note
}

// The point counter returns arbitrary precision orders, while the
// Riemann–Roch routines represent divisor coefficients by machine ints.
func (D *mxDivisor) canScale(m int) bool {
	limit := int(^uint(0)>>1) / m
	fits := func(gs []*mxGroup) bool {
		for _, g := range gs {
			if g.degree <= 0 || g.coeff < -(limit/g.degree) || g.coeff > limit/g.degree {
				return false
			}
		}
		return true
	}
	for _, gs := range D.finite {
		if !fits(gs) {
			return false
		}
	}
	return D.degree == 0 && fits(D.infinite)
}

// At an odd good prime p not dividing n, the affine model is smooth
// since g is squarefree. For e=gcd(n,d), the normalized fibre at infinity
// is parametrized by the e-th roots of lc(g): the unit y^(n/e)/θ^(d/e)
// has precisely those residue values (the Kummer place decomposition).
// The fibre is étale in the residue value since p does not divide e.
func (c *MixedRadicalCurve) jacobianOrderModP(g *polynomial.PolyMV, p int64) (*big.Int, bool) {
	if c.n == 2 {
		return hyperellipticJacobianOrderModP(g, c.thetaVar, c.genus, p)
	}
	if int64(c.n)%p == 0 {
		return nil, false
	}
	coeffs, d, ok := integerCoeffsModP(g, c.thetaVar, p)
	if !ok || d != c.delta || !isSquarefreeModP(coeffs, p) {
		return nil, false
	}
	e := gcdInt(c.n, d)
	counts := make([]*big.Int, c.genus+1)
	size := int64(1)
	for k := 1; k <= c.genus; k++ {
		if size > maxJacobianPointFieldSize/p {
			return nil, false
		}
		size *= p
		modulus, ok := irreducibleModPForPointCount(p, k)
		if !ok {
			return nil, false
		}
		affine, ok := radicalAffineCountFpk(coeffs, modulus, p, c.n)
		if !ok {
			return nil, false
		}
		roots := int64(gcdInt(e, int(size-1)))
		if powModInt(coeffs[d], (size-1)/roots, p) == 1 {
			affine += roots
		}
		counts[k] = big.NewInt(affine)
	}
	return jacobianOrderFromPointCounts(counts, p)
}
