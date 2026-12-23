package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Slow path for Trager Ch.6 §§6.2–6.3 (printed pp.282–284).
// Preserve the degree of every squarefree layer and separability of
// their product. Then the tame ramification data (and hence genus)
// are unchanged, even when the plane model itself is singular.
// The support of the divisor need not specialize: we use only the
// Jacobian orders and do every principality test in characteristic 0.
type mxGoodModel struct {
	point  map[string]*big.Rat
	layers []hzPoly
	lc     *big.Rat
}

// Bad specializations lie on a proper algebraic subset. Enumerate
// increasing boxes of integer points, visiting the boundary once.
func (c *MixedRadicalCurve) goodModel() *mxGoodModel {
	point := map[string]*big.Rat{}
	try := func() *mxGoodModel {
		lc, why := parametricEvalRationalFunc(mxLC(c.g), point)
		if why != "" || lc.Sign() == 0 {
			return nil
		}
		layers := make([]hzPoly, len(c.sqf))
		support := hzInt(1)
		for i, p := range c.sqf {
			layers[i] = make(hzPoly, len(p))
			for j, v := range p {
				t, why := parametricEvalRationalFunc(v, point)
				if why != "" {
					return nil
				}
				layers[i][j] = t
			}
			if hzDeg(layers[i]) != mxDeg(p) {
				return nil
			}
			support = hzMul(support, layers[i])
		}
		if hzDeg(hzGCD(support, mrPolynomialDerivative(support))) != 0 {
			return nil
		}
		return &mxGoodModel{point, layers, lc}
	}
	if len(c.params) == 0 {
		return try()
	}
	var visit func(int, int64, bool) *mxGoodModel
	visit = func(i int, b int64, edge bool) *mxGoodModel {
		if i == len(c.params) {
			if edge {
				return try()
			}
			return nil
		}
		for t := int64(1); t <= b; t++ {
			point[c.params[i]] = big.NewRat(t, 1)
			if m := visit(i+1, b, edge || t == b); m != nil {
				return m
			}
		}
		return nil
	}
	for b := int64(1); b > 0; b++ {
		if m := visit(0, b, false); m != nil {
			return m
		}
	}
	return nil
}

func (m *mxGoodModel) reduction(p int64) (*polynomial.PolyModP, bool) {
	lc, ok := mxRatModP(m.lc, p)
	if !ok || lc == 0 {
		return nil, false
	}
	F := big.NewInt(p)
	g := polynomial.NewPolyModP([]*big.Int{big.NewInt(lc)}, F)
	support := polynomial.NewPolyModP([]*big.Int{big.NewInt(1)}, F)
	for j, h := range m.layers {
		a := make([]*big.Int, len(h))
		for i, c := range h {
			t, ok := mxRatModP(c, p)
			if !ok {
				return nil, false
			}
			a[i] = big.NewInt(t)
		}
		layer := polynomial.NewPolyModP(a, F)
		if layer.Degree() != hzDeg(h) {
			return nil, false
		}
		var err error
		support, err = support.Mul(layer)
		if err != nil {
			return nil, false
		}
		for i := 0; i <= j; i++ {
			g, err = g.Mul(layer)
			if err != nil {
				return nil, false
			}
		}
	}
	coeff := make([]int64, len(support.Coeffs))
	for i, t := range support.Coeffs {
		coeff[i] = t.Int64()
	}
	return g, isSquarefreeModP(coeff, p)
}

// Stream closed points of the base P¹ in increasing degree, without
// allocating a table of p^g field elements. For a prime P of degree d
// and m=ord_P(g), the normalized fibre consists of the solutions of
// W^gcd(n,m)=g/P^m mod P. Over F_(p^k) with d|k each such solution
// contributes d points. The same computation at infinity uses m=−deg g
// and lc(g). Newton identities recover the Jacobian order from N_1..N_g.
func (c *MixedRadicalCurve) normalizedOrder(g *polynomial.PolyModP) (*big.Int, bool) {
	p := g.P
	counts := make([]*big.Int, c.genus+1)
	sizes := make([]*big.Int, c.genus+1)
	for k := 1; k <= c.genus; k++ {
		counts[k] = new(big.Int)
		sizes[k] = new(big.Int).Sub(new(big.Int).Exp(p, big.NewInt(int64(k)), nil), big.NewInt(1))
	}
	add := func(P, u *polynomial.PolyModP, m int) bool {
		d := P.Degree()
		h := big.NewInt(int64(gcdInt(c.n, m)))
		for k := d; k <= c.genus; k += d {
			r := new(big.Int).GCD(nil, nil, h, sizes[k])
			t, err := u.PowMod(new(big.Int).Quo(sizes[k], r), P)
			if err != nil || t.IsZero() {
				return false
			}
			if t.Degree() == 0 && t.Coeffs[0].Cmp(big.NewInt(1)) == 0 {
				counts[k].Add(counts[k], new(big.Int).Mul(r, big.NewInt(int64(d))))
			}
		}
		return true
	}
	X := polynomial.NewPolyModP([]*big.Int{nil, big.NewInt(1)}, p)
	if !add(X, polynomial.NewPolyModP([]*big.Int{g.Coeffs[g.Degree()]}, p), g.Degree()) {
		return nil, false
	}
	for d := 1; d <= c.genus; d++ {
		digits := make([]*big.Int, d+1)
		for i := range digits {
			digits[i] = new(big.Int)
		}
		digits[d].SetInt64(1)
		for {
			P := polynomial.NewPolyModP(digits, p)
			prime, err := polynomial.IsIrreducibleModP(P)
			if err != nil {
				return nil, false
			}
			if prime {
				q := g
				for m := 0; ; m++ {
					a, r, err := q.Div(P)
					if err != nil {
						return nil, false
					}
					if !r.IsZero() {
						if !add(P, r, m) {
							return nil, false
						}
						break
					}
					q = a
				}
			}
			j := 0
			for ; j < d; j++ {
				digits[j].Add(digits[j], big.NewInt(1))
				if digits[j].Cmp(p) < 0 {
					break
				}
				digits[j].SetInt64(0)
			}
			if j == d {
				break
			}
		}
	}
	return jacobianOrderFromPointCounts(counts, p.Int64())
}

// D has already failed the principal test. The good-reduction bound
// gives the complete list of remaining candidates, including the
// residue-characteristic parts. A failed computation is never a proof.
func (c *MixedRadicalCurve) normalizedTorsion(D *mxDivisor) (*MixedTorsionResult, error) {
	unknown := func(reason string) (*MixedTorsionResult, error) {
		return &MixedTorsionResult{Status: MixedTorsionUndecided, Reason: reason}, nil
	}
	if !c.regular || c.genus < 1 {
		return unknown("no geometrically integral positive-genus model")
	}
	m := c.goodModel()
	if m == nil {
		return unknown("failed to specialize the squarefree layers")
	}
	var p int64
	var hp *big.Int
	for q := int64(3); q > 0; q += 2 {
		if int64(c.n)%q == 0 || !mxIsPrime(q) || !c.F.primeHasDegreeOneValuation(q) {
			continue
		}
		g, ok := m.reduction(q)
		if !ok || g.Degree() != c.delta {
			continue
		}
		hq, ok := c.normalizedOrder(g)
		if !ok || hq.Sign() <= 0 {
			return unknown("the normalized point count could not be verified")
		}
		if hp == nil {
			p, hp = q, hq
			continue
		}
		b := mixedJacobianBound(hp, hq, p, q)
		res := &MixedTorsionResult{Primes: [2]int64{p, q}, Specialization: m.point,
			Reason: fmt.Sprintf("Trager 6.4–6.5 on the normalization at %v gives orders %s and %s modulo %d and %d. Any torsion order divides %s.%s", m.point, hp, hq, p, q, b, c.F.reductionNote())}
		// The divisor representation uses machine coefficients. Even if
		// the bound is larger, try all representable candidates in order.
		test := func(k int) (bool, error) {
			if !D.canScale(k) {
				res.Reason += " Divisor coefficients exceed the representation."
				return true, nil
			}
			ans, err := c.decidePrincipalResolved(D.scaled(k))
			if err != nil {
				return true, err
			}
			if ans.Status == MixedNotPrincipal {
				return false, nil
			}
			if ans.Status == MixedPrincipal {
				res.Status, res.Order, res.Generator = MixedTorsionFinite, k, ans.Generator
				res.Reason += fmt.Sprintf(" The least principal multiple is %d.", k)
			} else {
				res.Reason += " " + ans.Reason
			}
			return true, nil
		}
		if b.IsInt64() && int64(int(b.Int64())) == b.Int64() {
			for _, k := range divisorsInt64(b.Int64()) {
				if k == 1 {
					continue
				}
				if done, err := test(int(k)); done {
					return res, err
				}
			}
			res.Status = MixedTorsionInfinite
			res.Reason += " Every candidate failed the exact principality test."
			return res, nil
		}
		for k := 2; k > 0 && D.canScale(k); k++ {
			if new(big.Int).Mod(b, big.NewInt(int64(k))).Sign() == 0 {
				if done, err := test(k); done {
					return res, err
				}
			}
		}
		return unknown("the remaining divisors of the bound exceed the coefficient range")
	}
	return unknown("exhausted representable residue characteristics")
}
