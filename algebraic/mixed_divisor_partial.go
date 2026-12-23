package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// At P^m || g put h=gcd(n,m), e=n/h, s=m/h. The normalized
// residue generator W=y^e/P^s satisfies W^h=g/P^m, a unit at P.
// On the reciprocal chart replace y by Y=y/θ^c, P by 1/θ and
// g/P^m by ghat. A factor over a partially ramified place is always
// read in W. Its degree counts the places, e counts ramification.
func (c *MixedRadicalCurve) resolvePartial(inf bool, P mxPoly, m int, u mxPoly, groups []MixedPlaceGroup) ([]*mxGroup, error) {
	residue := *c
	residue.n = gcdInt(c.n, m)
	gs, err := residue.resolveUnramified(inf, P, c.F.mod(u, P), groups)
	if err != nil {
		return nil, err
	}
	for _, g := range gs {
		g.kind = mxPartiallyRamified
		g.m = m
		g.unit = u
	}
	return gs, nil
}

// Write i=a+e j. In the integral basis the contribution with index
// i is a unit denominator times (y^a/P^floor(am/n)) W^j. The e
// outside factors have distinct valuations mod e, so there can be
// cancellation only inside one W-polynomial. Each block is thus an
// unramified congruence over W, to precision ceil((t−a*s mod e)/e).
func (c *MixedRadicalCurve) partialConditions(g *mxGroup, t int, Dfull []mxPoly, bound, offset []int, cols int) ([][]*polynomial.RationalFunc, error) {
	h := gcdInt(c.n, g.m)
	e, s := c.n/h, g.m/h
	local := &MixedRadicalCurve{F: c.F, n: h, g: g.unit, ghat: g.unit, d: make([]mxPoly, h)}
	var rows [][]*polynomial.RationalFunc
	for a := 0; a < e; a++ {
		depth := ceilDivInt(t-(a*s)%e, e)
		if depth <= 0 {
			continue
		}
		bs, os, degs := make([]int, h), make([]int, h), make([]int, h)
		dens := make([]mxPoly, h)
		for j := 0; j < h; j++ {
			i := a + e*j
			bs[j], os[j] = bound[i], offset[i]
			if g.infinite {
				dens[j] = Dfull[i]
				degs[j] = mxDeg(Dfull[i])
			} else {
				var ok bool
				local.d[j], ok = c.F.exactDiv(c.d[i], c.F.pow(g.P, i*g.m/c.n))
				if !ok {
					return nil, fmt.Errorf("invalid ramified basis denominator")
				}
			}
		}
		var block [][]*polynomial.RationalFunc
		var err error
		if g.infinite {
			block, err = local.infinityConditions(g, depth, dens, degs, bs, os, cols)
		} else {
			block, err = local.unramifiedConditions(g, depth, bs, os, cols)
		}
		if err != nil {
			return nil, err
		}
		rows = append(rows, block...)
	}
	return rows, nil
}

// Independently test the required inequalities on u and 1/u. The
// numerator is given in the power basis, so retain P^floor(im/n)
// in each W coefficient. At infinity reverse the numerator first.
func (c *MixedRadicalCurve) checkPartial(g *mxGroup, P mxPoly, x *mxElem, mu, sign int) bool {
	h := gcdInt(c.n, g.m)
	e, s := c.n/h, g.m/h
	local := &MixedRadicalCurve{F: c.F, n: h}
	if g.infinite {
		mu = 0
		for i, v := range x.A {
			if !mxIsZero(v) {
				mu = max(mu, mxDeg(v)+c.rho[i]-mxDeg(x.den))
			}
		}
	}
	for a := 0; a < e; a++ {
		depth := ceilDivInt(sign*g.coeff+e*mu-(a*s)%e, e)
		if depth <= 0 {
			continue
		}
		B := make([]mxPoly, h)
		for j := range B {
			i := a + e*j
			if mxIsZero(x.A[i]) {
				continue
			}
			if g.infinite {
				shift := mu + mxDeg(x.den) - mxDeg(x.A[i]) - c.rho[i]
				B[j] = c.F.mul(c.F.pow(P, shift), mxReverse(x.A[i], mxDeg(x.A[i])))
			} else {
				B[j] = c.F.mul(c.F.pow(g.P, i*g.m/c.n), x.A[i])
			}
		}
		if v, _ := local.unramifiedGroupMin(P, g.T, B, g.unit, depth); v < depth {
			return false
		}
	}
	return true
}
