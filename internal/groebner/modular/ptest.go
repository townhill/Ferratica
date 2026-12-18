package modular

import (
	"math/big"
	"slices"
)

// pTest is pTestSB (Idrees-Pfister-Steidel p.675), in a stronger form: the candidate reduced modulo
// q, after dropping the terms that vanish, must equal the reduced basis modulo q exactly (the same
// number of elements, the same monomials, the same coefficients). IPS asks only that the reduction
// be a Gröbner basis of I_q; for a correct candidate and a lucky q the two agree by Pauer Prop 6.1
// (p.481). The prime q must not be one the candidate was built from (the caller passes primes of
// the batch that has not been folded in), must divide no input coefficient (IPS p.675), and must
// divide no denominator of the candidate; otherwise it is not a witness and the test fails.
//
// A pass is evidence, not a proof: see the package documentation.
func (c *class) pTest(res modResult) bool {
	if res.inputZero || len(res.basis) != len(c.elems) {
		return false
	}
	return c.par.forEach(len(c.elems), c.termCount(), func(i int, _ *scratch) bool {
		return c.elems[i].matches(res.basis[i], res.p, c.nvars, c.cmp)
	})
}

// matches compares the element reduced modulo q with g.
func (e *elemAcc) matches(g ModPoly, q uint64, nv int, cmp func(a, b []uint16) int) bool {
	if slices.Equal(e.exps, g.Exps) {
		for j, v := range g.Coeffs {
			if !ratIs(e.rats[j], uint64(v), q) {
				return false
			}
		}
		return true
	}
	j, n1 := 0, len(g.Coeffs)
	for i, x := range e.rats {
		d := 1
		if j < n1 {
			d = cmp(e.exps[i*nv:(i+1)*nv], g.Exps[j*nv:(j+1)*nv])
		}
		if d < 0 {
			return false // g has a monomial the candidate lacks
		}
		v := uint64(0)
		if d == 0 {
			v = uint64(g.Coeffs[j])
			j++
		}
		if !ratIs(x, v, q) {
			return false
		}
	}
	return j == n1
}

// ratIs reports whether x ≡ v (mod q), with the denominator of x prime to q.
func ratIs(x *big.Rat, v, q uint64) bool {
	d := modWords(x.Denom().Bits(), q)
	return d != 0 && modInt(x.Num(), q) == d*v%q
}

// result moves the reconstructed coefficients into the answer, dropping zero ones.
func (c *class) result() []RatPoly {
	nv := c.nvars
	out := make([]RatPoly, len(c.elems))
	for i := range c.elems {
		e := &c.elems[i]
		f := RatPoly{Exps: make([]uint16, 0, len(e.exps)), Coeffs: make([]*big.Rat, 0, len(e.rats))}
		for j, x := range e.rats {
			if x.Sign() != 0 {
				f.Exps = append(f.Exps, e.exps[j*nv:(j+1)*nv]...)
				f.Coeffs = append(f.Coeffs, x)
			}
		}
		out[i] = f
	}
	return out
}
