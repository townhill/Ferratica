// algebraic/mixed_divisor_field_arith.go
//
// Fraction-free arithmetic in k_E = E(params), E = Q[z]/(P) (mixed_divisor_field.go).
//
// An element is N/D with N ∈ Q[params][z] and D ∈ Q[params]. The generic routines of kArith keep
// every coefficient of z as a fraction in lowest terms: deg(P)² multivariate gcds for one product
// and one per step of an elimination for an inverse. With the parameter x of the mixed case that
// is what the principality test of a divisor over a field of degree 6 spent minutes on
// (Ferratica-klnpt). Here the numerators are multiplied and reduced as polynomials, an
// inverse is one Bareiss elimination over Q[params], and a result is put in lowest terms once.
//
// Nothing here changes the mathematics: every routine returns ok=false when its input is not in
// the expected shape, and the caller then uses kArith. An inverse is checked by multiplying back.
package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// zCoeffs returns the coefficients of p as a polynomial in z, reduced modulo P/lc(P): a slice of
// length deg(P), index = power of z, entries free of z.
func (F *mxField) zCoeffs(p *polynomial.PolyMV) ([]*polynomial.PolyMV, bool) {
	z, d := F.k.zVar, F.degree()
	n := max(degreeInVar(p, z)+1, d)
	cs, ok := polyMVPowerBasisNumerators(p, z, n)
	if !ok {
		return nil, false
	}
	// z^d = −Σ_{i<d} pMonic[i]·z^i.
	for deg := n - 1; deg >= d; deg-- {
		top := cs[deg]
		if top.IsZero() {
			continue
		}
		for i, c := range F.pMonic {
			if c.Sign() == 0 {
				continue
			}
			cs[deg-d+i] = cs[deg-d+i].Sub(top.Mul(polynomial.NewPolyConst(c)))
		}
	}
	return cs[:d], true
}

// fromZCoeffs is Σ cs[i]·z^i.
func (F *mxField) fromZCoeffs(cs []*polynomial.PolyMV) *polynomial.PolyMV {
	num := polynomial.NewPolyConst(new(big.Rat))
	zPower := polynomial.NewPolyConst(big.NewRat(1, 1))
	zPoly := polynomial.NewPolyVar(F.k.zVar)
	for _, c := range cs {
		if c != nil && !c.IsZero() {
			num = num.Add(c.Mul(zPower))
		}
		zPower = zPower.Mul(zPoly)
	}
	return num
}

// mulCanonical multiplies two elements whose denominators are free of z, with one simplification.
func (F *mxField) mulCanonical(a, b *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	z, d := F.k.zVar, F.degree()
	if a == nil || b == nil || polyMVContainsVar(a.Den, z) || polyMVContainsVar(b.Den, z) {
		return nil, false
	}
	ac, ok := F.zCoeffs(a.Num)
	if !ok {
		return nil, false
	}
	bc, ok := F.zCoeffs(b.Num)
	if !ok {
		return nil, false
	}
	product := make([]*polynomial.PolyMV, 2*d-1)
	for i := range product {
		product[i] = polynomial.NewPolyConst(new(big.Rat))
	}
	for i, ai := range ac {
		if ai.IsZero() {
			continue
		}
		for j, bj := range bc {
			if bj.IsZero() {
				continue
			}
			product[i+j] = product[i+j].Add(ai.Mul(bj))
		}
	}
	for deg := 2*d - 2; deg >= d; deg-- {
		top := product[deg]
		if top.IsZero() {
			continue
		}
		for i, c := range F.pMonic {
			if c.Sign() == 0 {
				continue
			}
			product[deg-d+i] = product[deg-d+i].Sub(top.Mul(polynomial.NewPolyConst(c)))
		}
	}
	return polynomial.NewRationalFunc(F.fromZCoeffs(product[:d]), a.Den.Mul(b.Den)), true
}

// invZCoeffs solves n·w ≡ 1 (mod P) for w = Σ X[i]·z^i / det, by fraction-free (Bareiss)
// elimination on the matrix of multiplication by n in the power basis. ok=false when n ≡ 0 or an
// exact division fails.
func (F *mxField) invZCoeffs(n []*polynomial.PolyMV) (X []*polynomial.PolyMV, det *polynomial.PolyMV, ok bool) {
	d := F.degree()
	zero := polynomial.NewPolyConst(new(big.Rat))
	// M[r][j] for j < d is the coefficient of z^r in n·z^j mod P; column d is the right-hand side 1.
	M := make([][]*polynomial.PolyMV, d)
	for r := range M {
		M[r] = make([]*polynomial.PolyMV, d+1)
		M[r][d] = zero
	}
	col := append([]*polynomial.PolyMV(nil), n...)
	for j := 0; j < d; j++ {
		for r := 0; r < d; r++ {
			M[r][j] = col[r]
		}
		top := col[d-1]
		next := make([]*polynomial.PolyMV, d)
		next[0] = zero
		copy(next[1:], col[:d-1])
		if !top.IsZero() {
			for i, c := range F.pMonic {
				if c.Sign() != 0 {
					next[i] = next[i].Sub(top.Mul(polynomial.NewPolyConst(c)))
				}
			}
		}
		col = next
	}
	M[0][d] = polynomial.NewPolyConst(big.NewRat(1, 1))
	prev := polynomial.NewPolyConst(big.NewRat(1, 1))
	for k := 0; k < d; k++ {
		piv := -1
		for r := k; r < d; r++ {
			if !M[r][k].IsZero() {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, nil, false
		}
		M[k], M[piv] = M[piv], M[k]
		for i := k + 1; i < d; i++ {
			for j := k + 1; j <= d; j++ {
				q, err := polynomial.PolyMVExactDiv(M[k][k].Mul(M[i][j]).Sub(M[i][k].Mul(M[k][j])), prev)
				if err != nil {
					return nil, nil, false
				}
				M[i][j] = q
			}
			M[i][k] = zero
		}
		prev = M[k][k]
	}
	// Back substitution for X = det·w: the entries are Cramer numerators, so each division is exact.
	det = M[d-1][d-1]
	X = make([]*polynomial.PolyMV, d)
	for i := d - 1; i >= 0; i-- {
		acc := det.Mul(M[i][d])
		for j := i + 1; j < d; j++ {
			acc = acc.Sub(M[i][j].Mul(X[j]))
		}
		q, err := polynomial.PolyMVExactDiv(acc, M[i][i])
		if err != nil {
			return nil, nil, false
		}
		X[i] = q
	}
	return X, det, true
}

// invFractionFree inverts an element whose denominator is free of z, and checks the inverse by
// multiplying back.
func (F *mxField) invFractionFree(a *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if a == nil || polyMVContainsVar(a.Den, F.k.zVar) {
		return nil, false
	}
	n, ok := F.zCoeffs(a.Num)
	if !ok {
		return nil, false
	}
	X, det, ok := F.invZCoeffs(n)
	if !ok || det.IsZero() {
		return nil, false
	}
	inv := polynomial.NewRationalFunc(a.Den.Mul(F.fromZCoeffs(X)), det)
	one, ok := F.mulCanonical(a, inv)
	if !ok || !one.Sub(polynomial.NewRationalOne()).IsZero() {
		return nil, false
	}
	return inv, true
}

// canonFractionFree puts any fraction in z and the parameters into canonical form.
func (F *mxField) canonFractionFree(a *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	z, d := F.k.zVar, F.degree()
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	if !polyMVContainsVar(a.Den, z) {
		if degreeInVar(a.Num, z) < d {
			return a, true
		}
		cs, ok := F.zCoeffs(a.Num)
		if !ok {
			return nil, false
		}
		return polynomial.NewRationalFunc(F.fromZCoeffs(cs), a.Den), true
	}
	denInv, ok := F.invFractionFree(polynomial.NewRationalFunc(a.Den, one))
	if !ok {
		return nil, false
	}
	return F.mulCanonical(polynomial.NewRationalFunc(a.Num, one), denInv)
}
