package polynomial

// Resultants in an auxiliary variable z by evaluation and interpolation (Ferratica-mjw0q).
//
// The weak normalizer (Bronstein, Symbolic Integration I, WeakNormalizer, p.183) and the residue test of a
// logarithmic derivative (the Rothstein-Trager polynomial, Theorem 4.4.3) both need
//
//	r(z) = resultant_t(B, S0 - z*S1)
//
// after the transcendental variables were specialized to rational numbers, so that the coefficients lie in
// Q(alpha) for at most one algebraic constant alpha. Computed as a resultant over Q(alpha)(z), with rational-
// function arithmetic in z and alpha, it took 5-7 s at deg_t B = 7 on the RUBI row
// (a+i*a*tan(e+f*x))^m*(c+d*tan(e+f*x))^n.
//
// r has degree at most m = deg_t B in z: in the Sylvester matrix z occurs only in the m rows of S0 - z*S1, each
// linearly. So r is determined by its values at m + 1 points. At a point z0 where S0 - z0*S1 keeps the formal
// degree F = max(deg_t S0, deg_t S1), r(z0) = resultant_t(B, S0 - z0*S1): the Sylvester matrix of the value is the
// value of the Sylvester matrix (the proof of Theorem 4.4.3, printed p.124, uses the same evaluation,
// sigma_beta(r) = +-lc(d)^(m_beta) * r_beta, where m_beta > 0 only when the degree drops). The coefficient of t^F in S0 - z*S1 is linear in z and not zero, so at most one
// integer point is skipped. Each value lies in Q(alpha) and is read in the power basis 1, alpha, ...,
// alpha^(d-1) (unique: alpha's minimal polynomial is irreducible of degree d), and every coordinate is
// interpolated exactly over Q.

import (
	"math/big"
)

// rdeZResultantCoords returns coords with r(z) = sum_j coords[j](z)*alpha^j for r(z) = resultant_t(B, S0 - z*S1):
// coords[j] lists the coefficients of a polynomial in Q[z], lowest degree first, deg_t B + 1 of them. B, S0 and
// S1 are polynomials in one variable whose coefficients are rational numbers (alpha == "", fld nil) or rational
// functions of alpha alone (fld carries alpha's minimal polynomial, which must mention alpha only). ok = false
// when a value cannot be computed or written in the power basis; nothing is inferred from that.
func rdeZResultantCoords(B, S0, S1 *PolyOverField, alpha string, fld *DifferentialField) ([][]*big.Rat, bool) {
	dim := 1
	if alpha != "" {
		if fld == nil {
			return nil, false
		}
		ac := fld.GetAlgebraicConstant(alpha)
		if ac == nil || ac.MinimalPoly == nil {
			return nil, false
		}
		for _, v := range collectPolyVariables(ac.MinimalPoly) {
			if v != alpha {
				return nil, false
			}
		}
		if dim = polyMVDegreeIn(ac.MinimalPoly, alpha); dim < 1 {
			return nil, false
		}
		var ok bool
		if B, ok = rdeCanonicalPoly(B, fld); !ok {
			return nil, false
		}
		if S0, ok = rdeCanonicalPoly(S0, fld); !ok {
			return nil, false
		}
		if S1, ok = rdeCanonicalPoly(S1, fld); !ok {
			return nil, false
		}
	}
	B, S0, S1 = normalizePolyOverFieldInput(B), normalizePolyOverFieldInput(S0), normalizePolyOverFieldInput(S1)
	m := B.Degree()
	if m < 1 {
		return nil, false
	}
	F := max(S0.Degree(), S1.Degree())
	xs := make([]*big.Rat, 0, m+1)
	values := make([][]*big.Rat, 0, m+1) // values[k][j]: coordinate j of r(xs[k])
	for z0 := int64(0); len(xs) < m+1 && z0 <= int64(m)+2; z0++ {
		zr := big.NewRat(z0, 1)
		S := S0.Sub(S1.Mul(NewPolyOverFieldConst(NewRationalConst(zr))))
		if alpha != "" {
			var ok bool
			if S, ok = rdeCanonicalPoly(S, fld); !ok {
				return nil, false
			}
		}
		if S = normalizePolyOverFieldInput(S); S.Degree() != F {
			continue // the formal degree drops at this point: r(z0) is not resultant_t(B, S)
		}
		var res *PolyOverField
		var err error
		if alpha == "" {
			res, err = Resultant(B, S)
		} else {
			res, err = ResultantWithField(B, S, fld)
		}
		if err != nil || res == nil {
			return nil, false
		}
		res = normalizePolyOverFieldInput(res)
		if res.Degree() > 0 {
			return nil, false
		}
		coords, ok := rdeConstantCoords(res.Const, alpha, dim, fld)
		if !ok {
			return nil, false
		}
		xs = append(xs, zr)
		values = append(values, coords)
	}
	if len(xs) < m+1 {
		return nil, false
	}
	out := make([][]*big.Rat, dim)
	ys := make([]*big.Rat, len(xs))
	for j := 0; j < dim; j++ {
		for k := range xs {
			ys[k] = values[k][j]
		}
		out[j] = rdeInterpolateQ(xs, ys)
	}
	return out, true
}

// rdeCanonicalPoly reduces every coefficient of p to its power-basis representative over fld.
func rdeCanonicalPoly(p *PolyOverField, fld *DifferentialField) (*PolyOverField, bool) {
	q, err := CanonicalizePolyOverFieldInConstantField(p, fld)
	if err != nil || q == nil {
		return nil, false
	}
	return normalizePolyOverFieldInput(q), true
}

// rdeConstantCoords writes c, an element of Q(alpha) (of Q when alpha == ""), in the power basis:
// c = sum_{j < dim} coords[j]*alpha^j with rational coords.
func rdeConstantCoords(c *RationalFunc, alpha string, dim int, fld *DifferentialField) ([]*big.Rat, bool) {
	coords := make([]*big.Rat, dim)
	for j := range coords {
		coords[j] = new(big.Rat)
	}
	if c == nil || c.IsZero() {
		return coords, true
	}
	if alpha == "" {
		q, ok := rationalFuncAsRat(c)
		if !ok {
			return nil, false
		}
		coords[0] = q
		return coords, true
	}
	canon, err := CanonicalizeRationalFuncInConstantField(c, fld)
	if err != nil || canon == nil {
		return nil, false
	}
	if canon = canon.Simplify(); canon.IsZero() {
		return coords, true
	}
	den, ok := rationalFuncAsRat(NewRationalFunc(canon.Den, polyOne))
	if !ok || den.Sign() == 0 {
		return nil, false
	}
	num := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(canon.Num, alpha))
	if num.Degree() >= dim {
		return nil, false
	}
	for j := 0; j <= num.Degree(); j++ {
		cj := getCoeffAtDegree(num, j)
		if cj == nil || cj.IsZero() {
			continue
		}
		q, ok := rationalFuncAsRat(cj)
		if !ok {
			return nil, false
		}
		coords[j] = new(big.Rat).Quo(q, den)
	}
	return coords, true
}

// rdeInterpolateQ returns the coefficients (lowest degree first) of the polynomial of degree < len(xs) through
// the points (xs[k], ys[k]); the xs are distinct. Newton's divided differences, exact over Q.
func rdeInterpolateQ(xs, ys []*big.Rat) []*big.Rat {
	n := len(xs)
	dd := make([]*big.Rat, n)
	for k := range ys {
		dd[k] = new(big.Rat).Set(ys[k])
	}
	for level := 1; level < n; level++ {
		for k := n - 1; k >= level; k-- {
			num := new(big.Rat).Sub(dd[k], dd[k-1])
			den := new(big.Rat).Sub(xs[k], xs[k-level])
			dd[k] = num.Quo(num, den)
		}
	}
	// Horner on the Newton form: p = dd[0] + (z - x0)(dd[1] + (z - x1)(...)).
	coeffs := []*big.Rat{new(big.Rat).Set(dd[n-1])}
	for k := n - 2; k >= 0; k-- {
		next := make([]*big.Rat, len(coeffs)+1)
		for e := range next {
			next[e] = new(big.Rat)
		}
		for e, c := range coeffs {
			next[e+1].Add(next[e+1], c)
			next[e].Sub(next[e], new(big.Rat).Mul(c, xs[k]))
		}
		next[0].Add(next[0], dd[k])
		coeffs = next
	}
	return coeffs
}

// rdeZDegree is the degree in z of sum_j coords[j](z)*alpha^j (-1 for zero).
func rdeZDegree(coords [][]*big.Rat) int {
	deg := -1
	for _, c := range coords {
		for e := len(c) - 1; e > deg; e-- {
			if c[e].Sign() != 0 {
				deg = e
				break
			}
		}
	}
	return deg
}

// rdeQPolyIn is the polynomial sum_e coeffs[e]*z^e in the variable z.
func rdeQPolyIn(coeffs []*big.Rat, z string) *PolyOverField {
	p := NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c.Sign() != 0 {
			p = p.Add(NewPolyOverFieldMonomial(z, NewRationalConst(c), e))
		}
	}
	return normalizePolyOverFieldInput(p)
}
