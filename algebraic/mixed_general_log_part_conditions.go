package algebraic

import (
	"ferratica/polynomial"
)

// The Riemann-Roch search behind mixedGeneralCurveLogPart (Ferratica-6nbz4): linear
// algebra over k for one multiple M of the residue divisor. The mathematics, its sources and the
// CLAUDE.md §7 caps are in the file comment of mixed_general_log_part.go.

// mixedGeneralLogColumn is the unknown coefficient of θ^power in b_elem.
type mixedGeneralLogColumn struct{ elem, power int }

// pieceExponent is the exponent r_P of the piece in the denominator of u for the multiple M:
// 0 on a piece with one residue, whose whole contribution is the factor P^(M·n_c), and
// max(0, max(−M·n_c)) over the residues of a piece with several.
func (p *mixedGeneralLogProblem) pieceExponent(pc mixedGeneralLogPiece, M int) int {
	r := 0
	if len(pc.roots) > 1 {
		for _, k := range pc.roots {
			r = max(r, -M*p.nc[k])
		}
	}
	return r
}

// scalarExponent is the exponent of P in the scalar factor of u.
func (p *mixedGeneralLogProblem) scalarExponent(pc mixedGeneralLogPiece, M int) int {
	if len(pc.roots) == 1 {
		return M * p.nc[pc.roots[0]]
	}
	return -p.pieceExponent(pc, M)
}

// columns lists the unknowns: deg b_i is bounded by the condition at infinity (file comment of
// mixed_general_log_part.go, INFINITY), with scalarDeg the θ-degree of the scalar factor.
func (p *mixedGeneralLogProblem) columns(M int) []mixedGeneralLogColumn {
	scalarDeg := 0
	for _, pc := range p.pieces {
		scalarDeg += p.scalarExponent(pc, M) * mxDeg(pc.P)
	}
	var cols []mixedGeneralLogColumn
	for i := 0; i < p.n; i++ {
		var bound int
		if p.totallyRamified {
			// v(u) = ν_i − n·deg b_i − n·scalarDeg ≥ −M·dfin at the one place over θ = ∞.
			bound = floorDivInt(p.nu[i]-p.n*scalarDeg+M*p.dfin, p.n)
		} else {
			bound = -p.delta[i] - scalarDeg
		}
		for j := 0; j <= bound; j++ {
			cols = append(cols, mixedGeneralLogColumn{elem: i, power: j})
		}
	}
	return cols
}

// candidate looks for u with div(u) = M·D. It returns the generator, or reports that there is
// none for this M, or that the search left its budget.
func (p *mixedGeneralLogProblem) candidate(M int) (*AlgebraicFunction, mixedGeneralLogStatus) {
	cols := p.columns(M)
	if len(cols) == 0 {
		return nil, mixedGeneralLogNone
	}
	var rows [][]*polynomial.RationalFunc
	for _, pc := range p.pieces {
		r := p.pieceExponent(pc, M)
		for _, k := range pc.roots {
			t := M*p.nc[k] + r
			if len(pc.roots) == 1 || t <= 0 {
				continue
			}
			if p.n*t*mxDeg(pc.P) > mixedGeneralLogPartMaxDimension {
				return nil, mixedGeneralLogOverBudget
			}
			conds, ok := p.conditions(pc, k, t, cols)
			if !ok {
				return nil, mixedGeneralLogOverBudget
			}
			rows = append(rows, conds...)
		}
	}
	// The kernel vector is exact (mixed_general_log_part_kernel.go certifies it against every
	// row), and deg(M·D) = 0, so any nonzero solution has divisor exactly M·D (Stichtenoth
	// Thm 1.4.11).
	sol, status := mixedGeneralLogKernelVector(rows, len(cols))
	if status != mixedGeneralLogFound {
		return nil, status
	}
	u := p.assemble(mixedGeneralLogPrimitive(sol), cols, M)
	if u == nil || u.Rep == nil || polyOverFieldVanishes(u.Rep) {
		return nil, mixedGeneralLogNone
	}
	return u, mixedGeneralLogFound
}

// conditions returns the linear conditions on the columns that give Σ b_i·e_i order ≥ r_p·t at
// every place p over the piece with residue roots[k].
//
// V = O/P^t·O is the product of the O_p/p^(r_p·t) over the places p above P. The cofactor
// G = Π_{c' ≠ c} h_{c'}^m, over the other residues of the piece, is a unit at the places with
// residue c (h_{c'} = (c − c')·T' ≠ 0 there) and has order m·v_p(h_{c'}) ≥ m ≥ r_p·t at the
// places with residue c', for m = n·t, or m = t when P is unramified. Every place over P has one
// of the residues of the piece, so G is a unit on the components of G_c and 0 on all others, and
// a·G = 0 in V iff a vanishes on the components of G_c. That is the membership in
// P^t·O + h_c^m·O of the file comment, stated through the complementary factor.
func (p *mixedGeneralLogProblem) conditions(pc mixedGeneralLogPiece, k, t int, cols []mixedGeneralLogColumn) ([][]*polynomial.RationalFunc, bool) {
	alg := &mixedGeneralLogAlgebra{F: p.F, Q: mxPow(pc.P, t), n: p.n}
	alg.dq = mxDeg(alg.Q)
	m := p.n * t
	if p.unramified(pc.P) {
		m = t
	}
	cofactor := alg.one()
	for _, other := range pc.roots {
		if other != k {
			cofactor = alg.mul(cofactor, alg.pow(alg.reduce(p.residueFunction(other)), m))
		}
	}
	rows := make([][]*polynomial.RationalFunc, alg.n*alg.dq)
	for i := range rows {
		rows[i] = make([]*polynomial.RationalFunc, len(cols))
	}
	for c := 0; c < len(cols); {
		i := cols[c].elem
		elem, ok := alg.element(p.elemNum[i], p.elemDen[i])
		if !ok {
			return nil, false
		}
		cur := alg.mul(elem, cofactor)
		for ; c < len(cols) && cols[c].elem == i; c++ {
			for a, v := range alg.vec(cur) {
				rows[a][c] = v
			}
			cur = alg.timesTheta(cur)
		}
	}
	if alg.failed {
		return nil, false
	}
	return rows, true
}

// unramified reports whether P is prime to the discriminant of F in y. The θ-denominators of the
// integral basis are prime to T (setElements), so O = k[θ][y]/(F) locally at P, and the places
// over a prime of P correspond to the factors of F modulo it, with their multiplicities as
// ramification indices (Kummer's theorem, Stichtenoth Thm 3.3.7, p.86): a squarefree fibre is
// unramified. false is the safe answer when the discriminant is not available.
func (p *mixedGeneralLogProblem) unramified(P mxPoly) bool {
	disc := p.in.discriminant()
	return !mxIsZero(disc) && mxCoprime(P, disc)
}

// assemble builds u = (Σ x_col·θ^power·e_elem)·Π_{single P} P^(M·n_c)/Π_{multi P} P^(r_P).
func (p *mixedGeneralLogProblem) assemble(x []*polynomial.RationalFunc, cols []mixedGeneralLogColumn, M int) *AlgebraicFunction {
	coeffs := make([]mxPoly, p.n)
	for c, col := range cols {
		if mxRFZero(x[c]) {
			continue
		}
		coeffs[col.elem] = mxAdd(coeffs[col.elem], mxMonomial(x[c], col.power))
	}
	u := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), p.elems[0].Extension)
	for i, b := range coeffs {
		if !mxIsZero(b) {
			u = u.Add(p.elems[i].Scale(mxToRF(b, p.theta)))
		}
	}
	scale := polynomial.NewRationalOne()
	for _, pc := range p.pieces {
		exp := p.scalarExponent(pc, M)
		factor := mxToRF(pc.P, p.theta)
		if exp < 0 {
			factor, exp = factor.Inv(), -exp
		}
		for j := 0; j < exp; j++ {
			scale = scale.Mul(factor)
		}
	}
	return u.Scale(scale)
}

// mixedGeneralLogPrimitive scales a vector over k = Q(generators) by an element of k so that its
// entries are polynomials in the generators with no common factor.
func mixedGeneralLogPrimitive(v []*polynomial.RationalFunc) []*polynomial.RationalFunc {
	var den, num *polynomial.PolyMV
	for _, c := range v {
		if mxRFZero(c) {
			continue
		}
		c = c.Simplify()
		if den == nil {
			den, num = c.Den, c.Num
			continue
		}
		// lcm of the denominators and gcd of the numerators: for entries in lowest terms the
		// gcd of the numerators over the lcm of the denominators is the content.
		g := polynomial.PolyMVGCD(den, c.Den)
		q, err := polynomial.PolyMVExactDiv(c.Den, g)
		if err != nil || q == nil {
			return v
		}
		den = den.Mul(q)
		num = polynomial.PolyMVGCD(num, c.Num)
	}
	if den == nil || num == nil || num.IsZero() || den.IsZero() {
		return v
	}
	factor := polynomial.NewRationalFunc(den, num)
	out := make([]*polynomial.RationalFunc, len(v))
	for i, c := range v {
		if mxRFZero(c) {
			out[i] = polynomial.NewRationalZero()
			continue
		}
		out[i] = c.Mul(factor).Simplify()
	}
	return out
}

// mixedGeneralLogAlgebra is V = (k[θ]/Q)[y]/(F), F monic of degree n in y: a k-vector space of
// dimension n·deg Q with basis θ^j·y^i, in which an element is n coefficients of degree < deg Q.
type mixedGeneralLogAlgebra struct {
	F     mxYPoly
	Q     mxPoly
	n, dq int
	// failed records a division that returned an error. F is monic by construction (setCurve),
	// so none is expected; if one happens the elements computed after it are not what they
	// claim to be, and conditions declines instead of returning rows built from them.
	failed bool
}

func (a *mixedGeneralLogAlgebra) reduce(x mxYPoly) mxYPoly {
	_, rem, err := mxYDivMonic(x, a.F, a.Q)
	out := make(mxYPoly, a.n)
	if err != nil {
		a.failed = true
		return out
	}
	copy(out, rem)
	return out
}

func (a *mixedGeneralLogAlgebra) mul(x, y mxYPoly) mxYPoly {
	return a.reduce(mxRationals.yMulPlain(x, y, a.Q))
}

// element returns num/den in V; den must be a unit modulo Q.
func (a *mixedGeneralLogAlgebra) element(num mxYPoly, den mxPoly) (mxYPoly, bool) {
	inv := mxOne()
	if mxDeg(den) > 0 {
		var ok bool
		if inv, ok = mxInvMod(den, a.Q); !ok {
			return nil, false
		}
	} else if mxIsZero(den) {
		return nil, false
	} else {
		inv = mxConst(mxLC(den).Inv())
	}
	out := make(mxYPoly, len(num))
	for i, c := range num {
		out[i] = mxMod(mxMul(c, inv), a.Q)
	}
	return a.reduce(out), true
}

func (a *mixedGeneralLogAlgebra) timesTheta(x mxYPoly) mxYPoly {
	theta := mxMonomial(polynomial.NewRationalOne(), 1)
	out := make(mxYPoly, a.n)
	for i, c := range x {
		out[i] = mxMod(mxMul(c, theta), a.Q)
	}
	return out
}

func (a *mixedGeneralLogAlgebra) vec(x mxYPoly) []*polynomial.RationalFunc {
	out := make([]*polynomial.RationalFunc, a.n*a.dq)
	for i := 0; i < a.n; i++ {
		for j := 0; j < a.dq; j++ {
			out[i*a.dq+j] = mxAt(mxYAt(x, i), j)
		}
	}
	return out
}

func (a *mixedGeneralLogAlgebra) one() mxYPoly {
	out := make(mxYPoly, a.n)
	out[0] = mxOne()
	return out
}

// pow is x^e by repeated squaring.
func (a *mixedGeneralLogAlgebra) pow(x mxYPoly, e int) mxYPoly {
	out := a.one()
	for ; e > 0; e >>= 1 {
		if e&1 == 1 {
			out = a.mul(out, x)
		}
		if e > 1 {
			x = a.mul(x, x)
		}
	}
	return out
}
