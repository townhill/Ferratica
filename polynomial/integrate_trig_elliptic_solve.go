package polynomial

// Row-incremental exact solve of the over-determined systems of ellipticReduce (the equations are the
// coefficients of a polynomial identity in w, so there are many more rows than unknowns).
//
// ekSolve eliminates column by column and so reduces EVERY row against every pivot, although once the
// rank equals the number of unknowns the remaining rows carry no information beyond a consistency
// check. Here the rows are taken in order and each is reduced only against the pivots found so far; as
// soon as the pivots span all unknowns the elimination stops, the unknowns are read off by
// back-substitution, and each unread row is verified exactly by substituting the solution into it with
// gcd-free polynomial arithmetic (ekRowSatisfied). Nothing is assumed: an inconsistent system is still
// detected (a reduced row 0 = c, c != 0, or a violated unread row), and a system of rank below the
// number of unknowns is reported as such so the caller solves it with ekSolve, whose choice of free
// unknowns (set to 0) is thereby unchanged. For a full-rank system the solution is unique, so this is
// the same vector as ekSolve returns. This is an implementation change only (CLAUDE.md sec. 5).

type ekSolveStatus int

const (
	ekSolved ekSolveStatus = iota
	ekInconsistent
	ekRankDeficient
)

type ekEchelonRow struct {
	col int
	a   []*RationalFunc // length cols+1, a[col] = 1, zero at every earlier pivot column
}

// ekSolveFullRank solves A x = b when A has full column rank (rows >= cols).
func ekSolveFullRank(cx *ekCtx, A [][]*RationalFunc, b []*RationalFunc) ([]*RationalFunc, ekSolveStatus, error) {
	rows, cols := len(A), 0
	if rows > 0 {
		cols = len(A[0])
	}
	var piv []ekEchelonRow
	used := 0
	for i := 0; i < rows && len(piv) < cols; i++ {
		used = i + 1
		v := append(append([]*RationalFunc(nil), A[i]...), b[i])
		for _, p := range piv {
			f := v[p.col]
			if f.IsZero() {
				continue
			}
			for j := 0; j <= cols; j++ {
				if !p.a[j].IsZero() {
					v[j] = ekSub(cx, v[j], ekMul(cx, f, p.a[j]))
				}
			}
		}
		c := -1
		for j := 0; j < cols; j++ {
			if !v[j].IsZero() {
				c = j
				break
			}
		}
		if c < 0 {
			if !v[cols].IsZero() {
				return nil, ekInconsistent, nil
			}
			continue
		}
		inv, err := ekInv(cx, v[c])
		if err != nil {
			return nil, ekSolved, err
		}
		for j := c; j <= cols; j++ {
			v[j] = ekMul(cx, v[j], inv)
		}
		piv = append(piv, ekEchelonRow{c, v})
	}
	if len(piv) < cols {
		// all rows were read: rank below the number of unknowns (or an inconsistent tail already returned)
		return nil, ekRankDeficient, nil
	}
	x := make([]*RationalFunc, cols)
	for k := len(piv) - 1; k >= 0; k-- {
		v := piv[k].a[cols]
		for _, q := range piv[k+1:] {
			if !piv[k].a[q.col].IsZero() {
				v = ekSub(cx, v, ekMul(cx, piv[k].a[q.col], x[q.col]))
			}
		}
		x[piv[k].col] = v
	}
	for i := used; i < rows; i++ {
		ok, err := ekRowSatisfied(cx, A[i], b[i], x)
		if err != nil {
			return nil, ekSolved, err
		}
		if !ok {
			return nil, ekInconsistent, nil
		}
	}
	return x, ekSolved, nil
}

// ekCommonDenominator is the lcm of the denominators of the entries (1 when all are polynomials).
func ekCommonDenominator(cx *ekCtx, es []*RationalFunc) *PolyMV {
	lcm := newPolyOneDetached()
	for _, e := range es {
		if e.IsZero() || e.Den.IsOne() {
			continue
		}
		cx.charge(polyTerms(lcm) * polyTerms(e.Den))
		lcm = polyMVLCM(lcm, e.Den)
	}
	return lcm
}

// ekScaledNumerator is the numerator of e over the common denominator d: e.Num * (d / e.Den).
func ekScaledNumerator(cx *ekCtx, e *RationalFunc, d *PolyMV) (*PolyMV, error) {
	if e.IsZero() {
		return NewPolyZero(), nil
	}
	f, err := PolyMVExactDiv(d, e.Den)
	if err != nil || f == nil || !d.Sub(f.Mul(e.Den)).IsZero() {
		return nil, errEllipticDecline
	}
	cx.charge(polyTerms(e.Num) * polyTerms(f))
	return e.Num.Mul(f), nil
}

// ekRowSatisfied reports whether sum_j row[j] x[j] = rhs exactly: over the common denominator of the row,
// of rhs and of the x_j the identity is one between polynomials, tested without any gcd of the
// (large) products.
func ekRowSatisfied(cx *ekCtx, row []*RationalFunc, rhs *RationalFunc, x []*RationalFunc) (bool, error) {
	if cx.tower != nil {
		// In a tower of algebraic constants an identity holds only modulo the relations of the generators, so the
		// gcd-free polynomial identity below is not a test; sum in the normal form instead.
		acc := ekNeg(rhs)
		for j, a := range row {
			if !a.IsZero() && !x[j].IsZero() {
				acc = ekAdd(cx, acc, ekMul(cx, a, x[j]))
			}
		}
		return acc.IsZero(), nil
	}
	var terms []*RationalFunc
	for j, a := range row {
		if !a.IsZero() && !x[j].IsZero() {
			terms = append(terms, a, x[j])
		}
	}
	terms = append(terms, rhs)
	d := ekCommonDenominator(cx, terms)
	sum := NewPolyZero()
	for j, a := range row {
		if a.IsZero() || x[j].IsZero() {
			continue
		}
		an, err := ekScaledNumerator(cx, a, d)
		if err != nil {
			return false, err
		}
		xn, err := ekScaledNumerator(cx, x[j], d)
		if err != nil {
			return false, err
		}
		cx.charge(polyTerms(an) * polyTerms(xn))
		sum = sum.Add(an.Mul(xn))
	}
	rn, err := ekScaledNumerator(cx, rhs, d)
	if err != nil {
		return false, err
	}
	cx.charge(polyTerms(rn) * polyTerms(d))
	return sum.Sub(rn.Mul(d)).IsZero(), nil
}
