package polynomial

// Back substitution from the top degree for the coefficient system of d*y' + a*y = b, deg(y) <= n, over a field
// of constants K (rde_base_coefficients.go). Ferratica-c9mey.
//
// THE STRUCTURE. Let delta = max(deg d - 1, deg a) (deg 0 = -1). Column i of the system is
// C_i = d*(x^i)' + a*x^i, of degree at most i + delta, and its coefficient at x^(i+delta) is
//
//	lambda_i = i*[x^(delta+1)]d + [x^delta]a.
//
// So the rows of x^delta, ..., x^(n+delta) are upper triangular with diagonal lambda_0, ..., lambda_n. This is
// Bronstein, Symbolic Integration I, Corollary 6.3.1 (p.199, Bronstein/PDFs/6, PDF page 19) read coefficient by
// coefficient: (i) delta = deg a, lambda_i = lc(a); (ii) delta = deg d - 1, lambda_i = i*lc(d); (iii) both, and
// lambda_i = i*lc(d) + lc(a) vanishes only for i = -lc(a)/lc(d). Solving from the top is the leading-monomial
// elimination of Sect. 6.5 (p.207): find lc(y), subtract, repeat with the bound lowered by one.
//
// AT MOST ONE lambda_i VANISHES. lambda is affine in i and not identically zero ([x^(delta+1)]d and [x^delta]a do
// not both vanish, by the choice of delta). When lambda_f = 0, y_f is carried as an unknown s: y = u + s*v with
// v_f = 1 and v_i = 0 for i > f. Row f + delta then reads (known) = 0, the rows below determine u_i and v_i, and
// the rows of x^0..x^(delta-1) are affine conditions on s alone. If s does not occur in them, v is a polynomial
// solution of the homogeneous equation and s = 0 is taken (Gauss-Jordan elimination also sets that coefficient to
// 0, because column f is a combination of the columns before it).
//
// WHY NOT GAUSS-JORDAN. SolveLinearSystemAugmented pivots from column 0, whose low-degree entries are unrelated to
// the leading terms: its intermediate entries are quotients of minors of the whole matrix, which cancel only at the
// end. For P^m*Q^n*R/x^2 over nine parameters (RUBI 1.3.2 line 615) that did not finish in ten minutes. Here every
// intermediate value is a coefficient of the solution (or of u and v), and the same system takes 10 ms.
//
// Every "no solution" below is a row that a forced partial solution violates, decided by an exact zero test in K.

// rdeTopDownState is the partial solution y = u + s*v, with v = nil until a diagonal entry vanishes.
type rdeTopDownState struct {
	cols []*PolyOverField
	b    *PolyOverField
	u, v []*RationalFunc
}

// solveBaseRDETopDown solves sum_i y_i*cols[i] = b for the columns above. rdeSolved returns y_0..y_n,
// rdeDecidedNoSolution is a proof that no y exists, and rdeUndecided means the columns do not have the shape above.
func solveBaseRDETopDown(cols []*PolyOverField, b *PolyOverField, delta int) ([]*RationalFunc, rdeDecision) {
	n := len(cols) - 1
	for i, col := range cols {
		if !col.IsZero() && col.Degree() > i+delta {
			return nil, rdeUndecided
		}
	}
	if !b.IsZero() && b.Degree() > n+delta {
		return nil, rdeDecidedNoSolution // no column reaches the degree of b
	}
	st := &rdeTopDownState{cols: cols, b: b, u: make([]*RationalFunc, n+1)}
	for i := n; i >= 0; i-- {
		row := i + delta
		lambda := rationalZero
		known, coefficient := rationalZero, rationalZero
		if row >= 0 {
			lambda = getCoeffAtDegree(cols[i], row).Simplify()
			known, coefficient = st.residualRow(row, i+1)
		}
		if !lambda.IsZero() {
			st.u[i] = known.Div(lambda).Simplify()
			if st.v != nil {
				st.v[i] = coefficient.Neg().Div(lambda).Simplify()
			}
			continue
		}
		if st.v != nil {
			return nil, rdeUndecided // two vanishing diagonal entries: not the shape above
		}
		if !known.IsZero() {
			return nil, rdeDecidedNoSolution // the row reads 0 = known
		}
		st.u[i] = rationalZero
		st.v = make([]*RationalFunc, n+1)
		for k := range st.v {
			st.v[k] = rationalZero
		}
		st.v[i] = rationalOne
	}
	return st.closeLowRows(delta)
}

// residualRow returns the row of x^row with the coefficients y_from..y_n moved to the right: known - s*coefficient.
func (st *rdeTopDownState) residualRow(row, from int) (known, coefficient *RationalFunc) {
	known, coefficient = getCoeffAtDegree(st.b, row), rationalZero
	for k := from; k < len(st.cols); k++ {
		entry := getCoeffAtDegree(st.cols[k], row)
		if entry.IsZero() {
			continue
		}
		if !st.u[k].IsZero() {
			known = known.Sub(entry.Mul(st.u[k]))
		}
		if st.v != nil && !st.v[k].IsZero() {
			coefficient = coefficient.Add(entry.Mul(st.v[k]))
		}
	}
	return known.Simplify(), coefficient.Simplify()
}

// closeLowRows checks the rows of x^0..x^(delta-1), which no diagonal entry covers: known = s*coefficient. The first
// row that mentions s fixes it.
func (st *rdeTopDownState) closeLowRows(delta int) ([]*RationalFunc, rdeDecision) {
	var s *RationalFunc
	type lowRow struct{ known, coefficient *RationalFunc }
	rows := make([]lowRow, 0, max(delta, 0))
	for row := delta - 1; row >= 0; row-- {
		known, coefficient := st.residualRow(row, 0)
		if coefficient.IsZero() {
			if !known.IsZero() {
				return nil, rdeDecidedNoSolution
			}
			continue
		}
		if s == nil {
			s = known.Div(coefficient).Simplify()
			continue
		}
		rows = append(rows, lowRow{known, coefficient})
	}
	if s == nil || s.IsZero() {
		s = rationalZero
	}
	for _, r := range rows {
		if !r.known.Sub(s.Mul(r.coefficient)).Simplify().IsZero() {
			return nil, rdeDecidedNoSolution
		}
	}
	if s.IsZero() {
		return st.u, rdeSolved
	}
	y := make([]*RationalFunc, len(st.u))
	for i := range y {
		y[i] = st.u[i].Add(s.Mul(st.v[i])).Simplify()
	}
	return y, rdeSolved
}
