package groebner

import (
	"context"
	"slices"
)

// The reduced basis.
//
// F4's output is not reduced: Theorem 2.2 (Faugère 1999, preprint p.8) gives a Gröbner basis
// G ⊇ F. The minimal basis keeps one element per minimal leading monomial (Modern Computer
// Algebra, Ch. 21); its inter-reduction is one more matrix: the minimal elements as pivot rows,
// plus the symbolic-preprocessing reducers of all their non-leading monomials (p.7), brought to
// the fully reduced echelon form. That form is computed by processing the pivot rows in
// INCREASING order of leading monomial: the tail columns of a row are smaller than its lead, so
// their pivot rows are already fully reduced, and subtracting them leaves the row with no entry
// at any pivot column but its own.
//
// By the closure of symbolic preprocessing every column divisible by a minimal leading monomial
// is a pivot column, so each reduced element has no non-leading monomial in the leading-monomial
// ideal: it is the element of the reduced Gröbner basis with that leading monomial (it lies in
// the ideal, is monic, and has the same leading monomial).

// minimalElements returns the active elements with no other element's leading monomial dividing
// theirs, one per leading monomial, sorted by increasing leading monomial.
func (e *engine) minimalElements() []int32 {
	bt := e.bt
	act := slices.Clone(e.active)
	slices.SortFunc(act, func(a, b int32) int {
		la, lb := e.lm(a), e.lm(b)
		return e.spec.cmp(bt.exp(la), bt.degs[la], bt.exp(lb), bt.degs[lb])
	})
	var minimal []int32
	for _, g := range act {
		dominated := false
		for _, k := range minimal {
			if divides(bt, e.lm(k), bt, e.lm(g)) {
				dominated = true
				break
			}
		}
		if !dominated {
			minimal = append(minimal, g)
		}
	}
	return minimal
}

// reducedBasis inter-reduces the minimal elements and returns the reduced basis, sorted by
// increasing leading monomial.
func (e *engine) reducedBasis() ([]Poly, error) {
	minimal := e.minimalElements()
	e.active = minimal
	e.resetMatrix()
	one := e.muls.quotient(e.bt, e.lm(minimal[0]), e.bt, e.lm(minimal[0]))
	for _, g := range minimal {
		r, err := e.addRow(one, g)
		if err != nil {
			return nil, err
		}
		e.ctPivot[e.colBuf[e.rows[r].start]] = r
	}
	if err := e.symbolicPreprocessing(); err != nil {
		return nil, err
	}
	e.sortColumns()
	if e.rec != nil {
		e.rec.setFinal(e, len(minimal))
	}
	ncols := e.ct.len()
	rowAt := make([]int32, ncols) // pivot row of each column, or -1
	for c, id := range e.colID {
		rowAt[c] = e.ctPivot[id]
	}
	tails, npCol, err := fullyReduce(e.ctx, e.p, rowAt, func(r int32) ([]int32, []uint32) {
		rw := e.rows[r]
		return e.colBuf[rw.start : rw.start+rw.n], e.basis[rw.poly].coeffs
	})
	if err != nil {
		return nil, err
	}
	exp := func(c int32) []uint16 { return e.ct.exp(e.colID[c]) }
	out := make([]Poly, len(minimal))
	for k := range minimal {
		lead := e.colBuf[e.rows[k].start] // the rows of the minimal elements come first
		out[k] = outputPoly(e.spec.nvars, lead, tails[lead], npCol, exp)
	}
	return out, nil
}

// compactTail is a fully reduced pivot row without its leading 1: indices into the non-pivot
// columns, increasing, and coefficients.
type compactTail struct {
	idx    []int32
	coeffs []uint32
}

// fullyReduce brings every pivot row of a matrix to the fully reduced echelon form, modulo p. The
// matrix has len(rowAt) columns; rowAt[c] is the row whose leading column is c, or -1, and row(r)
// returns the columns (increasing, the first one c) and coefficients (the first one 1) of row r.
// It returns the tails indexed by leading column, and the non-pivot columns in increasing order
// (the columns the tails' indices refer to).
func fullyReduce(ctx context.Context, p32 uint32, rowAt []int32, row func(r int32) ([]int32, []uint32)) ([]compactTail, []int32, error) {
	ncols := len(rowAt)
	// The non-pivot columns, in increasing order, are numbered 0..len(npCol)-1; npBefore[c]
	// counts those before column c.
	npIdx := make([]int32, ncols)
	npBefore := make([]int32, ncols+1)
	var npCol []int32
	for c := range ncols {
		npBefore[c] = int32(len(npCol))
		npIdx[c] = -1
		if rowAt[c] < 0 {
			npIdx[c] = int32(len(npCol))
			npCol = append(npCol, int32(c))
		}
	}
	npBefore[ncols] = int32(len(npCol))
	acc := make([]uint64, len(npCol))
	tails := make([]compactTail, ncols)
	p, bias := uint64(p32), accumulatorBias(p32)
	done := 0
	for c := ncols - 1; c >= 0; c-- {
		r := rowAt[c]
		if r < 0 {
			continue
		}
		// Count pivot rows, not columns: a column test would skip the check whenever the pivot
		// columns miss the multiples of ctxCheckEvery.
		if done++; done%ctxCheckEvery == 0 {
			if err := ctx.Err(); err != nil {
				return nil, nil, err
			}
		}
		cols, coeffs := row(r)
		hi := accumulateReduced(acc, cols[1:], coeffs[1:], npIdx, tails, p, bias)
		lo := npBefore[c+1]
		tails[c] = extractTail(acc[lo:max(lo, hi+1)], lo, p)
	}
	return tails, npCol, nil
}

// accumulateReduced adds into acc the tail (cols, coeffs) of a row, with every entry at a pivot
// column x replaced by minus that entry times the fully reduced tail of x. It returns the largest
// index it touched (-1 if none).
func accumulateReduced(acc []uint64, cols []int32, coeffs []uint32, npIdx []int32, tails []compactTail, p, bias uint64) int32 {
	hi := int32(-1)
	for k, x := range cols {
		if j := npIdx[x]; j >= 0 {
			acc[j] = addMul(acc[j], 1, uint64(coeffs[k]), bias)
			hi = max(hi, j)
			continue
		}
		t := tails[x]
		m := p - uint64(coeffs[k])
		for i, j := range t.idx {
			acc[j] = addMul(acc[j], m, uint64(t.coeffs[i]), bias)
		}
		if n := len(t.idx); n > 0 {
			hi = max(hi, t.idx[n-1])
		}
	}
	return hi
}

// extractTail collects the nonzero entries of acc (whose first index is base) modulo p and
// clears acc.
func extractTail(acc []uint64, base int32, p uint64) compactTail {
	var t compactTail
	for j, x := range acc {
		if x == 0 {
			continue
		}
		acc[j] = 0
		if v := x % p; v != 0 {
			t.idx = append(t.idx, base+int32(j))
			t.coeffs = append(t.coeffs, uint32(v))
		}
	}
	return t
}

// outputPoly converts the element with leading column lead and reduced tail t to a Poly; exp(c)
// returns the exponents of column c.
func outputPoly(n int, lead int32, t compactTail, npCol []int32, exp func(c int32) []uint16) Poly {
	f := Poly{Exps: make([]uint16, 0, n*(1+len(t.idx))), Coeffs: make([]uint32, 0, 1+len(t.idx))}
	f.Exps = append(f.Exps, exp(lead)...)
	f.Coeffs = append(f.Coeffs, 1)
	for i, j := range t.idx {
		f.Exps = append(f.Exps, exp(npCol[j])...)
		f.Coeffs = append(f.Coeffs, t.coeffs[i])
	}
	return f
}
