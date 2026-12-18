package groebner

import (
	"cmp"
	"slices"
)

// The linear algebra of a round: reduction of the lower rows by the pivots (Faugère 1999,
// preprint p.6, "Reduction to Row Echelon Form", restricted to what F~+ needs: see f4.go).

// sparseRow is a matrix row as increasing column indices and their coefficients.
type sparseRow struct {
	cols   []int32
	coeffs []uint32
}

// linalg is the reusable storage of the reduction.
type linalg struct {
	pivCols   [][]int32  // per column: the pivot row's columns, nil if none
	pivCoeffs [][]uint32 // per column: the pivot row's coefficients, the first one 1
	dense     []uint64   // the accumulator, all zero between rows
	outCols   []int32
	outCoeffs []uint32
}

// setPivots sizes the tables for ncols columns and installs the upper rows as pivots.
func (e *engine) setPivots(ncols int) {
	l := &e.lin
	l.pivCols = slices.Grow(l.pivCols[:0], ncols)[:ncols]
	l.pivCoeffs = slices.Grow(l.pivCoeffs[:0], ncols)[:ncols]
	clear(l.pivCols)
	clear(l.pivCoeffs)
	if cap(l.dense) < ncols {
		l.dense = make([]uint64, ncols)
	}
	l.dense = l.dense[:ncols]
	for id, r := range e.ctPivot {
		if r < 0 {
			continue
		}
		rw := e.rows[r]
		c := e.colOf[id]
		l.pivCols[c] = e.colBuf[rw.start : rw.start+rw.n : rw.start+rw.n]
		l.pivCoeffs[c] = e.basis[rw.poly].coeffs
	}
}

// reduceLowerRows reduces every lower row, in increasing order of leading column, by the upper
// rows and by the new pivots made from the lower rows before it, and returns the new pivots and,
// for each, the index in e.rows of the lower row it came from.
func (e *engine) reduceLowerRows() (pivots []sparseRow, from []int32, err error) {
	e.setPivots(e.ct.len())
	slices.SortFunc(e.lower, func(a, b int32) int {
		ra, rb := e.rows[a], e.rows[b]
		if c := cmp.Compare(e.colBuf[ra.start], e.colBuf[rb.start]); c != 0 {
			return c
		}
		return cmp.Compare(ra.n, rb.n)
	})
	for k, r := range e.lower {
		if k%ctxCheckEveryReduced == ctxCheckEveryReduced-1 {
			if err := e.ctx.Err(); err != nil {
				return nil, nil, err
			}
		}
		rw := e.rows[r]
		pv, ok := e.reduceRow(e.colBuf[rw.start:rw.start+rw.n], e.basis[rw.poly].coeffs)
		if ok {
			e.lin.pivCols[pv.cols[0]] = pv.cols
			e.lin.pivCoeffs[pv.cols[0]] = pv.coeffs
			pivots = append(pivots, pv)
			from = append(from, r)
		}
	}
	return pivots, from, nil
}

// reduceRow reduces the row (cols, coeffs) at every column by the current pivots, and returns
// the monic result in fresh storage; ok is false when it is zero.
//
// The row is spread into the dense accumulator; then, column by column from its first one, an
// entry v != 0 at a pivot column c is cancelled by adding (p - v) times the monic pivot row,
// which only touches columns after c. The reduction modulo p is delayed (see accumulatorBias),
// so the inner loop is one multiply-add and a branch-free guard per pivot entry.
func (e *engine) reduceRow(cols []int32, coeffs []uint32) (sparseRow, bool) {
	l := &e.lin
	d := l.dense
	p, bias := uint64(e.p), e.bias
	for k, c := range cols {
		d[c] = uint64(coeffs[k])
	}
	last := cols[len(cols)-1]
	oc, ov := l.outCols[:0], l.outCoeffs[:0]
	for c := cols[0]; c <= last; c++ {
		x := d[c]
		if x == 0 {
			continue
		}
		d[c] = 0
		v := x % p
		if v == 0 {
			continue
		}
		pc := l.pivCols[c]
		if pc == nil {
			oc = append(oc, c)
			ov = append(ov, uint32(v))
			continue
		}
		m := p - v
		pv := l.pivCoeffs[c][1:len(pc)]
		pc = pc[1:]
		for k, j := range pc {
			d[j] = addMul(d[j], m, uint64(pv[k]), bias)
		}
		if n := len(pc); n > 0 && pc[n-1] > last {
			last = pc[n-1]
		}
	}
	l.outCols, l.outCoeffs = oc, ov
	if len(oc) == 0 {
		return sparseRow{}, false
	}
	return makeMonic(oc, ov, e.p), true
}

// makeMonic copies the row and divides it by its first coefficient.
func makeMonic(cols []int32, coeffs []uint32, p uint32) sparseRow {
	r := sparseRow{cols: slices.Clone(cols), coeffs: make([]uint32, len(coeffs))}
	inv := uint64(invMod(coeffs[0], p))
	for k, c := range coeffs {
		r.coeffs[k] = uint32(uint64(c) * inv % uint64(p))
	}
	return r
}
