package groebner

import (
	"context"
	"errors"
	"fmt"
	"slices"
)

// Learn and replay.
//
// A multi-modular computation runs F4 on the same input modulo many primes, and modulo almost every
// prime the run takes the same course: the same pairs are selected, symbolic preprocessing picks the
// same reducers, the same lower rows reduce to zero, and the others give new elements with the same
// leading monomials. LearnModP records that course modulo one prime; ApplyModP repeats it modulo
// another. A replayed round builds its matrix from the recorded column indices, with no pair
// selection, no symbolic preprocessing and no hashing of monomials, and reduces only the lower rows
// that gave new elements, by only the pivot rows those can reach. The rows that reduced to zero
// are skipped, and they carry most of the work: 89% of the multiply-adds of katsura9's reduction
// (445 of 499 million modulo 1073741827), 89% for eco10, 69% for cyclic7.
//
// Sources. This is the trace algorithm of C. Traverso, Gröbner trace algorithms, Symbolic and
// Algebraic Computation (ISSAC '88), LNCS 358 (1989), 125-138, in the form of the F4 tracer of
// msolve (J. Berthomieu, C. Eder, M. Safey El Din, msolve: a library for solving polynomial
// systems, ISSAC '21, 51-58) and the learn and apply of Groebner.jl (A. Demin, S. Gao, Groebner.jl:
// a package for Gröbner bases computations in Julia, ICMS 2024). None of them is in the repository
// (CLAUDE.md §2, fallback); the argument below is derived here from the one in f4.go.
//
// What ApplyModP checks. The input modulo p must have the recorded leading monomials and no
// monomial outside the recorded supports. Each recorded lower row must reduce to a row with the
// recorded leading column and no column outside the recorded support of its new element. Otherwise
// ApplyModP returns ErrTraceMismatch. A coefficient may vanish modulo p: the element keeps the
// column, with the coefficient 0.
//
// What it does not check: that the lower rows that reduced to zero when the trace was learned also
// reduce to zero modulo p. Not reducing them is the point.
//
// Why the result is the reduced basis modulo p when they do (derived here). Compare the replay with
// a run of F4 modulo p that makes the recorded choices. The checks keep every new element's leading
// monomial, so round by round the selected pairs, their rows, the redundancy marks and the minimal
// elements are the recorded ones: all of them depend only on leading monomials. Every element's
// support modulo p lies within its recorded support, so every nonzero entry of a row u*g lies in a
// recorded column, and every recorded column divisible by an active leading monomial has its
// reducer: the closure of symbolic preprocessing (Faugère 1999, preprint p.7) holds. A column whose
// entries are all 0 modulo p changes nothing: its reducer is never applied. The kept rows are
// reduced by every pivot they can meet, because reduction only adds pivot rows at columns of the
// row or of rows already added, and that closure is what was recorded. So, as in f4.go, every new
// element has no monomial divisible by a leading monomial of the basis (Lemma 2.1, p.7); and when
// the skipped rows reduce to zero modulo p, every lower row lies in the span of the upper rows and
// the new pivots, which gives each selected pair's S-polynomial a standard representation below its
// lcm (Lemma 2.2, p.7; Theorem 2.2, p.8). The final inter-reduction is that of reduce.go on the
// recorded matrix, whose closure holds for the same reason. Hence the reduced basis of I_p, which
// is unique, so it is what BasisModP returns.
//
// When a skipped row does not reduce to zero modulo p (the trace was learned modulo a prime that
// made it vanish, or p makes another one appear), the result is still a set of polynomials of I_p,
// inter-reduced, with the recorded leading monomials, but it need not be a Gröbner basis of I_p.
// Package modular never trusts a replayed basis alone (see its documentation).

// ErrTraceMismatch reports that the computation modulo the given prime does not follow the trace.
var ErrTraceMismatch = errors.New("groebner: the computation modulo this prime does not follow the trace")

// Trace records one F4 computation (LearnModP) for ApplyModP. It is never modified after
// LearnModP returns, so ApplyModP may run concurrently from many goroutines.
type Trace struct {
	nvars  int
	ord    Order
	nin    int          // number of input polynomials
	inputs []traceInput // the input elements of the basis, in insertion order
	rounds []traceRound
	final  traceFinal
}

// traceInput is an input element of the basis: the index of its input polynomial and its
// monomials, in decreasing order, modulo the learning prime.
type traceInput struct {
	src    int32
	nterms int32
	exps   []uint16
}

// traceRow is a matrix row: a monomial multiple of the basis element poly, whose columns are
// cols[start : start+n] of its matrix.
type traceRow struct{ poly, start, n int32 }

// traceRound is one round of F4: the rows it needs, and the new elements it gave.
type traceRound struct {
	ncols   int32
	cols    []int32    // the columns of upper and lower, concatenated
	upper   []traceRow // the pivot rows the kept lower rows can reach
	lower   []traceRow // the lower rows that gave new elements, in reduction order
	support []int32    // the columns of each new element, concatenated in the order of lower
	supEnd  []int32    // supEnd[k]: the end of the k-th new element's columns in support
	order   []int32    // the new elements in insertion order, as indices into lower
}

// traceFinal is the matrix of the final inter-reduction (reduce.go). Every row is the pivot row of
// its leading column; the first nmin rows are the minimal elements, in increasing order.
type traceFinal struct {
	ncols   int32
	nmin    int32
	cols    []int32
	rows    []traceRow
	colExps []uint16 // the exponents of each column, ncols*nvars
}

// addInput records the input element f, the polynomial src of the caller's input.
func (tr *Trace) addInput(e *engine, f bpoly, src int32) {
	exps := make([]uint16, 0, len(f.mons)*tr.nvars)
	for _, m := range f.mons {
		exps = append(exps, e.bt.exp(m)...)
	}
	tr.inputs = append(tr.inputs, traceInput{src: src, nterms: int32(len(f.mons)), exps: exps})
}

// addRound records a round of reduceLowerRows: pivots are the new pivots, from[k] the lower row of
// pivots[k], and order the new elements in the order they are inserted into the basis.
func (tr *Trace) addRound(e *engine, pivots []sparseRow, from, order []int32) {
	ncols := e.ct.len()
	// The upper rows the kept lower rows can reach: the closure over the columns of the rows.
	reach := make([]bool, ncols)
	upper := make([]bool, len(e.rows))
	var stack []int32
	push := func(r int32) {
		rw := e.rows[r]
		for _, c := range e.colBuf[rw.start : rw.start+rw.n] {
			if !reach[c] {
				reach[c] = true
				stack = append(stack, c)
			}
		}
	}
	for _, r := range from {
		push(r)
	}
	for len(stack) > 0 {
		c := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if u := e.ctPivot[e.colID[c]]; u >= 0 && !upper[u] {
			upper[u] = true
			push(u)
		}
	}
	size, nsup := 0, 0
	for r, ok := range upper {
		if ok {
			size += int(e.rows[r].n)
		}
	}
	for k, r := range from {
		size += int(e.rows[r].n)
		nsup += len(pivots[k].cols)
	}
	rd := traceRound{ncols: int32(ncols), order: order, cols: make([]int32, 0, size),
		support: make([]int32, 0, nsup), supEnd: make([]int32, 0, len(from))}
	add := func(r int32) traceRow {
		rw := e.rows[r]
		t := traceRow{poly: rw.poly, start: int32(len(rd.cols)), n: rw.n}
		rd.cols = append(rd.cols, e.colBuf[rw.start:rw.start+rw.n]...)
		return t
	}
	for r, ok := range upper {
		if ok {
			rd.upper = append(rd.upper, add(int32(r)))
		}
	}
	for k, r := range from {
		rd.lower = append(rd.lower, add(r))
		rd.support = append(rd.support, pivots[k].cols...)
		rd.supEnd = append(rd.supEnd, int32(len(rd.support)))
	}
	tr.rounds = append(tr.rounds, rd)
}

// setFinal records the matrix of reducedBasis once its columns are sorted; its first nmin rows are
// the minimal elements.
func (tr *Trace) setFinal(e *engine, nmin int) {
	f := traceFinal{ncols: int32(e.ct.len()), nmin: int32(nmin), cols: slices.Clone(e.colBuf),
		rows: make([]traceRow, len(e.rows)), colExps: make([]uint16, 0, e.ct.len()*tr.nvars)}
	for r, rw := range e.rows {
		f.rows[r] = traceRow{poly: rw.poly, start: rw.start, n: rw.n}
	}
	for _, id := range e.colID {
		f.colExps = append(f.colExps, e.ct.exp(id)...)
	}
	tr.final = f
}

// ApplyModP repeats the traced computation modulo p for the input in, which must have as many
// polynomials as the input the trace was learned from. It returns ErrTraceMismatch when the
// computation modulo p leaves the trace (see the checks above), and otherwise a basis in the form
// of BasisModP: the reduced Gröbner basis modulo p if every lower row that reduced to zero when the
// trace was learned also reduces to zero modulo p, which is not checked.
func (tr *Trace) ApplyModP(ctx context.Context, in []Poly, p uint32) ([]Poly, error) {
	if err := checkArgs(ctx, tr.nvars, tr.ord, p); err != nil {
		return nil, err
	}
	if len(in) != tr.nin {
		return nil, fmt.Errorf("groebner: the trace was learned from %d polynomials, got %d", tr.nin, len(in))
	}
	e := newEngine(ctx, tr.nvars, tr.ord, p)
	polys, src, err := e.normalize(in)
	if err != nil {
		return nil, err
	}
	at := make([]int32, len(in)) // per input polynomial: its index in polys, or -1
	for i := range at {
		at[i] = -1
	}
	for k, s := range src {
		at[s] = int32(k)
	}
	basis := make([][]uint32, 0, len(tr.inputs))
	for _, ti := range tr.inputs {
		k := at[ti.src]
		if k < 0 {
			return nil, ErrTraceMismatch // zero modulo p, not when learning
		}
		at[ti.src] = -1
		c, ok := alignInput(e, polys[k], ti)
		if !ok {
			return nil, ErrTraceMismatch
		}
		basis = append(basis, c)
	}
	for _, k := range at {
		if k >= 0 {
			return nil, ErrTraceMismatch // zero when learning, not modulo p
		}
	}
	for i := range tr.rounds {
		if basis, err = tr.rounds[i].replay(e, basis); err != nil {
			return nil, err
		}
	}
	return tr.final.replay(e, basis, tr.nvars)
}

// alignInput returns the coefficients of f on the recorded support of ti, with 0 where f has no
// term; ok is false if f has another leading monomial or a monomial outside the support.
func alignInput(e *engine, f bpoly, ti traceInput) ([]uint32, bool) {
	n := e.spec.nvars
	m := int(ti.nterms)
	out := make([]uint32, m)
	i := 0
	for j, id := range f.mons {
		fe, fd := e.bt.exp(id), e.bt.degs[id]
		for ; i < m; i++ {
			le := ti.exps[i*n : (i+1)*n]
			c := e.spec.cmp(le, int32(totalDegree(le)), fe, fd)
			if c == 0 {
				break
			}
			if c < 0 {
				return nil, false // f's monomial is not in the support
			}
		}
		if i == m || j == 0 && i != 0 {
			return nil, false
		}
		out[i] = f.coeffs[j]
		i++
	}
	return out, true
}

// replay reduces the round's kept lower rows modulo e.p and appends the new elements to basis,
// each as its coefficients on its recorded support.
func (rd *traceRound) replay(e *engine, basis [][]uint32) ([][]uint32, error) {
	l := &e.lin
	ncols := int(rd.ncols)
	l.pivCols = slices.Grow(l.pivCols[:0], ncols)[:ncols]
	l.pivCoeffs = slices.Grow(l.pivCoeffs[:0], ncols)[:ncols]
	clear(l.pivCols)
	clear(l.pivCoeffs)
	if cap(l.dense) < ncols {
		l.dense = make([]uint64, ncols)
	}
	l.dense = l.dense[:ncols]
	for _, u := range rd.upper {
		cols := rd.cols[u.start : u.start+u.n : u.start+u.n]
		l.pivCols[cols[0]] = cols
		l.pivCoeffs[cols[0]] = basis[u.poly]
	}
	news := make([][]uint32, len(rd.lower))
	start := int32(0)
	for k, lw := range rd.lower {
		if k%ctxCheckEveryReduced == ctxCheckEveryReduced-1 {
			if err := e.ctx.Err(); err != nil {
				return nil, err
			}
		}
		sup := rd.support[start:rd.supEnd[k]]
		start = rd.supEnd[k]
		pv, ok := e.reduceRow(rd.cols[lw.start:lw.start+lw.n], basis[lw.poly])
		if !ok || pv.cols[0] != sup[0] {
			return nil, ErrTraceMismatch
		}
		c, ok := alignRow(pv, sup)
		if !ok {
			return nil, ErrTraceMismatch
		}
		l.pivCols[sup[0]] = pv.cols
		l.pivCoeffs[sup[0]] = pv.coeffs
		news[k] = c
	}
	for _, k := range rd.order {
		basis = append(basis, news[k])
	}
	return basis, nil
}

// alignRow returns the coefficients of the reduced row pv on the recorded support sup (both
// increasing columns), with 0 where pv has none; ok is false if pv has a column outside sup.
func alignRow(pv sparseRow, sup []int32) ([]uint32, bool) {
	out := make([]uint32, len(sup))
	i := 0
	for j, c := range pv.cols {
		for i < len(sup) && sup[i] < c {
			i++
		}
		if i == len(sup) || sup[i] != c {
			return nil, false
		}
		out[i] = pv.coeffs[j]
		i++
	}
	return out, true
}

// replay runs the final inter-reduction modulo e.p and returns the basis.
func (f *traceFinal) replay(e *engine, basis [][]uint32, nvars int) ([]Poly, error) {
	rowAt := make([]int32, f.ncols)
	for c := range rowAt {
		rowAt[c] = -1
	}
	for r, rw := range f.rows {
		rowAt[f.cols[rw.start]] = int32(r)
	}
	tails, npCol, err := fullyReduce(e.ctx, e.p, rowAt, func(r int32) ([]int32, []uint32) {
		rw := f.rows[r]
		return f.cols[rw.start : rw.start+rw.n], basis[rw.poly]
	})
	if err != nil {
		return nil, err
	}
	exp := func(c int32) []uint16 { return f.colExps[int(c)*nvars : (int(c)+1)*nvars] }
	out := make([]Poly, f.nmin)
	for k := range out {
		lead := f.cols[f.rows[k].start]
		out[k] = outputPoly(nvars, lead, tails[lead], npCol, exp)
	}
	return out, nil
}
