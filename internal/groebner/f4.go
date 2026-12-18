package groebner

import (
	"cmp"
	"context"
	"errors"
	"slices"
)

// Faugère's F4 with the normal strategy.
//
// Source: J.-C. Faugère, A new efficient algorithm for computing Gröbner bases (F4), J. Pure
// Appl. Algebra 139 (1999), 61-88; cited from the author's preprint: Algorithm F4 and Reduction
// (p.6), Symbolic Preprocessing (p.7), Theorem 2.2 (p.8), the normal strategy (p.13). Simplify
// (p.10) is not used.
//
// One round:
//
//   - Select all pairs whose lcm has the least total degree (normal strategy, p.13; in Lex, the
//     least lcm in the order: see selectPairs for that deviation). Group them by lcm. For each distinct lcm L one generator multiple u*g with leading monomial L is an
//     upper (pivot) row; every other multiple u'*g' with leading monomial L from those pairs is
//     a lower row. These are Left(P_d) and Right(P_d) of p.6, without repetitions.
//   - Symbolic preprocessing (p.7): every monomial m of any row that is not yet a pivot column and
//     is divisible by the leading monomial of an active basis element h gets the upper row
//     (m/LM(h))*h; repeat for the monomials those rows bring in, until closed.
//   - The columns are all monomials of the rows, in decreasing order. Each lower row is reduced
//     by the upper rows and by the lower rows already turned into pivots, at every column; a
//     nonzero result is made monic and becomes a new pivot at its leading column.
//   - The new pivots are the new basis elements (F~+_d of p.6); they enter the basis one at a
//     time through the Gebauer-Möller update (pairs.go).
//
// Why this is correct (the argument of Theorem 2.2, p.8, with Lemmas 2.1 and 2.2, p.7). By the
// closure of symbolic preprocessing every column divisible by a leading monomial of the active
// basis is an upper pivot column, and a reduced lower row is zero there; so no monomial of a new
// element is divisible by a leading monomial of the basis (Lemma 2.1), and in particular its
// leading column is not an upper one. The reduction writes each lower row as a combination of
// upper rows, earlier new pivots and its own residue, so the upper rows and the new pivots span
// the row space of all rows; they have pairwise distinct leading columns. Each selected pair's
// S-polynomial u_i*g_i - u_j*g_j lies in that span, and its expansion in a basis with distinct
// leading monomials has no term above its own leading monomial, which is below lcm(T(i), T(j)).
// Every element of that basis is a monomial multiple of an element of basis ∪ {new elements},
// so the expansion is a standard representation of the S-polynomial below the lcm, which is
// what Buchberger's criterion needs (Lemma 2.2). Redundant elements are not reducers, which
// loses nothing: by Gebauer-Möller 4.6 every leading monomial of the basis is divisible by an
// active one. Pairs deleted by the update are covered by Gebauer-Möller's Proposition 3.5 and
// 3.7 (pp.279-280).

// errUnit stops the computation when the ideal is found to be the unit ideal.
var errUnit = errors.New("groebner: unit ideal")

// ctxCheckEvery is how many matrix rows are built between two checks of the context, and
// ctxCheckEveryReduced how many lower rows are reduced: a reduction is a sweep over the dense
// row (about 0.2 ms each in katsura9's largest rounds), a context check tens of nanoseconds.
const (
	ctxCheckEvery        = 256
	ctxCheckEveryReduced = 16
)

// bpoly is a basis polynomial: monomial ids of the basis table in decreasing order and their
// coefficients, the first one 1.
type bpoly struct {
	mons   []int32
	coeffs []uint32
	maxDeg int32 // largest total degree of a term (above the leading one's only in Lex)
}

// row is the matrix row u*g: the multiplier u (an index into the round's multipliers), the basis
// element g, and its columns colBuf[start : start+n], which share g's coefficients.
type row struct {
	mul, poly, start, n int32
}

// multipliers holds the monomials u of a round's rows u*g.
type multipliers struct {
	exps   []uint16
	hashes []uint64
	degs   []int32
}

func (m *multipliers) reset() {
	m.exps, m.hashes, m.degs = m.exps[:0], m.hashes[:0], m.degs[:0]
}

// quotient appends a/b for monomials a of ta and b of tb with b | a, and returns its index. The
// hash of a quotient is the difference of the hashes because the hash is linear.
func (m *multipliers) quotient(ta *monoTable, a int32, tb *monoTable, b int32) int32 {
	ea, eb := ta.exp(a), tb.exp(b)
	for v := range ea {
		m.exps = append(m.exps, ea[v]-eb[v])
	}
	m.hashes = append(m.hashes, ta.hashes[a]-tb.hashes[b])
	m.degs = append(m.degs, ta.degs[a]-tb.degs[b])
	return int32(len(m.degs) - 1)
}

// engine is the state of one BasisModP call. Nothing in it is shared with another call.
type engine struct {
	ctx       context.Context
	spec      *monoSpec
	p         uint32
	bias      uint64 // accumulatorBias(p)
	bt        *monoTable
	basis     []bpoly
	redundant []bool
	active    []int32 // the non-redundant elements, the reducers
	pairs     []pair

	// scratch of update and selectPairs
	lcmDeg   []int32
	cands    []candidate
	selected []pair
	gens     []int32

	rec *Trace // the trace being recorded (LearnModP), or nil

	// one matrix
	ct      *monoTable // its monomials, reset every round
	muls    multipliers
	rows    []row
	colBuf  []int32
	ctPivot []int32 // per ct id: the index of the upper row with that leading monomial, or -1
	lower   []int32 // indices of the lower rows
	colID   []int32 // per column: its ct id
	colOf   []int32 // per ct id: its column
	lin     linalg
}

func newEngine(ctx context.Context, nvars int, ord Order, p uint32) *engine {
	spec := newMonoSpec(nvars, ord)
	return &engine{
		ctx:  ctx,
		spec: spec,
		p:    p,
		bias: accumulatorBias(p),
		bt:   newMonoTable(spec, 12),
		ct:   newMonoTable(spec, 12),
	}
}

func (e *engine) lm(i int32) int32 { return e.basis[i].mons[0] }

// insert appends a basis element and updates the pairs. A constant element proves the unit ideal.
func (e *engine) insert(f bpoly) error {
	if e.bt.degs[f.mons[0]] == 0 {
		return errUnit
	}
	e.basis = append(e.basis, f)
	return e.update(int32(len(e.basis) - 1))
}

// run is the main loop of F4 (p.6) with the normal strategy.
func (e *engine) run() error {
	for len(e.pairs) > 0 {
		if err := e.ctx.Err(); err != nil {
			return err
		}
		news, err := e.round(e.selectPairs())
		if err != nil {
			return err
		}
		for _, f := range news {
			if err := e.insert(f); err != nil {
				return err
			}
		}
	}
	return nil
}

// round builds and reduces the matrix of the selected pairs and returns the new elements in
// decreasing order of leading monomial. In that order, an element whose leading monomial is
// divisible by that of a later one is marked redundant when the later one is inserted.
func (e *engine) round(sel []pair) ([]bpoly, error) {
	e.resetMatrix()
	if err := e.pairRows(sel); err != nil {
		return nil, err
	}
	if err := e.symbolicPreprocessing(); err != nil {
		return nil, err
	}
	e.sortColumns()
	pivots, from, err := e.reduceLowerRows()
	if err != nil {
		return nil, err
	}
	news := make([]bpoly, len(pivots))
	order := make([]int32, len(pivots))
	for k, pv := range pivots {
		news[k] = e.toBasisPoly(pv)
		order[k] = int32(k)
	}
	slices.SortFunc(order, func(a, b int32) int {
		ma, mb := news[a].mons[0], news[b].mons[0]
		return -e.spec.cmp(e.bt.exp(ma), e.bt.degs[ma], e.bt.exp(mb), e.bt.degs[mb])
	})
	if e.rec != nil {
		e.rec.addRound(e, pivots, from, order)
	}
	sorted := make([]bpoly, len(news))
	for i, k := range order {
		sorted[i] = news[k]
	}
	return sorted, nil
}

func (e *engine) resetMatrix() {
	e.ct.reset()
	e.muls.reset()
	e.rows, e.colBuf, e.ctPivot, e.lower = e.rows[:0], e.colBuf[:0], e.ctPivot[:0], e.lower[:0]
}

// pairRows adds the rows of the selected pairs: per lcm, one upper row and the other distinct
// generators as lower rows. The upper row is the generator with the fewest terms.
func (e *engine) pairRows(sel []pair) error {
	slices.SortFunc(sel, func(a, b pair) int { return cmp.Compare(a.lcm, b.lcm) })
	for s := 0; s < len(sel); {
		l := sel[s].lcm
		gens := e.gens[:0]
		f := s
		for ; f < len(sel) && sel[f].lcm == l; f++ {
			gens = append(gens, sel[f].i, sel[f].j)
		}
		slices.Sort(gens)
		gens = slices.Compact(gens)
		e.gens = gens
		upper := gens[0]
		for _, g := range gens {
			if len(e.basis[g].mons) < len(e.basis[upper].mons) {
				upper = g
			}
		}
		for _, g := range gens {
			r, err := e.addRow(e.muls.quotient(e.bt, l, e.bt, e.lm(g)), g)
			if err != nil {
				return err
			}
			if g == upper {
				e.ctPivot[e.colBuf[e.rows[r].start]] = r
			} else {
				e.lower = append(e.lower, r)
			}
		}
		s = f
	}
	return nil
}

// addRow adds the row u*g, u = e.muls[mul], interning its monomials as columns.
func (e *engine) addRow(mul, g int32) (int32, error) {
	f := &e.basis[g]
	du := e.muls.degs[mul]
	if int(du)+int(f.maxDeg) > maxDegree {
		return 0, ErrDegree
	}
	n := e.spec.nvars
	eu := e.muls.exps[int(mul)*n : int(mul)*n+n]
	hu := e.muls.hashes[mul]
	start := len(e.colBuf)
	for _, m := range f.mons {
		e.colBuf = append(e.colBuf, e.ct.product(eu, hu, du, e.bt, m))
	}
	for len(e.ctPivot) < e.ct.len() {
		e.ctPivot = append(e.ctPivot, -1)
	}
	e.rows = append(e.rows, row{mul: mul, poly: g, start: int32(start), n: int32(len(f.mons))})
	if len(e.rows)%ctxCheckEvery == 0 {
		if err := e.ctx.Err(); err != nil {
			return 0, err
		}
	}
	return int32(len(e.rows) - 1), nil
}

// symbolicPreprocessing closes the rows under reduction (p.7): each column monomial, in the
// order the rows bring them in, that is not yet a pivot column and is divisible by an active
// leading monomial gets one upper row. The monomials already present when it starts include the
// leading monomials of the pair rows, which are pivot columns (Done := HT(F), p.7 and Remark 2.2).
func (e *engine) symbolicPreprocessing() error {
	for m := int32(0); int(m) < e.ct.len(); m++ {
		if e.ctPivot[m] >= 0 {
			continue
		}
		h := e.findReducer(m)
		if h < 0 {
			continue
		}
		r, err := e.addRow(e.muls.quotient(e.ct, m, e.bt, e.lm(h)), h)
		if err != nil {
			return err
		}
		e.ctPivot[m] = r
	}
	return nil
}

// findReducer returns an active element whose leading monomial divides the column monomial m,
// or -1. Any divisor is correct; it takes the first in insertion order. Measured against the
// divisor with the fewest terms on the casbench systems, the first is as fast or faster (noon6:
// 10 ms against 14 ms; katsura9, cyclic7, eco10 equal within noise).
func (e *engine) findReducer(m int32) int32 {
	for _, h := range e.active {
		if divides(e.bt, e.lm(h), e.ct, m) {
			return h
		}
	}
	return -1
}

// sortColumns orders the monomials of the matrix decreasingly and rewrites every row's ct ids
// as column indices. A row u*g keeps its terms in decreasing order because the order is
// compatible with multiplication, so its columns increase.
func (e *engine) sortColumns() {
	ct := e.ct
	n := ct.len()
	e.colID = e.colID[:0]
	for id := range n {
		e.colID = append(e.colID, int32(id))
	}
	slices.SortFunc(e.colID, func(a, b int32) int {
		return -e.spec.cmp(ct.exp(a), ct.degs[a], ct.exp(b), ct.degs[b])
	})
	e.colOf = slices.Grow(e.colOf[:0], n)[:n]
	for c, id := range e.colID {
		e.colOf[id] = int32(c)
	}
	for k, id := range e.colBuf {
		e.colBuf[k] = e.colOf[id]
	}
}

// toBasisPoly converts a new pivot row to a basis polynomial over the basis table.
func (e *engine) toBasisPoly(pv sparseRow) bpoly {
	f := bpoly{mons: make([]int32, len(pv.cols)), coeffs: pv.coeffs}
	for k, c := range pv.cols {
		id := e.bt.copyFrom(e.ct, e.colID[c])
		f.mons[k] = id
		f.maxDeg = max(f.maxDeg, e.bt.degs[id])
	}
	return f
}
