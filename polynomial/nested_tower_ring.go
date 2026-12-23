package polynomial

import (
	"fmt"
)

// nested_tower_ring.go (Ferratica-6nbz4): exact arithmetic in a finite algebra
//
//	R = L[y_1, ..., y_m] / (P_1, ..., P_m),   P_i monic in y_i over L[y_1, ..., y_{i-1}],
//
// over a field L of rational functions (L = k(theta), a RationalFunc in the symbols of the lower
// tower). It serves the re-presentation of a nested radical tower as one curve
// (nested_tower_representation.go): the tower is the case m > 1, the curve L[Y]/(F) the case m = 1.
//
// WHY its own arithmetic. ReduceRationalFuncModuloField (field_reduce.go) reduces numerator and
// denominator of a fraction separately and top-down, which is a normal form for a fraction, not for a
// ring element. The re-presentation needs the coordinates of an element in the monomial basis
// y_1^e_1 ... y_m^e_m (0 <= e_i < n_i): R is a free L-module on that basis because every P_i is monic
// (division with remainder by a monic polynomial is unique over any commutative ring), so equality in R
// is equality of coordinate vectors, and a coordinate is zero exactly when its numerator is the zero
// polynomial. Nothing here assumes R is a field: no element is ever inverted.
//
// Coordinates are stored with y_1 fastest: the coordinate of y_1^e_1 ... y_m^e_m is at index
// e_1 + n_1*(e_2 + n_2*(e_3 + ...)). An element of the subring on y_1..y_i is therefore a prefix-sized
// slice, and an element of R is n_m consecutive elements of the ring below it (its coefficients as a
// polynomial in y_m).

// towerElem is the coordinate vector of an element. Entries are never nil.
type towerElem []*RationalFunc

// nestedTowerRing is R. rels[i][j], an element of the ring on gens[:i], is the coefficient of
// gens[i]^j in the reduction rule gens[i]^degs[i] = sum_j rels[i][j]*gens[i]^j.
type nestedTowerRing struct {
	gens  []string
	degs  []int
	sizes []int // sizes[i] = degs[0]*...*degs[i-1]; sizes[0] = 1
	rels  [][]towerElem
}

func newNestedTowerRing() *nestedTowerRing {
	return &nestedTowerRing{sizes: []int{1}}
}

// adjoin adds the generator name with the rule name^deg = sum_j lower[j]*name^j, the lower[j] being
// elements of the ring built so far.
func (r *nestedTowerRing) adjoin(name string, deg int, lower []towerElem) error {
	if deg < 1 || len(lower) != deg {
		return fmt.Errorf("nested tower ring: generator %s needs %d reduction coefficients, got %d", name, deg, len(lower))
	}
	for j, c := range lower {
		if len(c) != r.size() {
			return fmt.Errorf("nested tower ring: coefficient %d of the rule for %s has %d coordinates, want %d", j, name, len(c), r.size())
		}
	}
	if r.genIndex(name) >= 0 {
		return fmt.Errorf("nested tower ring: generator %s adjoined twice", name)
	}
	r.gens = append(r.gens, name)
	r.degs = append(r.degs, deg)
	r.rels = append(r.rels, lower)
	r.sizes = append(r.sizes, r.size()*deg)
	return nil
}

// size is the rank of R over L.
func (r *nestedTowerRing) size() int { return r.sizes[len(r.sizes)-1] }

func (r *nestedTowerRing) genIndex(name string) int {
	for i, g := range r.gens {
		if g == name {
			return i
		}
	}
	return -1
}

func towerZeroElem(n int) towerElem {
	out := make(towerElem, n)
	for i := range out {
		out[i] = rationalZero
	}
	return out
}

func (r *nestedTowerRing) zero() towerElem { return towerZeroElem(r.size()) }

// scalar is the element c of L.
func (r *nestedTowerRing) scalar(c *RationalFunc) towerElem {
	out := r.zero()
	if c != nil {
		out[0] = c
	}
	return out
}

func (r *nestedTowerRing) one() towerElem { return r.scalar(rationalOne) }

// gen is the generator gens[i] as an element.
func (r *nestedTowerRing) gen(i int) towerElem {
	if r.degs[i] == 1 {
		// A degree-one "generator" is its own reduction rule.
		out := r.zero()
		copy(out, r.rels[i][0])
		return out
	}
	out := r.zero()
	out[r.sizes[i]] = rationalOne
	return out
}

func towerElemIsZero(a towerElem) bool {
	for _, c := range a {
		if c != nil && !c.IsZero() {
			return false
		}
	}
	return true
}

// towerElemAdd returns a + b; a nil operand is zero.
func towerElemAdd(a, b towerElem) towerElem {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	out := make(towerElem, len(a))
	for i := range a {
		out[i] = a[i].Add(b[i])
	}
	return out
}

func towerElemScale(a towerElem, c *RationalFunc) towerElem {
	out := make(towerElem, len(a))
	for i := range a {
		out[i] = a[i].Mul(c)
	}
	return out
}

func towerElemNeg(a towerElem) towerElem {
	out := make(towerElem, len(a))
	for i := range a {
		out[i] = a[i].Neg()
	}
	return out
}

func towerElemSub(a, b towerElem) towerElem { return towerElemAdd(a, towerElemNeg(b)) }

func towerElemEqual(a, b towerElem) bool {
	return len(a) == len(b) && towerElemIsZero(towerElemSub(a, b))
}

// mul is the product in R.
func (r *nestedTowerRing) mul(a, b towerElem) towerElem {
	return r.mulAt(len(r.gens), a, b)
}

// mulAt multiplies two elements of the ring on gens[:level]: as polynomials in gens[level-1] over the
// ring below, followed by the reduction rule from the top degree down (each step lowers the degree by
// at least one, so the loop ends with degree < degs[level-1]).
func (r *nestedTowerRing) mulAt(level int, a, b towerElem) towerElem {
	if level == 0 {
		return towerElem{a[0].Mul(b[0])}
	}
	n, sub := r.degs[level-1], r.sizes[level-1]
	prod := make([]towerElem, 2*n-1)
	for i := 0; i < n; i++ {
		ai := a[i*sub : (i+1)*sub]
		if towerElemIsZero(ai) {
			continue
		}
		for j := 0; j < n; j++ {
			bj := b[j*sub : (j+1)*sub]
			if towerElemIsZero(bj) {
				continue
			}
			prod[i+j] = towerElemAdd(prod[i+j], r.mulAt(level-1, ai, bj))
		}
	}
	rule := r.rels[level-1]
	for d := 2*n - 2; d >= n; d-- {
		h := prod[d]
		if h == nil || towerElemIsZero(h) {
			continue
		}
		for j := 0; j < n; j++ {
			if towerElemIsZero(rule[j]) {
				continue
			}
			prod[d-n+j] = towerElemAdd(prod[d-n+j], r.mulAt(level-1, h, rule[j]))
		}
	}
	out := make(towerElem, 0, n*sub)
	for i := 0; i < n; i++ {
		if prod[i] == nil {
			out = append(out, towerZeroElem(sub)...)
			continue
		}
		out = append(out, prod[i]...)
	}
	return out
}

// pow is a^e for e >= 0.
func (r *nestedTowerRing) pow(a towerElem, e int) towerElem {
	out := r.one()
	for i := 0; i < e; i++ {
		out = r.mul(out, a)
	}
	return out
}

// freeOfGens reports whether p involves no generator of R.
func (r *nestedTowerRing) freeOfGens(p *PolyMV) bool {
	for _, g := range r.gens {
		if polyMVDependsOnVar(p, g) {
			return false
		}
	}
	return true
}

// fromPolyMV is the normal form of a polynomial in the generators (and the symbols of L). It is the
// image of p under the ring map L[y_1..y_m] -> R, computed by Horner's rule in the main variable.
func (r *nestedTowerRing) fromPolyMV(p *PolyMV) towerElem {
	if p == nil || p.IsZero() {
		return r.zero()
	}
	if r.freeOfGens(p) {
		return r.scalar(NewRationalFunc(p, polyOne))
	}
	gi := r.genIndex(p.Var)
	raise := func(acc towerElem, by int) towerElem {
		if by == 0 {
			return acc
		}
		if gi >= 0 {
			g := r.gen(gi)
			for k := 0; k < by; k++ {
				acc = r.mul(acc, g)
			}
			return acc
		}
		v, step := NewPolyVar(p.Var), polyOne
		for k := 0; k < by; k++ {
			step = step.Mul(v)
		}
		return towerElemScale(acc, NewRationalFunc(step, polyOne))
	}
	acc, prev := r.zero(), -1
	for t := p.Head; t != nil; t = t.Next {
		if prev >= 0 {
			acc = raise(acc, prev-t.Exp)
		}
		acc = towerElemAdd(acc, r.fromPolyMV(t.Coeff))
		prev = t.Exp
	}
	if prev > 0 {
		acc = raise(acc, prev)
	}
	return acc
}

// fromRationalFunc is the normal form of a fraction whose denominator lies in L. A denominator that
// involves a generator is an error: this type never inverts an element of R.
func (r *nestedTowerRing) fromRationalFunc(q *RationalFunc) (towerElem, error) {
	if q == nil || q.IsZero() {
		return r.zero(), nil
	}
	if !r.freeOfGens(q.Den) {
		return nil, fmt.Errorf("denominator %s involves a generator of the tower", q.Den.String())
	}
	return towerElemScale(r.fromPolyMV(q.Num), NewRationalFunc(polyOne, q.Den)), nil
}

// monomialAt is the basis monomial of coordinate idx, in the ring on gens[:level].
func (r *nestedTowerRing) monomialAt(level, idx int) *PolyMV {
	m := polyOne
	for i := 0; i < level; i++ {
		e := idx % r.degs[i]
		idx /= r.degs[i]
		v := NewPolyVar(r.gens[i])
		for k := 0; k < e; k++ {
			m = m.Mul(v)
		}
	}
	return m
}

// toRationalFuncAt writes an element of the ring on gens[:level] as a fraction: the sum of its
// coordinates times the basis monomials. The denominator is a common denominator of the coordinates,
// so it lies in L.
func (r *nestedTowerRing) toRationalFuncAt(level int, a towerElem) *RationalFunc {
	out := rationalZero
	for idx, c := range a {
		if c == nil || c.IsZero() {
			continue
		}
		out = out.Add(c.Mul(NewRationalFunc(r.monomialAt(level, idx), polyOne)))
	}
	return out
}

func (r *nestedTowerRing) toRationalFunc(a towerElem) *RationalFunc {
	return r.toRationalFuncAt(len(r.gens), a)
}

// toPolyOverField writes an element as a polynomial in the top generator whose coefficients are the
// elements of the ring below, written as fractions (toRationalFuncAt).
func (r *nestedTowerRing) toPolyOverField(a towerElem) *PolyOverField {
	m := len(r.gens)
	if m == 0 {
		return NewPolyOverFieldConst(a[0])
	}
	n, sub := r.degs[m-1], r.sizes[m-1]
	coeffs := make([]*RationalFunc, n)
	for j := 0; j < n; j++ {
		coeffs[j] = r.toRationalFuncAt(m-1, a[j*sub:(j+1)*sub])
	}
	return polyOverFieldFromCoeffs(r.gens[m-1], coeffs)
}

// rationalMatrixInverse inverts a square matrix over a field of rational functions by Gauss-Jordan
// elimination. ok=false means the matrix is singular: some column had no pivot. The pivot test is exact
// (a RationalFunc is zero exactly when its numerator is the zero polynomial).
func rationalMatrixInverse(m [][]*RationalFunc) (inv [][]*RationalFunc, ok bool) {
	n := len(m)
	work := make([][]*RationalFunc, n)
	for i := range m {
		if len(m[i]) != n {
			return nil, false
		}
		work[i] = make([]*RationalFunc, 2*n)
		for j := 0; j < n; j++ {
			work[i][j] = m[i][j]
			work[i][n+j] = rationalZero
		}
		work[i][n+i] = rationalOne
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for row := col; row < n; row++ {
			if !work[row][col].IsZero() {
				pivot = row
				break
			}
		}
		if pivot < 0 {
			return nil, false
		}
		work[col], work[pivot] = work[pivot], work[col]
		scale := work[col][col].Inv()
		for j := col; j < 2*n; j++ {
			work[col][j] = work[col][j].Mul(scale)
		}
		for row := 0; row < n; row++ {
			if row == col || work[row][col].IsZero() {
				continue
			}
			factor := work[row][col]
			for j := col; j < 2*n; j++ {
				work[row][j] = work[row][j].Sub(factor.Mul(work[col][j]))
			}
		}
	}
	inv = make([][]*RationalFunc, n)
	for i := range inv {
		inv[i] = work[i][n:]
	}
	return inv, true
}

// rowTimesMatrix is the row vector v*m.
func rowTimesMatrix(v []*RationalFunc, m [][]*RationalFunc) []*RationalFunc {
	out := make([]*RationalFunc, len(m[0]))
	for j := range out {
		out[j] = rationalZero
	}
	for i, vi := range v {
		if vi == nil || vi.IsZero() {
			continue
		}
		for j, mij := range m[i] {
			if mij.IsZero() {
				continue
			}
			out[j] = out[j].Add(vi.Mul(mij))
		}
	}
	return out
}

// inverse returns u with u*a = 1. The rows of the matrix are a times each basis element, so u*matrix =
// (coordinates of 1) has the solution u = first row of the inverse matrix; the product u*a is then
// recomputed by ring arithmetic and compared with 1, so ok=true is a proof that a is a unit. ok=false
// means the matrix is singular: in an algebra of finite rank over a field that is exactly the case of
// a zero divisor (or zero), which has no inverse.
func (r *nestedTowerRing) inverse(a towerElem) (u towerElem, ok bool) {
	n := r.size()
	if len(a) != n || towerElemIsZero(a) {
		return nil, false
	}
	m := make([][]*RationalFunc, n)
	for b := 0; b < n; b++ {
		e := r.zero()
		e[b] = rationalOne
		m[b] = r.mul(e, a)
	}
	inv, ok := rationalMatrixInverse(m)
	if !ok {
		return nil, false
	}
	u = towerElem(inv[0])
	if !towerElemEqual(r.mul(u, a), r.one()) {
		return nil, false
	}
	return u, true
}
