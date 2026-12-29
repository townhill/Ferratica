package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
	"time"
)

// Exact linear algebra over K = Q(parameters), for the command-line matrix operations (inverse,
// rref, nullspace, charpoly, eigenvectors, linsolve) and for solve with several unknowns.
//
// Why this is not symbolic_matrix.go. The REPL's matrix_* functions work on expression text and
// test for zero by simplifying to the string "0". Their row reduction divides by a symbolic pivot
// without saying so: matrix_rref([[a,b],[c,d]]) is the identity, which is wrong at a = 0 and
// wherever a*d = b*c. Here the entries are elements of the field K of rational functions in the
// symbols (RationalFunc), so the zero test is exact, and every division is recorded:
//
// Conditions. A computation over K is a sequence of ring operations and inversions. If every
// inverted element is nonzero at a point p of parameter space, and every entry of the input is
// defined there, then every intermediate value is defined at p and the whole computation
// specialises to the same computation on the specialised input. So the result, with its rank and
// pivot columns, is valid at every such p. exCtx collects the irreducible factors of the inverted
// numerators and of the input denominators, and the result is reported together with
// "factor != 0" for each. A matrix of numbers records nothing. The parameters range over the
// complex numbers, so only a nonzero constant is "provably nonzero".
//
// Algebraic numbers. An eigenvalue that is not in K is handled in exTower, a ring
// K[t1]/(f1)[t2]/(f2)..., each fk monic in tk. For one irreducible f1 it is a field. In general
// it is only a ring, and every ring homomorphism to the algebraic closure sends the tk to a chain
// of roots, so an identity proved in the ring holds at every such chain, and an element with an
// inverse in the ring is nonzero at every chain. An element that is neither zero nor invertible
// stops the computation (errExNotUnit): it would be zero at some chains and not at others.
//
// The constants e and pi are read as symbols. Each is transcendental, so a nonzero polynomial in
// one of them alone is a nonzero number and gives no condition; an input with both is declined,
// since their algebraic independence is not known.

// ErrExactSingular reports a matrix whose determinant is zero identically.
var ErrExactSingular = errors.New("singular")

// ExactInputError marks an input the operation cannot be applied to at all: a ragged or
// non-square matrix, a right-hand side of the wrong length, a repeated unknown.
type ExactInputError struct{ Msg string }

func (e *ExactInputError) Error() string { return e.Msg }

func exInputErr(format string, a ...any) error {
	return &ExactInputError{Msg: fmt.Sprintf(format, a...)}
}

// errExNotUnit: an element of the tower that is neither zero nor invertible.
var errExNotUnit = errors.New("an algebraic number in the computation is zero for some of its conjugates and not for others")

// errExEntriesTooLarge stops an elimination at exTower.maxTerms.
var errExEntriesTooLarge = errors.New("the entries of the matrix grow too large in the elimination")

type exCtx struct {
	g      *spGens
	conds  []string
	seen   map[string]bool
	silent int // > 0: inversions are not recorded (the result is certified another way)
	// required: the quantities requireNonzeroSp has already turned into conditions.
	required map[string]bool
	// asPolynomial: format keeps a common numeric denominator inside the terms.
	asPolynomial bool
	// splitOn, when not nil, holds the generators that are unknowns of a system. A factor with
	// one of them is no condition on the parameters: it goes to splits, and the caller treats the
	// points where it vanishes on their own (solve_system_families.go).
	splitOn map[int]bool
	splits  []*spPoly
	// fieldWork, when not nil, is the work left for the arithmetic in K (mulK).
	fieldWork *int64
	// quadraticsByProof: a quadratic that irreducibleQuadratic proves irreducible is not given to the
	// factorizer (solve_system_retries.go).
	quadraticsByProof bool
	// otherOrderFirst: factorOverK declines such a quadratic when it is not linear in any of four symbols or more.
	otherOrderFirst bool
}

func newExCtx() *exCtx {
	return &exCtx{g: newSpGens(), seen: map[string]bool{}, required: map[string]bool{}}
}

var (
	exZero = NewRationalZero()
	exOne  = NewRationalConst(big.NewRat(1, 1))
)

// parse reads an entry as an element of K and records its denominator.
func (c *exCtx) parse(expr string) (*RationalFunc, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, exInputErr("cannot read %q: %v", expr, err)
	}
	frac, err := spFractionFromAST(parsed, spPolynomialLeaf(c.g))
	if err != nil {
		if strings.Contains(err.Error(), "division by zero") {
			return nil, exInputErr("%s: division by zero", strings.TrimSpace(expr))
		}
		return nil, fmt.Errorf("%s is not a rational function of symbols with rational coefficients (%v)", strings.TrimSpace(expr), err)
	}
	c.requireNonzeroSp(frac.den)
	return NewRationalFunc(spToPolyMV(frac.num, c.g), spToPolyMV(frac.den, c.g)), nil
}

// checkConstants declines an input with both e and pi (see the file comment).
func (c *exCtx) checkConstants() error {
	_, hasE := c.g.index["e"]
	_, hasPi := c.g.index["pi"]
	if hasE && hasPi {
		return fmt.Errorf("the input contains both e and pi, whose algebraic independence is not known, so exact zero tests are not available")
	}
	return nil
}

func exIsNumberSymbol(name string) bool { return name == "e" || name == "pi" }

// hasParameters reports whether some symbol other than e and pi was read.
func (c *exCtx) hasParameters() bool {
	for _, name := range c.g.names {
		if !exIsNumberSymbol(name) {
			return true
		}
	}
	return false
}

// requireNonzero records that the polynomial p must not vanish.
func (c *exCtx) requireNonzero(p *PolyMV) {
	if c.silent > 0 || p == nil || p.IsZero() || p.IsConstant() {
		return
	}
	sp, err := spFromPolyMV(p, c.g)
	if err != nil {
		c.addCondition(p.String())
		return
	}
	c.requireNonzeroSp(sp)
}

func (c *exCtx) requireNonzeroSp(sp *spPoly) {
	if c.silent > 0 || sp.isZero() {
		return
	}
	if vars, _ := spVarDegrees(sp); len(vars) == 0 {
		return
	}
	// One quantity is met many times (a determinant is the denominator of every entry of an
	// inverse), and its factorization may use the whole budget each time.
	key, _ := sp.format(c.g)
	if c.required[key] {
		return
	}
	c.required[key] = true
	factors, err := exFactorize(sp, c.g, exConditionFactorBudget)
	if err != nil || len(factors) == 0 {
		// Unfactored, the condition is the same statement, only less readable.
		prim := sp.clone()
		prim.scaleBy(new(big.Rat).Inv(spPrimitiveScale(prim, c.g)))
		factors = []spPolyFactor{{poly: prim, mult: 1}}
	}
	for _, f := range factors {
		vars, _ := spVarDegrees(f.poly)
		if len(vars) == 0 || (len(vars) == 1 && exIsNumberSymbol(c.g.names[vars[0]])) {
			continue // a nonzero number
		}
		if c.splitsAt(vars) {
			c.splits = append(c.splits, f.poly)
			continue
		}
		text, _ := f.poly.format(c.g)
		c.addCondition(text)
	}
}

// splitsAt reports whether one of the generators is an unknown of splitOn.
func (c *exCtx) splitsAt(gens []int) bool {
	for _, gi := range gens {
		if c.splitOn[gi] {
			return true
		}
	}
	return false
}

// CLAUDE.md section 7 override (time guard): the factorizer has no bound on its running time
// and does not finish in practice on some irreducible polynomials in many symbols (the
// determinant of a 3 by 3 matrix of nine symbols is one). exFactorize therefore gives it a
// wall-clock budget. Running out never changes an answer: a condition is then stated with the
// unfactored polynomial, which says the same thing (exConditionFactorBudget), and a
// factorization that an algorithm needs is reported as declined (exRootFactorBudget). The
// correct version is a factorizer that always terminates quickly.
const (
	exConditionFactorBudget = 2 * time.Second
	exRootFactorBudget      = 20 * time.Second
	// exProvedFactorBudget is for a quadratic proved irreducible: the solver has another way for it
	// (solve_system_retries.go).
	exProvedFactorBudget = 5 * time.Second
)

var errExFactorBudget = errors.New("the factorization did not finish within its time budget")

// exFactorize is spFactorize with a time budget. It works on copies, so a run that is abandoned
// shares nothing with the caller.
func exFactorize(p *spPoly, g *spGens, budget time.Duration) ([]spPolyFactor, error) {
	type result struct {
		factors []spPolyFactor
		err     error
	}
	own := &spGens{
		names:   append([]string(nil), g.names...),
		inverse: append([]bool(nil), g.inverse...),
		atomic:  append([]bool(nil), g.atomic...),
		index:   make(map[string]int, len(g.index)),
	}
	for k, v := range g.index {
		own.index[k] = v
	}
	q := p.clone()
	done := make(chan result, 1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				done <- result{err: fmt.Errorf("factorization failed: %v", r)}
			}
		}()
		_, factors, err := spFactorize(q, own)
		done <- result{factors, err}
	}()
	select {
	case r := <-done:
		return r.factors, r.err
	case <-time.After(budget):
		return nil, errExFactorBudget
	}
}

func (c *exCtx) addCondition(factor string) {
	cond := factor + " != 0"
	if !c.seen[cond] {
		c.seen[cond] = true
		c.conds = append(c.conds, cond)
	}
}

// conditions returns the recorded conditions, sorted, or nil when there are none.
func (c *exCtx) conditions() []string {
	if len(c.conds) == 0 {
		return nil
	}
	out := append([]string(nil), c.conds...)
	sort.Strings(out)
	return out
}

// inv inverts a nonzero element of K and records its numerator.
func (c *exCtx) inv(r *RationalFunc) *RationalFunc {
	c.requireNonzero(r.Num)
	return r.Inv()
}

// format prints an element of K in the input syntax, as numerator/denominator with the
// denominator primitive and its first term positive. The denominator is recorded: the printed
// expression must be defined wherever the result is claimed.
func (c *exCtx) format(r *RationalFunc) string {
	if r == nil || r.IsZero() {
		return "0"
	}
	num, errN := spFromPolyMV(r.Num, c.g)
	den, errD := spFromPolyMV(r.Den, c.g)
	if errN != nil || errD != nil {
		return r.String()
	}
	if vars, _ := spVarDegrees(den); len(vars) == 0 {
		num.scaleBy(new(big.Rat).Inv(spPrimitiveScale(den, c.g)))
		// A polynomial with a common denominator prints as (a + b)/2 rather than 1/2*a + 1/2*b,
		// which reads like 1/(2*a). Numbers keep their own form, 1/2.
		if nv, _ := spVarDegrees(num); len(nv) > 0 && !c.asPolynomial && num.den.Cmp(big.NewInt(1)) != 0 {
			common := num.den.String()
			num.den = big.NewInt(1)
			text, terms := num.format(c.g)
			if terms > 1 {
				text = "(" + text + ")"
			}
			return text + "/" + common
		}
		text, _ := num.format(c.g)
		return text
	}
	c.requireNonzeroSp(den)
	scale := new(big.Rat).Inv(spPrimitiveScale(den, c.g))
	den.scaleBy(scale)
	num.scaleBy(scale)
	nt, nn := num.format(c.g)
	dt, _ := den.format(c.g)
	if nn > 1 {
		nt = "(" + nt + ")"
	}
	if !isStandaloneIdentifier(dt) {
		dt = "(" + dt + ")"
	}
	return nt + "/" + dt
}

// --- the tower ring ---

// exElem is an element of an exTower: its coefficients in K on the monomial basis
// t1^e1 * ... * tm^em, at index e1 + d1*(e2 + d2*(...)). An element of a shorter tower is a
// prefix, so it is read in a longer one by padding with zeros.
type exElem []*RationalFunc

type exTower struct {
	c   *exCtx
	deg []int
	// rel[k][j], j < deg[k]: t_k^deg[k] = -sum_j rel[k][j] * t_k^j, each of length dimAt(k).
	rel [][]exElem
	// record, when not nil, takes the place of c.requireNonzero for an element that was inverted
	// (exact_functions.go).
	record func(t *exTower, u exElem, norm *PolyMV)
	// maxTerms, when not 0, stops rref with errExEntriesTooLarge once an entry left of the last column,
	// which is the right-hand side of a system, has more terms in its numerator or denominator.
	maxTerms int
}

// tooLarge reports whether u has more terms than t.maxTerms allows.
func (t *exTower) tooLarge(u exElem) bool {
	for _, r := range u {
		if polyMVTermCount(r.Num) > t.maxTerms || polyMVTermCount(r.Den) > t.maxTerms {
			return true
		}
	}
	return false
}

func (t *exTower) inverted(u exElem, norm *PolyMV) {
	if t.record != nil {
		t.record(t, u, norm)
		return
	}
	t.c.requireNonzero(norm)
}

func (t *exTower) dimAt(k int) int {
	d := 1
	for _, e := range t.deg[:k] {
		d *= e
	}
	return d
}

func (t *exTower) dim() int { return t.dimAt(len(t.deg)) }

// extend returns the tower with one more generator, defined by the monic polynomial with the
// given lower coefficients (lowest degree first).
func (t *exTower) extend(lower []exElem) *exTower {
	rel := make([]exElem, len(lower))
	for j, r := range lower {
		rel[j] = t.pad(r)
	}
	return &exTower{c: t.c, record: t.record, deg: append(append([]int(nil), t.deg...), len(lower)), rel: append(append([][]exElem(nil), t.rel...), rel)}
}

// gen returns the generator of level k (0-based).
func (t *exTower) gen(k int) exElem {
	if t.deg[k] == 1 {
		return t.neg(t.rel[k][0])
	}
	e := t.zero()
	e[t.dimAt(k)] = exOne
	return e
}

func (t *exTower) zero() exElem {
	e := make(exElem, t.dim())
	for i := range e {
		e[i] = exZero
	}
	return e
}

func (t *exTower) fromK(r *RationalFunc) exElem {
	e := t.zero()
	e[0] = r
	return e
}

func (t *exTower) pad(a exElem) exElem {
	D := t.dim()
	if len(a) == D {
		return a
	}
	out := make(exElem, D)
	n := copy(out, a)
	for i := n; i < D; i++ {
		out[i] = exZero
	}
	return out
}

func exIsZero(a exElem) bool {
	for _, c := range a {
		if c != nil && !c.IsZero() {
			return false
		}
	}
	return true
}

// exAddRaw returns a + sign*b for elements of the same length; a may be nil (zero).
func exAddRaw(a, b exElem, sign int) exElem {
	out := make(exElem, len(b))
	for i := range b {
		x := exZero
		if a != nil {
			x = a[i]
		}
		if sign < 0 {
			out[i] = x.Sub(b[i])
		} else {
			out[i] = x.Add(b[i])
		}
	}
	return out
}

func (t *exTower) add(a, b exElem, sign int) exElem { return exAddRaw(t.pad(a), t.pad(b), sign) }

func (t *exTower) neg(a exElem) exElem { return exAddRaw(nil, t.pad(a), -1) }

func (t *exTower) mul(a, b exElem) exElem { return t.mulAt(len(t.deg), t.pad(a), t.pad(b)) }

// exAbort carries the end of the work limit out of the arithmetic; decompose recovers it.
type exAbort struct{}

// mulK is the product in K. Under a work limit (exCtx.fieldWork) it charges the number of pairs
// of terms, and gives up by panic(exAbort{}) when the limit is reached.
func (c *exCtx) mulK(a, b *RationalFunc) *RationalFunc {
	if c.fieldWork != nil && !a.IsZero() && !b.IsZero() {
		size := func(r *RationalFunc) int64 { return int64(polyMVTermCount(r.Num) + polyMVTermCount(r.Den)) }
		if *c.fieldWork -= size(a) * size(b); *c.fieldWork < 0 {
			panic(exAbort{})
		}
	}
	return a.Mul(b)
}

// mulAt multiplies two elements of the tower of the first k levels.
func (t *exTower) mulAt(k int, a, b exElem) exElem {
	if k == 0 {
		return exElem{t.c.mulK(a[0], b[0])}
	}
	d, sub := t.deg[k-1], t.dimAt(k-1)
	prod := make([]exElem, 2*d-1)
	for i := 0; i < d; i++ {
		ai := a[i*sub : (i+1)*sub]
		if exIsZero(ai) {
			continue
		}
		for j := 0; j < d; j++ {
			bj := b[j*sub : (j+1)*sub]
			if exIsZero(bj) {
				continue
			}
			prod[i+j] = exAddRaw(prod[i+j], t.mulAt(k-1, ai, bj), 1)
		}
	}
	for e := 2*d - 2; e >= d; e-- {
		if prod[e] == nil || exIsZero(prod[e]) {
			continue
		}
		for j := 0; j < d; j++ {
			if r := t.rel[k-1][j]; !exIsZero(r) {
				prod[e-d+j] = exAddRaw(prod[e-d+j], t.mulAt(k-1, prod[e], r), -1)
			}
		}
	}
	out := make(exElem, d*sub)
	for i := 0; i < d; i++ {
		for s := 0; s < sub; s++ {
			out[i*sub+s] = exZero
			if prod[i] != nil {
				out[i*sub+s] = prod[i][s]
			}
		}
	}
	return out
}

// tryInv returns the inverse of u and the numerator of its norm, the determinant of
// multiplication by u on the K-basis of the tower, without recording anything. The inverse is
// adj(M)e0/det(M), whose entries are polynomials in the coefficients of u and of the relations
// divided by the norm, so the norm is the one quantity that must not vanish.
func (t *exTower) tryInv(u exElem) (exElem, *PolyMV, error) {
	u = t.pad(u)
	if exIsZero(u) {
		return nil, nil, errExNotUnit
	}
	D := t.dim()
	if D == 1 {
		return exElem{u[0].Inv()}, u[0].Num, nil
	}
	M := make([][]*RationalFunc, D)
	for i := range M {
		M[i] = make([]*RationalFunc, D+1)
		M[i][D] = exZero
	}
	M[0][D] = exOne
	for j := 0; j < D; j++ {
		bj := t.zero()
		bj[j] = exOne
		col := t.mul(u, bj)
		for i := 0; i < D; i++ {
			M[i][j] = col[i]
		}
	}
	det := exOne
	for col := 0; col < D; col++ {
		p := col
		for p < D && M[p][col].IsZero() {
			p++
		}
		if p == D {
			return nil, nil, errExNotUnit
		}
		M[col], M[p] = M[p], M[col]
		det = t.c.mulK(det, M[col][col])
		inv := M[col][col].Inv()
		for j := col; j <= D; j++ {
			M[col][j] = t.c.mulK(M[col][j], inv)
		}
		for i := 0; i < D; i++ {
			if i == col || M[i][col].IsZero() {
				continue
			}
			f := M[i][col]
			for j := col; j <= D; j++ {
				M[i][j] = M[i][j].Sub(t.c.mulK(f, M[col][j]))
			}
		}
	}
	v := make(exElem, D)
	for i := range v {
		v[i] = M[i][D]
	}
	return v, det.Num, nil
}

// inv inverts a unit and records its norm.
func (t *exTower) inv(u exElem) (exElem, error) {
	v, norm, err := t.tryInv(u)
	if err != nil {
		return nil, err
	}
	t.inverted(u, norm)
	return v, nil
}

// exScore ranks a pivot by the condition it costs: 0 for a number.
func exScore(norm *PolyMV) int {
	if norm.IsConstant() {
		return 0
	}
	return 1 + len(polyMVToDense(norm))
}

// rref reduces M in place to reduced row echelon form and returns the pivot columns. In each
// column the pivot is the candidate whose non-vanishing costs the least (a number if there is
// one), which keeps the reported conditions few; its norm is recorded.
func (t *exTower) rref(M [][]exElem) ([]int, error) {
	rows := len(M)
	if rows == 0 {
		return nil, nil
	}
	cols := len(M[0])
	if Q, numbers := t.numbers(M); numbers {
		R, pivots := ratRREF(Q)
		if !ratIsReduction(Q, R, pivots) {
			return nil, errors.New("the row reduction failed the check that its rows give the matrix back")
		}
		for i, row := range R {
			for j, q := range row {
				M[i][j] = t.pad(t.fromK(NewRationalConst(q)))
			}
		}
		return pivots, nil
	}
	var pivots []int
	r := 0
	for c := 0; c < cols && r < rows; c++ {
		best, bestScore, nonzero := -1, 0, false
		var bestInv exElem
		var bestNorm *PolyMV
		for i := r; i < rows; i++ {
			if exIsZero(M[i][c]) {
				continue
			}
			nonzero = true
			inv, norm, err := t.tryInv(M[i][c])
			if err != nil {
				continue
			}
			if s := exScore(norm); best < 0 || s < bestScore {
				best, bestScore, bestInv, bestNorm = i, s, inv, norm
			}
			if bestScore == 0 {
				break
			}
		}
		if best < 0 {
			if nonzero {
				return nil, errExNotUnit
			}
			continue
		}
		t.inverted(M[best][c], bestNorm)
		M[r], M[best] = M[best], M[r]
		for j := c; j < cols; j++ {
			M[r][j] = t.mul(M[r][j], bestInv)
		}
		for i := 0; i < rows; i++ {
			if i == r || exIsZero(M[i][c]) {
				continue
			}
			f := M[i][c]
			for j := c; j < cols; j++ {
				M[i][j] = t.add(M[i][j], t.mul(f, M[r][j]), -1)
				if t.maxTerms > 0 && j < cols-1 && t.tooLarge(M[i][j]) {
					return nil, errExEntriesTooLarge
				}
			}
		}
		pivots = append(pivots, c)
		r++
	}
	return pivots, nil
}

// numbers are the entries of M when all are rational numbers.
func (t *exTower) numbers(M [][]exElem) ([][]*big.Rat, bool) {
	Q := make([][]*big.Rat, len(M))
	for i, row := range M {
		Q[i] = make([]*big.Rat, len(row))
		for j, a := range row {
			for k, r := range a {
				if k > 0 && r != nil && !r.IsZero() {
					return nil, false
				}
			}
			q := new(big.Rat)
			if len(a) > 0 {
				var ok bool
				if q, ok = ratConstant(a[0]); !ok {
					return nil, false
				}
			}
			Q[i][j] = q
		}
	}
	return Q, true
}

// nullspaceFromRREF returns the basis of the null space read off a reduced matrix over its first
// cols columns: one vector per free column, 1 there and minus the reduced entries in the pivot
// positions. These vectors are independent (each is the only one that is nonzero in its free
// position) and there are cols - rank of them, so they span.
func (t *exTower) nullspaceFromRREF(R [][]exElem, pivots []int, cols int) [][]exElem {
	pivotRow := map[int]int{}
	for row, col := range pivots {
		if col < cols {
			pivotRow[col] = row
		}
	}
	var basis [][]exElem
	for free := 0; free < cols; free++ {
		if _, isPivot := pivotRow[free]; isPivot {
			continue
		}
		v := make([]exElem, cols)
		for j := range v {
			v[j] = t.zero()
		}
		v[free] = t.fromK(exOne)
		for col, row := range pivotRow {
			v[col] = t.neg(R[row][free])
		}
		basis = append(basis, v)
	}
	return basis
}

func (t *exTower) matVec(A [][]exElem, v []exElem) []exElem {
	out := make([]exElem, len(A))
	for i, row := range A {
		acc := t.zero()
		for j, a := range row {
			if !exIsZero(a) && !exIsZero(v[j]) {
				acc = t.add(acc, t.mul(a, v[j]), 1)
			}
		}
		out[i] = acc
	}
	return out
}

func (t *exTower) lift(A [][]*RationalFunc) [][]exElem {
	out := make([][]exElem, len(A))
	for i, row := range A {
		out[i] = make([]exElem, len(row))
		for j, a := range row {
			out[i][j] = t.fromK(a)
		}
	}
	return out
}

// hasRadicals reports whether some generator is not in K.
func (t *exTower) hasRadicals() bool {
	for _, d := range t.deg {
		if d > 1 {
			return true
		}
	}
	return false
}

// exSplitSign reads text as -body when it is a minus sign before an expression with no + or -
// outside parentheses, and as itself otherwise.
func exSplitSign(text string) (negative bool, body string) {
	s := strings.TrimSpace(text)
	if !strings.HasPrefix(s, "-") {
		return false, s
	}
	rest := strings.TrimSpace(s[1:])
	depth := 0
	for _, r := range rest {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
		case '+', '-':
			if depth == 0 {
				return false, s
			}
		}
	}
	return true, rest
}

// exAtomic reports whether text can be a factor or a base without parentheses: a name, a
// nonnegative integer, or one function call.
func exAtomic(text string) bool {
	if isStandaloneIdentifier(text) {
		return true
	}
	open := strings.IndexByte(text, '(')
	if open < 0 {
		for _, r := range text {
			if r < '0' || r > '9' {
				return false
			}
		}
		return text != ""
	}
	if !isStandaloneIdentifier(text[:open]) || !strings.HasSuffix(text, ")") {
		return false
	}
	depth := 0
	for k, r := range text[open:] {
		switch r {
		case '(':
			depth++
		case ')':
			if depth--; depth == 0 && open+k != len(text)-1 {
				return false
			}
		}
	}
	return true
}

// exCleanText rejects a display candidate with two operators in a row ("--x", "4*-x").
func exCleanText(text string) bool {
	compact := strings.ReplaceAll(text, " ", "")
	for _, bad := range []string{"--", "+-", "-+", "*-", "/-", "^-"} {
		if strings.Contains(compact, bad) {
			return false
		}
	}
	return compact != ""
}

// text prints an element with the given expressions for the generators, as a sum of
// coefficient*monomial terms with the signs of the coefficients and of the generators folded
// into the sign of each term. Unless that is one term in plainly printed generators, it is then
// offered to SimplifyAutoString, which returns only a candidate it certified equal to its input;
// its answer is used when it is cleanly printed, and the text as built otherwise.
func (t *exTower) text(a exElem, gens []string) string {
	a = t.pad(a)
	if !t.hasRadicals() {
		return t.c.format(a[0])
	}
	var b strings.Builder
	count, plain := 0, true // plain: every generator printed without parentheses
	for idx, coeff := range a {
		if coeff.IsZero() {
			continue
		}
		negative, ct := exSplitSign(t.c.format(coeff))
		var mono []string
		rest := idx
		for k, d := range t.deg {
			e := rest % d
			rest /= d
			if e == 0 {
				continue
			}
			gneg, body := exSplitSign(gens[k])
			if gneg && e%2 == 1 {
				negative = !negative
			}
			if !exAtomic(body) {
				body, plain = "("+body+")", false
			}
			if e > 1 {
				body = fmt.Sprintf("%s^%d", body, e)
			}
			mono = append(mono, body)
		}
		term := ct
		if len(mono) > 0 {
			term = strings.Join(mono, "*")
			if ct != "1" {
				if !exAtomic(ct) {
					ct = "(" + ct + ")"
				}
				term = ct + "*" + term
			}
		}
		switch {
		case count == 0 && negative:
			b.WriteString("-")
		case count > 0 && negative:
			b.WriteString(" - ")
		case count > 0:
			b.WriteString(" + ")
		}
		if count > 0 || negative {
			if neg2, _ := exSplitSign(term); neg2 || strings.ContainsAny(term, "+") && !exAtomic(term) && len(mono) == 0 {
				term = "(" + term + ")"
			}
		}
		b.WriteString(term)
		count++
	}
	if count == 0 {
		return "0"
	}
	raw := b.String()
	if count > 1 || !plain {
		if s, err := SimplifyAutoString(raw); err == nil && exCleanText(s) {
			return s
		}
	}
	if count == 1 && len(raw) > 2 && raw[0] == '(' && exAtomic("f"+raw) {
		raw = raw[1 : len(raw)-1] // a bare generator
	}
	return raw
}

// numericallyZero evaluates, in 256-bit arithmetic with the parameters at fixed sample values, an
// expression that exact arithmetic has proved to be zero. It guards the one step that proof does
// not cover: the text of the roots, which the equation solver writes, and its simplification for
// display. It reports false only for a value that is clearly not zero; an expression that cannot
// be evaluated at the sample (a pole there, say) is not evidence of anything.
func (c *exCtx) numericallyZero(expr string) bool {
	ev, err := NewAnswerEvaluator(expr, "")
	if err != nil {
		return true
	}
	point := map[string]complex128{}
	for k, name := range c.g.names {
		if !exIsNumberSymbol(name) {
			point[name] = complex(0.37+0.21*float64(k), 0.11)
		}
	}
	v := ev.Eval(point)
	if v.Err != "" {
		return true
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return math.Hypot(re, im) < 1e-20
}

// --- matrices over K ---

func exParseMatrix(c *exCtx, raw string) ([][]*RationalFunc, error) {
	rows, err := parseSymbolicMatrix(raw)
	if err != nil {
		return nil, exInputErr("%v", err)
	}
	A := make([][]*RationalFunc, len(rows))
	for i, row := range rows {
		A[i] = make([]*RationalFunc, len(row))
		for j, entry := range row {
			if A[i][j], err = c.parse(entry); err != nil {
				var in *ExactInputError
				if errors.As(err, &in) {
					return nil, exInputErr("matrix entry (%d,%d): %s", i, j, in.Msg)
				}
				return nil, fmt.Errorf("matrix entry (%d,%d): %w", i, j, err)
			}
		}
	}
	return A, c.checkConstants()
}

func exParseVector(c *exCtx, raw, name string) ([]*RationalFunc, error) {
	entries, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, exInputErr("%s: %v", name, err)
	}
	if len(entries) == 0 {
		return nil, exInputErr("%s must not be empty", name)
	}
	v := make([]*RationalFunc, len(entries))
	for i, entry := range entries {
		if strings.HasPrefix(strings.TrimSpace(entry), "[") {
			return nil, exInputErr("%s takes a list of entries such as \"[3,1]\", not a list of rows", name)
		}
		if v[i], err = c.parse(entry); err != nil {
			var in *ExactInputError
			if errors.As(err, &in) {
				return nil, exInputErr("%s entry %d: %s", name, i, in.Msg)
			}
			return nil, fmt.Errorf("%s entry %d: %w", name, i, err)
		}
	}
	return v, c.checkConstants()
}

func exNeedSquare(A [][]*RationalFunc, name string) error {
	if len(A) != len(A[0]) {
		return exInputErr("%s needs a square matrix, and this one is %d by %d", name, len(A), len(A[0]))
	}
	return nil
}

// exFaddeev runs the Faddeev-LeVerrier recursion M_1 = I, c_{n-k} = -tr(A*M_k)/k,
// M_{k+1} = A*M_k + c_{n-k}*I. It returns the coefficients of det(x*I - A), lowest degree first
// (coef[n] = 1), and M_n, for which A*M_n = -c_0*I. Only ring operations and divisions by the
// integers 1..n occur, so the result holds for every value of the parameters.
func exFaddeev(A [][]*RationalFunc) (coef []*RationalFunc, last [][]*RationalFunc) {
	n := len(A)
	coef = make([]*RationalFunc, n+1)
	coef[n] = exOne
	M := make([][]*RationalFunc, n)
	for i := range M {
		M[i] = make([]*RationalFunc, n)
		for j := range M[i] {
			M[i][j] = exZero
		}
		M[i][i] = exOne
	}
	for k := 1; k <= n; k++ {
		AM := exMatMul(A, M)
		tr := exZero
		for i := 0; i < n; i++ {
			tr = tr.Add(AM[i][i])
		}
		c := tr.Neg().Mul(NewRationalConst(big.NewRat(1, int64(k))))
		coef[n-k] = c
		if k < n {
			for i := 0; i < n; i++ {
				AM[i][i] = AM[i][i].Add(c)
			}
			M = AM
		}
	}
	return coef, M
}

// exCharpolyCoefficients are the coefficients of det(x*I - A), lowest degree first.
func exCharpolyCoefficients(A [][]*RationalFunc) []*RationalFunc {
	Q, numbers := ratConstants(A)
	if !numbers {
		coef, _ := exFaddeev(A)
		return coef
	}
	numeric := ratCharpoly(Q)
	coef := make([]*RationalFunc, len(numeric))
	for k, q := range numeric {
		coef[k] = NewRationalConst(q)
	}
	return coef
}

func exMatMul(A, B [][]*RationalFunc) [][]*RationalFunc {
	out := make([][]*RationalFunc, len(A))
	for i := range A {
		out[i] = make([]*RationalFunc, len(B[0]))
		for j := range out[i] {
			acc := exZero
			for k := range B {
				if !A[i][k].IsZero() && !B[k][j].IsZero() {
					acc = acc.Add(A[i][k].Mul(B[k][j]))
				}
			}
			out[i][j] = acc
		}
	}
	return out
}

func (c *exCtx) formatMatrix(A [][]*RationalFunc) [][]string {
	out := make([][]string, len(A))
	for i, row := range A {
		out[i] = make([]string, len(row))
		for j, a := range row {
			out[i][j] = c.format(a)
		}
	}
	return out
}

func (t *exTower) formatVectors(vs [][]exElem, gens []string) [][]string {
	out := make([][]string, len(vs))
	for i, v := range vs {
		out[i] = make([]string, len(v))
		for j, a := range v {
			out[i][j] = t.text(a, gens)
		}
	}
	return out
}

// ExactInverse is the inverse of a matrix over K. It is valid wherever Conditions hold.
type ExactInverse struct {
	Matrix      [][]string
	Determinant string
	Conditions  []string
}

// MatrixInverseExact inverts a square matrix exactly. The inverse is -M_n/c_0 of the
// Faddeev-LeVerrier recursion, which divides by the determinant only, so the one condition is
// that the determinant (and the denominators of the input) do not vanish. A*inverse = I is then
// checked entry by entry. A determinant that is zero identically gives ErrExactSingular.
func MatrixInverseExact(matrixRaw string) (*ExactInverse, error) {
	c := newExCtx()
	A, err := exParseMatrix(c, matrixRaw)
	if exNotRational(err) {
		f, A, _, err := readFunctions(matrixRaw, "")
		if err != nil {
			return nil, err
		}
		return f.inverse(A)
	}
	if err != nil {
		return nil, err
	}
	if err := exNeedSquare(A, "inverse"); err != nil {
		return nil, err
	}
	n := len(A)
	if Q, numbers := ratConstants(A); numbers {
		return c.numericInverse(Q)
	}
	coef, M := exFaddeev(A)
	det := coef[0]
	if n%2 == 1 {
		det = det.Neg()
	}
	if det.IsZero() {
		return nil, ErrExactSingular
	}
	scale := c.inv(coef[0]).Neg()
	inv := make([][]*RationalFunc, n)
	for i := range inv {
		inv[i] = make([]*RationalFunc, n)
		for j := range inv[i] {
			inv[i][j] = M[i][j].Mul(scale)
		}
	}
	for i, row := range exMatMul(A, inv) {
		for j, e := range row {
			want := exZero
			if i == j {
				want = exOne
			}
			if !e.Sub(want).IsZero() {
				return nil, fmt.Errorf("the inverse failed the check A*inverse = I at entry (%d,%d)", i, j)
			}
		}
	}
	res := &ExactInverse{Matrix: c.formatMatrix(inv), Determinant: c.format(det)}
	res.Conditions = c.conditions()
	return res, nil
}

// numericInverse is the inverse of a matrix of numbers (exact_integer_linalg.go), checked by A*inverse = I.
func (c *exCtx) numericInverse(Q [][]*big.Rat) (*ExactInverse, error) {
	inverse, det, ok := ratInverse(Q)
	if !ok {
		return nil, ErrExactSingular
	}
	identity := make([][]*big.Rat, len(Q))
	for i := range identity {
		identity[i] = make([]*big.Rat, len(Q))
		for j := range identity[i] {
			identity[i][j] = new(big.Rat)
		}
		identity[i][i].SetInt64(1)
	}
	if !ratProductIs(Q, inverse, identity) {
		return nil, fmt.Errorf("the inverse failed the check A*inverse = I")
	}
	res := &ExactInverse{Matrix: make([][]string, len(Q)), Determinant: c.format(NewRationalConst(det)), Conditions: c.conditions()}
	for i, row := range inverse {
		res.Matrix[i] = make([]string, len(row))
		for j, q := range row {
			res.Matrix[i][j] = c.format(NewRationalConst(q))
		}
	}
	return res, nil
}

// ExactRREF is a reduced row echelon form with its rank and pivot columns (0-based), valid
// wherever Conditions hold.
type ExactRREF struct {
	Matrix     [][]string
	Rank       int
	Pivots     []int
	Conditions []string
}

// MatrixRREFExact row-reduces a matrix over K. See the file comment for what Conditions mean.
func MatrixRREFExact(matrixRaw string) (*ExactRREF, error) {
	c := newExCtx()
	A, err := exParseMatrix(c, matrixRaw)
	if exNotRational(err) {
		f, A, _, err := readFunctions(matrixRaw, "")
		if err != nil {
			return nil, err
		}
		return f.rref(A)
	}
	if err != nil {
		return nil, err
	}
	t := &exTower{c: c}
	M := t.lift(A)
	pivots, err := t.rref(M)
	if err != nil {
		return nil, err
	}
	if pivots == nil {
		pivots = []int{}
	}
	res := &ExactRREF{Matrix: t.formatVectors(M, nil), Rank: len(pivots), Pivots: pivots}
	res.Conditions = c.conditions()
	return res, nil
}

// ExactNullspace is a basis of the null space, valid wherever Conditions hold.
type ExactNullspace struct {
	Basis      [][]string
	Rank       int
	Conditions []string
}

// MatrixNullspaceExact returns a basis of {v : A*v = 0}, read off the reduced row echelon form
// (nullspaceFromRREF). Each vector is then multiplied by the original matrix and checked to give
// zero exactly.
func MatrixNullspaceExact(matrixRaw string) (*ExactNullspace, error) {
	c := newExCtx()
	A, err := exParseMatrix(c, matrixRaw)
	if exNotRational(err) {
		f, A, _, err := readFunctions(matrixRaw, "")
		if err != nil {
			return nil, err
		}
		return f.nullspace(A)
	}
	if err != nil {
		return nil, err
	}
	t := &exTower{c: c}
	basis, rank, err := t.nullspace(t.lift(A))
	if err != nil {
		return nil, err
	}
	res := &ExactNullspace{Basis: t.formatVectors(basis, nil), Rank: rank}
	res.Conditions = c.conditions()
	return res, nil
}

// nullspace returns a verified basis of the null space of A and the rank of A.
func (t *exTower) nullspace(A [][]exElem) ([][]exElem, int, error) {
	M := make([][]exElem, len(A))
	for i := range A {
		M[i] = append([]exElem(nil), A[i]...)
	}
	pivots, err := t.rref(M)
	if err != nil {
		return nil, 0, err
	}
	cols := len(A[0])
	basis := t.nullspaceFromRREF(M, pivots, cols)
	if len(basis)+len(pivots) != cols {
		return nil, 0, fmt.Errorf("the null space basis has %d vectors for rank %d and %d columns", len(basis), len(pivots), cols)
	}
	for _, v := range basis {
		for i, e := range t.matVec(A, v) {
			if !exIsZero(e) {
				return nil, 0, fmt.Errorf("a null space vector failed the check A*v = 0 in row %d", i)
			}
		}
	}
	if basis == nil {
		basis = [][]exElem{}
	}
	return basis, len(pivots), nil
}

// ExactCharpoly is det(Variable*I - A).
type ExactCharpoly struct {
	Polynomial string
	Variable   string
	// Coefficients lists the coefficients, lowest degree first; the last is 1.
	Coefficients []string
	Conditions   []string
}

// MatrixCharpolyExact returns the characteristic polynomial det(variable*I - A), the convention
// of the REPL's matrix_charpoly, by the Faddeev-LeVerrier recursion. It holds for every value of
// the parameters at which the entries are defined, which is all Conditions can say.
func MatrixCharpolyExact(matrixRaw, variable string) (*ExactCharpoly, error) {
	variable = strings.TrimSpace(variable)
	if variable == "" {
		variable = "lambda"
	}
	if !isStandaloneIdentifier(variable) || exIsNumberSymbol(variable) || variable == "i" || variable == "I" {
		return nil, exInputErr("%q is not a variable name", variable)
	}
	c := newExCtx()
	A, err := exParseMatrix(c, matrixRaw)
	if exNotRational(err) {
		f, A, _, err := readFunctions(matrixRaw, "")
		if err != nil {
			return nil, err
		}
		return f.charpoly(A, variable)
	}
	if err != nil {
		return nil, err
	}
	if err := exNeedSquare(A, "charpoly"); err != nil {
		return nil, err
	}
	if _, clash := c.g.index[variable]; clash {
		return nil, exInputErr("the matrix already contains the symbol %s: choose another name with --var", variable)
	}
	coef := exCharpolyCoefficients(A)
	res := &ExactCharpoly{Variable: variable, Coefficients: make([]string, len(coef))}
	x, err := c.parse(variable)
	if err != nil {
		return nil, err
	}
	sum, power := exZero, exOne
	for k, ck := range coef {
		res.Coefficients[k] = c.format(ck)
		sum = sum.Add(ck.Mul(power))
		power = power.Mul(x)
	}
	c.asPolynomial = true // lambda^2 - 5/6*lambda + 1/6, not (6*lambda^2 - ...)/6
	res.Polynomial = c.format(sum)
	c.asPolynomial = false
	res.Conditions = c.conditions()
	return res, nil
}

// ExactLinearSolution is the solution set of A*x = b: empty when not Consistent, the single
// vector Particular when Basis is empty, and Particular + span(Basis) otherwise.
type ExactLinearSolution struct {
	Consistent bool
	Particular []string
	Basis      [][]string
	// Constants names the arbitrary constant of each vector of Basis: the first of c1, c2, ...
	// that the matrix and the right-hand side do not use.
	Constants  []string
	Rank       int
	Conditions []string
}

// LinearSolveExact solves A*x = b over K by reducing the augmented matrix. A pivot in the last
// column is an equation 0 = 1, so there is no solution. Otherwise the particular solution has
// the reduced right-hand side in the pivot positions and zeros in the free ones, and the
// homogeneous solutions are the null space of A. Both are checked against A and b.
func LinearSolveExact(matrixRaw, rhsRaw string) (*ExactLinearSolution, error) {
	c := newExCtx()
	A, err := exParseMatrix(c, matrixRaw)
	functions := func() (*ExactLinearSolution, error) {
		f, A, b, err := readFunctions(matrixRaw, rhsRaw)
		if err != nil {
			return nil, err
		}
		return f.linsolve(A, b, matrixRaw, rhsRaw)
	}
	if exNotRational(err) {
		return functions()
	}
	if err != nil {
		return nil, err
	}
	b, err := exParseVector(c, rhsRaw, "--rhs")
	if exNotRational(err) {
		return functions()
	}
	if err != nil {
		return nil, err
	}
	if len(b) != len(A) {
		return nil, exInputErr("the matrix has %d rows and --rhs has %d entries", len(A), len(b))
	}
	t := &exTower{c: c}
	bt := make([]exElem, len(b))
	for i := range b {
		bt[i] = t.fromK(b[i])
	}
	sol, err := t.linsolve(t.lift(A), bt)
	if err != nil {
		return nil, err
	}
	res := &ExactLinearSolution{Consistent: sol.consistent, Rank: sol.rank, Basis: [][]string{}}
	if sol.consistent {
		res.Particular = t.formatVectors([][]exElem{sol.particular}, nil)[0]
		res.Basis = t.formatVectors(sol.basis, nil)
		res.Constants = unusedConstantNames(len(res.Basis), matrixRaw, rhsRaw)
	}
	res.Conditions = c.conditions()
	return res, nil
}

type exLinearSolution struct {
	consistent bool
	particular []exElem
	basis      [][]exElem
	rank       int
}

func (t *exTower) linsolve(A [][]exElem, b []exElem) (*exLinearSolution, error) {
	rows, cols := len(A), len(A[0])
	M := make([][]exElem, rows)
	for i := range A {
		M[i] = append(append([]exElem(nil), A[i]...), b[i])
	}
	pivots, err := t.rref(M)
	if err != nil {
		return nil, err
	}
	if len(pivots) > 0 && pivots[len(pivots)-1] == cols {
		return &exLinearSolution{rank: len(pivots) - 1}, nil
	}
	sol := &exLinearSolution{consistent: true, rank: len(pivots), particular: make([]exElem, cols)}
	for j := range sol.particular {
		sol.particular[j] = t.zero()
	}
	for row, col := range pivots {
		sol.particular[col] = M[row][cols]
	}
	sol.basis = t.nullspaceFromRREF(M, pivots, cols)
	if sol.basis == nil {
		sol.basis = [][]exElem{}
	}
	if len(sol.basis)+len(pivots) != cols {
		return nil, fmt.Errorf("the homogeneous basis has %d vectors for rank %d and %d unknowns", len(sol.basis), len(pivots), cols)
	}
	for i, e := range t.matVec(A, sol.particular) {
		if !exIsZero(t.add(e, b[i], -1)) {
			return nil, fmt.Errorf("the particular solution failed the check A*x = b in row %d", i)
		}
	}
	for _, v := range sol.basis {
		for i, e := range t.matVec(A, v) {
			if !exIsZero(e) {
				return nil, fmt.Errorf("a homogeneous solution failed the check A*v = 0 in row %d", i)
			}
		}
	}
	return sol, nil
}
