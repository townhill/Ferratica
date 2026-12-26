package polynomial

import (
	"cmp"
	"math"
	"math/big"
	"slices"
	"strings"
	"time"

	"ferratica/ast"
)

// The largest and the smallest value of a function of several variables under conditions, by the critical points inside the set
// and on every part of its boundary.
//
// THE CANDIDATES. Let T be the set with every < read as <=. At a local extreme of f on T let B be the inequalities that are
// tight. The gradients of f, of the tight conditions g and of the equations h are then linearly dependent there: the
// conditions of F. John,
//
//	u0*grad f + sum u_i*grad g_i + sum v_j*grad h_j = 0,   not all of u0, u_i, v_j zero
//
// (E. Hansen, G. W. Walster, Global Optimization Using Interval Analysis, 2nd ed. 2004, (13.2.1a)-(13.2.1d)). They hold without any
// assumption on the conditions; Lagrange's rule with u0 = 1 needs the gradients of the conditions to be
// independent (J. Nocedal, S. J. Wright, Numerical Optimization, 2nd ed. 2006, Theorem 12.1, p. 321). With k tight
// conditions and equations, k < n, dependent means that all minors with k+1 rows of the matrix of the gradients
// are 0. With k >= n it is always true, and n of the equations say where the point is. So for every set B with k <= n the
// system
//
//	h = 0,  g_B = 0,  minors = 0
//
// is solved. SolveSystemStrings lists all its complex solutions or none, and those that are real and satisfy the other
// conditions are kept. The multipliers never appear.
//
// THE PROOF. The best candidate is the best value on T when that value is attained at all. It is, when the points of T
// where f is at least as good lie in a bounded set on which everything is continuous, by the theorem of Weierstrass. Two proofs:
//
//   - The numeric search of package globalopt drops every part of space where a condition fails or f is worse, and what is
//     left is bounded.
//   - The leading forms of polynomials show that the set is bounded, or that f grows at infinity (bounded, below), or that f
//     tends to a value at infinity that is worse than the best one (valueAtInfinity).
//
// Without a proof Global is false, and the best candidate is only given when the numeric search found nothing better.
//
// STRICT CONDITIONS. A best point where a strict condition is tight does not belong to the set. When the gradients of the
// tight conditions and equations are independent there, points of the set come as near as one likes (the implicit function theorem),
// so the value is the bound and is not attained.
//
// NO BOUND. A path x_i = c or c*t^k along which every condition holds from some t on, and f goes to infinity, is a proof
// that there is no bound (unbounded).

const methodBoundary = "critical points and Lagrange multipliers"

const (
	boundaryMaxVariables = 6
	boundaryMaxSystems   = 400
	// boundaryProofLimit bounds the numeric proof.
	boundaryProofLimit = 3 * time.Second
	// boundaryCheckLimit bounds the numeric search that only checks a proved answer.
	boundaryCheckLimit = 200 * time.Millisecond
)

// newPointSearch gives the evaluation of a problem in several variables at exact points.
func newPointSearch(t *optimizeTask) *lineSearch {
	return &lineSearch{v: newPwEnv(), t: t, markSeen: map[string]bool{}}
}

// valueAt is e at a point, nil where it has no real value.
func (o *lineSearch) valueAt(e ast.Expr, vars []string, point []ast.Expr) *dfForm {
	for i, name := range vars {
		e = substituteSymbolAST(e, name, point[i])
	}
	o.v.work = 0
	return o.at(e, nil)
}

type boundaryPoint struct {
	x      []*dfForm
	near   []float64
	value  *dfForm
	tight  []int // the inequalities that are tight
	family bool  // one of infinitely many with the same value
}

type boundarySearch struct {
	*lineSearch
	vars       []string
	gaps       []ast.Expr // left - right of every condition
	f          *dfForm
	slope      []*dfForm   // of f
	g          []*dfForm   // the forms of the gaps
	slopes     [][]*dfForm // of the gaps
	candidates []boundaryPoint
	// loose are the values on families of critical points of which no real point in the set was found.
	loose []*dfForm
}

func (t *optimizeTask) solveBoundary() (*Optimum, error) {
	if names := t.parameters(); len(names) > 0 {
		return nil, optimizeDecline("in several variables the exact method needs a number for %s", strings.Join(names, ", "))
	}
	if len(t.vars) > boundaryMaxVariables {
		return nil, optimizeDecline("the exact method takes at most %d variables here", boundaryMaxVariables)
	}
	s := &boundarySearch{lineSearch: newPointSearch(t), vars: t.vars}
	var out *Optimum
	why, ok := dfTry(func() { out = s.solve() })
	if !ok {
		return nil, optimizeDecline("%s", why)
	}
	return out, nil
}

func (s *boundarySearch) solve() *Optimum {
	v := s.v
	// Conditions without a variable hold or do not.
	kept := &optimizeTask{f: s.t.f, vars: s.t.vars, maximize: s.t.maximize}
	for _, c := range s.t.where {
		if slices.ContainsFunc(s.vars, func(name string) bool { return containsVariable(c.left, name) || containsVariable(c.right, name) }) {
			kept.where = append(kept.where, c)
		} else if s.holdsAt(ast.NewCall(c.sign, c.left, c.right), nil) != pwTrue {
			return &Optimum{Method: methodBoundary}
		}
	}
	s.t = kept
	for _, c := range s.t.where {
		s.gaps = append(s.gaps, ast.NewSub(c.left, c.right))
	}
	if out := s.unbounded(); out != nil {
		return out
	}
	s.read()
	s.collect()
	closed := s.closure()
	everywhere := s.continuous()
	proved := everywhere && closed.bounded()
	if len(s.candidates) == 0 {
		if !proved {
			r, err := closed.searchNumerically(NumericOptimizeOptions{Limit: boundaryProofLimit, valueOnly: true})
			proved = err == nil && !r.Feasible
		}
		if proved {
			return &Optimum{Method: methodBoundary}
		}
		v.fail("no critical point satisfies the conditions, so the best value is approached at the edge of the domain or at infinity, if there is one")
	}
	best := s.candidates[0]
	for _, c := range s.candidates[1:] {
		if s.compare(c.value, best.value) > 0 {
			best = c
		}
	}
	for _, value := range s.loose {
		if s.compare(value, best.value) > 0 {
			v.fail("whether a family of critical points holds one in the set is not decided")
		}
	}
	value, ok := optimizeNumber(s.text(best.value))
	if !ok {
		v.fail("the best value could not be computed")
	}
	out := &Optimum{Feasible: true, Method: methodBoundary, Value: s.text(best.value), AllPoints: true}
	if !proved && everywhere {
		far, ok := closed.valueAtInfinity()
		proved = ok && s.compare(best.value, far) > 0
	}
	limit := boundaryProofLimit
	if proved {
		limit = boundaryCheckLimit
	}
	r, err := closed.searchNumerically(NumericOptimizeOptions{Limit: limit, valueOnly: true})
	direction := 1.0
	if !s.t.maximize {
		direction = -1
	}
	tolerance := 1e-7 * (1 + math.Abs(value))
	switch {
	case err == nil && (!r.Feasible || direction*(r.Value-value) > tolerance || r.Global && direction*(value-r.Value) > tolerance):
		v.fail("the numeric search finds a better value than the critical points have")
	case err != nil && !proved:
		v.fail(err.Error())
	}
	out.Global = proved || r.Global
	s.places(out, best)
	return out
}

// compare is 1 when a is beyond b in the direction asked for.
func (s *boundarySearch) compare(a, b *dfForm) int {
	s.v.work = 0
	if sign := s.signOf(s.v.sub(a, b)); s.t.maximize {
		return sign
	} else {
		return -sign
	}
}

// closure is the problem with every < read as <=.
func (s *boundarySearch) closure() *optimizeTask {
	out := &optimizeTask{f: s.t.f, vars: s.t.vars, maximize: s.t.maximize}
	for _, c := range s.t.where {
		switch c.sign {
		case ast.LessHead:
			c.sign = ast.LessEqualHead
		case ast.GreaterHead:
			c.sign = ast.GreaterEqualHead
		}
		out.where = append(out.where, c)
	}
	return out
}

// places fills in where the best value is.
func (s *boundarySearch) places(out *Optimum, best boundaryPoint) {
	v := s.v
	var inside, edge []boundaryPoint
	for _, c := range s.candidates {
		if s.compare(c.value, best.value) != 0 {
			continue
		}
		out.AllPoints = out.AllPoints && !c.family
		if slices.ContainsFunc(c.tight, func(i int) bool { return s.t.where[i].strict() }) {
			edge = append(edge, c)
		} else {
			inside = append(inside, c)
		}
	}
	out.AllPoints = out.AllPoints && out.Global && !slices.ContainsFunc(s.loose, func(u *dfForm) bool { return s.compare(u, best.value) == 0 })
	byPlace := func(a, b boundaryPoint) int { return slices.Compare(a.near, b.near) }
	if len(inside) > 0 {
		out.Attained = true
		slices.SortFunc(inside, byPlace)
		for _, c := range inside {
			out.Points = append(out.Points, OptimumPoint{Coordinates: s.texts(c.x), OnBoundary: len(c.tight) > 0})
		}
		return
	}
	slices.SortFunc(edge, byPlace)
	for _, c := range edge {
		if s.independent(c) {
			out.Approached = s.texts(c.x)
			for _, x := range c.x {
				out.path = append(out.path, v.constantAST(x))
			}
			return
		}
	}
	v.fail("the best value belongs to a point outside the set, and whether the set comes near it is not decided")
}

func (s *boundarySearch) texts(x []*dfForm) []string {
	out := make([]string, len(x))
	for i, u := range x {
		out[i] = s.text(u)
	}
	return out
}

// ---- reading ----

// read makes the forms and their derivatives, and proves that everything is smooth where it is defined.
func (s *boundarySearch) read() {
	v := s.v
	for i, c := range s.t.where {
		gap := v.fromAST(s.gaps[i])
		s.g = append(s.g, gap)
		switch c.sign {
		case ast.LessHead, ast.LessEqualHead:
			v.know(gap, dfNeg|dfNil)
		case ast.GreaterHead, ast.GreaterEqualHead:
			v.know(gap, dfPos|dfNil)
		}
	}
	s.f = v.fromAST(s.t.f)
	for _, e := range append([]ast.Expr{s.t.f}, s.gaps...) {
		for _, guard := range s.guardsOf(e) {
			if guard.need == needNonnegative && v.sign(guard.g) <= 0 && !s.positiveOnSet(guard.g) {
				v.fail("the function or a condition has a root or an inverse function that is not smooth where " + v.format(guard.g) + " = 0, which the set may reach")
			}
		}
	}
	gradient := func(u *dfForm) []*dfForm {
		out := make([]*dfForm, len(s.vars))
		for k, name := range s.vars {
			v.work = 0
			out[k] = v.derivative(u, name)
		}
		return out
	}
	s.slope = gradient(s.f)
	for _, g := range s.g {
		s.slopes = append(s.slopes, gradient(g))
	}
}

// guardsOf lists what has to hold for e to have a real value.
func (s *boundarySearch) guardsOf(e ast.Expr) []lineGuard {
	v := s.v
	if !slices.ContainsFunc(s.vars, func(name string) bool { return containsVariable(e, name) }) {
		return nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return nil
	case *ast.UnaryExpr:
		return s.guardsOf(n.Expr)
	case *ast.BinaryExpr:
		out := append(s.guardsOf(n.Left), s.guardsOf(n.Right)...)
		switch n.Op {
		case ast.BinaryDiv:
			out = append(out, lineGuard{v.fromAST(n.Right), needNonzero})
		case ast.BinaryPow:
			out = append(out, s.powerGuards(v.fromAST(n.Left), v.fromAST(n.Right))...)
		}
		return out
	case *ast.CallExpr:
		if n.Callee == nil || ast.IsListCall(n) {
			break
		}
		if ast.IsPiecewiseCall(n) || stepFunctionName(n) != "" {
			v.fail("in several variables the exact method does not take a function with cases or kinks (" + n.Callee.Name + ")")
		}
		var out []lineGuard
		args := make([]*dfForm, len(n.Args))
		for i, a := range n.Args {
			out = append(out, s.guardsOf(a)...)
			args[i] = v.fromAST(a)
		}
		guards, known := s.lineGuards(n.Callee.Name, args)
		if !known {
			s.unknownFunction(n.Callee.Name)
		}
		return append(out, guards...)
	}
	v.fail("the function holds a construct that the exact method does not read")
	return nil
}

// positiveOnSet proves by the numeric search that u > 0 on the closed set.
func (s *boundarySearch) positiveOnSet(u *dfForm) bool {
	least := s.closure()
	least.f, least.maximize = s.v.sumAST(u), false
	r, err := least.searchNumerically(NumericOptimizeOptions{Limit: time.Second})
	return err == nil && (!r.Feasible || r.Global && r.Bound > 0)
}

// continuous proves that the function and the conditions have values on the whole closed set, or rather that nothing there has a
// denominator that is 0 or the like. Then the points of it where f is at least c form a closed set.
func (s *boundarySearch) continuous() bool {
	for _, e := range append([]ast.Expr{s.t.f}, s.gaps...) {
		for _, guard := range s.guardsOf(e) {
			known := s.v.sign(guard.g)
			if known > 0 || known < 0 && guard.need == needNonzero {
				continue
			}
			if !s.positiveOnSet(guard.g) {
				return false
			}
		}
	}
	return true
}

// ---- the candidates ----

// collect solves the system of every part of the boundary.
func (s *boundarySearch) collect() {
	var equations, inequalities []int
	for i, c := range s.t.where {
		if c.equation() {
			equations = append(equations, i)
		} else {
			inequalities = append(inequalities, i)
		}
	}
	n := len(s.vars)
	systems := 0
	var choose func(from int, tight []int)
	choose = func(from int, tight []int) {
		if systems++; systems > boundaryMaxSystems {
			s.v.fail("the boundary has too many parts")
		}
		s.part(append(slices.Clone(equations), tight...))
		if len(equations)+len(tight) >= n {
			return
		}
		for i := from; i < len(inequalities); i++ {
			choose(i+1, append(slices.Clone(tight), inequalities[i]))
		}
	}
	choose(0, nil)
}

// part finds the points where these conditions are tight and the gradients are dependent.
func (s *boundarySearch) part(tight []int) {
	var system []*dfForm
	rows := [][]*dfForm{s.slope}
	for _, i := range tight {
		system = append(system, s.g[i])
		rows = append(rows, s.slopes[i])
	}
	if len(rows) <= len(s.vars) {
		s.eachMinor(rows, func(minor *dfForm) bool {
			system = append(system, minor)
			return true
		})
	}
	var texts []string
	for _, u := range system {
		text, zero, never := s.equationText(u)
		if never {
			return
		}
		if !zero && !slices.Contains(texts, text) {
			texts = append(texts, text)
		}
	}
	if len(texts) == 0 { // every point is critical
		s.family(slices.Clone(s.vars), s.vars)
		return
	}
	solved, err := SolveSystemStrings(texts, s.vars)
	if err != nil {
		s.v.fail("the critical points are not all found: " + err.Error())
	}
	if !solved.Consistent {
		return
	}
	if len(solved.Conditions) > 0 {
		s.v.fail("the critical points depend on a condition that is not decided: " + solved.Conditions[0])
	}
	if len(solved.Parameters) > 0 {
		s.v.fail("there are infinitely many critical points")
	}
	if solved.Solutions == nil {
		at := slices.Clone(solved.Particular)
		for k, constant := range solved.Constants {
			for i := range at {
				if solved.Basis[k][i] != "0" {
					at[i] = "(" + at[i] + ")+(" + solved.Basis[k][i] + ")*" + constant
				}
			}
		}
		s.family(at, solved.Constants)
		return
	}
	for i, at := range solved.Solutions {
		if solved.Free != nil && len(solved.Free[i]) > 0 {
			s.family(at, solved.Free[i])
			continue
		}
		isReal := true
		for _, x := range at {
			real, err := criticalIsReal(x)
			if err != nil {
				if !criticalRealByConjugation(solved.Solutions, i) {
					s.v.fail("whether a critical point is real could not be decided")
				}
				real = true
			}
			if isReal = isReal && real; !isReal {
				break
			}
		}
		if isReal {
			s.keep(pointExprs(at), false)
		}
	}
}

// eachMinor gives the largest minors of the rows, until f returns false.
func (s *boundarySearch) eachMinor(rows [][]*dfForm, f func(*dfForm) bool) {
	n, k := len(rows[0]), len(rows)
	var choose func(from int, columns []int) bool
	choose = func(from int, columns []int) bool {
		if len(columns) == k {
			s.v.work = 0
			return f(s.determinant(rows, columns))
		}
		for c := from; c < n; c++ {
			if !choose(c+1, append(slices.Clone(columns), c)) {
				return false
			}
		}
		return true
	}
	choose(0, nil)
}

// determinant expands along the first row.
func (s *boundarySearch) determinant(rows [][]*dfForm, columns []int) *dfForm {
	v := s.v
	if len(rows) == 1 {
		return rows[0][columns[0]]
	}
	out := dfZeroForm
	for i, c := range columns {
		if rows[0][c].isZero() {
			continue
		}
		term := v.mul(rows[0][c], s.determinant(rows[1:], slices.Delete(slices.Clone(columns), i, i+1)))
		if i%2 == 1 {
			term = v.neg(term)
		}
		out = v.add(out, term)
	}
	return out
}

// equationText is u = 0 without the factors that have no zero: denominators and exponentials. never says that u has no zero.
func (s *boundarySearch) equationText(u *dfForm) (text string, zero, never bool) {
	v := s.v
	u = v.refresh(u)
	if u.isZero() {
		return "", true, false
	}
	if u.isConstant() {
		return "", false, s.signOf(u) != 0
	}
	content, rest := v.splitContent(u, func(dfFactor) bool { return true })
	factors := []*dfForm{}
	keep := func(f dfFactor) {
		if f.e.Sign() > 0 && f.a.kind != dfExp && f.a.kind != dfPrime && slices.ContainsFunc(s.vars, f.a.hasSymbol) {
			factors = append(factors, dfAtomForm(f.a, dfOneRat))
		}
	}
	for _, f := range content.f {
		keep(f)
	}
	if len(rest.terms) == 1 {
		for _, f := range rest.terms[0].f {
			keep(f)
		}
	} else {
		factors = append(factors, s.withoutExponential(rest))
	}
	var parts []string
	for _, f := range factors {
		if v.signSet(f)&dfNil != 0 {
			parts = append(parts, "("+ast.Format(v.sumAST(f))+")")
		}
	}
	return strings.Join(parts, "*"), false, len(parts) == 0
}

// withoutExponential divides by an exponential that all terms have, up to a constant power.
func (s *boundarySearch) withoutExponential(u *dfForm) *dfForm {
	v := s.v
	for _, f := range u.terms[0].f {
		if f.a.kind != dfExp {
			continue
		}
		inverse := dfAtomForm(f.a, new(big.Rat).Neg(f.e))
		out := v.mul(u, inverse)
		left := false
		for _, t := range out.terms {
			for _, g := range t.f {
				left = left || g.a.kind == dfExp && slices.ContainsFunc(s.vars, g.a.hasSymbol)
			}
		}
		if !left {
			return out
		}
	}
	return u
}

// keep evaluates a point and stores it when it belongs to the closed set.
func (s *boundarySearch) keep(point []ast.Expr, family bool) bool {
	v := s.v
	c := boundaryPoint{family: family}
	for i, w := range s.t.where {
		gap := s.valueAt(s.gaps[i], s.vars, point)
		if gap == nil {
			return false
		}
		sign := s.signOf(gap)
		switch w.sign {
		case ast.LessHead, ast.LessEqualHead:
			sign = -sign
		case ast.EqualHead:
			if sign != 0 {
				return false
			}
			continue
		}
		if sign < 0 {
			return false
		}
		if sign == 0 {
			c.tight = append(c.tight, i)
		}
	}
	if c.value = s.valueAt(s.t.f, s.vars, point); c.value == nil {
		return false
	}
	for _, e := range point {
		x := s.at(e, nil)
		if x == nil {
			return false
		}
		near, ok := optimizeNumber(s.text(x))
		if !ok {
			v.fail("a coordinate of a critical point could not be computed")
		}
		c.x, c.near = append(c.x, x), append(c.near, near)
	}
	for i, old := range s.candidates {
		same := true
		for k := range c.x {
			same = same && math.Abs(old.near[k]-c.near[k]) <= 1e-9*(1+math.Abs(c.near[k])) && s.signOf(v.sub(old.x[k], c.x[k])) == 0
		}
		if same {
			s.candidates[i].family = old.family || family
			return true
		}
	}
	s.candidates = append(s.candidates, c)
	return true
}

// family takes infinitely many critical points, with free unknowns. f has to be constant on them, and then one point stands for all.
func (s *boundarySearch) family(at []string, free []string) {
	v := s.v
	value := v.fromAST(s.t.f)
	expressions := pointExprs(at)
	for i, name := range s.vars {
		// A free unknown has its own name, so the values go in under other names first.
		value = v.substitute(value, name, dfSymbolForm("\x02"+name))
		for _, u := range free {
			expressions[i] = substituteSymbolAST(expressions[i], u, ast.NewVariable("\x03"+u))
		}
	}
	for i, name := range s.vars {
		value = v.substitute(value, "\x02"+name, v.fromAST(expressions[i]))
	}
	value = v.refresh(value)
	if !value.isConstant() {
		v.fail("there are infinitely many critical points, with different values")
	}
	samples := []int64{0, 1, -1, 2, -2, 3, -3}
	halves := []*big.Rat{}
	for _, n := range samples {
		halves = append(halves, big.NewRat(n, 1))
	}
	halves = append(halves, big.NewRat(1, 2), big.NewRat(-1, 2), big.NewRat(3, 2), big.NewRat(1, 10))
	tries := 0
	var choose func(k int, point []ast.Expr) bool
	choose = func(k int, point []ast.Expr) bool {
		if k == len(free) {
			tries++
			found := false
			dfTry(func() { found = s.keep(point, true) })
			return found
		}
		for _, q := range halves {
			next := make([]ast.Expr, len(point))
			for i, e := range point {
				next[i] = substituteSymbolAST(e, "\x03"+free[k], ast.NewNumberLiteral(q))
			}
			if choose(k+1, next) {
				return true
			}
			if tries > 200 {
				return false
			}
		}
		return false
	}
	if !choose(0, expressions) {
		s.loose = append(s.loose, value)
	}
}

// independent reports that the gradients of the tight conditions and the equations are independent at a point.
func (s *boundarySearch) independent(c boundaryPoint) bool {
	v := s.v
	var rows [][]*dfForm
	for i, w := range s.t.where {
		if !w.equation() && !slices.Contains(c.tight, i) {
			continue
		}
		row := make([]*dfForm, len(s.vars))
		for k, u := range s.slopes[i] {
			for l, name := range s.vars {
				u = v.substitute(u, name, c.x[l])
			}
			row[k] = v.refresh(u)
		}
		rows = append(rows, row)
	}
	if len(rows) > len(s.vars) {
		return false
	}
	found := false
	s.eachMinor(rows, func(minor *dfForm) bool {
		found = s.signOf(minor) != 0
		return !found
	})
	return found
}

// ---- infinity, by leading forms ----

// Let every variable x_i have a weight w_i >= 1, and suppose that points x of the closed set go to infinity. With
// r = max |x_i|^(1/w_i) and x_i = r^(w_i)*u_i the points u have max |u_i| = 1, so some of them tend to a point u with
// max |u_i| = 1, a direction. A polynomial p with the leading form p0, of weighted degree d > 0, is r^d*(p0(u) + O(1/r)). So a
// condition g <= 0 gives g0(u) <= 0 in the limit, and h = 0 gives h0(u) = 0. Interval arithmetic proves on the 2n faces u_i = 1 and
// u_i = -1 of the cube that there is no such u.

// leadingPart is the condition p (sign) 0.
type leadingPart struct {
	p    setPolynomial
	sign string
}

type leadingForms struct {
	v     *dfEnv
	vars  []string
	parts []leadingPart
}

// leadingForms are those of the conditions. One that is no polynomial is left out, which makes the set larger.
func (t *optimizeTask) leadingForms() *leadingForms {
	l := &leadingForms{v: newPwEnv(), vars: t.vars}
	for _, c := range t.where {
		if p, ok := l.read(ast.NewSub(c.left, c.right)); ok {
			l.parts = append(l.parts, leadingPart{p, c.sign})
		}
	}
	return l
}

func (l *leadingForms) read(e ast.Expr) (setPolynomial, bool) {
	p, ok := readSetPolynomial(l.v, e, l.vars)
	return slices.DeleteFunc(p, func(m setMonomial) bool { return m.c.isZero() }), ok
}

// weights are the choices that the pure powers of the polynomials suggest: x^4 + y^2 is seen with the weights 1 and 2.
func (l *leadingForms) weights(more ...setPolynomial) [][]int {
	n := len(l.vars)
	out := [][]int{slices.Repeat([]int{1}, n)}
	for _, part := range l.parts {
		more = append(more, part.p)
	}
	for _, p := range more {
		powers := make([]int, n)
		common := 1
		for _, m := range p {
			for k, d := range m.powers {
				if d > 0 && d == m.degree() {
					powers[k] = max(powers[k], d)
				}
			}
		}
		for _, d := range powers {
			if d > 0 {
				common = common / gcdInt(common, d) * d
			}
		}
		w := make([]int, n)
		for k, d := range powers {
			w[k] = 1
			if d > 0 {
				w[k] = common / d
			}
		}
		if common <= 1000 && len(out) < 6 && !slices.ContainsFunc(out, func(old []int) bool { return slices.Equal(old, w) }) {
			out = append(out, w)
		}
	}
	return out
}

// leading is the leading form of p and its degree.
func (l *leadingForms) leading(p setPolynomial, w []int) (ast.Expr, int) {
	degree := func(m setMonomial) int {
		d := 0
		for k, e := range m.powers {
			d += e * w[k]
		}
		return d
	}
	top := 0
	for _, m := range p {
		top = max(top, degree(m))
	}
	lead := slices.DeleteFunc(slices.Clone(p), func(m setMonomial) bool { return degree(m) < top })
	return l.v.sumAST(lead.form(l.v, l.vars)), top
}

// leadingLimit bounds the time for one face of the cube.
const leadingLimit = 300 * time.Millisecond

// noDirection proves that no direction satisfies the conditions and more.
func (l *leadingForms) noDirection(w []int, more ...leadingPart) bool {
	zero := ast.NewNumberLiteral(new(big.Rat))
	number := func(k int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(k, 1)) }
	cube := &optimizeTask{f: zero, vars: l.vars}
	for _, part := range append(slices.Clone(l.parts), more...) {
		if form, degree := l.leading(part.p, w); degree > 0 {
			cube.where = append(cube.where, optimizeCondition{sign: part.sign, left: form, right: zero})
		}
	}
	for _, name := range l.vars {
		x := ast.NewVariable(name)
		cube.where = append(cube.where, optimizeCondition{sign: ast.LessEqualHead, left: x, right: number(1)},
			optimizeCondition{sign: ast.GreaterEqualHead, left: x, right: number(-1)})
	}
	for _, name := range l.vars {
		for _, side := range []int64{1, -1} {
			face := *cube
			face.where = append(slices.Clone(cube.where), optimizeCondition{sign: ast.EqualHead, left: ast.NewVariable(name), right: number(side)})
			r, err := face.searchNumerically(NumericOptimizeOptions{Limit: leadingLimit, valueOnly: true})
			if err != nil || r.Feasible || r.TimeOut {
				return false
			}
		}
	}
	return true
}

// bounded proves that the points of the closed set where f is not worse than c form a bounded set, for every c. For f this
// is the condition f <= c (or >= c), when f is a polynomial.
func (t *optimizeTask) bounded() bool {
	l := t.leadingForms()
	var more []leadingPart
	var shapes []setPolynomial
	if p, ok := l.read(t.f); ok {
		sign := ast.LessEqualHead
		if t.maximize {
			sign = ast.GreaterEqualHead
		}
		more, shapes = []leadingPart{{p, sign}}, []setPolynomial{p}
	}
	proved := false
	dfTry(func() {
		proved = slices.ContainsFunc(l.weights(shapes...), func(w []int) bool { return l.noDirection(w, more...) })
	})
	return proved
}

// valueAtInfinity is the value to which f tends when points of the closed set go to infinity in any way, if that is proved. f is a
// sum of terms, and every term with a variable has to vanish:
//
//   - with an exponential exp(q) in it when q0(u) < 0 for all directions u, since a power of r does not make up for
//     exp(-c*r^d);
//   - otherwise when its weighted degree is negative.
//
// A power b^e with e < 0 needs b0(u) != 0 for all directions, so that |b| >= c*r^d.
func (t *optimizeTask) valueAtInfinity() (value *dfForm, ok bool) {
	l := t.leadingForms()
	v := l.v
	dfTry(func() {
		f := v.fromAST(t.f)
		value = dfZeroForm
		var moving []dfTerm
		var shapes []setPolynomial
		polynomial := func(u *dfForm) setPolynomial {
			p, ok := l.read(v.sumAST(u))
			if !ok {
				v.fail("not a polynomial")
			}
			return p
		}
		variable := func(a *dfAtom) bool { return slices.ContainsFunc(l.vars, a.hasSymbol) }
		for _, term := range f.terms {
			if !slices.ContainsFunc(term.f, func(g dfFactor) bool { return variable(g.a) }) {
				value = v.add(value, dfTermForm(term))
				continue
			}
			moving = append(moving, term)
			for _, g := range term.f {
				if variable(g.a) && (g.a.kind == dfExp || g.a.kind == dfBase) {
					shapes = append(shapes, polynomial(g.a.args[0]))
				}
			}
		}
		for _, w := range l.weights(shapes...) {
			vanishes := func(term dfTerm) bool {
				degree := new(big.Rat)
				exponent := dfZeroForm
				count := func(p setPolynomial, e *big.Rat) bool {
					_, d := l.leading(p, w)
					degree.Add(degree, new(big.Rat).Mul(e, big.NewRat(int64(d), 1)))
					return e.Sign() > 0 || l.noDirection(w, leadingPart{p, ast.EqualHead})
				}
				for _, g := range term.f {
					switch {
					case !variable(g.a):
					case g.a.kind == dfExp:
						exponent = v.add(exponent, v.scale(g.a.args[0], g.e))
					case g.a.kind == dfSymbol, g.a.kind == dfBase:
						u := dfAtomForm(g.a, dfOneRat)
						if g.a.kind == dfBase {
							u = g.a.args[0]
						}
						if !count(polynomial(u), g.e) {
							return false
						}
					case g.a.kind == dfCall && g.e.Sign() > 0 && slices.Contains([]string{"sin", "cos", "arctan", "tanh", "erf"}, g.a.name):
					default:
						return false
					}
				}
				if exponent.isZero() {
					return degree.Sign() < 0
				}
				q := polynomial(exponent)
				_, d := l.leading(q, w)
				return d > 0 && l.noDirection(w, leadingPart{q, ast.GreaterEqualHead})
			}
			if !slices.ContainsFunc(moving, func(term dfTerm) bool { return !vanishes(term) }) {
				ok = true
				return
			}
		}
	})
	return value, ok
}

// ---- no bound ----

// unbounded looks for a path along which f goes to infinity in the direction asked for.
func (s *boundarySearch) unbounded() *Optimum {
	v := s.v
	n := len(s.vars)
	along := ast.NewVariable(dfVariableName)
	number := func(q *big.Rat) ast.Expr { return ast.NewNumberLiteral(q) }
	type coordinate struct {
		e     ast.Expr
		moves int
		at    func(t float64) float64
	}
	var paths []coordinate
	for _, c := range []int64{1, -1} {
		q := big.NewRat(c, 1)
		sign := float64(c)
		paths = append(paths, coordinate{ast.NewMul(number(q), along), 1, func(t float64) float64 { return sign * t }})
	}
	if n <= 3 {
		for _, c := range []int64{1, -1} {
			q := big.NewRat(c, 1)
			sign := float64(c)
			paths = append(paths, coordinate{ast.NewDiv(number(q), along), 2, func(t float64) float64 { return sign / t }})
		}
	}
	choices := make([][]coordinate, n)
	for k := range s.vars {
		values := []*big.Rat{new(big.Rat), big.NewRat(1, 1), big.NewRat(-1, 1)}
		for i := range s.t.where {
			if a, a0, ok := s.t.linearForm(s.gaps[i]); ok && !allZeroRats(a) {
				alone := true
				for l, q := range a {
					alone = alone && (l == k) == (q.Sign() != 0)
				}
				if alone {
					end := new(big.Rat).Neg(new(big.Rat).Quo(a0, a[k]))
					values = append(values, end, new(big.Rat).Add(end, big.NewRat(1, 1)), new(big.Rat).Sub(end, big.NewRat(1, 1)))
				}
			}
		}
		for i, q := range values {
			if slices.ContainsFunc(values[:i], func(p *big.Rat) bool { return p.Cmp(q) == 0 }) {
				continue
			}
			f, _ := q.Float64()
			choices[k] = append(choices[k], coordinate{number(q), 0, func(float64) float64 { return f }})
		}
		choices[k] = append(choices[k], paths...)
	}
	total := 1
	for _, c := range choices {
		if total *= len(c); total > 4000 {
			return nil
		}
	}
	evaluators := make([]*AnswerEvaluator, 0, 1+len(s.gaps))
	for _, e := range append([]ast.Expr{s.t.f}, s.gaps...) {
		ev, err := NewAnswerEvaluator(ast.Format(e), "")
		if err != nil {
			return nil
		}
		ev.EvaluateSteps()
		evaluators = append(evaluators, ev)
	}
	direction := 1.0
	if !s.t.maximize {
		direction = -1
	}
	type tried struct {
		path  []coordinate
		moves int
	}
	var likely []tried
	path := make([]coordinate, n)
	point := map[string]complex128{}
	holds := func(t float64) (value float64, ok bool) {
		for k, name := range s.vars {
			point[name] = complex(path[k].at(t), 0)
		}
		for i, c := range s.t.where {
			gap, finite := definiteFiniteValue(evaluators[i+1].Eval(point))
			if !finite {
				return 0, false
			}
			x := real(gap)
			switch c.sign {
			case ast.LessHead, ast.LessEqualHead:
				ok = x <= 1e-9
			case ast.GreaterHead, ast.GreaterEqualHead:
				ok = x >= -1e-9
			default:
				ok = math.Abs(x) <= 1e-9
			}
			if !ok {
				return 0, false
			}
		}
		f, finite := definiteFiniteValue(evaluators[0].Eval(point))
		return direction * real(f), finite && math.Abs(imag(f)) <= 1e-9*math.Abs(real(f))
	}
	var choose func(k, moves int)
	choose = func(k, moves int) {
		if k < n {
			for _, c := range choices[k] {
				path[k] = c
				choose(k+1, moves+c.moves)
			}
			return
		}
		if moves == 0 {
			return
		}
		near, ok := holds(1e2)
		if !ok {
			return
		}
		if far, ok := holds(1e4); ok && far > near+1 {
			likely = append(likely, tried{slices.Clone(path), moves})
		}
	}
	choose(0, 0)
	first := func(c tried) int { return slices.IndexFunc(c.path, func(x coordinate) bool { return x.moves == 1 }) }
	slices.SortStableFunc(likely, func(a, b tried) int {
		return cmp.Or(cmp.Compare(a.moves, b.moves), cmp.Compare(first(a), first(b)))
	})
	for i, c := range likely {
		if i > 20 {
			break
		}
		var out *Optimum
		dfTry(func() { out = s.alongPath(func(k int) ast.Expr { return c.path[k].e }) })
		if out != nil {
			return out
		}
	}
	v.work = 0
	return nil
}

// alongPath proves that the conditions hold on a path from some point on and that f goes to infinity there.
func (s *boundarySearch) alongPath(path func(k int) ast.Expr) *Optimum {
	v := s.v
	before := v.facts
	defer func() { v.facts = before }()
	v.facts = &dfFacts{list: slices.Clone(before.list), variable: before.variable}
	v.know(dfSymbolForm(dfVariableName), dfPos)
	put := func(e ast.Expr) ast.Expr {
		for k, name := range s.vars {
			e = substituteSymbolAST(e, name, path(k))
		}
		return e
	}
	// eventually is the sign from some point on.
	eventually := func(u *dfForm) int {
		if u.isZero() {
			return 0
		}
		for range 6 {
			limit := v.limit(u, dfVariableName, nil, 1)
			if limit.value == nil {
				return limit.sign
			}
			if sign := s.signOf(limit.value); sign != 0 {
				return sign
			}
			u = v.mul(u, dfSymbolForm(dfVariableName))
		}
		v.fail("the sign along the path is not known")
		return 0
	}
	for _, e := range append([]ast.Expr{s.t.f}, s.gaps...) {
		for _, guard := range s.guardsOf(e) {
			if guard.need.violates(eventually(v.fromAST(put(v.sumAST(guard.g))))) {
				return nil
			}
		}
	}
	for i, c := range s.t.where {
		if compareSign(c.sign, eventually(v.fromAST(put(s.gaps[i])))) != pwTrue {
			return nil
		}
	}
	limit := v.limit(v.fromAST(put(s.t.f)), dfVariableName, nil, 1)
	want := 1
	out := &Optimum{Feasible: true, Global: true, Method: methodBoundary, Value: "oo", AllPoints: true}
	if !s.t.maximize {
		want, out.Value = -1, "-oo"
	}
	if limit.value != nil || limit.sign != want {
		return nil
	}
	for k := range s.vars {
		out.path = append(out.path, path(k))
		out.Approached = append(out.Approached, s.limitText(path(k)))
	}
	return out
}
