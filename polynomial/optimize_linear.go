package polynomial

import (
	"math/big"
	"slices"

	"ferratica/ast"
)

// The largest and the smallest value of a linear function under linear conditions, in rational numbers.
//
// THE FORM. The simplex method of linear_integer_programming.go maximizes over variables that are not negative. A
// variable with a lower bound L is written L + y, any other one y - z. To minimize c*x is to maximize -c*x. (J. Nocedal, S. J. Wright,
// Numerical Optimization, 2nd ed. 2006, chapter 13.)
//
// STRICT CONDITIONS. Let S be the set and T the one where every < is <=. When S is not empty, T is its closure (the segment from a
// point of S to a point of T lies in S up to its end), and both have the same bound. S is not empty
// when a slack t > 0 fits into every strict condition; the bound is attained in S when it also fits at the
// value of the bound.
//
// ALL PLACES. The points where the bound is attained form a polyhedron. It is one point when every coordinate has
// the same largest and smallest value on it.

// linearRow is the condition a*x (sense) b.
type linearRow struct {
	a      []*big.Rat
	sense  string // <=, >= or =
	b      *big.Rat
	strict bool
}

const methodSimplex = "simplex"

// solveLinear is nil without an error when the function or a condition is not linear with rational coefficients.
func (t *optimizeTask) solveLinear() (*Optimum, error) {
	n := len(t.vars)
	c, c0, ok := t.linearForm(t.f)
	if !ok {
		return nil, nil
	}
	var rows []linearRow
	for _, w := range t.where {
		a, a0, ok := t.linearForm(ast.NewSub(w.left, w.right))
		if !ok {
			return nil, nil
		}
		row := linearRow{a: a, b: new(big.Rat).Neg(a0), strict: w.strict()}
		switch w.sign {
		case ast.LessHead, ast.LessEqualHead:
			row.sense = "<="
		case ast.GreaterHead, ast.GreaterEqualHead:
			row.sense = ">="
		default:
			row.sense = "="
		}
		rows = append(rows, row)
	}
	if !t.maximize {
		c = negatedRats(c)
	}
	value := func(v *big.Rat) string { // of the function, for the value of the maximized form
		if !t.maximize {
			v = new(big.Rat).Neg(v)
		}
		return new(big.Rat).Add(v, c0).RatString()
	}
	if !slices.ContainsFunc(rows, func(r linearRow) bool { return r.strict }) {
		best, err := maximizeLinear(rows, c)
		if err != nil {
			return nil, err
		}
		switch best.status {
		case "infeasible":
			return &Optimum{Method: methodSimplex}, nil
		case "unbounded":
			return t.linearRay(rows, c)
		}
		out := &Optimum{Feasible: true, Attained: true, Global: true, Method: methodSimplex, Value: value(best.value)}
		return out, t.linearPlaces(out, rows, c, best)
	}
	inner, err := maximizeLinear(withSlack(rows, n), unitRats(n+1, n))
	if err != nil {
		return nil, err
	}
	if inner.status != "optimal" || inner.value.Sign() <= 0 {
		return &Optimum{Method: methodSimplex}, nil
	}
	best, err := maximizeLinear(rows, c)
	if err != nil {
		return nil, err
	}
	if best.status == "unbounded" {
		return t.linearRay(rows, c)
	}
	out := &Optimum{Feasible: true, Global: true, Method: methodSimplex, Value: value(best.value)}
	onFace := append(slices.Clone(rows), linearRow{a: c, sense: "=", b: best.value})
	face, err := maximizeLinear(withSlack(onFace, n), unitRats(n+1, n))
	if err != nil {
		return nil, err
	}
	if face.status != "optimal" || face.value.Sign() <= 0 {
		out.Approached = ratTexts(best.x)
		out.path = constantPath(best.x)
		return out, nil
	}
	out.Attained = true
	return out, t.linearPlaces(out, rows, c, linearBest{x: face.x[:n], value: best.value})
}

// linearForm reads e = a*x + a0 with rational coefficients.
func (t *optimizeTask) linearForm(e ast.Expr) (a []*big.Rat, a0 *big.Rat, ok bool) {
	p, ok := readSetPolynomial(newDfEnv(), e, t.vars)
	if !ok {
		return nil, nil, false
	}
	a, a0 = zeroRatVector(len(t.vars)), new(big.Rat)
	for _, m := range p {
		q, rational := m.c.rat()
		if !rational || m.degree() > 1 {
			return nil, nil, false
		}
		at := a0
		for i, k := range m.powers {
			if k == 1 {
				at = a[i]
			}
		}
		at.Add(at, q)
	}
	return a, a0, true
}

type linearBest struct {
	status string // optimal, unbounded or infeasible
	x      []*big.Rat
	value  *big.Rat
}

// linearIterations bounds the pivots of one linear program.
const linearIterations = 20000

// maximizeLinear maximizes c*x under the rows, strict ones read as <= and >=.
func maximizeLinear(rows []linearRow, c []*big.Rat) (linearBest, error) {
	n := len(c)
	lower := make([]*big.Rat, n)
	bound := func(r linearRow) (i int, at *big.Rat) { // a row that says x_i >= at
		i = -1
		for j, q := range r.a {
			if q.Sign() == 0 {
				continue
			}
			if i >= 0 {
				return -1, nil
			}
			i = j
		}
		if i < 0 || !(r.sense == ">=" && r.a[i].Sign() > 0 || r.sense == "<=" && r.a[i].Sign() < 0) {
			return -1, nil
		}
		return i, new(big.Rat).Quo(r.b, r.a[i])
	}
	for _, r := range rows {
		if i, at := bound(r); i >= 0 && (lower[i] == nil || at.Cmp(lower[i]) > 0) {
			lower[i] = at
		}
	}
	// Column j of the program is variable owner[j], with the sign sign[j].
	var owner []int
	var sign []int64
	for i := range c {
		owner, sign = append(owner, i), append(sign, 1)
		if lower[i] == nil {
			owner, sign = append(owner, i), append(sign, -1)
		}
	}
	columns := func(a []*big.Rat) []*big.Rat {
		out := make([]*big.Rat, len(owner))
		for j, i := range owner {
			out[j] = new(big.Rat).Mul(a[i], big.NewRat(sign[j], 1))
		}
		return out
	}
	var matrix [][]*big.Rat
	var rhs []*big.Rat
	var senses []string
	for _, r := range rows {
		if i, _ := bound(r); i >= 0 {
			continue // the shift says so
		}
		b := new(big.Rat).Set(r.b)
		for i, q := range r.a {
			if lower[i] != nil {
				b.Sub(b, new(big.Rat).Mul(q, lower[i]))
			}
		}
		matrix, rhs, senses = append(matrix, columns(r.a)), append(rhs, b), append(senses, r.sense)
	}
	if len(matrix) == 0 { // the solver wants a row
		matrix, rhs, senses = [][]*big.Rat{zeroRatVector(len(owner))}, []*big.Rat{big.NewRat(1, 1)}, []string{"<="}
	}
	model, err := linearProgrammingBuildTwoPhaseCanonical(matrix, rhs, columns(c), senses)
	if err != nil {
		return linearBest{}, optimizeDecline("%v", err)
	}
	solved, err := linearProgrammingSolveTwoPhase(model, linearIterations)
	if err != nil {
		return linearBest{}, optimizeDecline("%v", err)
	}
	out := linearBest{status: solved.Status, x: make([]*big.Rat, n), value: new(big.Rat)}
	if solved.Status != "optimal" {
		return out, nil
	}
	for i := range out.x {
		out.x[i] = new(big.Rat)
		if lower[i] != nil {
			out.x[i].Set(lower[i])
		}
	}
	for j, i := range owner {
		out.x[i].Add(out.x[i], new(big.Rat).Mul(solved.Solution[j], big.NewRat(sign[j], 1)))
	}
	out.value = dotRats(c, out.x)
	for _, r := range rows {
		if !r.holds(out.x) {
			return linearBest{}, optimizeDecline("a check failed: the vertex that the simplex method found breaks a condition")
		}
	}
	return out, nil
}

// holds is the row at x, a strict one read as <= or >=.
func (r linearRow) holds(x []*big.Rat) bool {
	s := dotRats(r.a, x).Cmp(r.b)
	switch r.sense {
	case "<=":
		return s <= 0
	case ">=":
		return s >= 0
	}
	return s == 0
}

// withSlack adds a last variable t, 0 <= t <= 1, by which every strict row holds.
func withSlack(rows []linearRow, n int) []linearRow {
	var out []linearRow
	for _, r := range rows {
		slack := new(big.Rat)
		if r.strict {
			slack.SetInt64(1)
			if r.sense == ">=" {
				slack.SetInt64(-1)
			}
		}
		out = append(out, linearRow{a: append(slices.Clone(r.a), slack), sense: r.sense, b: r.b})
	}
	t := unitRats(n+1, n)
	return append(out, linearRow{a: t, sense: ">=", b: new(big.Rat)}, linearRow{a: t, sense: "<=", b: big.NewRat(1, 1)})
}

// linearRay is the answer for a function without a bound: a point of the set and a direction in which it can be left behind for
// ever.
func (t *optimizeTask) linearRay(rows []linearRow, c []*big.Rat) (*Optimum, error) {
	n := len(c)
	inside, err := maximizeLinear(withSlack(rows, n), unitRats(n+1, n))
	if err != nil {
		return nil, err
	}
	var recession []linearRow
	for _, r := range rows {
		recession = append(recession, linearRow{a: r.a, sense: r.sense, b: new(big.Rat)})
	}
	for i := range n {
		recession = append(recession, linearRow{a: unitRats(n, i), sense: "<=", b: big.NewRat(1, 1)},
			linearRow{a: unitRats(n, i), sense: ">=", b: big.NewRat(-1, 1)})
	}
	ray, err := maximizeLinear(recession, c)
	if err != nil {
		return nil, err
	}
	if inside.status != "optimal" || ray.status != "optimal" || ray.value.Sign() <= 0 {
		return nil, optimizeDecline("the simplex method found no bound, and no direction that shows why")
	}
	out := &Optimum{Feasible: true, Global: true, Method: methodSimplex, Value: "oo", AllPoints: true}
	if !t.maximize {
		out.Value = "-oo"
	}
	for i, d := range ray.x {
		text := inside.x[i].RatString()
		switch d.Sign() {
		case 1:
			text = "oo"
		case -1:
			text = "-oo"
		}
		out.Approached = append(out.Approached, text)
		out.path = append(out.path, ast.NewAdd(ast.NewNumberLiteral(inside.x[i]), ast.NewMul(ast.NewNumberLiteral(d), ast.NewVariable(dfVariableName))))
	}
	return out, nil
}

// linearPlaces lists the points where the bound is attained: the only one, or vertices of the polyhedron of all of them.
func (t *optimizeTask) linearPlaces(out *Optimum, rows []linearRow, c []*big.Rat, best linearBest) error {
	n := len(c)
	face := append(slices.Clone(rows), linearRow{a: c, sense: "=", b: best.value})
	strict := slices.ContainsFunc(rows, func(r linearRow) bool { return r.strict })
	places := [][]*big.Rat{best.x}
	out.AllPoints = true
	for i := range n {
		for _, direction := range []int64{1, -1} {
			end, err := maximizeLinear(face, scaledRats(unitRats(n, i), direction))
			if err != nil {
				return err
			}
			if end.status == "optimal" && end.x[i].Cmp(best.x[i]) == 0 {
				continue
			}
			out.AllPoints = false
			if end.status != "optimal" || strict && slices.ContainsFunc(rows, func(r linearRow) bool {
				return r.strict && dotRats(r.a, end.x).Cmp(r.b) == 0
			}) {
				continue
			}
			if !slices.ContainsFunc(places, func(p []*big.Rat) bool { return slices.EqualFunc(p, end.x, sameRat) }) {
				places = append(places, end.x)
			}
		}
	}
	slices.SortFunc(places, func(a, b []*big.Rat) int {
		return slices.CompareFunc(a, b, func(x, y *big.Rat) int { return x.Cmp(y) })
	})
	for _, p := range places {
		edge := slices.ContainsFunc(rows, func(r linearRow) bool {
			return r.sense != "=" && !allZeroRats(r.a) && dotRats(r.a, p).Cmp(r.b) == 0
		})
		out.Points = append(out.Points, OptimumPoint{Coordinates: ratTexts(p), OnBoundary: edge})
	}
	return nil
}

// ---- vectors ----

func sameRat(a, b *big.Rat) bool { return a.Cmp(b) == 0 }

func allZeroRats(a []*big.Rat) bool {
	return !slices.ContainsFunc(a, func(q *big.Rat) bool { return q.Sign() != 0 })
}

func dotRats(a, x []*big.Rat) *big.Rat {
	out := new(big.Rat)
	for i := range a {
		out.Add(out, new(big.Rat).Mul(a[i], x[i]))
	}
	return out
}

func scaledRats(a []*big.Rat, k int64) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i, q := range a {
		out[i] = new(big.Rat).Mul(q, big.NewRat(k, 1))
	}
	return out
}

func negatedRats(a []*big.Rat) []*big.Rat { return scaledRats(a, -1) }

// unitRats is the vector of length n with 1 at i.
func unitRats(n, i int) []*big.Rat {
	out := zeroRatVector(n)
	out[i].SetInt64(1)
	return out
}

func ratTexts(x []*big.Rat) []string {
	out := make([]string, len(x))
	for i, q := range x {
		out[i] = q.RatString()
	}
	return out
}

func constantPath(x []*big.Rat) []ast.Expr {
	out := make([]ast.Expr, len(x))
	for i, q := range x {
		out[i] = ast.NewNumberLiteral(q)
	}
	return out
}
