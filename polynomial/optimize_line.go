package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"time"

	"ferratica/ast"
)

// The largest and the smallest value of a function of one variable.
//
// THE PIECES. The syntax tree is walked from the leaves up. Every node that restricts the real domain or has a step
// (a denominator, a root, a logarithm, abs, floor, max, a function by cases) cuts the line at the zeros of a
// function g of its arguments, its guard, and on each part the sign of g decides: the part drops out of the domain, or the node
// becomes one of its branches. Inner nodes come first, so that a guard is only looked at where it is real. The conditions are
// worked off in the same way before the function. What is left is a list of open intervals, on each of which
// the function is one expression that is analytic there.
//
// THE CANDIDATES. On such an interval the supremum is the largest of the limits at its ends and of the values at the zeros
// of the derivative. At a cut the function has the value that it has there, if any; the conditions and the domain are
// decided at the point itself. The least upper bound is the largest candidate, and it is attained when a point has it.
// This is a proof as long as every list of zeros is complete. Where zerosOn cannot find all, interval arithmetic may still prove
// that nothing better lies on the piece (settle); otherwise this method aborts.
//
// PERIODIC FUNCTIONS. A function that holds the variable only inside sin, cos and the like has the values that it has on
// one period, when the conditions leave a whole period.
//
// CHECK. The answer is compared with values of the function at points of the set. A contradiction, which
// would be an error of this program, declines.

type lineSearch struct {
	v        *dfEnv
	t        *optimizeTask
	marks    []*dfForm // where the line is cut
	markSeen map[string]bool
	open     []openPiece
}

// openPiece is a piece where the zeros of the derivative are not all known.
type openPiece struct {
	linePiece
	why string
}

const lineMaxPieces = 2000

// newLineSearch prepares a problem in one variable: inside it has the name dfVariableName.
func newLineSearch(t *optimizeTask) *lineSearch {
	inner := ast.NewVariable(dfVariableName)
	own := &optimizeTask{f: substituteSymbolAST(t.f, t.vars[0], inner), vars: t.vars, maximize: t.maximize}
	for _, c := range t.where {
		own.where = append(own.where, optimizeCondition{c.sign, substituteSymbolAST(c.left, t.vars[0], inner), substituteSymbolAST(c.right, t.vars[0], inner), c.text})
	}
	o := &lineSearch{v: newPwEnv(), t: own, markSeen: map[string]bool{}}
	o.v.facts.variable = t.vars[0]
	return o
}

// solveLine solves a problem in one variable.
func (t *optimizeTask) solveLine() (*Optimum, error) {
	o := newLineSearch(t)
	var out *Optimum
	why, ok := dfTry(func() {
		if window := o.window(); window != nil {
			out = o.periodic(window)
			return
		}
		out = o.search(dfRange{}, nil)
	})
	if !ok {
		return nil, optimizeDecline("%s", why)
	}
	return out, nil
}

// ---- the search ----

// lineCandidate is a value that the function has at a point, or a limit.
type lineCandidate struct {
	value    *dfForm // nil for an infinite limit
	infinite int
	at       *dfForm // nil for infinity in the direction toward
	toward   int
	side     int64 // for a limit at a point: the piece lies above it (1) or below it (-1)
	attained bool
	edge     bool // the point is an end of the set
	interval bool // the function is constant around the point
}

// periodWindow is one period of a periodic function: the points above lo up to hi, both of which may be ends of the set.
type periodWindow struct {
	period, lo, hi *dfForm
	low            bool // lo belongs to the window, and hi does not
	// The condition that bounds the set on one side is edge.
	edge *dfForm
}

// pieces are the open intervals of the range where the conditions hold and the function has a value. feasible reports that there is
// an interval where the conditions hold.
func (o *lineSearch) pieces(r dfRange) (defined []linePiece, feasible bool) {
	v := o.v
	whole := linePiece{facts: slices.Clone(v.facts.list)}
	whole = o.within(whole, r)
	pieces := []linePiece{whole}
	for _, c := range o.orderedConditions() {
		var next []linePiece
		for _, p := range pieces {
			for _, t := range o.truths(ast.NewCall(c.sign, c.left, c.right), p) {
				if t.truth == pwTrue {
					next = append(next, t.linePiece)
				} else {
					o.markEnds(t.linePiece)
				}
			}
		}
		pieces = next
	}
	for _, p := range pieces {
		for _, q := range o.resolve(o.t.f, p) {
			o.markEnds(q)
			if q.expr != nil {
				defined = append(defined, q)
			}
		}
	}
	return defined, len(pieces) > 0
}

// valuesAtMarks are the values of the function at the places where the line is cut, as far as they belong to the set. inSet reports that
// one of them does.
func (o *lineSearch) valuesAtMarks(defined []linePiece, window *periodWindow) (values []lineCandidate, inSet bool) {
	v := o.v
	ends := func(q *dfForm) (below, above bool) {
		for _, p := range defined {
			below = below || p.r.hi != nil && v.sub(p.r.hi, q).isZero()
			above = above || p.r.lo != nil && v.sub(p.r.lo, q).isZero()
		}
		return below, above
	}
	if window != nil {
		if window.low {
			o.mark(window.lo)
		} else {
			o.mark(window.hi)
		}
	}
	v.work = 0
	for _, m := range v.orderPoints(slices.Clone(o.marks)) {
		v.work = 0
		if window != nil && (window.low && v.sub(m, window.hi).isZero() || !window.low && v.sub(m, window.lo).isZero()) {
			continue // the other end of the period stands for it
		}
		if !o.conditionsAt(m) {
			continue
		}
		inSet = true
		value := o.at(o.t.f, m)
		if value == nil {
			continue
		}
		below, above := ends(m)
		edge := !below || !above
		if window != nil && (v.sub(m, window.hi).isZero() || v.sub(m, window.lo).isZero()) {
			edge = window.edge != nil && v.sub(m, window.edge).isZero()
		}
		values = append(values, lineCandidate{value: value, at: m, attained: true, edge: edge})
	}
	return values, inSet
}

// search solves the problem on the range, whose ends are inside the range only as marks.
func (o *lineSearch) search(r dfRange, window *periodWindow) *Optimum {
	v := o.v
	defined, feasible := o.pieces(r)
	var candidates []lineCandidate
	for _, p := range defined {
		candidates = append(candidates, o.onPiece(p)...)
	}
	values, inSet := o.valuesAtMarks(defined, window)
	candidates, feasible = append(candidates, values...), feasible || inSet
	if !feasible {
		return &Optimum{Method: methodLine}
	}
	if len(candidates) == 0 {
		v.fail("the function has no real value where the conditions hold")
	}
	for _, p := range o.open {
		o.settle(p, candidates)
	}
	out := o.choose(candidates)
	o.check(out, defined, candidates)
	return out
}

// lineSettleLimit bounds the numeric proof for one piece.
const lineSettleLimit = time.Second

// settle proves that nothing better than the candidates lies inside a piece where the zeros of the derivative are not all known.
// It aborts when it cannot. The value may be out of reach there by its sign, as 0 is for a sum of exponentials. Otherwise the
// interval search either finds only worse values, or proves that the best one on the closed piece is at an end of it,
// and the ends are candidates. (At an end that pieceTask has moved inside, the function is less good than its limit at the end of the
// piece, or gets better from there on, and then the best value is not at that end.)
func (o *lineSearch) settle(p openPiece, candidates []lineCandidate) {
	v := o.v
	best := o.best(candidates)
	direction := 1
	if !o.t.maximize {
		direction = -1
	}
	if best.value == nil && best.infinite == direction {
		return
	}
	if best.value != nil {
		beyond := false
		dfTry(func() {
			o.on(p.linePiece, func() { beyond = v.sign(v.sub(v.fromAST(p.expr), best.value)) == -direction })
		})
		if beyond {
			return
		}
	}
	if len(o.t.parameters()) > 1 { // the variable itself is one
		v.fail(p.why)
	}
	inside, _, ok := o.pieceTask(p.linePiece, nil)
	if !ok {
		v.fail(p.why)
	}
	r, err := inside.searchNumerically(NumericOptimizeOptions{Limit: lineSettleLimit})
	if err != nil || !r.Feasible || !r.Global {
		v.fail(p.why)
	}
	if r.atCorner {
		return
	}
	if value, ok := optimizeNumber(o.text(orZero(best.value))); !ok || best.value == nil || float64(direction)*(value-r.Bound) <= 1e-12*(1+math.Abs(value)) {
		v.fail(p.why)
	}
}

func orZero(u *dfForm) *dfForm {
	if u == nil {
		return dfZeroForm
	}
	return u
}

// orderedConditions puts those that are linear in the variable first: they bound the range on which
// the others are looked at.
func (o *lineSearch) orderedConditions() []optimizeCondition {
	var first, rest []optimizeCondition
	for _, c := range o.t.where {
		if _, _, ok := o.linearBound(c); ok {
			first = append(first, c)
		} else {
			rest = append(rest, c)
		}
	}
	return append(first, rest...)
}

// linearBound reads a condition c1*x + c0 (sign) 0 with c1 of known sign as a bound: side is 1 for a lower one, -1 for an
// upper one and 0 for an equation.
func (o *lineSearch) linearBound(c optimizeCondition) (at *dfForm, side int, ok bool) {
	v := o.v
	dfTry(func() {
		gap := v.sub(v.fromAST(c.left), v.fromAST(c.right))
		c1, c0, linear := v.linearIn(gap, dfVariableName)
		if !linear || v.sign(c1) == 0 {
			return
		}
		at, ok = v.neg(v.div(c0, c1)), true
		switch c.sign {
		case ast.GreaterHead, ast.GreaterEqualHead:
			side = v.sign(c1)
		case ast.LessHead, ast.LessEqualHead:
			side = -v.sign(c1)
		}
	})
	return at, side, ok
}

func (o *lineSearch) conditionsAt(x *dfForm) bool {
	for _, c := range o.t.where {
		if o.holdsAt(ast.NewCall(c.sign, c.left, c.right), x) != pwTrue {
			return false
		}
	}
	return true
}

// onPiece lists the critical values and the limits at both ends.
func (o *lineSearch) onPiece(p linePiece) []lineCandidate {
	v := o.v
	var out []lineCandidate
	u := o.form(p.expr, p)
	var slope *dfForm
	o.on(p, func() {
		slope = v.refresh(v.derivative(u, dfVariableName))
		if !slope.hasSymbol(dfVariableName) && o.signOf(slope) == 0 {
			slope = dfZeroForm
		}
	})
	if slope.isZero() {
		return append(out, o.constantOn(p, u))
	}
	var zeros []*dfForm
	if why, ok := dfTry(func() { zeros = o.zeros(slope, p) }); !ok {
		o.open = append(o.open, openPiece{p, why})
	}
	for _, z := range zeros {
		var value *dfForm
		o.on(linePiece{facts: o.v.facts.list}, func() { value = o.at(p.expr, z) })
		if value == nil {
			v.fail("the function has no value at a zero of its derivative")
		}
		out = append(out, lineCandidate{value: value, at: z, attained: true})
	}
	for _, end := range []struct {
		at  *dfForm
		dir int64
	}{{p.r.lo, 1}, {p.r.hi, -1}} {
		out = append(out, o.limitAt(p, u, end.at, end.dir))
	}
	return out
}

// limitAt is the limit at an end of the piece, from inside: dir is 1 at the lower end and -1 at the upper one.
func (o *lineSearch) limitAt(p linePiece, u, end *dfForm, dir int64) lineCandidate {
	v := o.v
	c := lineCandidate{at: end, side: dir}
	if end == nil {
		c.toward = -int(dir)
	} else {
		c.value = o.endValue(p, end)
	}
	if c.value != nil {
		return c
	}
	o.on(p, func() {
		if end == nil {
			dir = -dir
		}
		limit := v.limit(u, dfVariableName, end, dir)
		if limit.value == nil && limit.sign == 0 {
			place := "infinity"
			if end != nil {
				place = v.displayVariable(end)
			}
			v.fail("the function has no limit at " + place)
		}
		if limit.value != nil && !v.isReal(limit.value) {
			v.fail("a limit of the function is not real")
		}
		c.value, c.infinite = limit.value, limit.sign
	})
	if c.value != nil {
		c.infinite = 0
	}
	return c
}

// endValue is the value of the expression of a piece at an end of it, nil for none. Every function on the list is continuous where it is
// defined, so this is also the limit.
func (o *lineSearch) endValue(p linePiece, end *dfForm) (value *dfForm) {
	o.on(linePiece{facts: o.v.facts.list}, func() { value = o.at(p.expr, end) })
	return value
}

// constantOn is the value on a piece where the function is constant.
func (o *lineSearch) constantOn(p linePiece, u *dfForm) lineCandidate {
	v := o.v
	c := lineCandidate{attained: true, interval: true}
	switch x, ok := v.interiorPoint(p.r, big.NewRat(1, 2)); {
	case p.r.lo == nil && p.r.hi == nil:
		c.at = dfZeroForm
	case ok:
		c.at = dfRatForm(x)
	case p.r.lo != nil && p.r.hi != nil:
		c.at = v.scale(v.add(p.r.lo, p.r.hi), dfHalfRat)
	case p.r.lo != nil:
		c.at = v.add(p.r.lo, dfOneForm)
	default:
		c.at = v.sub(p.r.hi, dfOneForm)
	}
	c.value = o.at(p.expr, c.at)
	if c.value == nil {
		v.fail("the function has no value at a point where it is constant")
	}
	return c
}

// better compares two candidates: 1 when a is beyond b in the direction asked for, 0 when they are equal.
func (o *lineSearch) better(a, b lineCandidate) int {
	direction := 1
	if !o.t.maximize {
		direction = -1
	}
	switch {
	case a.value == nil && b.value == nil:
		return direction * (a.infinite - b.infinite) / 2
	case a.value == nil:
		return direction * a.infinite
	case b.value == nil:
		return -direction * b.infinite
	}
	o.v.work = 0
	return direction * o.signOf(o.v.sub(a.value, b.value))
}

func (o *lineSearch) best(candidates []lineCandidate) lineCandidate {
	best := candidates[0]
	for _, c := range candidates[1:] {
		if o.better(c, best) > 0 {
			best = c
		}
	}
	return best
}

// choose finds the best candidate and the places where it is.
func (o *lineSearch) choose(candidates []lineCandidate) *Optimum {
	v := o.v
	best := o.best(candidates)
	out := &Optimum{Feasible: true, Global: true, Method: methodLine, AllPoints: true}
	switch {
	case best.value != nil:
		out.Value = o.text(o.nicest(best, candidates))
	case best.infinite > 0:
		out.Value = "oo"
	default:
		out.Value = "-oo"
	}
	var places []*dfForm
	edges := map[string]bool{}
	inside := map[string]bool{}
	var approached *lineCandidate
	for _, c := range candidates {
		if o.better(c, best) != 0 {
			continue
		}
		if !c.attained {
			if approached == nil || placeRank(c) > placeRank(*approached) {
				approached = &c
			}
			continue
		}
		out.Attained = true
		if c.interval {
			out.AllPoints = false
			inside[c.at.key()] = true
		}
		places = append(places, c.at)
		edges[c.at.key()] = c.edge
	}
	if !out.Attained {
		at := *approached
		switch {
		case at.at != nil:
			out.Approached = []string{o.text(at.at)}
			step := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(at.side, 1)), ast.NewVariable(dfVariableName))
			out.path = []ast.Expr{ast.NewAdd(v.sumAST(at.at), step)}
		case at.toward > 0:
			out.Approached = []string{"oo"}
			out.path = []ast.Expr{ast.NewVariable(dfVariableName)}
		default:
			out.Approached = []string{"-oo"}
			out.path = []ast.Expr{&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVariable(dfVariableName)}}
		}
		return out
	}
	// The ends of an interval where the function is constant say more than a point inside it.
	if len(places) > len(inside) {
		places = slices.DeleteFunc(places, func(p *dfForm) bool { return inside[p.key()] })
	}
	for _, p := range v.orderPoints(places) {
		out.Points = append(out.Points, OptimumPoint{Coordinates: []string{o.text(p)}, OnBoundary: edges[p.key()]})
	}
	return out
}

const methodLine = "critical points and limits"

// placeRank prefers infinity to minus infinity and both to a pole.
func placeRank(c lineCandidate) int {
	if c.at != nil {
		return 0
	}
	return 2 + c.toward
}

// nicest is the shortest way to write the best value among the candidates that have it.
func (o *lineSearch) nicest(best lineCandidate, candidates []lineCandidate) *dfForm {
	value := best.value
	for _, c := range candidates {
		if c.value != nil && len(o.text(c.value)) < len(o.text(value)) && o.better(c, best) == 0 {
			value = c.value
		}
	}
	return value
}

func (o *lineSearch) text(u *dfForm) string { return o.v.exactText(u) }

// exactText writes a value: sqrt(2)/2 and -pi/6 for a constant.
func (v *dfEnv) exactText(u *dfForm) string {
	if !u.isConstant() {
		return v.format(u)
	}
	if u.holdsRootNumber() {
		return TidyDisplayString(ast.Format(simplerConstants(tidyArguments(v.constantAST(u)))))
	}
	text := ast.Format(tidyArguments(v.constantAST(u)))
	if w, ok := v.denested(u); ok {
		if short := ast.Format(v.constantAST(w)); len(short) < len(text) {
			return short
		}
	}
	return text
}

// tidyArguments does the arithmetic on numbers inside the arguments of functions: exp(-1/2).
func tidyArguments(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: tidyArguments(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: tidyArguments(n.Left), Right: tidyArguments(n.Right)}
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			return n
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i], _ = foldNumbers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// denested writes one term with a root of a sum in it, as sqrt(2)*sqrt(3 + sqrt(5)), as a sum of roots: 1 + sqrt(5). Both have the
// same square and the same sign.
func (v *dfEnv) denested(u *dfForm) (out *dfForm, ok bool) {
	if len(u.terms) != 1 || !slices.ContainsFunc(u.terms[0].f, func(f dfFactor) bool { return f.a.kind == dfBase && f.e.Cmp(dfHalfRat) == 0 }) {
		return nil, false
	}
	dfTry(func() {
		square := v.refresh(v.mul(u, u))
		root, found := denestQuadraticSurdArg(v.constantAST(square))
		if !found {
			return
		}
		w := v.fromAST(root)
		if !v.sub(v.mul(w, w), square).isZero() {
			return
		}
		switch v.sign(w) * v.sign(u) {
		case 1:
			out, ok = w, true
		case -1:
			out, ok = v.neg(w), true
		}
	})
	return out, ok
}

// ---- periodic functions ----

// window is one period of the function when it is periodic and the conditions leave at least one whole period: they are
// periodic themselves or bound the variable on one side only.
func (o *lineSearch) window() *periodWindow {
	v := o.v
	var out *periodWindow
	dfTry(func() {
		var rates []*dfForm
		if !o.collectRates(o.t.f, &rates) || len(rates) == 0 {
			return
		}
		var lo, hi *dfForm
		for _, c := range o.t.where {
			if !containsVariable(c.left, dfVariableName) && !containsVariable(c.right, dfVariableName) {
				continue
			}
			if at, side, ok := o.linearBound(c); ok {
				switch {
				case side == 0 || side > 0 && hi != nil || side < 0 && lo != nil:
					return
				case side > 0 && (lo == nil || o.signOf(v.sub(at, lo)) > 0):
					lo = at
				case side < 0 && (hi == nil || o.signOf(v.sub(at, hi)) < 0):
					hi = at
				}
				continue
			}
			if !o.collectRates(c.left, &rates) || !o.collectRates(c.right, &rates) {
				return
			}
		}
		period := o.commonPeriod(rates)
		if period == nil {
			return
		}
		period = o.shortest(period)
		half := v.scale(period, dfHalfRat)
		switch {
		case lo != nil:
			out = &periodWindow{period: period, lo: lo, hi: v.add(lo, period), edge: lo}
			out.low = o.conditionsAt(lo)
		case hi != nil:
			out = &periodWindow{period: period, lo: v.sub(hi, period), hi: hi, edge: hi}
			out.low = !o.conditionsAt(hi)
		default:
			out = &periodWindow{period: period, lo: v.neg(half), hi: half}
		}
	})
	return out
}

func (o *lineSearch) periodic(w *periodWindow) *Optimum {
	out := o.search(dfRange{w.lo, w.hi}, w)
	period := o.text(w.period)
	for i := range out.Points {
		out.Points[i].Periodic = period
	}
	return out
}

// collectRates lists the numbers c such that the function has the period 2*pi/c, one for each place where the variable stands.
// It is false when the variable stands outside the trigonometric functions.
func (o *lineSearch) collectRates(e ast.Expr, rates *[]*dfForm) bool {
	v := o.v
	if !containsVariable(e, dfVariableName) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return o.collectRates(n.Expr, rates)
	case *ast.BinaryExpr:
		return o.collectRates(n.Left, rates) && o.collectRates(n.Right, rates)
	case *ast.CallExpr:
		if n.Callee == nil {
			return false
		}
		name, _ := dfCallName(n.Callee.Name, len(n.Args))
		if len(n.Args) == 1 {
			turn := int64(0)
			switch name {
			case "sin", "cos", "sec", "csc":
				turn = 1
			case "tan", "cot":
				turn = 2
			}
			if turn != 0 {
				if c1, _, ok := v.linearIn(v.fromAST(n.Args[0]), dfVariableName); ok && c1.isConstant() && v.sign(c1) != 0 {
					*rates = append(*rates, v.scale(c1, big.NewRat(turn*int64(v.sign(c1)), 1)))
					return true
				}
			}
		}
		for _, a := range n.Args {
			if !o.collectRates(a, rates) {
				return false
			}
		}
		return true
	}
	return false
}

// commonPeriod is the least common multiple of the periods, nil when there is none.
func (o *lineSearch) commonPeriod(rates []*dfForm) *dfForm {
	v := o.v
	common := new(big.Rat)
	for _, r := range rates {
		q, ok := v.div(r, rates[0]).rat()
		if !ok {
			return nil
		}
		common = dfRatGCD(common, q)
	}
	return v.div(v.scale(dfPiForm, big.NewRat(2, 1)), v.scale(rates[0], common))
}

// shortest is the shortest period that a shift of the function and of the conditions proves. A constant has every number as a
// period, and none is the shortest: then the given one stays.
func (o *lineSearch) shortest(period *dfForm) *dfForm {
	v := o.v
	texts := []ast.Expr{o.t.f}
	for _, c := range o.t.where {
		if _, _, ok := o.linearBound(c); !ok {
			texts = append(texts, c.left, c.right)
		}
	}
	var forms []*dfForm // that hold the variable
	if _, ok := dfTry(func() {
		for _, e := range texts {
			if u := v.fromAST(e); u.hasSymbol(dfVariableName) {
				forms = append(forms, u)
			}
		}
	}); !ok || len(forms) == 0 {
		return period
	}
	repeats := func(shift *dfForm) bool {
		equal := true
		_, ok := dfTry(func() {
			for _, u := range forms {
				moved := v.substitute(u, dfVariableName, v.add(dfSymbolForm(dfVariableName), shift))
				equal = equal && v.sub(moved, u).isZero()
			}
		})
		return ok && equal
	}
	// Each step makes the period at least twice as short, and sin(x)^n has none below pi/n.
	const mostSteps = 64
	for range mostSteps {
		next := slices.IndexFunc(shorterPeriods, func(k int64) bool { return repeats(v.scale(period, big.NewRat(1, k))) })
		if next < 0 {
			break
		}
		period = v.scale(period, big.NewRat(1, shorterPeriods[next]))
	}
	return period
}

// shorterPeriods are the parts of a period that are tried.
var shorterPeriods = []int64{2, 3, 5}

// ---- the check ----

// check compares the answer with values of the function in float64.
func (o *lineSearch) check(out *Optimum, pieces []linePiece, candidates []lineCandidate) {
	v := o.v
	if len(o.t.parameters()) > 1 { // the variable itself is one
		return
	}
	bound, ok := optimizeNumber(out.Value)
	if !ok {
		return
	}
	program, err := NewAnswerEvaluator(ast.Format(substituteSymbolAST(o.t.f, dfVariableName, ast.NewVariable("x"))), "")
	if err != nil {
		return
	}
	program.EvaluateSteps()
	for _, p := range pieces {
		for _, share := range []*big.Rat{big.NewRat(1, 2), big.NewRat(1, 7), big.NewRat(5, 6), big.NewRat(1, 50), big.NewRat(49, 50)} {
			x, ok := v.interiorPoint(p.r, share)
			if !ok {
				continue
			}
			at, _ := x.Float64()
			value, ok := definiteFiniteValue(program.Eval(map[string]complex128{"x": complex(at, 0)}))
			if !ok {
				continue
			}
			beyond := real(value) - bound
			if !o.t.maximize {
				beyond = -beyond
			}
			size := 1 + math.Abs(bound) + math.Abs(real(value))
			if beyond > 1e-9*size {
				v.fail(fmt.Sprintf("a check failed: the value at %s = %g is beyond the bound that was found", v.facts.variable, at))
			}
		}
	}
}
