package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Improper and parametric definite integrals: the fundamental theorem on the pieces between the
// singular points, with one-sided limits.
//
// The integrand f and its antiderivative F are read into the normal form of definite_form.go. The
// critical functions of both (definite_critical.go) are the only places where either can fail to be
// continuous.
//
//   - Between constant bounds their zeros are located and cut the interval into pieces.
//   - Between symbolic bounds, or for a critical function with a parameter, a condition on the
//     symbols is stated under which the function has no zero between the bounds.
//
// On each piece f and F are built again with the signs of the critical functions known, so that
// abs(u), sqrt(u^2) and log(u) are resolved, and the piece contributes F(end-) - F(start+), by
// substitution where F is continuous at the end and by a one-sided limit otherwise
// (definite_local.go). The sum is the integral. Jumps of F cancel in it, because each side of a
// point belongs to its own piece.
//
// An infinite limit, or none, at a point where f is not bounded or at an infinite end makes the
// integral divergent. A finite value is never taken from the cancellation of two of them: that
// would be a principal value.
//
// The value holds under the facts that the calculation needed (definite_facts.go). Where a needed
// sign is open, both are tried, and a convergent answer is preferred.
//
// The numerical checks at the end (definite_numeric_check.go) can only reject an answer.

// The convergence of an improper integral, in DefiniteIntegralReport.
const (
	DefiniteConvergent = "convergent"
	DefiniteDivergent  = "divergent"
)

// DefiniteMethodFTCLimits: F(end-) - F(start+) summed over the pieces between the singular points,
// with one-sided limits where the integrand or the antiderivative is not continuous, at infinite
// bounds, and under the stated conditions on symbolic parameters.
const DefiniteMethodFTCLimits DefiniteIntegralMethod = "ftc_limits"

type dfIntegral struct {
	variable string
	f        *dfForm // in dfVariableName, like F
	F        *dfForm // nil: every piece is integrated on its own
	fExpr    ast.Expr
	lo, hi   *dfForm // nil: -infinity, +infinity
	sign     int64   // -1 when the bounds stand in decreasing order
	given    []dfFact
	names    []string       // the symbols of the integrand and the bounds other than the variable
	signs    map[string]int // dfEnv.signs, which every attempt shares
	// integrate returns an antiderivative of an integrand and whether the engine verified it.
	integrate func(text string) (primitive string, verified, ok bool)
	verified  bool // F was verified by the engine
}

type dfPiece struct {
	r    dfRange
	f, F *dfForm
}

// dfAnswer is a definite integral with a value, or a divergent one.
type dfAnswer struct {
	value      *dfForm // nil when divergent
	infinite   int     // the sign of a divergent integral, 0 when it has none
	improper   bool
	needs      []dfFact // the conditions, and as they are printed
	conditions []string
	facts      *dfFacts
	pieces     []dfPiece
	primitive  string // the antiderivative, when one serves the whole interval
}

type dfWalk struct {
	v          *dfEnv
	p          *dfIntegral
	splitting  bool // there is no antiderivative of the whole integrand
	oriented   bool // the bounds are known to stand in increasing order
	improper   bool
	sign       int64 // the sign of the integral over the range that is walked
	total      *dfForm
	tails      []int // the signs of the infinite contributions, 0 for one without a limit
	pieces     []dfPiece
	known      []dfFact // signs of critical functions on the whole range
	verified   bool
	primitives map[string]bool
}

const (
	dfMaxAttempts  = 48
	dfRealAttempts = 12 // how many more choices are tried after an answer that is complex
	dfMaxDepth     = 8
)

// solve searches the seeds and the open signs for an answer. A convergent one is preferred to a
// divergent one, and one that is written without i to one that is not.
func (p *dfIntegral) solve() (*dfAnswer, string) {
	type seed struct {
		orient bool
		facts  []dfFact
	}
	seeds := []seed{{}, {orient: true}}
	for _, signs := range []int{dfPos, dfNeg} {
		for _, name := range p.names {
			seeds = append(seeds, seed{true, []dfFact{{dfSymbolForm(name), signs}}})
		}
	}
	if len(p.names) > 1 {
		var all []dfFact
		for _, name := range p.names {
			all = append(all, dfFact{dfSymbolForm(name), dfPos})
		}
		seeds = append(seeds, seed{true, all})
	}
	if len(p.names) == 0 {
		seeds = seeds[:1]
	}
	var divergent, unreal *dfAnswer
	why := ""
	attempts, limit := 0, dfMaxAttempts
	for _, s := range seeds {
		scripts := [][]int{nil}
		for len(scripts) > 0 && attempts < limit {
			script := scripts[0]
			scripts = scripts[1:]
			attempts++
			answer, asked, reason := p.attempt(s.orient, s.facts, script)
			for i := len(script); i < asked && len(script) < 6; i++ {
				next := append(append([]int(nil), script...), make([]int, i-len(script))...)
				scripts = append(scripts, append(next, 1))
			}
			switch {
			case answer == nil:
				if why == "" {
					why = reason
				}
			case answer.value != nil && (!answer.value.hasImaginaryUnit() || len(p.names) == 0):
				return answer, ""
			case answer.value != nil && unreal == nil:
				// sqrt(x-a) from 0 to 1 is real for a <= 0: a few more choices are tried.
				unreal, limit = answer, min(limit, attempts+dfRealAttempts)
			case answer.value == nil && divergent == nil:
				divergent = answer
			}
		}
		if unreal == nil && divergent != nil {
			return divergent, ""
		}
	}
	if unreal != nil {
		return unreal, ""
	}
	return nil, why
}

// attempt runs the calculation with one choice of the open signs. asked is the number of signs it
// had to choose.
func (p *dfIntegral) attempt(orient bool, seed []dfFact, script []int) (answer *dfAnswer, asked int, why string) {
	v := newDfEnv()
	v.readLiterals = true
	v.signs = p.signs
	v.knowAssumedIntegers()
	v.facts.set(append([]dfFact(nil), p.given...))
	v.facts.script = script
	v.facts.variable = p.variable
	w := &dfWalk{v: v, p: p, total: dfZeroForm, verified: p.verified, primitives: map[string]bool{}}
	why, ok := dfTry(func() {
		for _, s := range seed {
			if v.signSet(s.u)&^s.signs != 0 {
				v.assume(s.u, s.signs)
			}
		}
		r, sign := dfRange{p.lo, p.hi}, p.sign
		w.oriented = r.lo == nil || r.hi == nil
		if !w.oriented {
			gap := v.sub(r.hi, r.lo)
			s := v.sign(gap)
			if gap.isZero() {
				v.fail("the two bounds are equal")
			}
			if s == 0 && orient {
				s = v.chooseSign(gap)
			}
			if s == 0 && gap.isConstant() {
				v.fail("the order of the bounds could not be decided")
			}
			if s < 0 {
				r.lo, r.hi, sign = r.hi, r.lo, -sign
			}
			w.oriented = s != 0
		}
		w.sign = sign
		w.enter(r)
		f, F := v.refresh(p.f), p.F
		if F != nil {
			F = v.refresh(F)
		}
		w.splitting = F == nil
		w.walk(r, f, F, 0)
		v.facts.set(v.withoutVariable(v.facts.list))
		answer = &dfAnswer{improper: w.improper, pieces: w.pieces, facts: v.facts}
		if len(w.primitives) == 1 {
			for text := range w.primitives {
				answer.primitive = text
			}
		}
		if len(w.tails) > 0 {
			answer.infinite = w.tails[0]
			for _, s := range w.tails {
				if s != answer.infinite {
					answer.infinite = 0
				}
			}
			answer.infinite *= int(sign)
		} else {
			answer.value = v.refresh(v.scale(w.total, big.NewRat(sign, 1)))
		}
		answer.needs, answer.conditions = v.conditions()
		w.check(answer, r)
	})
	if !ok {
		answer = nil
	}
	return answer, v.facts.asked, why
}

// withoutVariable drops the facts about the integration variable.
func (v *dfEnv) withoutVariable(list []dfFact) []dfFact {
	var out []dfFact
	for _, f := range list {
		if !f.u.hasSymbol(dfVariableName) {
			out = append(out, f)
		}
	}
	return out
}

// restore goes back to the facts of base and keeps the assumptions made since.
func (v *dfEnv) restore(base []dfFact) {
	v.facts.set(append([]dfFact(nil), base...))
	for _, a := range v.facts.assumed {
		v.know(a.u, a.signs)
	}
}

// probe runs f without keeping the facts it adds, and reports whether it ended without an abort and
// without an assumption.
func (v *dfEnv) probe(f func()) bool {
	saved := v.facts
	v.facts = saved.clone()
	v.facts.script, v.facts.asked = nil, 0
	n := len(v.facts.assumed)
	_, ok := dfTry(f)
	settled := ok && v.facts.asked == 0 && len(v.facts.assumed) == n
	v.facts = saved
	return settled
}

// enter records that the variable lies in the range.
func (w *dfWalk) enter(r dfRange) {
	if !w.oriented {
		return
	}
	x := dfSymbolForm(dfVariableName)
	if r.lo != nil {
		w.v.know(w.v.sub(x, r.lo), dfPos)
	}
	if r.hi != nil {
		w.v.know(w.v.sub(r.hi, x), dfPos)
	}
}

func dfConstantRange(r dfRange) bool {
	return (r.lo == nil || r.lo.isConstant()) && (r.hi == nil || r.hi.isConstant())
}

// onlyVariable reports whether the integration variable is the only symbol of g.
func (g *dfForm) onlyVariable() bool {
	names := map[string]bool{}
	g.symbols(names)
	delete(names, dfVariableName)
	return len(names) == 0
}

// walk cuts the range at the zeros of the critical functions and visits the pieces.
func (w *dfWalk) walk(r dfRange, f, F *dfForm, depth int) {
	v := w.v
	if depth > dfMaxDepth {
		v.fail("the integrand could not be split into pieces on which it is continuous")
	}
	var list []dfCritical
	var blocked string
	for round := 0; ; round++ {
		n := len(v.facts.assumed)
		list, blocked = v.criticalFunctions(f, F)
		if len(v.facts.assumed) == n {
			break
		}
		if round > dfMaxDepth {
			v.fail("the conditions on the symbols did not settle")
		}
		f = v.refresh(f)
		if F != nil {
			F = v.refresh(F)
		}
	}
	w.known = nil
	var inside []*dfForm
	var settled []*dfForm // the critical functions without a zero inside the pieces
	for _, c := range list {
		if v.isReal(c.g) && v.signSet(c.g)&dfNil == 0 {
			settled = append(settled, c.g)
			continue
		}
		points, ok := w.zerosOf(c, r)
		inside = append(inside, points...)
		if ok {
			settled = append(settled, c.g)
		}
	}
	if len(inside) > 0 && !w.oriented {
		v.fail("the order of the bounds and the singular points is not known")
	}
	inside = v.sortConstants(inside)
	base := append([]dfFact(nil), v.facts.list...)
	known := w.known
	ends := append(append([]*dfForm{r.lo}, inside...), r.hi)
	for i := 0; i+1 < len(ends); i++ {
		part := dfRange{ends[i], ends[i+1]}
		v.restore(base)
		w.enter(part)
		for _, k := range known {
			v.know(k.u, k.signs)
		}
		for _, g := range settled {
			if s := w.signOn(g, part); s != 0 {
				v.know(g, 1<<(s+1))
			}
		}
		f1 := v.refresh(f)
		var F1 *dfForm
		if F != nil {
			F1 = v.refresh(F)
		}
		changed := !f1.equal(f) || F != nil && !F1.equal(F)
		switch {
		case changed || len(inside) > 0 && blocked != "":
			w.walk(part, f1, F1, depth+1)
		case blocked != "":
			v.fail(blocked)
		case F == nil:
			w.walk(part, f1, w.integratePiece(f1), depth+1)
		default:
			w.visit(part, f1, F1)
		}
	}
	v.restore(base)
}

// integratePiece asks the engine for an antiderivative of the integrand as it reads on a piece.
func (w *dfWalk) integratePiece(f *dfForm) *dfForm {
	v := w.v
	text := v.format(v.substitute(f, dfVariableName, dfSymbolForm(w.p.variable)))
	primitive, verified, ok := w.p.integrate(text)
	if !ok {
		v.fail("no antiderivative was found for " + text)
	}
	F, ok := v.readForm(primitive)
	if !ok {
		v.fail("the antiderivative of " + text + " holds a construct that is not analysed")
	}
	w.verified = w.verified && verified
	w.primitives[primitive] = true
	return v.refresh(v.substitute(F, w.p.variable, dfSymbolForm(dfVariableName)))
}

// zerosOf returns the zeros of a critical function between the bounds, or states a condition under
// which there is none. all is false when the function may have other zeros there: with a parameter,
// those of a quantity that is continuous and real on both sides (the argument of abs) do no harm.
func (w *dfWalk) zerosOf(c dfCritical, r dfRange) (zeros []*dfForm, all bool) {
	if c.g.onlyVariable() && dfConstantRange(r) {
		return w.v.zerosOn(c.g, r), true
	}
	if !c.singular && !c.radicand {
		if !w.splitting {
			return nil, false
		}
		c.singular = true // the form of the integrand depends on its sign
	}
	return w.keepAway(c, r), true
}

// signOn is the sign of g on a piece that holds no zero of it, 0 when it is not decided.
func (w *dfWalk) signOn(g *dfForm, r dfRange) int {
	v := w.v
	if !v.isRealShape(g) {
		return 0
	}
	if s := v.sign(g); s != 0 {
		return s
	}
	if g.onlyVariable() && dfConstantRange(r) {
		for _, share := range []*big.Rat{dfHalfRat, big.NewRat(1, 3), big.NewRat(4, 5), big.NewRat(1, 9)} {
			x, ok := v.interiorPoint(r, share)
			if !ok {
				continue
			}
			if s := v.signAt(g, x); s != 0 {
				return s
			}
			at, _ := x.Float64()
			if z, ok := dfNumeric(v.sumAST(g), map[string]float64{dfVariableName: at}); ok && (real(z) > 1e-9 || real(z) < -1e-9) {
				if real(z) > 0 {
					return 1
				}
				return -1
			}
		}
		return 0
	}
	if !w.oriented {
		return 0
	}
	// g is continuous and not zero inside, so it has the sign of a nonzero limit at an end.
	sign := 0
	for i, s := range []*dfForm{r.lo, r.hi} {
		dir := int64(1)
		if (i == 0) == (s == nil) {
			dir = -1
		}
		v.probe(func() {
			end := v.endValue(g, s, dir)
			switch {
			case end.value == nil:
				sign = end.sign
			case v.isReal(end.value):
				sign = v.sign(end.value)
			}
		})
		if sign != 0 {
			return sign
		}
	}
	return 0
}

// keepAway makes sure that a critical function with parameters, or between symbolic bounds, has no
// zero there, by a condition if need be. A zero that is one of the bounds itself is not counted: the
// limits at the bounds take care of it. For a function with one zero that is known to lie between
// the bounds, the zero is returned.
func (w *dfWalk) keepAway(c dfCritical, r dfRange) []*dfForm {
	v := w.v
	m, s := v.splitContent(c.g, func(dfFactor) bool { return true })
	var parts []*dfForm
	factors := m.f
	if len(s.terms) == 1 {
		factors = append(append([]dfFactor(nil), factors...), s.terms[0].f...)
	} else if s.hasSymbol(dfVariableName) {
		if m.c.Sign() < 0 {
			s = v.neg(s) // a radicand is to be positive, not its negative
		}
		parts = append(parts, s)
	}
	for _, f := range factors {
		switch {
		case f.a.kind == dfExp:
		case f.a.hasSymbol(dfVariableName) && f.e.Sign() > 0:
			parts = append(parts, f.a.base())
		case w.splitting && !f.a.hasSymbol(dfVariableName) && f.a.kind != dfPrime && f.a.kind != dfMinusOne && v.isRealShape(f.a.base()):
			v.chooseSign(f.a.base())
		}
	}
	var inside []*dfForm
	for _, g := range parts {
		if v.isReal(g) && v.signSet(g)&dfNil == 0 {
			continue
		}
		points, set := w.partSign(g, c, r)
		inside = append(inside, points...)
		if len(points) == 0 && set != 0 {
			w.known = append(w.known, dfFact{g, set})
		}
	}
	return inside
}

// partSign states the condition for one factor g of a critical function, and returns the sign of g
// between the bounds, or its zero there.
func (w *dfWalk) partSign(g *dfForm, c dfCritical, r dfRange) (inside []*dfForm, set int) {
	v := w.v
	if a, ok := g.atom(); ok && a.kind == dfCall {
		u := a.args[len(a.args)-1]
		switch a.name {
		case "log":
			return w.partSign(v.sub(u, dfOneForm), c, r)
		case "sinh", "tanh", "arctan", "arcsinh", "arctanh", "arcsin", "erf", "erfi", "Si", "Shi", "Ti_2":
			return w.partSign(u, c, r)
		}
	}
	// A quantity of one sign plus a part without the variable of the same sign: that part must not
	// vanish.
	free, rest := &dfForm{}, &dfForm{}
	for _, t := range g.terms {
		if (&dfForm{terms: []dfTerm{t}}).hasSymbol(dfVariableName) {
			rest.terms = append(rest.terms, t)
		} else {
			free.terms = append(free.terms, t)
		}
	}
	if !free.isZero() && v.isReal(free) && v.isReal(rest) {
		a, b := v.signSet(free), v.signSet(rest)
		if (a|b)&dfNeg == 0 || (a|b)&dfPos == 0 {
			v.requireNonzero(free)
			return nil, v.signSet(free)
		}
	}
	end := func(s *dfForm, dir int64) *dfForm {
		out := v.endValue(g, s, dir)
		if out.value == nil {
			if out.sign == 0 {
				v.fail("the sign of " + v.displayVariable(g) + " at a bound could not be decided")
			}
			return dfIntForm(int64(out.sign))
		}
		return out.value
	}
	atLo, atHi := end(r.lo, dfEndDirection(r.lo, true)), end(r.hi, dfEndDirection(r.hi, false))
	coeffs, polynomial := v.polynomialIn(g, dfVariableName)
	switch {
	case polynomial && len(coeffs) == 2:
		root := v.neg(v.div(coeffs[0], coeffs[1]))
		return w.sameSign(c, atLo, atHi, root)
	case polynomial && len(coeffs) == 3:
		return w.quadraticSign(c, coeffs, atLo, atHi)
	}
	if g.onlyVariable() {
		if set, ok := w.cellSign(g, r); ok {
			return nil, set
		}
	}
	monotone := false
	v.probe(func() {
		s := v.signSet(v.derivative(g, dfVariableName))
		monotone = s&dfNeg == 0 || s&dfPos == 0
	})
	if monotone {
		return w.sameSign(c, atLo, atHi, nil)
	}
	v.cannotLocate(g)
	return nil, 0
}

func dfEndDirection(s *dfForm, lower bool) int64 {
	if lower == (s == nil) {
		return -1
	}
	return 1
}

// sameSign makes sure that a monotone function has the same sign at both ends. root is its zero when
// it is known; a zero between the bounds is then returned instead.
func (w *dfWalk) sameSign(c dfCritical, atLo, atHi, root *dfForm) ([]*dfForm, int) {
	v := w.v
	if !c.singular {
		v.requireNonnegative(atLo)
		v.requireNonnegative(atHi)
		return nil, dfPos
	}
	sign := func(u *dfForm) int {
		if u.isZero() {
			return 0
		}
		return v.chooseSign(u)
	}
	a, b := sign(atLo), sign(atHi)
	switch {
	case a == 0 && b == 0:
		v.fail("a quantity the integrand divides by vanishes at both bounds")
	case a == 0:
		return nil, 1 << (b + 1)
	case b == 0 || a == b:
		return nil, 1 << (a + 1)
	case root == nil:
		v.fail("a singular point between the bounds could not be located")
	}
	return []*dfForm{root}, dfSome
}

// quadraticSign is the sign of c2*x^2 + c1*x + c0 between the bounds. A concave quadratic that is
// not negative at both ends is positive between them; a convex one is positive everywhere when its
// discriminant is negative. With opposite signs at the ends there is one zero between them, which is
// returned for a singular point.
func (w *dfWalk) quadraticSign(c dfCritical, p []*dfForm, atLo, atHi *dfForm) (inside []*dfForm, set int) {
	v := w.v
	curve := v.chooseSign(p[2])
	sign := func(u *dfForm) int {
		if u.isZero() {
			return 0
		}
		return -curve * v.chooseSign(u) // for the concave one of g and -g
	}
	a, b := sign(atLo), sign(atHi)
	if a >= 0 && b >= 0 {
		return nil, 1 << (1 - curve)
	}
	discriminant := v.sub(v.powInt(p[1], 2), v.scale(v.mul2(p[2], p[0]), big.NewRat(4, 1)))
	if a <= 0 && b <= 0 && a+b < 0 {
		v.requirePositive(v.neg(discriminant))
		return nil, 1 << (curve + 1)
	}
	if !c.singular {
		v.fail("a condition the result needs cannot hold")
	}
	// The convex one of g and -g is positive at the end where a or b is -1: right of the larger zero
	// or left of the smaller one.
	side := int64(curve)
	if a < 0 {
		side = -side
	}
	root := v.scale(v.pow(discriminant, dfHalfRat), big.NewRat(side, 1))
	return []*dfForm{v.div(v.sub(root, p[1]), v.scale(p[2], big.NewRat(2, 1)))}, dfSome
}

// cellSign treats a function of the variable alone between a constant bound and a symbolic one: the
// symbolic bound must lie before the next zero on each side of the constant one.
func (w *dfWalk) cellSign(g *dfForm, r dfRange) (int, bool) {
	v := w.v
	at, other := r.lo, r.hi
	if at == nil || !at.isConstant() {
		at, other = r.hi, r.lo
	}
	if at == nil || other == nil || !at.isConstant() {
		return 0, false
	}
	var zeros []*dfForm
	complete := true
	if _, ok := dfTry(func() { zeros = v.zerosOn(g, dfRange{}) }); !ok {
		complete = false
		wide := dfIntForm(40)
		if _, ok := dfTry(func() { zeros = v.zerosOn(g, dfRange{v.sub(at, wide), v.add(at, wide)}) }); !ok {
			return 0, false
		}
	}
	var before, after *dfForm
	onZero := false
	for _, z := range zeros {
		gap := v.sub(z, at)
		switch s := v.sign(gap); {
		case gap.isZero():
			onZero = true
		case s < 0:
			before = z
		case s > 0 && after == nil:
			after = z
		case s == 0:
			return 0, false
		}
	}
	forward := 0
	if gap := v.sub(other, at); onZero {
		forward = v.chooseSign(gap)
	} else {
		forward = v.sign(gap)
	}
	if !complete && (before == nil && forward <= 0 || after == nil && forward >= 0) {
		return 0, false
	}
	if after != nil && forward >= 0 {
		v.requirePositive(v.sub(after, other))
	}
	if before != nil && forward <= 0 {
		v.requirePositive(v.sub(other, before))
	}
	cell := dfRange{before, after}
	if onZero && forward > 0 {
		cell.lo = at
	} else if onZero {
		cell.hi = at
	}
	for _, share := range []*big.Rat{dfHalfRat, big.NewRat(1, 3), big.NewRat(4, 5)} {
		if x, ok := v.interiorPoint(cell, share); ok {
			if s := v.signAt(g, x); s != 0 {
				// The symbolic bound lies strictly inside the cell.
				if end := v.substitute(g, dfVariableName, other); v.isReal(end) {
					v.know(end, 1<<(s+1))
				}
				return 1 << (s + 1), true
			}
		}
	}
	return dfNeg | dfPos, true
}

// endValue is the one-sided limit of u at an end of a piece: the point s from above (dir 1) or below
// (dir -1), or infinity in the direction dir when s is nil. Where u is continuous at s, the limit is
// the value.
func (v *dfEnv) endValue(u *dfForm, s *dfForm, dir int64) dsLimit {
	if !u.hasSymbol(dfVariableName) {
		return dsLimit{value: u}
	}
	if s != nil && v.continuousAt(u, s) {
		var value *dfForm
		if _, ok := dfTry(func() { value = v.substitute(u, dfVariableName, s) }); ok {
			return dsLimit{value: value}
		}
	}
	return v.limit(u, dfVariableName, s, dir)
}

// continuousAt reports whether no critical function of u at which it may be singular vanishes at s,
// by assumption where a parameter leaves it open.
func (v *dfEnv) continuousAt(u, s *dfForm) bool {
	list, blocked := v.criticalFunctions(u)
	if blocked != "" {
		return false
	}
	for _, c := range list {
		if !c.singular {
			continue
		}
		var w *dfForm
		if _, ok := dfTry(func() { w = v.substitute(c.g, dfVariableName, s) }); !ok || w.isZero() || !v.isReal(w) {
			return false
		}
		if v.signSet(w)&dfNil == 0 {
			continue
		}
		if w.isConstant() {
			return false
		}
		v.requireNonzero(w)
	}
	return true
}

// visit adds the contribution of a piece.
func (w *dfWalk) visit(r dfRange, f, F *dfForm) {
	v := w.v
	for i, s := range []*dfForm{r.lo, r.hi} {
		weight := int64(2*i - 1)
		dir := dfEndDirection(s, i == 0)
		if !w.oriented {
			dir = 0
		}
		// Is the integrand bounded at this end?
		unbounded := s == nil
		if !unbounded {
			finite := false
			v.probe(func() { finite = v.continuousAt(f, s) })
			if !finite {
				if dir == 0 {
					v.fail("the order of the bounds is not known")
				}
				settled := v.probe(func() { finite = v.limit(f, dfVariableName, s, dir).value != nil })
				unbounded = !settled || !finite
			}
		}
		w.improper = w.improper || unbounded
		if dir == 0 && !v.continuousAt(F, s) {
			v.fail("the order of the bounds is not known")
		}
		end := v.endValue(F, s, dir)
		if end.value != nil {
			w.total = v.add(w.total, v.scale(end.value, big.NewRat(weight, 1)))
			continue
		}
		if !unbounded {
			v.fail("the antiderivative is unbounded at a point where the integrand is not, so it is not used")
		}
		w.tails = append(w.tails, end.sign*int(weight))
	}
	w.pieces = append(w.pieces, dfPiece{r, f, F})
}

// definiteByPieces computes the integral of a parsed integrand. primitive is an antiderivative that
// was already found, or "". given holds facts about the symbols that need not be stated.
func definiteByPieces(parsed ast.Expr, variable, lower, upper, primitive string, verified bool, given []dfFact) (*dfAnswer, string) {
	p := &dfIntegral{variable: variable, fExpr: parsed, sign: 1, given: given, verified: true}
	reader := newDfEnv()
	reader.readLiterals = true
	reader.knowAssumedIntegers()
	p.signs = reader.signs
	reader.facts.set(append([]dfFact(nil), given...))
	x := dfSymbolForm(dfVariableName)
	why, ok := dfTry(func() {
		p.f = reader.substitute(reader.fromAST(parsed), variable, x)
		dirs := [2]int64{}
		ends := [2]*dfForm{}
		for i, text := range []string{lower, upper} {
			if isInfiniteBound(text) {
				dirs[i] = 1
				if strings.HasPrefix(strings.TrimSpace(text), "-") {
					dirs[i] = -1
				}
				continue
			}
			bound, ok := reader.readForm(text)
			if !ok || bound.hasSymbol(variable) {
				reader.fail("a bound could not be used")
			}
			ends[i] = bound
		}
		if dirs[0] == dirs[1] && dirs[0] != 0 {
			reader.fail("both bounds are the same infinity")
		}
		p.lo, p.hi = ends[0], ends[1]
		if dirs[0] > 0 || dirs[1] < 0 {
			p.lo, p.hi, p.sign = p.hi, p.lo, -1
		}
		names := map[string]bool{}
		for _, u := range []*dfForm{p.f, p.lo, p.hi} {
			if u != nil {
				u.symbols(names)
			}
		}
		delete(names, dfVariableName)
		p.names = dfSortedNames(names)
	})
	if !ok {
		return nil, why
	}
	tried := map[string]definitePrimitiveAnswer{}
	engine := func(text string) definitePrimitiveAnswer {
		a, ok := tried[text]
		if !ok {
			a = definitePrimitive(text, variable)
			tried[text] = a
		}
		return a
	}
	p.integrate = func(text string) (string, bool, bool) {
		a := engine(text)
		f, ok := reader.readForm(text)
		if ok && (!a.ok || len(f.terms) > 1 && definiteHalfAngle(a.text, text)) {
			if b := reader.primitiveByTerms(f, variable, engine); b.ok {
				a = b
			}
		}
		return a.text, a.verified, a.ok
	}
	// The antiderivative of the whole integrand comes first, unless it holds a half-angle quotient
	// that the integrand of several terms does not have.
	whole := definitePrimitiveAnswer{primitive, verified, primitive != ""}
	byTerms := func() definitePrimitiveAnswer {
		return reader.primitiveByTerms(reader.substitute(p.f, dfVariableName, dfSymbolForm(variable)), variable, engine)
	}
	candidates := []func() definitePrimitiveAnswer{func() definitePrimitiveAnswer { return whole }, byTerms}
	if whole.ok && len(p.f.terms) > 1 && definiteHalfAngle(primitive, ast.Format(parsed)) {
		candidates[0], candidates[1] = candidates[1], candidates[0]
	}
	for _, candidate := range candidates {
		a := candidate()
		if !a.ok {
			continue
		}
		reason := "the antiderivative holds a construct that is not analysed"
		if F, ok := reader.readForm(a.text); ok {
			p.F, p.verified = reader.substitute(F, variable, x), a.verified
			answer, declined := p.solve()
			if answer != nil {
				answer.primitive = a.text
				return answer, ""
			}
			reason = declined
		}
		if why == "" {
			why = reason
		}
	}
	// With the signs of the critical functions known, the integrand may read differently on each
	// piece: abs(u) is u or -u there.
	p.F, p.verified = nil, true
	if !p.readsDifferently() {
		return nil, why
	}
	answer, reason := p.solve()
	if answer == nil && why == "" {
		why = reason
	}
	return answer, why
}

func dfSortedNames(names map[string]bool) []string {
	var out []string
	for name := range names {
		out = append(out, name)
	}
	sortStrings(out)
	return out
}

// readsDifferently reports whether a sign on a piece can change the form of the integrand: it holds
// abs, sign or floor of the variable, or a radical of a sum.
func (p *dfIntegral) readsDifferently() bool {
	found := false
	var visit func(u *dfForm)
	visit = func(u *dfForm) {
		for _, t := range u.terms {
			for _, f := range t.f {
				if !f.a.hasSymbol(dfVariableName) {
					continue
				}
				switch {
				case f.a.kind == dfCall && (f.a.name == "abs" || f.a.name == "sign" || f.a.name == "floor"):
					found = true
				case f.a.kind == dfBase && !f.e.IsInt():
					found = true
				}
				for _, a := range f.a.args {
					visit(a)
				}
			}
		}
	}
	visit(p.f)
	return found
}

const dfMaxTerms = 12

// primitiveByTerms is an antiderivative of a sum as the sum of the antiderivatives of its terms,
// each with its factors without the variable in front. The engine may write that of the whole sum
// in tan((y+1)/2), as it does for cos(y+1) - cos(y), or find none, as for x*abs(a). It has no answer
// when a term has none, or when the integrand is a single term without such a factor.
func (v *dfEnv) primitiveByTerms(f *dfForm, variable string, integrate func(string) definitePrimitiveAnswer) definitePrimitiveAnswer {
	if len(f.terms) > dfMaxTerms {
		return definitePrimitiveAnswer{}
	}
	out := definitePrimitiveAnswer{verified: true}
	_, ok := dfTry(func() {
		sum := dfZeroForm
		for _, t := range f.terms {
			front, rest := dfTerm{c: t.c}, dfTerm{c: dfOneRat}
			for _, factor := range t.f {
				if factor.a.hasSymbol(variable) {
					rest.f = append(rest.f, factor)
				} else {
					front.f = append(front.f, factor)
				}
			}
			if len(f.terms) == 1 && len(front.f) == 0 {
				v.fail("the term is the whole integrand")
			}
			a := integrate(v.format(dfTermForm(rest)))
			F, ok := v.readForm(a.text)
			if !a.ok || !ok {
				v.fail("a term has no antiderivative")
			}
			out.verified = out.verified && a.verified
			sum = v.add(sum, v.mul2(dfTermForm(front), F))
		}
		out.text, out.ok = v.format(sum), true
	})
	if !ok {
		return definitePrimitiveAnswer{}
	}
	return out
}

// definiteHalfAngle reports whether an antiderivative holds trigonometric functions in a form that
// the integrand does not have: under a fraction bar, or tan, cot, sec and csc.
func definiteHalfAngle(primitive, integrand string) bool {
	F, errF := parseStandaloneExpr(primitive)
	f, errf := parseStandaloneExpr(integrand)
	return errF == nil && errf == nil && definiteTrigRewritten(F, f)
}

type definitePrimitiveAnswer struct {
	text         string
	verified, ok bool
}

// definitePrimitive is an antiderivative by the indefinite engine.
func definitePrimitive(text, variable string) definitePrimitiveAnswer {
	outcome, err := IntegrateExpr(text, variable, &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		CollectTrace:    false,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess || strings.TrimSpace(outcome.Formatted) == "" {
		return definitePrimitiveAnswer{}
	}
	return definitePrimitiveAnswer{outcome.Formatted, outcome.Certificate != nil && outcome.Certificate.Verified, true}
}

// report turns an answer into the fields of a DefiniteIntegralReport.
func (a *dfAnswer) report() *DefiniteIntegralReport {
	report := &DefiniteIntegralReport{Method: DefiniteMethodFTCLimits, Antiderivative: a.primitive, Conditions: a.conditions, needs: a.needs}
	switch {
	case a.value == nil:
		report.Convergence = DefiniteDivergent
		report.Value = map[int]string{1: "oo", -1: "-oo", 0: "undefined"}[a.infinite]
	default:
		v := newDfEnv()
		v.facts = a.facts
		report.Value = v.format(a.value)
		if a.improper {
			report.Convergence = DefiniteConvergent
		}
	}
	return report
}

// trace reports the calculation as steps.
func (a *dfAnswer) trace(tracer Tracer, variable string, report *DefiniteIntegralReport) {
	if _, silent := tracer.(NoOpTracer); silent {
		return
	}
	v := newDfEnv()
	v.facts = a.facts
	var ranges, primitives []string
	for _, p := range a.pieces {
		lo, hi := "-oo", "oo"
		if p.r.lo != nil {
			lo = v.format(p.r.lo)
		}
		if p.r.hi != nil {
			hi = v.format(p.r.hi)
		}
		ranges = append(ranges, "("+lo+", "+hi+")")
		if p.F != nil {
			primitives = append(primitives, v.format(v.substitute(p.F, dfVariableName, dfSymbolForm(variable))))
		}
	}
	if len(ranges) > 0 {
		tracer.AddStep("Pieces", "The integrand and the antiderivative F are continuous inside each piece. The pieces end at the bounds and at the points where one of them may not be.", strings.Join(ranges, ", "))
	}
	switch {
	case a.primitive != "":
		tracer.AddStep("Antiderivative", "F on the whole interval.", a.primitive)
	case len(primitives) == len(ranges) && len(ranges) > 0:
		tracer.AddStep("Antiderivatives", "F on each piece, in order.", strings.Join(primitives, "; "))
	}
	if len(report.Conditions) > 0 {
		tracer.AddStep("Conditions", "What the symbols have to satisfy for the value to hold.", strings.Join(report.Conditions, " and "))
	}
	what := "The sum of F(end-) - F(start+) over the pieces, with a one-sided limit where F is not continuous."
	if a.value == nil {
		what = "F has no finite limit at an end of a piece, so the integral diverges."
	}
	tracer.AddStep("Value", what, report.Value)
}
