package polynomial

import (
	"math/big"
	"time"

	"ferratica/ast"
)

// Limits at infinity, and from one side at a point, by the MrvLimit algorithm of D. Gruntz, On Computing Limits in a Symbolic
// Manipulation System, Diss. ETH No. 11432 (1996), chapter 3 and section 5.2.
//
// Two functions are in the same comparability class when log|f|/log|g| has a finite nonzero limit
// (Lemma 3.6). The limit of u is found from its most rapidly varying subexpressions, the set mrv(u) of
// Algorithm 3.12, which are x or exponentials:
//
//  1. While x is one of them, x is replaced by exp(x): the limit is the same (Lemma 3.23) and so is the
//     order of the classes (Lemma 3.24).
//  2. One of them, w = exp(t) with t -> -oo, contains none of the others (Lemma 3.20). Every other one,
//     exp(s), is A*w^c with c = lim s/t and A = exp(s - c*t) (3.2).
//  3. u is expanded in powers of w, with coefficients in lower classes (Theorem 3.22). The leading
//     exponent decides: the limit is 0, or an infinity with the sign of the leading coefficient, or the
//     limit of that coefficient, which is found the same way.
//
// The thesis assumes an oracle that tells whether a coefficient is 0. There is none here. A coefficient
// counts as nonzero only when its sign was found, by the same algorithm, down to a number whose sign is
// certified (dfEnv.constantSign), and as zero only when a normal form says so (vanishes). Without either
// the limit is declined.
//
// The functions are real and the expansion never leaves the real numbers: a logarithm or a root of a
// function that is negative for large x is declined, and so is one that oscillates.

const (
	// gruntzBudget is the time for one limit.
	gruntzBudget = 5 * time.Second
	// gruntzMaxTerms bounds the terms kept of one series. When the leading term is not among them the
	// limit is declined.
	gruntzMaxTerms = 48
	// gruntzMaxDepth bounds the nesting of limits, and gruntzMaxMoves the steps x -> exp(x) in a row.
	// The recursion ends for exp-log functions (section 3.4); the bounds are for the rest.
	gruntzMaxDepth = 300
	gruntzMaxMoves = 12
)

// gruntzShort ends an expansion that kept too few terms. It is caught by the loop that chose their number.
const gruntzShort = "the expansion needs more terms"

type gruntz struct {
	v       *dfEnv
	x       *dfForm // the variable
	limits  map[string]dsLimit
	signs   map[string]int
	sets    map[string]*gruntzSet
	taylor  map[string][]*dfForm
	running map[string]bool
	depth   int
}

func newGruntz(v *dfEnv) *gruntz {
	return &gruntz{v: v, x: dfSymbolForm(dfVariableName), limits: map[string]dsLimit{}, signs: map[string]int{},
		sets: map[string]*gruntzSet{}, taylor: map[string][]*dfForm{}, running: map[string]bool{}}
}

var limitGruntzStep = limitStepText{"Most rapidly varying subexpression",
	"Expanded the function in powers of its most rapidly varying subexpression, whose leading exponent decides the limit, and went on with the leading coefficient in the same way (Gruntz's algorithm)."}

var limitGruntzPointStep = limitStepText{limitGruntzStep.title,
	"Wrote the variable as the point plus or minus 1/s, which turns the approach from one side into s -> oo. " + limitGruntzStep.description}

// limitByGruntz is the limit of expr at +oo or -oo, under the assumptions in force. It declines with the
// errors of limitByExpansion.
func limitByGruntz(expr ast.Expr, variable string, negInfinity bool) (string, error) {
	return limitByGruntzToward(expr, nil, variable, "", negInfinity)
}

// limitByGruntzAt is the limit of expr at a real point from the side dir, "+" or "-", or from both for "".
//
// The side is the limit for s -> +oo with the variable written as point + 1/s or point - 1/s, which maps
// it one to one onto the large s. The algorithm is asked itself, not the analysis at infinity, which
// writes its variable as 1/t and would come back to the finite point.
//
// It reads real functions only, and the limit command principal complex values: x*log(x) tends to 0 from
// the left at 0, and is declined here. A side that is declined says nothing, so both have to be found
// for a two-sided limit, and it does not exist only when they are proved to differ.
func limitByGruntzAt(expr, point ast.Expr, variable, dir string) (string, error) {
	if dir != "" {
		return limitByGruntzToward(expr, point, variable, dir, false)
	}
	right, err := limitByGruntzToward(expr, point, variable, "+", false)
	if err != nil {
		return "", err
	}
	left, err := limitByGruntzToward(expr, point, variable, "-", false)
	if err != nil {
		return "", err
	}
	if out, ok := combineOneSidedLimits(right, left); ok {
		return out, nil
	}
	return "", errLimitUndetermined
}

// limitByGruntzToward is one limit: at +oo or -oo for a nil point, or else at the point from the side dir.
func limitByGruntzToward(expr, point ast.Expr, variable, dir string, negInfinity bool) (string, error) {
	return limitExpandedBy(factorialsAsGamma(expr, variable), point, variable, dir, negInfinity, func() *dfEnv {
		v := newDfEnv()
		v.until = time.Now().Add(gruntzBudget)
		v.keepAbs = true
		// The variable is as large as need be (limitAlongGruntz writes the one at -oo or at a point with it).
		v.know(dfSymbolForm(dfVariableName), dfPos)
		v.know(v.sub(dfSymbolForm(dfVariableName), dfIntForm(3)), dfPos)
		if anyAssumptionInForce() {
			dfTry(v.knowAssumptions)
		}
		return v
	}, limitAlongGruntz)
}

func limitAlongGruntz(v *dfEnv, expr ast.Expr, at *dfForm, direction int64) dsLimit {
	x := &ast.Symbol{Name: dfVariableName}
	switch {
	case at != nil:
		step := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(direction, 1)), x)
		expr = substituteSymbolAST(expr, dfVariableName, ast.NewAdd(v.toAST(at), step))
	case direction < 0:
		expr = substituteSymbolAST(expr, dfVariableName, ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), x))
	}
	g := newGruntz(v)
	out := g.limit(g.resolve(v.fromAST(expr)))
	if out.value != nil && !v.isRealShape(out.value) {
		v.fail("the limit was not shown to be real")
	}
	return out
}

// ---- limits and signs ----

func (g *gruntz) enter(key string) func() {
	if g.running[key] || g.depth >= gruntzMaxDepth {
		g.v.fail("the comparison of the growth of the subexpressions does not end")
	}
	g.running[key] = true
	g.depth++
	return func() {
		g.depth--
		delete(g.running, key)
	}
}

// limit is the limit of u for x -> +oo.
func (g *gruntz) limit(u *dfForm) dsLimit {
	if !u.hasSymbol(dfVariableName) {
		return dsLimit{value: u}
	}
	if a, ok := u.atom(); ok && a.kind == dfSymbol {
		return dsLimit{sign: 1} // x itself, on which the recursion rests
	}
	key := u.key()
	if out, ok := g.limits[key]; ok {
		return out
	}
	defer g.enter("limit " + key)()
	var out dsLimit
	g.expand(u, func(s *gruntzSeries) bool {
		for _, t := range s.terms {
			switch g.compareExponents(t.e, dfZeroForm) {
			case -1:
				if sign := g.sign(t.c); sign != 0 {
					out = dsLimit{sign: sign}
					return true
				}
			case 0:
				out = g.limit(t.c)
				return true
			case 1:
				out = dsLimit{value: dfZeroForm}
				return true
			}
		}
		out = dsLimit{value: dfZeroForm}
		return s.order == nil || g.compareExponents(s.order, dfZeroForm) > 0 || g.vanishes(u)
	})
	g.limits[key] = out
	return out
}

// sign is the sign of u for all large x. It is 0 only when u is proved to be 0.
func (g *gruntz) sign(u *dfForm) int {
	if u.isZero() {
		return 0
	}
	if !u.hasSymbol(dfVariableName) {
		return g.constantSign(u)
	}
	key := u.key()
	if s, ok := g.signs[key]; ok {
		return s
	}
	defer g.enter("sign " + key)()
	out := 0
	if isProduct(u) {
		out = g.productSign(u.terms[0])
	} else {
		g.expand(u, func(s *gruntzSeries) bool {
			for _, t := range s.terms {
				if out = g.sign(t.c); out != 0 {
					return true
				}
			}
			return s.order == nil || g.vanishes(u)
		})
	}
	g.signs[key] = out
	return out
}

// isProduct reports that the sign of u is that of its factors: u is one term, but no function or symbol.
func isProduct(u *dfForm) bool {
	a, ok := u.atom()
	return len(u.terms) == 1 && len(u.terms[0].f) > 0 && !(ok && (a.kind == dfCall || a.kind == dfSymbol))
}

func (g *gruntz) productSign(t dfTerm) int {
	out := t.c.Sign()
	for _, f := range t.f {
		s := 1
		switch {
		case f.a.kind == dfMinusOne:
			g.v.fail("a complex quantity stands in the expression")
		case f.a.kind == dfSymbol && f.a.name == dfVariableName, f.a.kind == dfPrime, f.a.kind == dfExp:
		default:
			s = g.sign(f.a.base())
			if s < 0 && !f.e.IsInt() {
				g.v.fail("a root of a negative quantity stands in the expression")
			}
			if f.e.IsInt() && f.e.Num().Bit(0) == 0 {
				s *= s
			}
		}
		out *= s
	}
	return out
}

// constantSign is the sign of a quantity without x. That of a parameter is assumed, which the caller
// reports as a condition; a number whose sign stays open ends the calculation.
func (g *gruntz) constantSign(u *dfForm) int {
	if u.isZero() {
		return 0
	}
	if u.isConstant() {
		if isProduct(u) {
			return g.productSign(u.terms[0]) // the product may be too large for the interval arithmetic
		}
		if !g.v.isReal(u) { // arcsin(2)
			g.v.fail("a constant was not shown to be real")
		}
		switch g.v.signSet(u) {
		case dfPos:
			return 1
		case dfNeg:
			return -1
		}
		if g.vanishes(u) {
			return 0
		}
	}
	return g.v.chooseSign(u)
}

// vanishes reports that u is 0 by a normal form: that of numbers (constantProvedZeroByIdentity), or the
// numerator over a common denominator, with cos^2 written as 1 - sin^2 and the derivatives of a tail by
// its differential equation. false claims nothing.
func (g *gruntz) vanishes(u *dfForm) bool {
	v := g.v
	if u.isZero() {
		return true
	}
	if len(u.terms) < 2 {
		return false
	}
	if u.isConstant() {
		return constantProvedZeroByIdentity(v.toAST(u))
	}
	for range 24 {
		var clear dfFactor
		var cosine, tail *dfAtom
		var lower *dfForm
		for _, t := range u.terms {
			for _, f := range t.f {
				switch {
				case f.a.kind == dfBase && f.e.Sign() < 0 && (clear.a == nil || clear.a.key == f.a.key && f.e.Cmp(clear.e) < 0):
					clear = f
				case f.a.kind == dfCall && f.a.name == "cos" && f.e.IsInt() && f.e.Cmp(big.NewRat(2, 1)) >= 0:
					cosine = f.a
				case f.a.kind == dfCall && f.a.name == gruntzTailName && tail == nil && !f.a.args[1].isZero():
					if lower = g.lowerTail(f.a); lower != nil {
						tail = f.a
					}
				}
			}
		}
		switch {
		case clear.a != nil:
			u = v.mul2(u, v.powOfAtom(clear.a, new(big.Rat).Neg(clear.e)))
		case tail != nil:
			u = v.rebuild(u, func(a *dfAtom) *dfForm {
				if a.key == tail.key {
					return lower
				}
				return nil
			})
		case cosine != nil:
			s := v.newSum()
			for _, t := range u.terms {
				p := dfRatForm(t.c)
				for _, f := range t.f {
					q := dfAtomForm(f.a, f.e)
					if f.a.key == cosine.key && f.e.IsInt() && f.e.Cmp(big.NewRat(2, 1)) >= 0 {
						n := f.e.Num().Int64()
						q = v.powInt(v.sub(dfOneForm, v.powInt(v.call("sin", cosine.args), 2)), n/2)
						if n%2 == 1 {
							q = v.mul2(q, dfAtomForm(cosine, dfOneRat))
						}
					}
					p = v.mul2(p, q)
				}
				s.addForm(p, dfOneRat)
			}
			u = s.form()
		default:
			return false
		}
		if u.isZero() {
			return true
		}
	}
	return false
}

// ---- the most rapidly varying subexpressions ----

// gruntzSet is a set of subexpressions of one comparability class: x, if hasX, and exponentials.
type gruntzSet struct {
	hasX bool
	exps []*dfAtom
}

func (s *gruntzSet) empty() bool { return !s.hasX && len(s.exps) == 0 }

func (s *gruntzSet) has(a *dfAtom) bool {
	for _, b := range s.exps {
		if a.key == b.key {
			return true
		}
	}
	return false
}

func (s *gruntzSet) union(r *gruntzSet) *gruntzSet {
	out := &gruntzSet{hasX: s.hasX || r.hasX, exps: s.exps[:len(s.exps):len(s.exps)]}
	for _, a := range r.exps {
		if !s.has(a) {
			out.exps = append(out.exps, a)
		}
	}
	return out
}

// fastest is mrv(u), Algorithm 3.12, p. 40.
func (g *gruntz) fastest(u *dfForm) *gruntzSet {
	if !u.hasSymbol(dfVariableName) {
		return &gruntzSet{}
	}
	key := u.key()
	if s, ok := g.sets[key]; ok {
		return s
	}
	out := &gruntzSet{}
	for _, t := range u.terms {
		for _, f := range t.f {
			out = g.faster(out, g.fastestOfAtom(f.a))
		}
	}
	g.sets[key] = out
	return out
}

func (g *gruntz) fastestOfAtom(a *dfAtom) *gruntzSet {
	if a.kind == dfSymbol {
		return &gruntzSet{hasX: a.name == dfVariableName}
	}
	out := &gruntzSet{}
	for _, u := range a.args {
		out = g.faster(out, g.fastest(u))
	}
	if a.kind == dfExp && !out.empty() && g.limit(a.args[0]).value == nil {
		out = g.faster(out, &gruntzSet{exps: []*dfAtom{a}})
	}
	return out
}

// faster is the set in the higher comparability class, or the union of two of the same class.
func (g *gruntz) faster(r, s *gruntzSet) *gruntzSet {
	switch {
	case r.empty():
		return s
	case s.empty():
		return r
	case r.hasX && s.hasX:
		return r.union(s)
	}
	for _, a := range r.exps {
		if s.has(a) {
			return r.union(s)
		}
	}
	size := func(s *gruntzSet) *dfForm { // the logarithm of a member
		if s.hasX {
			return g.v.log(g.x)
		}
		return s.exps[0].args[0]
	}
	quotient := g.limit(g.v.div(size(r), size(s)))
	switch {
	case quotient.value == nil:
		return r
	case g.constantSign(quotient.value) == 0:
		return s
	}
	return r.union(s)
}

// ---- the expansion ----

// gruntzTerm is c*w^e: e is a constant, and c is in a lower class than w.
type gruntzTerm struct{ c, e *dfForm }

// gruntzSeries is a sum of terms in ascending order of the exponents, up to terms of the exponent
// order or higher. It is exact when order is nil. A coefficient may be 0 without being known to be.
type gruntzSeries struct {
	terms []gruntzTerm
	order *dfForm
}

// gruntzExpansion expands functions in w = exp(t), t -> -oo, one of the set.
type gruntzExpansion struct {
	g    *gruntz
	v    *dfEnv
	set  *gruntzSet
	t    *dfForm
	keep int // the number of terms kept of a series
	memo map[string]*gruntzSeries
}

// expand gives read the expansion of u in its most rapidly varying subexpression, with more and more
// terms until read is content.
func (g *gruntz) expand(u *dfForm, read func(*gruntzSeries) bool) {
	v := g.v
	set := g.fastest(u)
	var t *dfForm
	for moves := 0; set.hasX; moves++ {
		if moves == gruntzMaxMoves {
			v.fail("no exponential of the expression varies most rapidly")
		}
		// The members of the class of x become those of the class of exp(x) (Lemma 3.24). There may be
		// none left, as in log(x) -> x, and then u was in a lower class.
		u = v.substitute(u, dfVariableName, v.exp(g.x))
		if set = g.classOfExp(u); set.empty() {
			set = g.fastest(u)
		} else {
			t = v.neg(g.x)
		}
	}
	if t == nil {
		t = g.slowestExponent(set)
	}
	depth := g.depth
	for keep := 2; keep <= gruntzMaxTerms; keep *= 2 {
		done := false
		why, ok := dfTry(func() {
			e := &gruntzExpansion{g: g, v: v, set: set, t: t, keep: keep, memo: map[string]*gruntzSeries{}}
			done = read(e.series(u))
		})
		switch {
		case done:
			return
		case !ok && why != gruntzShort:
			v.fail(why)
		}
		g.depth = depth
	}
	v.fail("the leading term of an expansion was not found")
}

// slowestExponent is t for the element w = exp(t) or 1/w = exp(-t) of the set that contains none of the
// others, with t -> -oo (Lemma 3.20).
func (g *gruntz) slowestExponent(set *gruntzSet) *dfForm {
	var omega *dfAtom
	for _, a := range set.exps {
		if !g.touches(a.args[0], set) && (omega == nil || len(a.key) < len(omega.key)) {
			omega = a
		}
	}
	if omega == nil {
		g.v.fail("no subexpression varies most rapidly")
	}
	t := omega.args[0]
	if g.limit(t).sign > 0 {
		t = g.v.neg(t)
	}
	return t
}

// classOfExp are the exponentials in u that vary as fast as exp(x), the class of which none in u exceeds.
func (g *gruntz) classOfExp(u *dfForm) *gruntzSet {
	out := &gruntzSet{}
	var walk func(u *dfForm)
	walk = func(u *dfForm) {
		if !u.hasSymbol(dfVariableName) {
			return
		}
		for _, t := range u.terms {
			for _, f := range t.f {
				for _, w := range f.a.args {
					walk(w)
				}
				if f.a.kind != dfExp || !f.a.hasSymbol(dfVariableName) || out.has(f.a) {
					continue
				}
				rate := g.limit(g.v.div(f.a.args[0], g.x))
				if rate.value == nil {
					g.v.fail("an exponential grows faster than its class allows")
				}
				if g.constantSign(rate.value) != 0 {
					out.exps = append(out.exps, f.a)
				}
			}
		}
	}
	walk(u)
	return out
}

// touches reports whether an element of the set stands in u.
func (g *gruntz) touches(u *dfForm, set *gruntzSet) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if g.atomTouches(f.a, set) {
				return true
			}
		}
	}
	return false
}

func (g *gruntz) atomTouches(a *dfAtom, set *gruntzSet) bool {
	if a.kind == dfExp && set.has(a) {
		return true
	}
	for _, u := range a.args {
		if g.touches(u, set) {
			return true
		}
	}
	return false
}

func (g *gruntz) compareExponents(a, b *dfForm) int {
	if p, ok := a.rat(); ok {
		if q, ok := b.rat(); ok {
			return p.Cmp(q)
		}
	}
	return g.constantSign(g.v.sub(a, b))
}

func (e *gruntzExpansion) short() { e.v.fail(gruntzShort) }

func (e *gruntzExpansion) constant(c *dfForm) *gruntzSeries {
	if c.isZero() {
		return &gruntzSeries{}
	}
	return &gruntzSeries{terms: []gruntzTerm{{c, dfZeroForm}}}
}

// smaller is the smaller of two orders, nil being infinite.
func (e *gruntzExpansion) smaller(a, b *dfForm) *dfForm {
	if a == nil || b != nil && e.g.compareExponents(b, a) < 0 {
		return b
	}
	return a
}

// cut drops the terms from the exponent order on, and all but the first terms of a long series.
func (e *gruntzExpansion) cut(s *gruntzSeries, order *dfForm) *gruntzSeries {
	out := &gruntzSeries{terms: s.terms, order: e.smaller(s.order, order)}
	if out.order != nil {
		for i, t := range out.terms {
			if e.g.compareExponents(t.e, out.order) >= 0 {
				out.terms = out.terms[:i]
				break
			}
		}
	}
	if len(out.terms) > e.keep {
		out.order = out.terms[e.keep].e
		out.terms = out.terms[:e.keep]
	}
	return out
}

func (e *gruntzExpansion) add(list ...*gruntzSeries) *gruntzSeries {
	out := &gruntzSeries{}
	for _, s := range list {
		out.order = e.smaller(out.order, s.order)
	next:
		for _, t := range s.terms {
			at := len(out.terms)
			for i, r := range out.terms {
				switch e.g.compareExponents(t.e, r.e) {
				case 0:
					terms := append([]gruntzTerm(nil), out.terms...)
					if c := e.v.add(r.c, t.c); c.isZero() {
						terms = append(terms[:i], terms[i+1:]...)
					} else {
						terms[i].c = c
					}
					out.terms = terms
					continue next
				case -1:
					at = i
				}
				if at == i {
					break
				}
			}
			terms := append([]gruntzTerm(nil), out.terms[:at]...)
			out.terms = append(append(terms, t), out.terms[at:]...)
		}
	}
	return e.cut(out, nil)
}

// times is c*w^p*s.
func (e *gruntzExpansion) times(s *gruntzSeries, c, p *dfForm) *gruntzSeries {
	if c.isZero() {
		return &gruntzSeries{}
	}
	out := &gruntzSeries{}
	for _, t := range s.terms {
		if d := e.v.mul2(c, t.c); !d.isZero() {
			out.terms = append(out.terms, gruntzTerm{d, e.v.add(t.e, p)})
		}
	}
	if s.order != nil {
		out.order = e.v.add(s.order, p)
	}
	return out
}

func (e *gruntzExpansion) mul(a, b *gruntzSeries) *gruntzSeries {
	first := func(s *gruntzSeries) *dfForm { // a lower bound of the exponents, nil for the series 0
		if len(s.terms) > 0 {
			return s.terms[0].e
		}
		return s.order
	}
	la, lb := first(a), first(b)
	if la == nil || lb == nil {
		return &gruntzSeries{}
	}
	var order *dfForm
	if a.order != nil {
		order = e.v.add(a.order, lb)
	}
	if b.order != nil {
		order = e.smaller(order, e.v.add(b.order, la))
	}
	parts := make([]*gruntzSeries, 0, len(a.terms)+1)
	parts = append(parts, &gruntzSeries{order: order})
	for _, t := range a.terms {
		parts = append(parts, e.times(&gruntzSeries{terms: b.terms}, t.c, t.e))
	}
	return e.add(parts...)
}

// lead drops the leading coefficients that are 0 and gives the sign of the first that is not.
func (e *gruntzExpansion) lead(s *gruntzSeries) (*gruntzSeries, int) {
	for i, t := range s.terms {
		if sign := e.g.sign(t.c); sign != 0 {
			return &gruntzSeries{terms: s.terms[i:], order: s.order}, sign
		}
	}
	if s.order == nil {
		e.v.fail("a quantity that has to be nonzero is 0")
	}
	e.short()
	return nil, 0
}

// split writes s as c + r with r -> 0: a quantity with a finite limit, or one of a lower class.
func (e *gruntzExpansion) split(s *gruntzSeries) (c *dfForm, r *gruntzSeries) {
	c, r = dfZeroForm, &gruntzSeries{order: s.order}
	if s.order != nil && e.g.compareExponents(s.order, dfZeroForm) <= 0 {
		e.short()
	}
	for i, t := range s.terms {
		switch e.g.compareExponents(t.e, dfZeroForm) {
		case -1:
			if e.g.sign(t.c) != 0 {
				e.v.fail("the argument of a function grows faster than its class allows")
			}
		case 0:
			c = t.c
		case 1:
			r.terms = s.terms[i:]
			return c, r
		}
	}
	return c, r
}

// compose is the sum of coefficient(k)*r^k for a series r -> 0.
func (e *gruntzExpansion) compose(r *gruntzSeries, coefficient func(k int64) *dfForm) *gruntzSeries {
	parts := []*gruntzSeries{e.constant(coefficient(0))}
	if len(r.terms) == 0 && r.order == nil {
		return parts[0]
	}
	step := r.order
	if len(r.terms) > 0 {
		step = r.terms[0].e
	}
	if e.g.compareExponents(step, dfZeroForm) <= 0 {
		e.v.fail("a series is composed with one that does not tend to 0")
	}
	power := r
	for k := int64(1); ; k++ {
		c := coefficient(k)
		if c.isZero() { // the power keeps its error term
			parts = append(parts, &gruntzSeries{order: power.order})
		} else {
			parts = append(parts, e.times(power, c, dfZeroForm))
		}
		if len(power.terms) == 0 {
			break
		}
		if k == int64(e.keep) {
			parts = append(parts, &gruntzSeries{order: e.v.scale(step, big.NewRat(k+1, 1))})
			break
		}
		power = e.mul(power, r)
	}
	return e.add(parts...)
}

// relative writes s = c*w^p*(1 + r) with a coefficient c of known sign.
func (e *gruntzExpansion) relative(s *gruntzSeries) (c, p *dfForm, r *gruntzSeries, sign int) {
	s, sign = e.lead(s)
	c, p = s.terms[0].c, s.terms[0].e
	r = e.times(&gruntzSeries{terms: s.terms[1:], order: s.order}, e.v.inv(c), e.v.neg(p))
	return c, p, r, sign
}

// power is s^r for a constant r, the binomial series.
func (e *gruntzExpansion) power(s *gruntzSeries, r *dfForm) *gruntzSeries {
	v := e.v
	q, rational := r.rat()
	if rational && q.IsInt() && q.Sign() > 0 && q.Num().Cmp(big.NewInt(8)) <= 0 {
		out := s
		for n := q.Num().Int64(); n > 1; n-- {
			out = e.mul(out, s)
		}
		return out
	}
	c, p, rest, sign := e.relative(s)
	if sign < 0 && !(rational && q.IsInt()) {
		v.fail("a root of a negative quantity stands in the expression")
	}
	binomial, last := dfOneForm, int64(0)
	out := e.compose(rest, func(k int64) *dfForm {
		for ; last < k; last++ {
			binomial = v.scale(v.mul2(binomial, v.sub(r, dfIntForm(last))), big.NewRat(1, last+1))
		}
		return binomial
	})
	return e.times(out, v.power(c, r), v.mul2(p, r))
}

func (e *gruntzExpansion) log(s *gruntzSeries) *gruntzSeries {
	c, p, rest, sign := e.relative(s)
	if sign < 0 {
		e.v.fail("the logarithm of a negative quantity stands in the expression")
	}
	return e.add(e.constant(e.v.add(e.v.log(c), e.v.mul2(p, e.t))), e.compose(rest, logarithmTerm))
}

// logarithmTerm is the coefficient of r^k in log(1 + r).
func logarithmTerm(k int64) *dfForm {
	if k == 0 {
		return dfZeroForm
	}
	return dfRatForm(big.NewRat(2*(k%2)-1, k))
}

// exp is exp(s) when s is bounded or of a lower class.
func (e *gruntzExpansion) exp(s *gruntzSeries) *gruntzSeries {
	c, rest := e.split(s)
	inverse, last := big.NewRat(1, 1), int64(0)
	return e.times(e.compose(rest, func(k int64) *dfForm {
		for ; last < k; last++ {
			inverse = new(big.Rat).Quo(inverse, big.NewRat(last+1, 1))
		}
		return dfRatForm(inverse)
	}), e.v.exp(c), dfZeroForm)
}

func (e *gruntzExpansion) series(u *dfForm) *gruntzSeries {
	if !e.g.touches(u, e.set) {
		return e.constant(u)
	}
	key := u.key()
	if s, ok := e.memo[key]; ok {
		return s
	}
	parts := make([]*gruntzSeries, 0, len(u.terms))
	for _, t := range u.terms {
		c := dfTerm{c: t.c} // the factors that do not depend on w
		var product *gruntzSeries
		for _, f := range t.f {
			if !e.g.atomTouches(f.a, e.set) {
				c.f = append(c.f, f)
				continue
			}
			s := e.atom(f)
			if product == nil {
				product = s
			} else {
				product = e.mul(product, s)
			}
		}
		if product == nil {
			parts = append(parts, e.constant(dfTermForm(c)))
		} else {
			parts = append(parts, e.times(product, dfTermForm(c), dfZeroForm))
		}
	}
	out := e.add(parts...)
	e.memo[key] = out
	return out
}

func (e *gruntzExpansion) atom(f dfFactor) *gruntzSeries {
	v := e.v
	var s *gruntzSeries
	switch f.a.kind {
	case dfExp:
		arg := f.a.args[0]
		if !e.set.has(f.a) {
			s = e.exp(e.series(arg))
			break
		}
		// exp(arg) = exp(arg - c*t)*w^c, c = lim arg/t (3.2).
		quotient := e.g.limit(v.div(arg, e.t))
		if quotient.value == nil {
			v.fail("two exponentials of one class have no finite quotient of logarithms")
		}
		c := quotient.value
		s = e.times(e.exp(e.series(v.sub(arg, v.mul2(c, e.t)))), dfOneForm, c)
	case dfBase:
		s = e.series(f.a.args[0])
	case dfCall:
		s = e.call(f.a)
	default:
		v.fail("the expansion met a variable")
	}
	if f.e.Cmp(dfOneRat) == 0 {
		return s
	}
	return e.power(s, dfRatForm(f.e))
}

// call expands a function of w. Except for the logarithm, resolve has left only functions that are
// regular at the limit of their argument, and the functions of limit_gruntz_functions.go.
func (e *gruntzExpansion) call(a *dfAtom) *gruntzSeries {
	v := e.v
	switch a.name {
	case "log":
		return e.log(e.series(a.args[0]))
	case gruntzTailName:
		return e.tail(a)
	case gruntzLambertName:
		return e.lambert(a)
	}
	place := len(a.args) - 1
	for _, u := range a.args[:place] {
		if u.hasSymbol(dfVariableName) {
			v.fail("a parameter of " + a.name + " depends on the variable")
		}
	}
	at := e.g.limit(a.args[place])
	if at.value == nil || !e.g.regularAt(a, at.value) {
		v.fail(a.name + " stands at a singular point of its own")
	}
	c, rest := e.split(e.series(a.args[place]))
	inverse := big.NewRat(1, 1)
	last := int64(0)
	return e.compose(rest, func(k int64) *dfForm {
		for ; last < k; last++ {
			inverse = new(big.Rat).Quo(inverse, big.NewRat(last+1, 1))
		}
		return v.scale(v.substitute(e.g.derivative(a, int(k)), dfLocalName, c), inverse)
	})
}

// derivative is the k-th derivative of the function a in its last argument, which is written dfLocalName.
func (g *gruntz) derivative(a *dfAtom, k int) *dfForm {
	args := append([]*dfForm(nil), a.args...)
	args[len(args)-1] = dfSymbolForm(dfLocalName)
	f := g.v.call(a.name, args)
	key := f.key()
	list := g.taylor[key]
	if list == nil {
		list = []*dfForm{f}
	}
	for len(list) <= k {
		list = append(list, g.v.derivative(list[len(list)-1], dfLocalName))
	}
	g.taylor[key] = list
	return list[k]
}
