package polynomial

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// Where an expression can fail to be continuous on an interval.
//
// criticalFunctions walks an expression and lists the real functions g whose zeros are the only
// points of the real line where the expression can be undefined, jump, or leave its branch. It
// knows, for a real argument u:
//
//   - a quotient and a negative power of u: u = 0;
//   - a power of u with a fractional exponent: u = 0 (continuous there when the exponent is positive);
//   - log(u): u = 0;
//   - tan and sec: cos(u) = 0; cot and csc: sin(u) = 0; coth and csch: u = 0;
//   - arcsin and arccos: u = 1 or -1, continuous; arctanh and arccosh: u = 1 or -1;
//   - abs(u): u = 0, continuous; sign(u): u = 0; floor(u): u an integer;
//   - Ei, Ci, Chi and GammaInc(s, u): u = 0; li(u): u = 0 or 1; polylog(n, u): u = 1;
//   - Gamma(u): u > 0 is required;
//   - exp, sin, cos, sinh, cosh, tanh, sech, arctan, arcsinh, erf, erfc, erfi, FresnelS, FresnelC, Si,
//     Shi, Ti_2 and Hypergeometric1F1(a, b, u): none, and elliptic_e(u, m), elliptic_f(u, m): none for a
//     m < 1, and 1 - m*sin(u)^2 = 0, continuous, for a constant m > 1;
//   - arccot, arccoth, arcsec and arccsc as the inverse functions of 1/u (dfEnv.call).
//
// Everything else, and a call of these with a complex argument it cannot split into real and
// imaginary parts, is declined. For a complex argument the branch cuts are real half-lines of the
// argument (imaginary ones for arctan and arcsinh), so the zeros of its imaginary (real) part are
// listed. The list may hold points where the expression is continuous; it never misses one where it
// is not.

type dfCritical struct {
	g *dfForm
	// singular: the expression may be unbounded, undefined or jump at a zero of g. Otherwise it is
	// continuous there and only its derivative is not.
	singular bool
	// radicand: the expression is real only where g >= 0.
	radicand bool
}

type dfCriticalList struct {
	v    *dfEnv
	list []dfCritical
	seen map[string]int
	done map[string]bool
	// blocked is the reason why some argument could not be analysed. It may go away when the
	// interval is cut at the zeros already listed and the signs on each piece are known.
	blocked string
}

func (v *dfEnv) newCriticalList() *dfCriticalList {
	return &dfCriticalList{v: v, seen: map[string]int{}, done: map[string]bool{}}
}

// criticalFunctions lists the critical functions of the expressions. A factor without the variable
// must have a value: what it divides by is not zero, by assumption if need be. blocked is not empty
// when an argument could not be analysed under the present facts; the list is then incomplete.
func (v *dfEnv) criticalFunctions(us ...*dfForm) (list []dfCritical, blocked string) {
	c := v.newCriticalList()
	for _, u := range us {
		if u != nil {
			c.visit(u)
		}
	}
	return c.list, c.blocked
}

func (c *dfCriticalList) block(why string) {
	if c.blocked == "" {
		c.blocked = why
	}
}

func (c *dfCriticalList) add(g *dfForm, singular, radicand bool) {
	if !g.hasSymbol(dfVariableName) {
		return
	}
	s, _ := c.v.primitive(g)
	k := s.key()
	if i, ok := c.seen[k]; ok {
		c.list[i].singular = c.list[i].singular || singular
		c.list[i].radicand = c.list[i].radicand || radicand
		return
	}
	c.seen[k] = len(c.list)
	c.list = append(c.list, dfCritical{g, singular, radicand})
}

const dfNotSplit = "a complex argument in the antiderivative could not be split into real and imaginary parts"

// addCut lists the points where a quantity can meet a branch cut or point on the real axis: its own
// zeros when it is real, those of its imaginary part otherwise.
func (c *dfCriticalList) addCut(u *dfForm, singular bool) {
	if c.realShape(u) {
		c.add(u, singular, true)
		return
	}
	re, im, ok := c.v.parts(u)
	switch {
	case !ok:
		c.block(dfNotSplit)
	case im.isZero():
		c.add(re, singular, false)
	default:
		c.add(im, true, false)
	}
}

func (c *dfCriticalList) visit(u *dfForm) {
	if c.done[u.key()] {
		return
	}
	c.done[u.key()] = true
	for _, t := range u.terms {
		for _, f := range t.f {
			for _, a := range f.a.args {
				c.visit(a)
			}
			if f.a.hasSymbol(dfVariableName) {
				c.visitFactor(f)
			} else {
				c.define(f)
			}
		}
	}
}

// define makes sure that a factor without the variable has a value.
func (c *dfCriticalList) define(f dfFactor) {
	v := c.v
	switch f.a.kind {
	case dfMinusOne, dfPrime, dfExp:
		return
	}
	if dfAtomForm(f.a, dfOneRat).isConstant() {
		return
	}
	if f.e.Sign() < 0 {
		v.requireNonzeroValue(f.a.base())
	}
	if f.a.kind != dfCall {
		return
	}
	u := f.a.args[len(f.a.args)-1]
	switch f.a.name {
	case "log", "coth", "csch", "Ei", "Ci", "Chi", "GammaInc":
		v.requireNonzeroValue(u)
	case "tan", "sec":
		v.requireNonzeroValue(v.trig("cos", u))
	case "cot", "csc":
		v.requireNonzeroValue(v.trig("sin", u))
	case "Gamma":
		if v.isRealShape(u) {
			v.requirePositive(u)
		}
	case "arctanh", "arccosh":
		v.requireNonzeroValue(v.sub(dfOneForm, v.powInt(u, 2)))
	case "li":
		v.requirePositive(u)
		v.requireNonzero(v.sub(u, dfOneForm))
	}
}

// requireNonzeroValue is requireNonzero for a quantity that may be complex.
func (v *dfEnv) requireNonzeroValue(c *dfForm) {
	if v.isReal(c) || v.isRealShape(c) {
		v.requireNonzero(c)
		return
	}
	re, im, ok := v.parts(c)
	if !ok {
		if len(c.terms) == 1 {
			return // a product of nonzero factors
		}
		v.fail("a complex constant could not be tested for zero")
	}
	if !im.isZero() && v.signSet(im)&dfNil == 0 || !re.isZero() && v.signSet(re)&dfNil == 0 {
		return
	}
	if im.isZero() {
		v.requireNonzero(re)
		return
	}
	v.requireNonzero(im)
}

func (c *dfCriticalList) visitFactor(f dfFactor) {
	v := c.v
	if f.a.kind != dfExp && (f.e.Sign() < 0 || !f.e.IsInt()) {
		base := f.a.base()
		switch {
		case !f.e.IsInt():
			c.addCut(base, f.e.Sign() < 0)
		case c.realShape(base):
			c.add(base, true, false)
		default:
			// Zero only where both parts are.
			re, im, ok := v.parts(base)
			switch {
			case !ok:
				c.block("a complex denominator in the antiderivative could not be split into real and imaginary parts")
			case re.isZero() || im.isZero():
				c.add(v.add(re, im), true, false)
			case v.signSet(re)&dfNil != 0 && v.signSet(im)&dfNil != 0:
				c.add(im, true, false)
			}
		}
	}
	if f.a.kind == dfCall {
		c.visitCall(f.a)
	}
}

func (c *dfCriticalList) visitCall(a *dfAtom) {
	v := c.v
	one := dfOneForm
	u := a.args[len(a.args)-1]
	realArgument := func() {
		if !c.realShape(u) {
			c.block(a.name + " of a complex argument is not analysed")
		}
	}
	onUnit := func(singular bool) {
		if c.realShape(u) {
			c.add(v.sub(one, u), singular, true)
			c.add(v.add(one, u), singular, true)
			return
		}
		c.addCut(u, true)
	}
	switch a.name {
	case "exp", "sin", "cos", "sinh", "cosh", "erf", "erfi", "FresnelS", "FresnelC", "Si", "Shi":
	case "tanh", "sech", "Ti_2":
		realArgument()
	case "Hypergeometric1F1":
		if a.args[0].hasSymbol(dfVariableName) || a.args[1].hasSymbol(dfVariableName) {
			v.fail("a parameter of " + a.name + " depends on the variable")
		}
	case "arctan", "arcsinh":
		if c.realShape(u) {
			return
		}
		re, im, ok := v.parts(u)
		switch {
		case !ok:
			c.block(dfNotSplit)
		case re.isZero():
			c.add(v.sub(one, im), true, false)
			c.add(v.add(one, im), true, false)
		default:
			c.add(re, true, false)
		}
	case "log":
		c.addCut(u, true)
	case "tan", "sec":
		realArgument()
		c.add(v.trig("cos", u), true, false)
	case "cot", "csc":
		realArgument()
		c.add(v.trig("sin", u), true, false)
	case "coth", "csch":
		realArgument()
		c.add(u, true, false)
	case "arcsin", "arccos":
		onUnit(false)
	case "arctanh":
		onUnit(true)
	case "arccosh":
		if c.realShape(u) {
			c.add(v.sub(u, one), true, true)
			c.add(v.add(u, one), true, false)
			return
		}
		c.addCut(u, true)
	case "abs":
		realArgument()
		c.add(u, false, false)
	case "sign":
		realArgument()
		c.add(u, true, false)
	case "floor":
		realArgument()
		c.add(v.trig("sin", v.mul2(dfPiForm, u)), true, false)
	case "Ei", "Ci", "Chi":
		c.addCut(u, true)
	case "li":
		realArgument()
		c.add(u, true, true)
		c.add(v.sub(u, one), true, false)
	case "GammaInc":
		if a.args[0].hasSymbol(dfVariableName) {
			v.fail("the order of an incomplete gamma function depends on the variable")
		}
		c.addCut(u, true)
	case "besselj", "bessely", "besseli", "besselk":
		if a.args[0].hasSymbol(dfVariableName) {
			v.fail("the order of a Bessel function depends on the variable")
		}
		if !dfBesselEntire(a.name, a.args[0]) {
			c.addCut(u, true)
		}
	case "polylog":
		if a.args[0].hasSymbol(dfVariableName) {
			v.fail("the order of a polylogarithm depends on the variable")
		}
		c.addCut(v.sub(one, u), false)
	case dfEllipticE, dfEllipticF:
		if a.args[1].hasSymbol(dfVariableName) || !c.realShape(a.args[0]) {
			v.fail(a.name + " with a modulus that depends on the variable is not analysed")
		}
		if !v.isReal(a.args[1]) {
			v.fail(a.name + " with a complex modulus is not analysed")
		}
		if gap := v.sub(one, a.args[1]); gap.isConstant() && v.sign(gap) < 0 {
			// Real where m*sin(phi)^2 <= 1, and continuous there: the integrand of the first kind has an
			// inverse square root at the end.
			c.add(v.sub(one, v.mul2(a.args[1], v.powInt(v.sineOfAmplitude(a.args[0]), 2))), false, true)
			return
		}
		v.requirePositive(v.sub(one, a.args[1]))
	default:
		v.fail("the continuity of " + a.name + " is not known")
	}
}

// realShape reports whether u is real wherever its radicands that hold the variable are not
// negative and its logarithms of the variable have positive arguments: it holds no imaginary unit.
// Where such a radicand is negative its own zeros are listed, and on each side of them the form is
// built again with the sign known. The sign of a radicand without the variable is chosen here when
// it is open; the caller then builds the form again.
func (c *dfCriticalList) realShape(u *dfForm) bool {
	if !c.v.isRealShape(u) {
		return false
	}
	c.settleParameters(u)
	return true
}

func (c *dfCriticalList) settleParameters(u *dfForm) {
	v := c.v
	for _, t := range u.terms {
		for _, f := range t.f {
			for _, a := range f.a.args {
				c.settleParameters(a)
			}
			if f.a.kind == dfExp || f.a.kind == dfPrime || f.a.hasSymbol(dfVariableName) {
				continue
			}
			w := f.a.base()
			if w.isConstant() {
				continue
			}
			if !f.e.IsInt() && v.signSet(w)&dfNeg != 0 {
				v.chooseSign(w)
			}
			if f.a.kind == dfCall && f.a.name == "log" && v.signSet(f.a.args[0])&dfNeg != 0 {
				v.chooseSign(f.a.args[0])
			}
		}
	}
}

// dfEntireFunctions are analytic at every complex argument.
var dfEntireFunctions = map[string]bool{
	"exp": true, "sin": true, "cos": true, "sinh": true, "cosh": true, "erf": true, "erfi": true,
	"FresnelS": true, "FresnelC": true, "Si": true, "Shi": true, "Hypergeometric1F1": true,
}

// regularAt reports whether the function is analytic at the point `at` of its argument.
func (v *dfEnv) regularAt(a *dfAtom, at *dfForm) bool {
	if dfEntireFunctions[a.name] || dfBesselKind(a.name) != 0 && dfBesselEntire(a.name, a.args[0]) {
		return true
	}
	if !v.isReal(at) {
		re, _, ok := v.parts(at)
		if a.name == "arctan" && ok && !re.isZero() && v.signSet(re)&dfNil == 0 {
			return true // the cuts of arctan lie on the imaginary axis
		}
		v.fail("the regularity of " + a.name + " at a complex argument could not be decided")
	}
	args := append([]*dfForm(nil), a.args...)
	place := len(args) - 1
	if dfIsEllipticFE(a.name) {
		place = 0
	}
	args[place] = dfSymbolForm(dfVariableName)
	c := v.newCriticalList()
	c.visitCall(&dfAtom{kind: dfCall, name: a.name, args: args})
	if c.blocked != "" {
		v.fail(c.blocked)
	}
	for _, g := range c.list {
		w := v.substitute(g.g, dfVariableName, at)
		if w.isZero() {
			return false
		}
		v.requireNonzero(w)
	}
	return true
}

// dfRange is an open interval with constant ends; a nil end is infinite.
type dfRange struct{ lo, hi *dfForm }

// contains reports whether the constant z lies strictly inside; an end is outside.
func (v *dfEnv) contains(r dfRange, z *dfForm) bool {
	for _, side := range []struct {
		end  *dfForm
		sign int
	}{{r.lo, 1}, {r.hi, -1}} {
		if side.end == nil {
			continue
		}
		gap := v.sub(z, side.end)
		if gap.isZero() {
			return false
		}
		s := v.sign(gap)
		if s == 0 {
			v.fail("two points of the interval could not be ordered")
		}
		if s != side.sign {
			return false
		}
	}
	return true
}

const dfMaxPoints = 200

// zerosOn returns the zeros of g strictly inside the range, sorted. g is a real function of the
// integration variable without parameters. It aborts when it cannot find all of them in closed form.
func (v *dfEnv) zerosOn(g *dfForm, r dfRange) []*dfForm {
	w := &dfEnv{facts: &dfFacts{}, signs: v.signs, work: v.work}
	defer func() { v.work = w.work }()
	x := dfSymbolForm(dfVariableName)
	if r.lo != nil {
		w.know(w.sub(x, r.lo), dfPos)
	}
	if r.hi != nil {
		w.know(w.sub(r.hi, x), dfPos)
	}
	return w.sortedInside(r, w.zeros(g, r))
}

func (v *dfEnv) sortedInside(r dfRange, zs []*dfForm) []*dfForm {
	var out []*dfForm
	seen := map[string]bool{}
	for _, z := range zs {
		if !seen[z.key()] && v.contains(r, z) {
			seen[z.key()] = true
			out = append(out, z)
		}
	}
	if len(out) > dfMaxPoints {
		v.fail("the interval holds too many singular points")
	}
	return v.sortConstants(out)
}

// sortConstants sorts constants and drops equal ones.
func (v *dfEnv) sortConstants(zs []*dfForm) []*dfForm {
	sort.SliceStable(zs, func(i, j int) bool {
		gap := v.sub(zs[j], zs[i])
		if gap.isZero() {
			return false
		}
		s := v.sign(gap)
		if s == 0 && gap.isConstant() {
			v.fail("two points of the interval could not be ordered")
		}
		if s == 0 {
			s = v.chooseSign(gap)
		}
		return s > 0
	})
	var out []*dfForm
	for _, z := range zs {
		if len(out) > 0 && v.sub(z, out[len(out)-1]).isZero() {
			continue
		}
		out = append(out, z)
	}
	return out
}

func (v *dfEnv) cannotLocate(g *dfForm) {
	v.fail("the zeros of " + v.displayVariable(g) + " on the interval could not be located, so the continuity of the integrand there is not decided")
}

// displayVariable prints a form with the integration variable's own name.
func (v *dfEnv) displayVariable(g *dfForm) string {
	name := v.facts.variable
	if name == "" {
		name = "x"
	}
	return v.format(v.substitute(g, dfVariableName, dfSymbolForm(name)))
}

func (v *dfEnv) zeros(g *dfForm, r dfRange) []*dfForm {
	v.tick(20)
	if g.isZero() {
		v.fail("a quantity the integrand divides by vanishes on the whole interval")
	}
	if !g.hasSymbol(dfVariableName) {
		return nil
	}
	m, s := v.splitContent(g, func(dfFactor) bool { return true })
	var out []*dfForm
	factors := m.f
	if len(s.terms) == 1 {
		factors = append(append([]dfFactor(nil), factors...), s.terms[0].f...)
	} else {
		out = v.sumZeros(s, r)
	}
	for _, f := range factors {
		if f.e.Sign() > 0 && f.a.hasSymbol(dfVariableName) {
			out = append(out, v.atomZeros(f.a, r)...)
		}
	}
	return out
}

func (v *dfEnv) atomZeros(a *dfAtom, r dfRange) []*dfForm {
	switch a.kind {
	case dfSymbol:
		return []*dfForm{dfZeroForm}
	case dfExp, dfPrime, dfMinusOne:
		return nil
	case dfBase:
		return v.zeros(a.args[0], r)
	}
	return v.solveCall(a, dfZeroForm, r)
}

// solveCall solves a = c for a function atom and a real constant c.
func (v *dfEnv) solveCall(a *dfAtom, c *dfForm, r dfRange) []*dfForm {
	u := a.args[len(a.args)-1]
	if dfIsEllipticFE(a.name) {
		u = a.args[0]
	}
	at := func(w *dfForm) []*dfForm { return v.zeros(v.sub(u, w), r) }
	apply := func(name string) *dfForm { return v.call(name, []*dfForm{c}) }
	fullTurn, halfTurn := v.scale(dfPiForm, big.NewRat(2, 1)), dfPiForm
	outsideUnit := func() bool {
		s := v.signSet(v.sub(dfOneForm, v.powInt(c, 2)))
		if s&dfNeg != 0 && s != dfNeg {
			v.fail("a trigonometric equation at a singular point could not be decided")
		}
		return s == dfNeg
	}
	switch a.name {
	case "log":
		return at(v.exp(c))
	case "sin":
		if outsideUnit() {
			return nil
		}
		if c.isZero() {
			return v.solveAngle(u, dfZeroForm, halfTurn, r)
		}
		asin := apply("arcsin")
		return append(v.solveAngle(u, asin, fullTurn, r), v.solveAngle(u, v.sub(dfPiForm, asin), fullTurn, r)...)
	case "cos":
		if outsideUnit() {
			return nil
		}
		if c.isZero() {
			return v.solveAngle(u, v.scale(dfPiForm, dfHalfRat), halfTurn, r)
		}
		acos := apply("arccos")
		return append(v.solveAngle(u, acos, fullTurn, r), v.solveAngle(u, v.neg(acos), fullTurn, r)...)
	case "tan":
		return v.solveAngle(u, apply("arctan"), halfTurn, r)
	case "cot":
		if c.isZero() {
			return v.solveAngle(u, v.scale(dfPiForm, dfHalfRat), halfTurn, r)
		}
		return v.solveAngle(u, v.call("arctan", []*dfForm{v.inv(c)}), halfTurn, r)
	case "sec", "csc":
		if c.isZero() {
			return nil
		}
		other := map[string]string{"sec": "cos", "csc": "sin"}[a.name]
		return v.solveCall(&dfAtom{kind: dfCall, name: other, args: a.args}, v.inv(c), r)
	case "sinh":
		return at(apply("arcsinh"))
	case "arctan":
		if s := v.signSet(v.sub(v.scale(dfPiForm, dfHalfRat), v.call("abs", []*dfForm{c}))); s != dfPos {
			if s&dfPos == 0 {
				return nil
			}
			break
		}
		return at(v.trig("tan", c))
	case "arcsinh":
		return at(apply("sinh"))
	case "arctanh":
		return at(apply("tanh"))
	case "tanh":
		if v.signSet(v.sub(dfOneForm, v.powInt(c, 2))) != dfPos {
			break
		}
		return at(apply("arctanh"))
	case "cosh":
		s := v.signSet(v.sub(c, dfOneForm))
		switch {
		case s == dfNeg:
			return nil
		case s&dfNeg == 0:
			acosh := apply("arccosh")
			return append(at(acosh), at(v.neg(acosh))...)
		}
	case "abs":
		if v.sign(c) < 0 {
			return nil
		}
		return append(at(c), at(v.neg(c))...)
	}
	if c.isZero() {
		switch a.name {
		case "arcsin", "erf", "erfi", "Si", "Shi", "Ti_2", "FresnelS", "FresnelC", "sign", dfEllipticE, dfEllipticF:
			return at(dfZeroForm)
		case "arccos", "arccosh":
			return at(dfOneForm)
		case "sech", "csch", "coth", "GammaInc":
			return nil
		}
	}
	return v.noZeroByIntervals(v.sub(dfAtomForm(a, dfOneRat), c), r)
}

// solveAngle solves u = theta + k*period over all integers k.
func (v *dfEnv) solveAngle(u, theta, period *dfForm, r dfRange) []*dfForm {
	if !u.hasSymbol(dfVariableName) {
		return nil
	}
	lo, hi := v.valueRange(u, r)
	if lo == nil || hi == nil {
		v.fail("the interval holds infinitely many zeros of a trigonometric function")
	}
	first, ok1 := v.floorOfConstant(v.div(v.sub(lo, theta), period))
	last, ok2 := v.floorOfConstant(v.div(v.sub(hi, theta), period))
	if !ok1 || !ok2 {
		// An end sits on a zero: one step wider on each side covers it.
		first, ok1 = v.nearInteger(v.div(v.sub(lo, theta), period))
		last, ok2 = v.nearInteger(v.div(v.sub(hi, theta), period))
		if !ok1 || !ok2 {
			v.fail("the zeros of a trigonometric function on the interval could not be counted")
		}
	}
	a, b := new(big.Int).Sub(first, big.NewInt(1)), new(big.Int).Add(last, big.NewInt(1))
	if new(big.Int).Sub(b, a).Cmp(big.NewInt(dfMaxPoints)) > 0 {
		v.fail("the interval holds too many singular points")
	}
	var out []*dfForm
	for k := a; k.Cmp(b) <= 0; k = new(big.Int).Add(k, big.NewInt(1)) {
		value := v.add(theta, v.scale(period, new(big.Rat).SetInt(k)))
		if v.signSet(v.sub(value, lo)) == dfNeg || v.signSet(v.sub(hi, value)) == dfNeg {
			continue
		}
		out = append(out, v.zeros(v.sub(u, value), r)...)
	}
	return out
}

// nearInteger is an integer within 1 of a constant.
func (v *dfEnv) nearInteger(u *dfForm) (*big.Int, bool) {
	iv, ok := v.enclose(u, 128)
	if !ok {
		return nil, false
	}
	q, _ := iv.lo.Rat(nil)
	if q == nil {
		return nil, false
	}
	return new(big.Int).Div(q.Num(), q.Denom()), true
}

// valueRange bounds a continuous u on the range by its values at the ends and at the zeros of its
// derivative. A nil bound is infinite.
func (v *dfEnv) valueRange(u *dfForm, r dfRange) (lo, hi *dfForm) {
	var values []*dfForm
	for _, side := range []struct {
		end *dfForm
		dir int64
	}{{r.lo, -1}, {r.hi, 1}} {
		if side.end == nil {
			out := v.limit(u, dfVariableName, nil, side.dir)
			if out.value == nil {
				return nil, nil
			}
			values = append(values, out.value)
			continue
		}
		out := v.limit(u, dfVariableName, side.end, -side.dir)
		if out.value == nil {
			return nil, nil
		}
		values = append(values, out.value)
	}
	derivative := v.derivative(u, dfVariableName)
	if derivative.hasSymbol(dfVariableName) {
		for _, z := range v.sortedInside(r, v.zeros(derivative, r)) {
			values = append(values, v.substitute(u, dfVariableName, z))
		}
	}
	values = v.sortConstants(values)
	return values[0], values[len(values)-1]
}

// sumZeros finds the zeros of a sum without common factors.
func (v *dfEnv) sumZeros(s *dfForm, r dfRange) []*dfForm {
	if v.isReal(s) && v.signSet(s)&dfNil == 0 {
		return nil
	}
	if coeffs, ok := v.polynomialIn(s, dfVariableName); ok {
		return v.polynomialZeros(coeffs, r)
	}
	if out, ok := v.fractionalZeros(s, r); ok {
		return out
	}
	if t, ok := v.commonExponential(s); ok {
		s = t
	}
	if out, ok := v.trigonometricZeros(s, r); ok {
		return out
	}
	if out, ok := v.kernelZeros(s, r); ok {
		return out
	}
	if out, ok := v.radicalZeros(s, r); ok {
		return out
	}
	return v.noZeroByIntervals(s, r)
}

// polynomialZeros finds the real zeros of a polynomial with constant coefficients.
func (v *dfEnv) polynomialZeros(p []*dfForm, r dfRange) []*dfForm {
	n := len(p) - 1
	for n > 0 && p[n].isZero() {
		n--
	}
	p = p[:n+1]
	if n == 0 {
		return nil
	}
	if p[0].isZero() {
		return append([]*dfForm{dfZeroForm}, v.polynomialZeros(p[1:], r)...)
	}
	rational := make([]*big.Rat, len(p))
	for i, c := range p {
		q, ok := c.rat()
		if !ok {
			return v.surdPolynomialZeros(p, r)
		}
		rational[i] = q
	}
	if n <= 2 {
		return v.surdPolynomialZeros(p, r)
	}
	factors, err := FactorUnivariateQ(polyOverFieldFromDescendingRationalCoeffs(dfDescending(rational), "x"))
	if err != nil || len(factors) == 0 {
		v.fail("a polynomial in the integrand could not be factored")
	}
	var out []*dfForm
	seen := map[string]bool{}
	for _, f := range factors {
		coeffs, ok := v.rationalCoefficients(f)
		if !ok {
			v.fail("a polynomial in the integrand could not be factored")
		}
		key := ""
		for _, c := range coeffs {
			key += c.RatString() + ","
		}
		if len(coeffs) < 2 || seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, v.irreducibleZeros(coeffs, r)...)
	}
	return out
}

func (v *dfEnv) rationalCoefficients(f *PolyOverField) ([]*big.Rat, bool) {
	e, ok := v.readForm(f.String())
	if !ok {
		return nil, false
	}
	coeffs, ok := v.polynomialIn(e, "x")
	if !ok {
		return nil, false
	}
	out := make([]*big.Rat, len(coeffs))
	for i, c := range coeffs {
		q, ok := c.rat()
		if !ok {
			return nil, false
		}
		out[i] = q
	}
	return out, true
}

// irreducibleZeros finds the zeros of a factor over Q: by radicals up to degree 2 and for a
// polynomial of that kind in a power of x, and otherwise their absence by Sturm's theorem, or the real
// ones as algebraic numbers RootOf(P, k).
func (v *dfEnv) irreducibleZeros(p []*big.Rat, r dfRange) []*dfForm {
	forms := make([]*dfForm, len(p))
	step := 0
	for i, c := range p {
		forms[i] = dfRatForm(c)
		if c.Sign() != 0 && i > 0 {
			step = int(new(big.Int).GCD(nil, nil, big.NewInt(int64(step)), big.NewInt(int64(i))).Int64())
		}
	}
	degree := len(p) - 1
	if degree <= 2 || degree/step <= 2 {
		return v.surdPolynomialZeros(forms, r)
	}
	a, okA := v.outerRational(r.lo, false, dfCauchyBound(p))
	b, okB := v.outerRational(r.hi, true, dfCauchyBound(p))
	if okA && okB && a.Cmp(b) < 0 {
		if n, err := dfCountRoots(p, a, b); err == nil && n == 0 {
			return nil
		}
	}
	if zeros, ok := v.rootNumberZeros(p); ok {
		return zeros
	}
	var text *dfForm
	for i, c := range p {
		term := v.scale(v.powInt(dfSymbolForm(dfVariableName), int64(i)), c)
		if text == nil {
			text = term
		} else {
			text = v.add(term, text)
		}
	}
	v.fail("a singular point is a zero of " + v.displayVariable(text) + ", which is not solved in closed form")
	return nil
}

func dfCauchyBound(p []*big.Rat) *big.Rat {
	bound := big.NewRat(1, 1)
	lead := p[len(p)-1]
	for _, c := range p[:len(p)-1] {
		q := new(big.Rat).Abs(new(big.Rat).Quo(c, lead))
		if q.Add(q, dfOneRat).Cmp(bound) > 0 {
			bound = q
		}
	}
	return new(big.Rat).Add(bound, dfOneRat)
}

// surdPolynomialZeros solves a polynomial of degree 1 or 2 in a power of x.
func (v *dfEnv) surdPolynomialZeros(p []*dfForm, r dfRange) []*dfForm {
	step := 0
	for i, c := range p {
		if i > 0 && !c.isZero() {
			step = int(new(big.Int).GCD(nil, nil, big.NewInt(int64(step)), big.NewInt(int64(i))).Int64())
		}
	}
	degree := (len(p) - 1) / step
	var ys []*dfForm
	switch degree {
	case 1:
		ys = []*dfForm{v.neg(v.div(p[0], p[step]))}
	case 2:
		a, b, c := p[2*step], p[step], p[0]
		disc := v.sub(v.powInt(b, 2), v.scale(v.mul2(a, c), big.NewRat(4, 1)))
		switch v.signSet(disc) {
		case dfNeg:
			return nil
		case dfNil:
			ys = []*dfForm{v.neg(v.div(b, v.scale(a, big.NewRat(2, 1))))}
		case dfPos:
			root := v.pow(disc, dfHalfRat)
			half := v.inv(v.scale(a, big.NewRat(2, 1)))
			ys = []*dfForm{v.mul2(v.sub(v.neg(b), root), half), v.mul2(v.add(v.neg(b), root), half)}
		default:
			v.fail("the zeros of a quadratic in the integrand could not be decided")
		}
	default:
		v.fail("a singular point is a zero of a polynomial that is not solved in closed form")
	}
	if step == 1 {
		return ys
	}
	var out []*dfForm
	index := big.NewRat(1, int64(step))
	for _, y := range ys {
		if y.isZero() {
			out = append(out, y)
			continue
		}
		s := v.sign(y)
		switch {
		case s == 0:
			v.fail("the zeros of a polynomial in the integrand could not be decided")
		case s < 0 && step%2 == 0:
		case s < 0:
			out = append(out, v.neg(v.pow(v.neg(y), index)))
		default:
			root := v.pow(y, index)
			out = append(out, root)
			if step%2 == 0 {
				out = append(out, v.neg(root))
			}
		}
	}
	return out
}

// fractionalZeros solves a polynomial in x^(1/n) on a range where x > 0.
func (v *dfEnv) fractionalZeros(s *dfForm, r dfRange) ([]*dfForm, bool) {
	n := big.NewInt(1)
	for _, t := range s.terms {
		for _, f := range t.f {
			if f.a.kind == dfSymbol && f.a.name == dfVariableName {
				g := new(big.Int).GCD(nil, nil, n, f.e.Denom())
				n.Mul(n, new(big.Int).Quo(f.e.Denom(), g))
			} else if f.a.hasSymbol(dfVariableName) {
				return nil, false
			}
		}
	}
	x := dfSymbolForm(dfVariableName)
	if n.Cmp(big.NewInt(1)) == 0 || n.Cmp(big.NewInt(24)) > 0 || v.signSet(x)&dfNeg != 0 {
		return nil, false
	}
	scaled := &dfForm{}
	for _, t := range s.terms {
		w := dfTerm{c: t.c}
		for _, f := range t.f {
			if f.a.kind == dfSymbol && f.a.name == dfVariableName {
				f.e = new(big.Rat).Mul(f.e, new(big.Rat).SetInt(n))
			}
			w.f = append(w.f, f)
		}
		scaled.terms = append(scaled.terms, w)
	}
	coeffs, ok := v.polynomialIn(scaled, dfVariableName)
	if !ok {
		return nil, false
	}
	var out []*dfForm
	for _, y := range v.polynomialZeros(coeffs, dfRange{lo: dfZeroForm}) {
		if y.isZero() || v.sign(y) > 0 {
			out = append(out, v.powInt(y, n.Int64()))
		}
	}
	return out, true
}

// commonExponential writes exponentials exp(a_i*x + b_i) with commensurable rates as powers of one
// exponential, which the kernel solver then treats as its unknown.
func (v *dfEnv) commonExponential(s *dfForm) (*dfForm, bool) {
	var rate *dfForm
	common := new(big.Rat)
	var visit func(t dfTerm) bool
	type use struct {
		ratio *big.Rat
		shift *dfForm
	}
	uses := map[string]use{}
	visit = func(t dfTerm) bool {
		for _, f := range t.f {
			if f.a.kind != dfExp || !f.a.hasSymbol(dfVariableName) {
				if f.a.hasSymbol(dfVariableName) {
					return false
				}
				continue
			}
			c1, c0, ok := v.linearIn(f.a.args[0], dfVariableName)
			if !ok {
				return false
			}
			if rate == nil {
				rate = c1
			}
			ratio, ok := v.div(c1, rate).rat()
			if !ok {
				return false
			}
			uses[f.a.key] = use{ratio, c0}
			common = dfRatGCD(common, ratio)
		}
		return true
	}
	for _, t := range s.terms {
		if !visit(t) {
			return nil, false
		}
	}
	if rate == nil || len(uses) < 2 {
		return nil, false
	}
	unknown := newDfAtom(dfExp, "", nil, v.mul2(v.scale(rate, common), dfSymbolForm(dfVariableName)))
	out := &dfForm{}
	for _, t := range s.terms {
		w := dfTerm{c: t.c}
		shift := dfOneForm
		for _, f := range t.f {
			if u, ok := uses[f.a.key]; ok {
				shift = v.mul2(shift, v.exp(u.shift))
				f = dfFactor{unknown, new(big.Rat).Quo(u.ratio, common)}
			}
			w.f = append(w.f, f)
		}
		// The powers of the unknown exponential are kept apart from the constant one: the kernel
		// solver reads them, and nothing else does.
		for _, c := range shift.terms {
			out.terms = append(out.terms, dfTerm{c: new(big.Rat).Mul(w.c, c.c), f: append(append([]dfFactor(nil), w.f...), c.f...)})
		}
	}
	return out, true
}

func dfRatGCD(a, b *big.Rat) *big.Rat {
	a, b = new(big.Rat).Abs(a), new(big.Rat).Abs(b)
	if a.Sign() == 0 {
		return b
	}
	if b.Sign() == 0 {
		return a
	}
	// gcd(p/q, r/s) = gcd(p*s, r*q)/(q*s).
	num := new(big.Int).GCD(nil, nil, new(big.Int).Mul(a.Num(), b.Denom()), new(big.Int).Mul(b.Num(), a.Denom()))
	return new(big.Rat).SetFrac(num, new(big.Int).Mul(a.Denom(), b.Denom()))
}

// kernelZeros solves a sum that is a polynomial in one atom, whose argument alone holds x.
func (v *dfEnv) kernelZeros(s *dfForm, r dfRange) ([]*dfForm, bool) {
	var kernel *dfAtom
	least := new(big.Rat)
	unit := new(big.Rat)
	for _, t := range s.terms {
		for _, f := range t.f {
			if !f.a.hasSymbol(dfVariableName) {
				continue
			}
			if kernel == nil {
				kernel = f.a
			} else if kernel.key != f.a.key {
				return nil, false
			}
			if f.e.Cmp(least) < 0 {
				least = f.e
			}
			unit = dfRatGCD(unit, f.e)
		}
	}
	if kernel == nil || kernel.kind == dfSymbol {
		return nil, false
	}
	if kernel.kind == dfBase && !unit.IsInt() && v.signSet(kernel.args[0])&dfNeg != 0 {
		return nil, false // the radical is not real on the whole range
	}
	sums := map[int64]*dfSum{}
	degree := int64(0)
	for _, t := range s.terms {
		e := new(big.Rat).Neg(least)
		rest := dfTerm{c: t.c}
		for _, f := range t.f {
			if f.a.key == kernel.key {
				e.Add(e, f.e)
			} else {
				rest.f = append(rest.f, f)
			}
		}
		e.Quo(e, unit)
		if !e.IsInt() || e.Num().Int64() > 64 {
			return nil, false
		}
		k := e.Num().Int64()
		if sums[k] == nil {
			sums[k] = v.newSum()
		}
		sums[k].add(rest, dfOneRat)
		if k > degree {
			degree = k
		}
	}
	coeffs := make([]*dfForm, degree+1)
	for k := range coeffs {
		coeffs[k] = dfZeroForm
		if q := sums[int64(k)]; q != nil {
			coeffs[k] = q.form()
		}
	}
	index := new(big.Rat).Inv(unit)
	var out []*dfForm
	for _, y := range v.polynomialZeros(coeffs, dfRange{}) {
		// kernel^unit = y.
		if unit.Cmp(dfOneRat) != 0 {
			if y.isZero() {
				out = append(out, v.atomZeros(kernel, r)...)
				continue
			}
			switch s := v.sign(y); {
			case s == 0:
				v.fail("the zeros of the integrand could not be decided")
			case s < 0 && !unit.IsInt():
				continue
			case s < 0 && unit.Num().Bit(0) == 0:
				continue
			case s < 0:
				y = v.neg(v.pow(v.neg(y), index))
			default:
				y = v.pow(y, index)
				if unit.IsInt() && unit.Num().Bit(0) == 0 {
					out = append(out, v.solveAtom(kernel, v.neg(y), r)...)
				}
			}
		}
		out = append(out, v.solveAtom(kernel, y, r)...)
	}
	return out, true
}

func (v *dfEnv) solveAtom(a *dfAtom, c *dfForm, r dfRange) []*dfForm {
	switch a.kind {
	case dfExp:
		if c.isZero() || v.signSet(c) == dfNeg {
			return nil
		}
		if v.sign(c) == 0 {
			v.fail("an exponential equation at a singular point could not be decided")
		}
		return v.zeros(v.sub(a.args[0], v.log(c)), r)
	case dfBase:
		return v.zeros(v.sub(a.args[0], c), r)
	}
	return v.solveCall(a, c, r)
}

// radicalZeros solves A + c*sqrt(S) = 0 through A^2 = c^2*S; a zero of that equation counts only
// when the sum itself vanishes there.
func (v *dfEnv) radicalZeros(s *dfForm, r dfRange) ([]*dfForm, bool) {
	at := -1
	for i, t := range s.terms {
		for _, f := range t.f {
			if f.a.kind == dfBase && f.e.Cmp(dfHalfRat) == 0 && f.a.hasSymbol(dfVariableName) {
				if at >= 0 && at != i {
					return nil, false
				}
				at = i
			}
		}
	}
	if at < 0 {
		return nil, false
	}
	radical := dfTermForm(s.terms[at])
	rest := v.sub(s, radical)
	gap := v.sub(v.powInt(radical, 2), v.powInt(rest, 2))
	if gap.isZero() {
		return nil, false
	}
	var out []*dfForm
	for _, z := range v.sortedInside(r, v.zeros(gap, r)) {
		value := v.substitute(s, dfVariableName, z)
		switch {
		case value.isZero():
			out = append(out, z)
		case !v.isReal(value) || v.sign(value) == 0:
			v.cannotLocate(s)
		}
	}
	return out, true
}

// trigonometricZeros solves a polynomial in sines and cosines of commensurable multiples of one
// angle.
func (v *dfEnv) trigonometricZeros(s *dfForm, r dfRange) ([]*dfForm, bool) {
	var first *dfForm
	common := new(big.Rat)
	ratios := map[string]*big.Rat{}
	names := map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}
	for _, t := range s.terms {
		for _, f := range t.f {
			if !f.a.hasSymbol(dfVariableName) {
				continue
			}
			if f.a.kind != dfCall || !names[f.a.name] || !f.e.IsInt() {
				return nil, false
			}
			u := f.a.args[0]
			if first == nil {
				first = u
			}
			q := new(big.Rat).Quo(dfLeadingTerm(u).c, dfLeadingTerm(first).c)
			if !v.sub(u, v.scale(first, q)).isZero() {
				return nil, false
			}
			ratios[u.key()] = q
			common = dfRatGCD(common, q)
		}
	}
	if first == nil {
		return nil, false
	}
	angle := v.scale(first, common)
	sinSymbol, cosSymbol := dfSymbolForm("\x01s"), dfSymbolForm("\x01c")
	multiple := func(k int64) (sin, cos *dfForm) { // (cos + i*sin)^k
		negative := k < 0
		if negative {
			k = -k
		}
		sin, cos = dfZeroForm, dfOneForm
		for ; k > 0; k-- {
			sin, cos = v.add(v.mul2(sin, cosSymbol), v.mul2(cos, sinSymbol)), v.sub(v.mul2(cos, cosSymbol), v.mul2(sin, sinSymbol))
		}
		if negative {
			sin = v.neg(sin)
		}
		return sin, cos
	}
	tooHigh := false
	p := v.rebuild(s, func(a *dfAtom) *dfForm {
		if a.kind != dfCall || !names[a.name] || !a.hasSymbol(dfVariableName) {
			return nil
		}
		k := new(big.Rat).Quo(ratios[a.args[0].key()], common)
		if !k.IsInt() || k.Num().CmpAbs(big.NewInt(12)) > 0 {
			tooHigh = true
			return dfOneForm
		}
		sin, cos := multiple(k.Num().Int64())
		switch a.name {
		case "sin":
			return sin
		case "cos":
			return cos
		case "tan":
			return v.div(sin, cos)
		case "cot":
			return v.div(cos, sin)
		case "sec":
			return v.inv(cos)
		}
		return v.inv(sin)
	})
	if tooHigh {
		return nil, false
	}
	// The poles of tan, cot, sec and csc are listed on their own: clear the denominators.
	for i := 0; i < 8; i++ {
		m, q := v.splitContent(p, func(f dfFactor) bool { return true })
		p = q
		negative := false
		for _, f := range m.f {
			if f.e.Sign() > 0 {
				p = v.mul2(p, dfAtomForm(f.a, f.e))
			} else {
				negative = true
			}
		}
		if !negative {
			break
		}
	}
	// cos^2 = 1 - sin^2 leaves p = p0(sin) + cos*p1(sin); the same with the roles exchanged.
	reduce := func(square *dfForm, name, other string) (*dfForm, *dfForm, bool) {
		coeffs, ok := v.polynomialIn(p, name)
		if !ok {
			return nil, nil, false
		}
		even, odd := dfZeroForm, dfZeroForm
		power := dfOneForm
		for k := 0; k < len(coeffs); k += 2 {
			even = v.add(even, v.mul2(coeffs[k], power))
			if k+1 < len(coeffs) {
				odd = v.add(odd, v.mul2(coeffs[k+1], power))
			}
			power = v.mul2(power, square)
		}
		return even, odd, true
	}
	p0, p1, ok0 := reduce(v.sub(dfOneForm, v.powInt(sinSymbol, 2)), "\x01c", "\x01s")
	q0, q1, ok1 := reduce(v.sub(dfOneForm, v.powInt(cosSymbol, 2)), "\x01s", "\x01c")
	if !ok0 || !ok1 {
		return nil, false
	}
	fullTurn := v.scale(dfPiForm, big.NewRat(2, 1))
	solve := func(q *dfForm, name string) []*dfForm {
		coeffs, ok := v.polynomialIn(q, name)
		if !ok {
			v.cannotLocate(s)
		}
		var out []*dfForm
		function := map[string]string{"\x01s": "sin", "\x01c": "cos"}[name]
		for _, z := range v.polynomialZeros(coeffs, dfRange{}) {
			out = append(out, v.solveCall(&dfAtom{kind: dfCall, name: function, args: []*dfForm{angle}}, z, r)...)
		}
		return out
	}
	switch {
	case p0.isZero() && p1.isZero():
		v.fail("a quantity the integrand divides by vanishes on the whole interval")
	case p1.isZero():
		return solve(p0, "\x01s"), true
	case q1.isZero():
		return solve(q0, "\x01c"), true
	case p0.isZero():
		return append(solve(p1, "\x01s"), solve(cosSymbol, "\x01c")...), true
	case q0.isZero():
		return append(solve(q1, "\x01c"), solve(sinSymbol, "\x01s")...), true
	}
	// a*sin + b*cos = 0.
	if a, zero, ok := v.linearIn(p0, "\x01s"); ok && zero.isZero() && !p1.hasSymbol("\x01s") && !a.hasSymbol("\x01c") {
		theta := v.call("arctan", []*dfForm{v.neg(v.div(p1, a))})
		return v.solveAngle(angle, theta, dfPiForm, r), true
	}
	// tan(angle/2) = y: sin = 2*y/(1 + y^2), cos = (1 - y^2)/(1 + y^2); the angle pi has no y.
	var out []*dfForm
	atPi := v.substitute(v.substitute(p, "\x01s", dfZeroForm), "\x01c", dfIntForm(-1))
	if atPi.isZero() {
		out = append(out, v.solveAngle(angle, dfPiForm, fullTurn, r)...)
	}
	y := dfSymbolForm("\x01y")
	den := v.add(dfOneForm, v.powInt(y, 2))
	q := v.substitute(v.substitute(p, "\x01s", v.mul(dfIntForm(2), y, v.inv(den))), "\x01c", v.mul2(v.sub(dfOneForm, v.powInt(y, 2)), v.inv(den)))
	for i := 0; i < 16; i++ {
		if _, ok := v.polynomialIn(q, "\x01y"); ok {
			break
		}
		q = v.mul2(q, den)
		q = v.refresh(q)
	}
	coeffs, ok := v.polynomialIn(q, "\x01y")
	if !ok {
		return nil, false
	}
	for _, z := range v.polynomialZeros(coeffs, dfRange{}) {
		theta := v.scale(v.call("arctan", []*dfForm{z}), big.NewRat(2, 1))
		out = append(out, v.solveAngle(angle, theta, fullTurn, r)...)
	}
	return out, true
}

// noZeroByIntervals proves by interval arithmetic that g has no zero on a finite closed interval,
// and aborts when it cannot.
func (v *dfEnv) noZeroByIntervals(g *dfForm, r dfRange) []*dfForm {
	if r.lo == nil || r.hi == nil {
		v.cannotLocate(g)
	}
	a, okA := v.outerRational(r.lo, false, dfOneRat)
	b, okB := v.outerRational(r.hi, true, dfOneRat)
	if !okA || !okB {
		v.cannotLocate(g)
	}
	e := v.enclosableAST(g)
	boxes := 0
	var clear func(a, b *big.Rat, depth int) bool
	clear = func(a, b *big.Rat, depth int) bool {
		boxes++
		if boxes > 2000 || depth > 40 {
			return false
		}
		iv, ok := boxEnclosure(e, dfVariableName, a, b, 80)
		if ok && (iv.lo.Sign() > 0 || iv.hi.Sign() < 0) {
			return true
		}
		mid := new(big.Rat).Quo(new(big.Rat).Add(a, b), big.NewRat(2, 1))
		return clear(a, mid, depth+1) && clear(mid, b, depth+1)
	}
	if !clear(a, b, 0) {
		v.cannotLocate(g)
	}
	v.tick(100 * boxes)
	return nil
}

// boxEnclosure encloses the values of expr while the symbol runs over [a, b].
func boxEnclosure(expr ast.Expr, name string, a, b *big.Rat, prec uint) (enclosure fiv, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, abort := r.(ivAbort); abort {
				enclosure, ok = fiv{}, false
				return
			}
			panic(r)
		}
	}()
	c := &ivCtx{p: prec}
	c.box = map[string]fiv{name: {c.fromRat(a).lo, c.fromRat(b).hi}}
	return c.eval(expr, nil), true
}

// signAt is the sign of g at a rational value of the variable, 0 when it is not decided.
func (v *dfEnv) signAt(g *dfForm, x *big.Rat) int {
	e := v.enclosableAST(g)
	for _, prec := range constantEnclosurePrecisions {
		iv, ok := constantEnclosure(e, map[string]*big.Rat{dfVariableName: x}, prec)
		if !ok {
			return 0
		}
		if iv.lo.Sign() > 0 {
			return 1
		}
		if iv.hi.Sign() < 0 {
			return -1
		}
	}
	return 0
}

// interiorPoint is a rational number strictly inside the range, away from its ends.
func (v *dfEnv) interiorPoint(r dfRange, share *big.Rat) (*big.Rat, bool) {
	inner := func(x *dfForm, upper bool) (*big.Rat, bool) {
		if q, ok := x.rat(); ok {
			return q, true
		}
		iv, ok := v.enclose(x, 128)
		if !ok {
			return nil, false
		}
		end := iv.hi
		if upper {
			end = iv.lo
		}
		q, _ := end.Rat(nil)
		return q, q != nil
	}
	switch {
	case r.lo == nil && r.hi == nil:
		return share, true
	case r.lo == nil:
		b, ok := inner(r.hi, true)
		if !ok {
			return nil, false
		}
		return new(big.Rat).Sub(b, share), true
	case r.hi == nil:
		a, ok := inner(r.lo, false)
		if !ok {
			return nil, false
		}
		return new(big.Rat).Add(a, share), true
	}
	a, okA := inner(r.lo, false)
	b, okB := inner(r.hi, true)
	if !okA || !okB || a.Cmp(b) >= 0 {
		return nil, false
	}
	return new(big.Rat).Add(a, new(big.Rat).Mul(share, new(big.Rat).Sub(b, a))), true
}
