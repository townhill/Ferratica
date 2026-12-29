package polynomial

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// Signs of real forms (definite_form.go) and the conditions a parametric integral is stated under.
//
// signSet returns the set of signs a form can have, given the facts. It only ever leaves out a sign
// that is impossible:
//
//   - a constant is enclosed by outward-rounded interval arithmetic (constant_enclosure.go);
//   - a product has the product of the signs of its factors, a sum of terms of one sign has that
//     sign;
//   - A + c*sqrt(S) has the sign of c where c^2*S - A^2 > 0 and the sign of A where it is negative;
//   - a form that differs from a multiple of a fact by a term of the right sign has that sign;
//   - a polynomial in one symbol with a known numeric range is positive there when it has no zero
//     in the range (Sturm's theorem) and is positive at one point of it;
//   - so is any other form in one symbol that is real and continuous on the range (the rules of
//     definite_critical.go), between two neighbouring zeros.
//
// The symbols of a definite integral stand for real numbers. Where a sign that the calculation needs
// is open, the driver assumes one, records it, and states it in the conditions of the answer.

const (
	dfNeg  = 1
	dfNil  = 2
	dfPos  = 4
	dfSome = dfNeg | dfNil | dfPos
)

// dfFact says that the sign of u is in signs. u is in the primitive form of dfEnv.primitive.
type dfFact struct {
	u     *dfForm
	signs int
}

type dfFacts struct {
	list    []dfFact
	assumed []dfFact // the facts among list that the integral's conditions must state
	// script holds the choices to make where a sign is open and either sign may be assumed; asked
	// counts the choices made so far.
	script []int
	asked  int
	open   []int // the number of alternatives at each choice
	// variable is the name of the integration variable, for messages.
	variable string
	// seen holds the sign sets found under the facts in list, by depth and form. It is dropped
	// whenever list changes.
	seen map[dfSeenSign]int
	// openOrder is the last difference of two points of a line whose sign was needed and is not known
	// (piecewise_line.go).
	openOrder *dfForm
}

type dfSeenSign struct {
	depth, chain int
	form         string
}

// set replaces the facts.
func (f *dfFacts) set(list []dfFact) { f.list, f.seen = list, nil }

func (f *dfFacts) clone() *dfFacts {
	return &dfFacts{
		list:    append([]dfFact(nil), f.list...),
		assumed: append([]dfFact(nil), f.assumed...),
		script:  f.script,
		asked:   f.asked,
		open:    f.open,

		variable: f.variable,
	}
}

// knowAssumptions adds what the user has assumed about symbols (assume in the shell). These facts are
// given: the conditions of an answer do not repeat them, and an answer for the other sign of a symbol
// is not given.
func (v *dfEnv) knowAssumptions() {
	for _, name := range assumedSymbols() {
		if _, constant := IsBuiltinConstantName(name); constant {
			continue
		}
		s, x := snapshotSymbolAssumptions(name), dfSymbolForm(name)
		signs := dfSome
		for _, known := range []struct {
			holds bool
			signs int
		}{
			{s.Positive, dfPos}, {s.Negative, dfNeg}, {s.NonNegative, dfPos | dfNil},
			{s.NonPositive, dfNeg | dfNil}, {s.NonZero, dfPos | dfNeg},
		} {
			if known.holds {
				signs &= known.signs
			}
		}
		if signs == 0 {
			v.fail(dfContradiction)
		}
		if signs != dfSome {
			v.know(x, signs)
		}
		if s.UnitInterval {
			v.know(v.sub(dfOneForm, x), dfPos|dfNil)
			v.know(v.add(dfOneForm, x), dfPos|dfNil)
		}
		if s.Integer {
			v.knowInteger(name)
			v.tightenInteger(x)
		}
	}
	v.knowRelations()
	for _, s := range assumedSymbols() { // integers found by the comparisons
		if v.integerNames[s] {
			v.tightenInteger(dfSymbolForm(s))
		}
	}
}

func dfFlip(s int) int {
	out := s & dfNil
	if s&dfNeg != 0 {
		out |= dfPos
	}
	if s&dfPos != 0 {
		out |= dfNeg
	}
	return out
}

func dfMulSigns(a, b int) int {
	out := 0
	if (a|b)&dfNil != 0 {
		out |= dfNil
	}
	if a&dfPos != 0 && b&dfPos != 0 || a&dfNeg != 0 && b&dfNeg != 0 {
		out |= dfPos
	}
	if a&dfPos != 0 && b&dfNeg != 0 || a&dfNeg != 0 && b&dfPos != 0 {
		out |= dfNeg
	}
	return out
}

func dfAddSigns(a, b int) int {
	switch {
	case a == 0 || b == 0:
		return 0
	case a == dfNil:
		return b
	case b == dfNil:
		return a
	case a&dfNeg == 0 && b&dfNeg == 0:
		if a == dfPos || b == dfPos {
			return dfPos
		}
		return dfPos | dfNil
	case a&dfPos == 0 && b&dfPos == 0:
		if a == dfNeg || b == dfNeg {
			return dfNeg
		}
		return dfNeg | dfNil
	}
	return dfSome
}

// primitive writes u = c*s with c = 1 or -1 up to a positive rational factor: s has content 1 and a
// positive leading term.
func (v *dfEnv) primitive(u *dfForm) (*dfForm, bool) {
	m, s := v.splitContent(u, func(dfFactor) bool { return false })
	return s, m.c.Sign() < 0
}

const dfFactsContradict = "the conditions the result needs contradict each other"

// know records a fact.
func (v *dfEnv) know(u *dfForm, signs int) {
	if u.isZero() || u.isConstant() {
		return
	}
	s, flipped := v.primitive(u)
	if flipped {
		signs = dfFlip(signs)
	}
	for i, f := range v.facts.list {
		if f.u.equal(s) {
			v.facts.list[i].signs &= signs
			v.facts.seen = nil
			if v.facts.list[i].signs == 0 {
				v.fail(dfFactsContradict)
			}
			return
		}
	}
	v.facts.set(append(v.facts.list, dfFact{s, signs}))
}

// assume records a fact that the conditions of the answer must state.
func (v *dfEnv) assume(u *dfForm, signs int) {
	if signs == dfPos && len(u.terms) == 1 && u.terms[0].c.Sign() > 0 && len(u.terms[0].f) == 1 {
		if a := u.terms[0].f[0].a; a.kind == dfCall && a.name == "abs" { // abs(w) > 0 is w != 0
			v.requireNonzero(a.args[0])
			v.know(u, signs)
			return
		}
	}
	if signs == dfPos || signs == dfNeg {
		u, signs = v.signCarrier(u, signs)
	}
	v.know(u, signs)
	s, flipped := v.primitive(u)
	if flipped {
		signs = dfFlip(signs)
	}
	v.facts.assumed = append(v.facts.assumed, dfFact{s, signs})
}

// sign is 1 or -1 when u is known to be positive or negative, and 0 when it is neither or open.
func (v *dfEnv) sign(u *dfForm) int {
	if !v.isReal(u) {
		return 0
	}
	switch v.signSet(u) {
	case dfPos:
		return 1
	case dfNeg:
		return -1
	}
	return 0
}

func (v *dfEnv) positive(u *dfForm) bool { return v.sign(u) > 0 }

const (
	dfSignDepth = 7
	dfSignChain = 2 // the number of facts that are combined to find one sign
)

// signSet is the set of possible signs of the real form u. For a form not known to be real the
// answer has no meaning; callers check isReal.
func (v *dfEnv) signSet(u *dfForm) int {
	v.tick(4)
	if q, ok := u.rat(); ok {
		return 1 << (q.Sign() + 1)
	}
	if u.isConstant() {
		return v.constantSign(u)
	}
	if v.depth >= dfSignDepth {
		return dfSome
	}
	at := dfSeenSign{v.depth, v.chain, u.key()}
	if set, ok := v.facts.seen[at]; ok {
		return set
	}
	v.depth++
	set := v.findSignSet(u)
	v.depth--
	if v.facts.seen == nil {
		v.facts.seen = map[dfSeenSign]int{}
	}
	v.facts.seen[at] = set
	return set
}

func (v *dfEnv) findSignSet(u *dfForm) int {
	set := dfSome
	narrow := func(s int) bool { // reports whether the sign is settled
		set &= s
		return set == dfPos || set == dfNeg || set == dfNil || set == 0
	}
	s, flipped := v.primitive(u)
	for _, f := range v.facts.list {
		if f.u.equal(s) {
			known := f.signs
			if flipped {
				known = dfFlip(known)
			}
			if narrow(known) {
				return set
			}
		}
	}
	if len(u.terms) == 1 {
		if !narrow(v.termSign(u.terms[0])) && set != dfPos|dfNil && set != dfNeg|dfNil {
			narrow(v.rangeSign(u))
		}
		return set
	}
	sum := dfNil
	for _, t := range u.terms {
		sum = dfAddSigns(sum, v.termSign(t))
	}
	if narrow(sum) || narrow(v.commonFactorSign(u)) || narrow(v.radicalSign(u)) ||
		narrow(v.linearSign(u, set)) || narrow(v.rangeSign(u)) {
		return set
	}
	return set
}

// commonFactorSign takes the factors common to all terms out and multiplies the signs.
func (v *dfEnv) commonFactorSign(u *dfForm) int {
	m, s := v.splitContent(u, func(dfFactor) bool { return true })
	if len(m.f) == 0 || len(s.terms) == 1 {
		return dfSome
	}
	return dfMulSigns(v.termSign(m), v.signSet(s))
}

func (v *dfEnv) termSign(t dfTerm) int {
	out := 1 << (t.c.Sign() + 1)
	for _, f := range t.f {
		out = dfMulSigns(out, v.factorSign(f))
	}
	return out
}

func (v *dfEnv) factorSign(f dfFactor) int {
	switch f.a.kind {
	case dfMinusOne:
		return dfSome
	case dfPrime, dfExp:
		return dfPos
	}
	base := v.atomSign(f.a)
	if f.e.IsInt() {
		if f.e.Num().Bit(0) == 0 {
			base = dfMulSigns(base, base)
			if base&dfNeg != 0 {
				base = base&^dfNeg | dfPos
			}
		}
		if f.e.Sign() < 0 {
			base &^= dfNil // the power is defined, so the base is not zero
		}
		return base
	}
	if base&dfNeg != 0 {
		return dfSome
	}
	if f.e.Sign() < 0 {
		base &^= dfNil
	}
	return base
}

// atomSign is the sign of the value an atom stands for at exponent 1.
func (v *dfEnv) atomSign(a *dfAtom) int {
	switch a.kind {
	case dfSymbol:
		if a.name == "pi" {
			return dfPos
		}
		for _, f := range v.facts.list {
			if f.u.key() == dfAtomForm(a, dfOneRat).key() {
				return f.signs
			}
		}
		return v.linearSign(dfAtomForm(a, dfOneRat), dfSome)
	case dfBase:
		return v.signSet(a.args[0])
	case dfCall:
		return v.callSign(a)
	}
	return dfPos
}

func (v *dfEnv) callSign(a *dfAtom) int {
	u := dfAtomForm(a, dfOneRat)
	for _, f := range v.facts.list {
		if f.u.key() == u.key() {
			return f.signs
		}
	}
	if u.isConstant() {
		return v.constantSign(u)
	}
	if len(a.args) != 1 {
		return dfSome
	}
	w := a.args[0]
	if !v.isReal(w) {
		if a.name == "abs" {
			return dfPos | dfNil
		}
		return dfSome
	}
	switch a.name {
	case "cosh", "sech":
		return dfPos
	case dfParityName:
		return dfPos | dfNeg
	case "abs":
		s := v.signSet(w)
		out := s & dfNil
		if s&(dfPos|dfNeg) != 0 {
			out |= dfPos
		}
		return out
	case "sinh", "tanh", "coth", "csch", "arctan", "arcsin", "arcsinh", "arctanh", "erf", "erfi", "Si", "Shi", "Ti_2", "sign":
		// Odd and increasing through 0, or the reciprocal of such a function.
		return v.signSet(w)
	case "arccos", "arccosh":
		return dfPos | dfNil
	case "log":
		return v.signSet(v.sub(w, dfOneForm))
	case "Gamma":
		if v.sign(w) > 0 {
			return dfPos
		}
	}
	return dfSome
}

// radicalSign decides A + c*sqrt(S) by comparing c^2*S with A^2.
func (v *dfEnv) radicalSign(u *dfForm) int {
	for i, t := range u.terms {
		at := -1
		for j, f := range t.f {
			if f.a.kind == dfBase && f.e.Cmp(dfHalfRat) == 0 {
				at = j
			}
		}
		if at < 0 {
			continue
		}
		rest := &dfForm{}
		rest.terms = append(append(rest.terms, u.terms[:i]...), u.terms[i+1:]...)
		if !v.isReal(rest) || v.signSet(t.f[at].a.args[0])&dfNeg != 0 {
			continue
		}
		radical := dfTermForm(t)
		if len(rest.terms) > 6 {
			continue
		}
		var gap *dfForm
		if _, ok := dfTry(func() { gap = v.sub(v.powInt(radical, 2), v.powInt(rest, 2)) }); !ok {
			continue
		}
		switch v.signSet(gap) {
		case dfPos:
			return v.termSign(t)
		case dfNeg:
			return v.signSet(rest)
		}
	}
	return dfSome
}

// linearSign compares u with the facts: if u - c*f with c > 0 and a fact f > 0 is not negative, u is
// positive.
func (v *dfEnv) linearSign(u *dfForm, set int) int {
	if v.depth >= dfSignDepth-2 || v.chain >= dfSignChain {
		return dfSome
	}
	v.chain++
	defer func() { v.chain-- }()
	for _, f := range v.facts.list {
		if f.signs&dfNeg != 0 && f.signs&dfPos != 0 || f.signs == dfNil {
			continue
		}
		for _, t := range f.u.terms {
			if len(t.f) == 0 {
				continue
			}
			k := t.productKey()
			for _, w := range u.terms {
				if w.productKey() != k {
					continue
				}
				c := new(big.Rat).Quo(w.c, t.c)
				rest := v.sub(u, v.scale(f.u, c))
				if len(rest.terms) >= len(u.terms)+len(f.u.terms)-1 {
					continue
				}
				part := dfMulSigns(1<<(c.Sign()+1), f.signs)
				if s := dfAddSigns(part, v.signSet(rest)); s != dfSome {
					set &= s
					if set == dfPos || set == dfNeg {
						return set
					}
				}
			}
		}
	}
	return set
}

// dfEnd is an end of a numeric range: nil for an infinite end, strict when the range leaves it out.
type dfEnd struct {
	at     *dfForm
	strict bool
}

// symbolRange is the numeric range that the facts give a symbol: facts linear in the symbol alone.
func (v *dfEnv) symbolRange(name string) (lo, hi dfEnd) {
	for _, f := range v.facts.list {
		c1, c0, ok := v.linearIn(f.u, name)
		if !ok || !c1.isConstant() || !c0.isConstant() {
			continue
		}
		s := v.sign(c1)
		if s == 0 {
			continue
		}
		at := v.neg(v.div(c0, c1))
		signs := f.signs
		if s < 0 {
			signs = dfFlip(signs)
		}
		if signs&dfNeg == 0 && (lo.at == nil || v.sign(v.sub(at, lo.at)) > 0) {
			lo = dfEnd{at, signs&dfNil == 0}
		}
		if signs&dfPos == 0 && (hi.at == nil || v.sign(v.sub(hi.at, at)) > 0) {
			hi = dfEnd{at, signs&dfNil == 0}
		}
	}
	return lo, hi
}

// linearIn writes u = c1*name + c0 with c1 and c0 free of name.
func (v *dfEnv) linearIn(u *dfForm, name string) (c1, c0 *dfForm, ok bool) {
	coeffs, ok := v.polynomialIn(u, name)
	if !ok || len(coeffs) != 2 {
		return nil, nil, false
	}
	return coeffs[1], coeffs[0], true
}

// polynomialIn returns the coefficients of u as a polynomial in the symbol, lowest first.
func (v *dfEnv) polynomialIn(u *dfForm, name string) ([]*dfForm, bool) {
	sums := map[int64]*dfSum{}
	degree := int64(0)
	for _, t := range u.terms {
		k := int64(0)
		rest := dfTerm{c: t.c}
		for _, f := range t.f {
			if f.a.kind == dfSymbol && f.a.name == name {
				if !f.e.IsInt() || f.e.Sign() < 0 || f.e.Num().Int64() > 64 {
					return nil, false
				}
				k = f.e.Num().Int64()
				continue
			}
			if f.a.hasSymbol(name) {
				return nil, false
			}
			rest.f = append(rest.f, f)
		}
		if sums[k] == nil {
			sums[k] = v.newSum()
		}
		sums[k].add(rest, dfOneRat)
		if k > degree {
			degree = k
		}
	}
	out := make([]*dfForm, degree+1)
	for k := range out {
		out[k] = dfZeroForm
		if s := sums[int64(k)]; s != nil {
			out[k] = s.form()
		}
	}
	for len(out) > 1 && out[len(out)-1].isZero() {
		out = out[:len(out)-1]
	}
	return out, true
}

// continuousSign is the sign set of a form in one symbol, which is not the integration variable, on
// the open range that the facts give the symbol. The form must be real and continuous there; its
// sign is then constant between neighbouring zeros, and one point of each part shows it. The
// condition y >= 0 of an inner integral that reads sin(y) >= 0 is settled for y between 0 and pi.
func (v *dfEnv) continuousSign(u *dfForm, name string) int {
	if name == dfVariableName || v.depth > 3 {
		return dfSome
	}
	lo, hi := v.symbolRange(name)
	if lo.at == nil && hi.at == nil {
		return dfSome
	}
	r := dfRange{lo.at, hi.at}
	key := "range"
	for _, end := range []*dfForm{r.lo, r.hi} {
		key += "|"
		if end != nil {
			key += end.key()
		}
	}
	key += "|" + u.key()
	if set, ok := v.signs[key]; ok {
		return set
	}
	set := 0
	w := &dfEnv{facts: &dfFacts{}, signs: v.signs, work: v.work}
	_, ok := dfTry(func() {
		x := dfSymbolForm(dfVariableName)
		if r.lo != nil {
			w.know(w.sub(x, r.lo), dfPos)
		}
		if r.hi != nil {
			w.know(w.sub(r.hi, x), dfPos)
		}
		g := w.substitute(u, name, x)
		list, blocked := w.criticalFunctions(g)
		if blocked != "" || !w.isReal(g) {
			w.fail("the form is not known to be real and continuous")
		}
		for _, c := range list {
			if c.singular && len(w.zerosOn(c.g, r)) > 0 {
				w.fail("the form is not continuous")
			}
		}
		points := w.zerosOn(g, r)
		if len(points) > 0 {
			set = dfNil
		}
		ends := append(append([]*dfForm{r.lo}, points...), r.hi)
		for i := 0; i+1 < len(ends); i++ {
			at, ok := w.interiorPoint(dfRange{ends[i], ends[i+1]}, dfHalfRat)
			s := 0
			if ok {
				s = w.signAt(g, at)
			}
			if s == 0 {
				w.fail("the sign between two zeros is not decided")
			}
			set |= 1 << (s + 1)
		}
	})
	v.work = w.work
	// A closed end may be a zero of the form.
	if !ok || len(w.facts.assumed) > 0 || w.facts.asked > 0 {
		set = dfSome
	} else if lo.at != nil && !lo.strict || hi.at != nil && !hi.strict {
		set |= dfNil
	}
	v.signs[key] = set
	return set
}

// rangeSign decides a form in one symbol on the numeric range the facts give the symbol.
func (v *dfEnv) rangeSign(u *dfForm) int {
	names := map[string]bool{}
	u.symbols(names)
	if len(names) != 1 {
		return dfSome
	}
	for name := range names {
		coeffs, ok := v.polynomialIn(u, name)
		if !ok {
			return v.continuousSign(u, name)
		}
		p := make([]*big.Rat, len(coeffs))
		for i, c := range coeffs {
			q, ok := c.rat()
			if !ok {
				return v.continuousSign(u, name)
			}
			p[i] = q
		}
		lo, hi := v.symbolRange(name)
		return v.polynomialSignOn(p, lo, hi)
	}
	return dfSome
}

// polynomialSignOn is the sign set of a rational polynomial, lowest coefficient first, on the
// range from lo to hi. The real zeros in a slightly larger rational interval are counted; when all
// of them are ends of the range, the polynomial has the sign it has at a point inside.
func (v *dfEnv) polynomialSignOn(p []*big.Rat, lo, hi dfEnd) int {
	eval := func(x *big.Rat) *big.Rat {
		out := new(big.Rat)
		for i := len(p) - 1; i >= 0; i-- {
			out.Add(out.Mul(out, x), p[i])
		}
		return out
	}
	bound := big.NewRat(1, 1) // Cauchy: every real root is smaller in absolute value
	lead := p[len(p)-1]
	for _, c := range p[:len(p)-1] {
		q := new(big.Rat).Abs(new(big.Rat).Quo(c, lead))
		if q.Add(q, dfOneRat).Cmp(bound) > 0 {
			bound = q
		}
	}
	bound = new(big.Rat).Add(bound, dfOneRat)
	a, okA := v.outerRational(lo.at, false, bound)
	b, okB := v.outerRational(hi.at, true, bound)
	if !okA || !okB || a.Cmp(b) >= 0 {
		return dfSome
	}
	margin := new(big.Rat).Quo(new(big.Rat).Sub(b, a), big.NewRat(1<<20, 1))
	wideA, wideB := new(big.Rat).Sub(a, margin), new(big.Rat).Add(b, margin)
	if eval(wideA).Sign() == 0 {
		return dfSome
	}
	n, err := dfCountRoots(p, wideA, wideB)
	if err != nil {
		return dfSome
	}
	set := 0
	for _, end := range []dfEnd{lo, hi} {
		if end.at == nil || n == 0 {
			continue
		}
		value := dfZeroForm
		power := dfOneForm
		for _, c := range p {
			value = v.add(value, v.scale(power, c))
			power = v.mul2(power, end.at)
		}
		if value.isZero() {
			n--
			if !end.strict {
				set |= dfNil
			}
		}
	}
	if n != 0 {
		return dfSome
	}
	// Any point well inside the interval; the zeros are at its ends.
	for _, w := range []int64{3, 4, 5} {
		x := new(big.Rat).Add(new(big.Rat).Mul(a, big.NewRat(7-w, 7)), new(big.Rat).Mul(b, big.NewRat(w, 7)))
		if s := eval(x).Sign(); s != 0 {
			return set | 1<<(s+1)
		}
	}
	return dfSome
}

// outerRational is a rational number at or beyond the end x of an interval, within the bound.
func (v *dfEnv) outerRational(x *dfForm, upper bool, bound *big.Rat) (*big.Rat, bool) {
	if x == nil {
		if upper {
			return bound, true
		}
		return new(big.Rat).Neg(bound), true
	}
	if q, ok := x.rat(); ok {
		return q, true
	}
	iv, ok := v.enclose(x, 128)
	if !ok {
		return nil, false
	}
	end := iv.lo
	if upper {
		end = iv.hi
	}
	q, _ := end.Rat(nil)
	return q, q != nil
}

func dfDescending(p []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(p))
	for i, c := range p {
		out[len(p)-1-i] = c
	}
	return out
}

// dfCountRoots counts the distinct real roots of p in (a, b], for p(a) != 0.
func dfCountRoots(p []*big.Rat, a, b *big.Rat) (int, error) {
	seq, _, err := buildSturmSequenceSquarefree(polyOverFieldFromDescendingRationalCoeffs(dfDescending(p), "x"))
	if err != nil {
		return 0, err
	}
	return sturmCountOnInterval(seq, a, b)
}

// enclose encloses a real constant form.
func (v *dfEnv) enclose(u *dfForm, prec uint) (fiv, bool) {
	return constantEnclosure(v.enclosableAST(u), nil, prec)
}

// enclosableAST is toAST without the display rewrites and with the inverse functions the interval
// evaluator lacks written through arctan and log.
func (v *dfEnv) enclosableAST(u *dfForm) ast.Expr {
	return mapExprAST(v.sumAST(u), func(e ast.Expr) ast.Expr {
		c, ok := e.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 {
			return e
		}
		w := c.Args[0]
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		two := ast.NewNumberLiteral(big.NewRat(2, 1))
		square := ast.NewPower(w, two)
		switch c.Callee.Name {
		case "arcsin": // 2*arctan(w/(1 + sqrt(1 - w^2)))
			return ast.NewMul(two, ast.NewCall("arctan", ast.NewDiv(w, ast.NewAdd(one, ast.NewCall("sqrt", ast.NewSub(one, square))))))
		case "arccos":
			asin := ast.NewMul(two, ast.NewCall("arctan", ast.NewDiv(w, ast.NewAdd(one, ast.NewCall("sqrt", ast.NewSub(one, square))))))
			return ast.NewSub(ast.NewDiv(ast.NewVariable("pi"), two), asin)
		case "arcsinh":
			return ast.NewLog(ast.NewAdd(w, ast.NewCall("sqrt", ast.NewAdd(one, square))))
		case "arccosh":
			return ast.NewLog(ast.NewAdd(w, ast.NewCall("sqrt", ast.NewSub(square, one))))
		case "arctanh":
			return ast.NewDiv(ast.NewLog(ast.NewDiv(ast.NewAdd(one, w), ast.NewSub(one, w))), two)
		case "cot":
			return ast.NewDiv(ast.NewCall("cos", w), ast.NewCall("sin", w))
		case "sec":
			return ast.NewDiv(one, ast.NewCall("cos", w))
		case "csc":
			return ast.NewDiv(one, ast.NewCall("sin", w))
		}
		return e
	})
}

// constantSign is the sign of a real constant. An enclosure that contains 0 decides nothing, and so
// does a function the enclosures lack, for which a value of the answer evaluator (256-bit
// arithmetic) counts when it is far above its rounding error.
func (v *dfEnv) constantSign(u *dfForm) int {
	k := u.key()
	if s, ok := v.signs[k]; ok {
		return s
	}
	v.tick(200)
	s := v.computeConstantSign(u)
	v.signs[k] = s
	return s
}

func (v *dfEnv) computeConstantSign(u *dfForm) int {
	if !v.isRealShape(u) {
		return dfSome
	}
	e := v.enclosableAST(u)
	if u.holdsRootNumber() {
		if sign, isReal, ok := algebraicConstantSign(e); ok && isReal {
			return map[int]int{-1: dfNeg, 0: dfNil, 1: dfPos}[sign]
		}
	}
	for _, prec := range constantEnclosurePrecisions {
		iv, ok := constantEnclosure(e, nil, prec)
		if !ok {
			break
		}
		if iv.lo.Sign() > 0 {
			return dfPos
		}
		if iv.hi.Sign() < 0 {
			return dfNeg
		}
		if prec == constantEnclosurePrecisions[len(constantEnclosurePrecisions)-1] {
			return dfSome
		}
	}
	z, ok := dfEvaluate(ast.Format(v.sumAST(u)), nil)
	if !ok || real(z) > -1e-9 && real(z) < 1e-9 {
		return dfSome
	}
	if real(z) > 0 {
		return dfPos
	}
	return dfNeg
}

// dfEvaluate is the value of an expression at a point, by the evaluator of `evalf`.
func dfEvaluate(text string, point map[string]complex128) (complex128, bool) {
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		return 0, false
	}
	if point == nil {
		point = map[string]complex128{}
	}
	return definiteFiniteValue(ev.Eval(point))
}

// isRealShape reports whether u is real because no factor of it can be complex, without a sign test
// on constants inside it.
func (v *dfEnv) isRealShape(u *dfForm) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfMinusOne || f.a.kind == dfSymbol && !v.realSymbol(f.a.name) {
				return false
			}
			if f.a.isRootNumber() && !f.a.isRealRootNumber() {
				return false
			}
			for _, a := range f.a.args {
				if !v.isRealShape(a) {
					return false
				}
			}
		}
	}
	return true
}

// dfRealEverywhere are the functions that are real for every real argument where they are defined.
var dfRealEverywhere = map[string]bool{
	"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true, "arctan": true,
	"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true, "arcsinh": true,
	"abs": true, "sign": true, "floor": true, dfParityName: true, "erf": true, "erfi": true, "FresnelS": true, "FresnelC": true,
	"Si": true, "Shi": true, "Ti_2": true, "Gamma": true, "Digamma": true, "PolyGamma": true, "zeta": true, "Hypergeometric1F1": true,
}

// isReal reports whether u is known to be real for real values of its symbols.
func (v *dfEnv) isReal(u *dfForm) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if !v.isRealFactor(f) {
				return false
			}
		}
	}
	return true
}

func (v *dfEnv) isRealFactor(f dfFactor) bool {
	switch f.a.kind {
	case dfMinusOne:
		return false
	case dfPrime:
		return true
	case dfSymbol:
		return v.realSymbol(f.a.name) && (f.e.IsInt() || v.atomSign(f.a)&dfNeg == 0)
	case dfExp:
		return v.isReal(f.a.args[0])
	case dfBase:
		return v.isReal(f.a.args[0]) && (f.e.IsInt() || v.signSet(f.a.args[0])&dfNeg == 0)
	}
	if f.a.isRootNumber() {
		return f.a.isRealRootNumber() && (f.e.IsInt() || v.callSign(f.a)&dfNeg == 0)
	}
	if v.complexSymbols && f.a.name == "abs" {
		return true // the absolute value of any complex number
	}
	for _, a := range f.a.args {
		if !v.isReal(a) {
			return false
		}
	}
	if !dfRealEverywhere[f.a.name] {
		if len(f.a.args) == 0 {
			return false
		}
		u := f.a.args[len(f.a.args)-1]
		atLeast := func(w *dfForm) bool { return v.signSet(w)&dfNeg == 0 }
		inUnit := func(w *dfForm) bool {
			return atLeast(v.sub(dfOneForm, w)) && atLeast(v.add(dfOneForm, w))
		}
		ok := false
		switch f.a.name {
		case "log", "Ci", "Chi", "li", "GammaInc":
			ok = atLeast(u)
		case "LambertW":
			ok = atLeast(v.add(u, v.exp(dfIntForm(-1))))
		case "besselj", "bessely", "besseli", "besselk":
			ok = atLeast(u) || dfBesselEntire(f.a.name, f.a.args[0])
		case "Ei":
			ok = true
		case "arcsin", "arccos", "arctanh":
			ok = inUnit(u)
		case "arccosh":
			ok = atLeast(v.sub(u, dfOneForm))
		case "polylog":
			ok = atLeast(v.sub(dfOneForm, u))
		case dfEllipticE, dfEllipticF:
			ok = atLeast(v.sub(dfOneForm, u))
		}
		if !ok {
			return false
		}
	}
	return f.e.IsInt() || v.callSign(f.a)&dfNeg == 0
}

// parts writes u = re + i*im with real re and im.
func (v *dfEnv) parts(u *dfForm) (re, im *dfForm, ok bool) {
	re, im = dfZeroForm, dfZeroForm
	for _, t := range u.terms {
		a, b := dfRatForm(t.c), dfZeroForm
		for _, f := range t.f {
			c, d, ok := v.factorParts(f)
			if !ok {
				return nil, nil, false
			}
			if d.isZero() {
				a, b = v.mul2(a, c), v.mul2(b, c)
			} else {
				a, b = v.sub(v.mul2(a, c), v.mul2(b, d)), v.add(v.mul2(a, d), v.mul2(b, c))
			}
		}
		re, im = v.add(re, a), v.add(im, b)
	}
	return re, im, true
}

func (v *dfEnv) factorParts(f dfFactor) (re, im *dfForm, ok bool) {
	if v.isRealFactor(f) {
		return dfAtomForm(f.a, f.e), dfZeroForm, true
	}
	switch f.a.kind {
	case dfMinusOne: // exp(i*pi*e)
		angle := v.scale(dfPiForm, f.e)
		return v.trig("cos", angle), v.trig("sin", angle), true
	case dfExp:
		a, b, ok := v.parts(f.a.args[0])
		if !ok {
			return nil, nil, false
		}
		size := v.exp(a)
		return v.mul2(size, v.trig("cos", b)), v.mul2(size, v.trig("sin", b)), true
	case dfBase:
		if !f.e.IsInt() {
			return nil, nil, false
		}
		a, b, ok := v.parts(f.a.args[0])
		if !ok {
			return nil, nil, false
		}
		n := f.e.Num().Int64()
		norm := v.add(v.powInt(a, 2), v.powInt(b, 2))
		if n < 0 { // 1/(a + i*b) = (a - i*b)/(a^2 + b^2)
			inverse := v.inv(norm)
			a, b, n = v.mul2(a, inverse), v.neg(v.mul2(b, inverse)), -n
		}
		re, im = a, b
		for ; n > 1; n-- {
			re, im = v.sub(v.mul2(re, a), v.mul2(im, b)), v.add(v.mul2(re, b), v.mul2(im, a))
		}
		return re, im, true
	}
	return nil, nil, false
}

// The questions the driver asks. An open sign of a form in the parameters is assumed and recorded;
// an open sign of a constant ends the computation, because no condition can state it.

// needParameters ends the computation unless the sign of u is a condition on the parameters.
func (v *dfEnv) needParameters(u *dfForm) {
	if u.isConstant() {
		v.fail("a constant whose sign could not be decided stands in the calculation")
	}
	for name := range v.boundSymbols(u) {
		v.fail("a sign that depends on " + name + " could not be decided on the interval")
	}
}

// boundSymbols are the names in u that are not parameters: the integration variable and the
// distance from a point in a local expansion.
func (v *dfEnv) boundSymbols(u *dfForm) map[string]bool {
	names := map[string]bool{}
	u.symbols(names)
	for name := range names {
		if name != dfVariableName && name != dfLocalName {
			delete(names, name)
		}
	}
	return names
}

// The names that stand for the integration variable and for the distance from a point in the forms;
// they cannot be typed.
const (
	dfVariableName = "\x01x"
	dfLocalName    = "\x01t"
)

// requireNonzero makes sure that u is not zero, by assumption if need be.
func (v *dfEnv) requireNonzero(u *dfForm) {
	set := v.signSet(u)
	switch {
	case u.isZero() || set == dfNil:
		v.fail("a quantity the result divides by is zero")
	case set&dfNil == 0:
		return
	}
	if len(u.terms) == 1 && !u.isConstant() {
		// A product is nonzero when its factors are.
		for _, f := range u.terms[0].f {
			if v.factorSign(f)&dfNil == 0 {
				continue
			}
			base := f.a.base()
			if f.a.kind == dfBase || len(u.terms[0].f) > 1 || f.e.Cmp(dfOneRat) != 0 {
				v.requireNonzero(base)
				continue
			}
			v.needParameters(base)
			v.assume(base, dfNeg|dfPos)
		}
		return
	}
	v.needParameters(u)
	v.assume(u, dfNeg|dfPos)
}

// requirePositive makes sure that u > 0.
func (v *dfEnv) requirePositive(u *dfForm) {
	set := v.signSet(u)
	switch {
	case set == dfPos:
		return
	case set&dfPos == 0:
		v.fail("a condition the result needs cannot hold")
	case set&dfNeg == 0:
		v.requireNonzero(u)
		return
	}
	v.needParameters(u)
	v.assume(u, dfPos)
}

// requireNonnegative makes sure that u >= 0.
func (v *dfEnv) requireNonnegative(u *dfForm) {
	set := v.signSet(u)
	switch {
	case set&dfNeg == 0:
		return
	case set&(dfPos|dfNil) == 0:
		v.fail("a condition the result needs cannot hold")
	}
	v.needParameters(u)
	v.assume(u, dfPos|dfNil)
}

// chooseSign is the sign of u, which must not be zero. An open sign is a choice: the script says
// which sign to assume, positive first, and the driver runs the calculation again for the other.
func (v *dfEnv) chooseSign(u *dfForm) int {
	if u.isZero() {
		return 0
	}
	switch v.signSet(u) {
	case dfPos:
		return 1
	case dfNeg:
		return -1
	case dfNil:
		return 0
	case dfPos | dfNil:
		v.requireNonzero(u)
		return 1
	case dfNeg | dfNil:
		v.requireNonzero(u)
		return -1
	}
	v.needParameters(u)
	f := v.facts
	pick := 0
	if f.asked < len(f.script) {
		pick = f.script[f.asked]
	}
	f.asked++
	f.open = append(f.open, 2)
	// The first choice for -a is a > 0.
	if _, flipped := v.primitive(u); (pick == 0) != flipped {
		v.assume(u, dfPos)
		return 1
	}
	v.assume(u, dfNeg)
	return -1
}

// signCarrier replaces a product that has to have the sign `signs` by the product of its factors with
// an odd exponent, and makes sure that the others are not zero: 1/a > 0 is a > 0.
func (v *dfEnv) signCarrier(u *dfForm, signs int) (*dfForm, int) {
	if len(u.terms) != 1 || len(u.terms[0].f) == 0 {
		return u, signs
	}
	t := u.terms[0]
	out := dfTerm{c: big.NewRat(1, 1)}
	for _, f := range t.f {
		if !f.e.IsInt() || f.a.kind != dfSymbol && f.a.kind != dfBase && f.a.kind != dfCall {
			return u, signs
		}
		if f.e.Num().Bit(0) == 0 {
			continue
		}
		out.f = append(out.f, dfFactor{f.a, dfOneRat})
	}
	if len(out.f) == 0 {
		return u, signs
	}
	for _, f := range t.f {
		if f.e.Num().Bit(0) == 0 {
			v.requireNonzero(f.a.base())
		}
	}
	if t.c.Sign() < 0 {
		signs = dfFlip(signs)
	}
	if len(out.f) == 1 {
		return out.f[0].a.base(), signs
	}
	return dfTermForm(out), signs
}

// conditions are the assumptions as relations, without those the others imply.
func (v *dfEnv) conditions() (needs []dfFact, relations []string) {
	assumed := v.mergedAssumptions()
	// Drop an assumption that follows from the others.
	for i := 0; i < len(assumed); {
		others := append(append([]dfFact(nil), assumed[:i]...), assumed[i+1:]...)
		w := &dfEnv{facts: &dfFacts{list: append([]dfFact(nil), others...)}, signs: v.signs, integerNames: v.integerNames}
		implied := false
		if _, ok := dfTry(func() { implied = w.signSet(assumed[i].u)&^assumed[i].signs == 0 }); ok && implied || v.excludesZero(others, assumed[i]) {
			assumed = others
			continue
		}
		i++
	}
	for _, f := range assumed {
		relations = append(relations, v.relation(f.u, f.signs))
	}
	return assumed, relations
}

// excludesZero reports whether the facts rule out the zero of a symbol that f excludes: a^2 > 1 does
// so for a != 0.
func (v *dfEnv) excludesZero(facts []dfFact, f dfFact) bool {
	names := map[string]bool{}
	f.u.symbols(names)
	if f.signs != dfNeg|dfPos || len(names) != 1 {
		return false
	}
	for name := range names {
		c1, c0, ok := v.linearIn(f.u, name)
		if !ok || !c1.isConstant() || !c0.isConstant() {
			return false
		}
		root := v.neg(v.div(c0, c1))
		for _, other := range facts {
			excluded := false
			if _, ok := dfTry(func() {
				at := v.substitute(other.u, name, root)
				excluded = at.isConstant() && v.signSet(at)&other.signs == 0
			}); ok && excluded {
				return true
			}
		}
	}
	return false
}

func (v *dfEnv) mergedAssumptions() []dfFact {
	var assumed []dfFact
	for _, f := range v.facts.assumed {
		merged := false
		for i, g := range assumed {
			if g.u.equal(f.u) {
				assumed[i].signs &= f.signs
				merged = true
			}
		}
		if !merged {
			assumed = append(assumed, f)
		}
	}
	return assumed
}

// relation writes "sign of u in signs" as one relation, solved for a symbol where u is linear in it
// with a rational coefficient.
func (v *dfEnv) relation(u *dfForm, signs int) string {
	op := map[int]string{
		dfPos: ">", dfNeg: "<", dfNil: "=", dfPos | dfNil: ">=", dfNeg | dfNil: "<=", dfPos | dfNeg: "!=",
	}
	names := map[string]bool{}
	u.symbols(names)
	sorted := make([]string, 0, len(names))
	for n := range names {
		sorted = append(sorted, n)
	}
	sort.Strings(sorted)
	if len(sorted) == 1 {
		if c1, c0, ok := v.linearIn(u, sorted[0]); ok && c1.isConstant() && c0.isConstant() {
			if s := v.sign(c1); s != 0 {
				if s < 0 {
					signs = dfFlip(signs)
				}
				return sorted[0] + " " + op[signs] + " " + v.format(v.neg(v.div(c0, c1)))
			}
		}
	}
	if len(u.terms) == 2 {
		// a - b != 0 reads a != b.
		for i, t := range u.terms {
			w := u.terms[1-i]
			if t.c.Cmp(dfOneRat) == 0 && w.c.Sign() < 0 {
				return v.format(dfTermForm(t)) + " " + op[signs] + " " + v.format(v.neg(dfTermForm(w)))
			}
		}
	}
	return v.format(u) + " " + op[signs] + " 0"
}
