package polynomial

import (
	"math/big"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"
)

// Printing of the functions of t that laplace_inverse_symbolic.go and dsolve_system_symbolic.go
// compute, and the conditions that the printed form needs: what it divides by is not zero.
//
// Terms with the same exponential are written once, exp(-t/2)*(cos(...) + ...), and so is a common
// denominator that holds symbols, (exp(-b*t) - exp(-a*t))/(a - b).

// ilPrinter collects what a printed text needs. Use a new one for each text.
type ilPrinter struct {
	*ilField
	nonzero  []*spPoly // printed denominators and radicands under a fraction bar
	positive []*spPoly // radicands that must be positive for the text to be in real terms
	// real asks for a text that is real for real symbols: where the sign of a radicand is open, it
	// becomes a condition. Otherwise the text holds on the principal branch whatever the sign is.
	real bool
}

// ilTime is the argument of a function: the variable, or the variable minus a delay.
type ilTime struct {
	name    string
	minus   ilFrac
	shifted bool
}

// ilItem is one term: prefix*c*root^(rootExp/2)*power*exp*body.
type ilItem struct {
	c       ilFrac
	prefix  string
	root    *spPoly
	rootExp int // 1, 0 or -1
	power   string
	exp     string
	body    []string
}

// ilTerm is a printed term, still in pieces.
type ilTerm struct {
	negative bool
	n, d     *big.Int
	num, den []string
}

func (t ilTerm) text() string {
	num := t.num
	if t.n.Cmp(big.NewInt(1)) != 0 || len(num) == 0 {
		num = append([]string{t.n.String()}, num...)
	}
	den := t.den
	if t.d.Cmp(big.NewInt(1)) != 0 {
		den = append([]string{t.d.String()}, den...)
	}
	out := strings.Join(num, "*")
	switch len(den) {
	case 0:
	case 1:
		out += "/" + den[0]
	default:
		out += "/(" + strings.Join(den, "*") + ")"
	}
	return out
}

func (t ilTerm) signed() string {
	if t.negative {
		return "-" + t.text()
	}
	if t.n.Cmp(big.NewInt(1)) == 0 && t.d.Cmp(big.NewInt(1)) == 0 && len(t.num) == 1 && len(t.den) == 0 {
		return ilWithoutParentheses(t.num[0])
	}
	return t.text()
}

// ilWithoutParentheses drops a pair of parentheses around the whole text.
func ilWithoutParentheses(s string) string {
	if !strings.HasPrefix(s, "(") || !strings.HasSuffix(s, ")") {
		return s
	}
	depth := 0
	for i, r := range s {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 && i != len(s)-1 {
				return s
			}
		}
	}
	return s[1 : len(s)-1]
}

// ilJoin writes a sum, a positive term first when there is one.
func ilJoin(terms []ilTerm) string {
	if len(terms) == 0 {
		return "0"
	}
	if len(terms) == 1 {
		return terms[0].signed()
	}
	terms = append([]ilTerm(nil), terms...)
	for i, t := range terms {
		if !t.negative {
			copy(terms[1:i+1], terms[:i])
			terms[0] = t
			break
		}
	}
	var b strings.Builder
	for i, t := range terms {
		switch {
		case i == 0 && t.negative:
			b.WriteString("-")
		case i > 0 && t.negative:
			b.WriteString(" - ")
		case i > 0:
			b.WriteString(" + ")
		}
		b.WriteString(t.text())
	}
	return b.String()
}

// polyText is p as a sum with a positive term first.
func (k *ilField) polyText(p *spPoly) string {
	p = p.clone()
	p.normalize()
	var terms []ilTerm
	for _, t := range p.sortedTerms(k.g.generatorRank()) {
		term := ilTerm{negative: t.coeff.Sign() < 0}
		c := new(big.Rat).SetFrac(new(big.Int).Abs(t.coeff), p.den)
		term.n, term.d = c.Num(), c.Denom()
		for j, gi := range t.idx {
			term.num = append(term.num, k.powerText(gi, t.exp[j]))
		}
		terms = append(terms, term)
	}
	return ilJoin(terms)
}

func (k *ilField) powerText(gi, exp int) string {
	var b strings.Builder
	writeSpPower(&b, k.g, gi, exp)
	return b.String()
}

// factorTexts writes a primitive polynomial as factors, or expanded when that is shorter.
func (k *ilField) factorTexts(p *spPoly) []string {
	if _, constant := spRationalConstant(p); constant {
		return nil
	}
	expanded := []string{spParen(k.polyText(p))}
	factors, ok := k.irreducibles(p)
	if !ok {
		return expanded
	}
	factors = append([]spPolyFactor(nil), factors...)
	sort.SliceStable(factors, func(i, j int) bool {
		a, b := factors[i].poly, factors[j].poly
		if len(a.terms) != len(b.terms) {
			return len(a.terms) < len(b.terms)
		}
		return k.polyText(a) < k.polyText(b)
	})
	var out []string
	length := 0
	for _, f := range factors {
		s := spParen(k.polyText(f.poly))
		if len(f.poly.terms) == 1 {
			for key := range f.poly.terms {
				idx, _ := spKeyPairs(key)
				s = k.powerText(idx[0], 1)
			}
		}
		if f.mult > 1 {
			s += "^" + strconv.Itoa(f.mult)
		}
		out = append(out, s)
		length += len(s) + 1
	}
	if len(p.terms) > 1 && len(expanded[0]) < length-1 {
		return expanded
	}
	return out
}

// term writes an item in pieces.
func (k *ilField) term(it ilItem) ilTerm {
	num := it.c.num.clone()
	scale := spPrimitiveScale(num, k.g)
	t := ilTerm{negative: scale.Sign() < 0}
	size := new(big.Rat).Abs(scale)
	t.n, t.d = new(big.Int).Set(size.Num()), new(big.Int).Set(size.Denom())
	if it.prefix != "" {
		t.num = append(t.num, it.prefix)
	}
	t.num = append(t.num, k.factorTexts(k.primitive(num))...)
	t.den = k.factorTexts(it.c.den)
	if it.rootExp != 0 {
		root := "sqrt(" + k.polyText(it.root) + ")"
		if it.rootExp > 0 {
			t.num = append(t.num, root)
		} else {
			t.den = append(t.den, root)
		}
	}
	for _, s := range append([]string{it.power, it.exp}, it.body...) {
		if s != "" {
			t.num = append(t.num, s)
		}
	}
	return t
}

// text is x written out.
func (k *ilField) text(x ilFrac) string {
	if x.isZero() {
		return "0"
	}
	return k.term(ilItem{c: x}).signed()
}

func (p *ilPrinter) need(polys ...*spPoly) {
	for _, q := range polys {
		if _, constant := spRationalConstant(q); !constant {
			p.nonzero = appendNewPoly(p.nonzero, q)
		}
	}
}

// timeText is the argument of a function: t, t - a or t - a + b.
func (p *ilPrinter) timeText(at ilTime) string {
	if !at.shifted {
		return at.name
	}
	p.need(at.minus.den)
	one := spConst(dfOneRat)
	if !spEqual(at.minus.den, one) {
		t := p.term(ilItem{c: p.neg(at.minus)})
		if t.negative {
			return at.name + " - " + t.text()
		}
		return at.name + " + " + t.text()
	}
	text := p.polyText(at.minus.num.neg())
	if len(at.minus.num.terms) > 1 {
		// Keep the order of the terms of -c behind t.
		var terms []ilTerm
		for _, t := range at.minus.num.neg().sortedTerms(p.g.generatorRank()) {
			single := &spPoly{terms: map[string]*big.Int{spKeyOf(t): t.coeff}, den: at.minus.num.den}
			terms = append(terms, p.term(ilItem{c: ilFrac{single, one}}))
		}
		first := ilTerm{n: big.NewInt(1), d: big.NewInt(1), num: []string{at.name}}
		return ilJoin(append([]ilTerm{first}, terms...))
	}
	if rest, negative := strings.CutPrefix(text, "-"); negative {
		return at.name + " - " + rest
	}
	return at.name + " + " + text
}

func spKeyOf(t spPrintTerm) string {
	idx, exp := append([]int(nil), t.idx...), append([]int(nil), t.exp...)
	order := make([]int, len(idx))
	for i := range order {
		order[i] = i
	}
	sort.Slice(order, func(a, b int) bool { return idx[order[a]] < idx[order[b]] })
	i2, e2 := make([]int, len(idx)), make([]int, len(idx))
	for i, o := range order {
		i2[i], e2[i] = idx[o], exp[o]
	}
	return spKey(i2, e2)
}

// argument is w*sqrt(root)*t.
func (p *ilPrinter) argument(w ilFrac, root *spPoly, at ilTime) string {
	p.need(w.den)
	it := ilItem{c: w, body: []string{spParen(p.timeText(at))}}
	if root != nil {
		it.root, it.rootExp = root, 1
	}
	return p.term(it).signed()
}

// ---- square roots ----

// ilSquareSplitLimit bounds the trial division that takes squares out of an integer radicand. What
// is left behind stays under the root, which is right, only less simplified.
const ilSquareSplitLimit = 100000

// splitSquare writes n = m^2*rest for n > 0.
func splitSquare(n *big.Int) (m, rest *big.Int) {
	m, rest = big.NewInt(1), new(big.Int).Set(n)
	if r := new(big.Int).Sqrt(rest); new(big.Int).Mul(r, r).Cmp(rest) == 0 {
		return r, big.NewInt(1)
	}
	square, quo, rem := new(big.Int), new(big.Int), new(big.Int)
	for f := int64(2); f <= ilSquareSplitLimit; f++ {
		square.SetInt64(f * f)
		if square.Cmp(rest) > 0 {
			break
		}
		for {
			quo.QuoRem(rest, square, rem)
			if rem.Sign() != 0 {
				break
			}
			rest.Set(quo)
			m.Mul(m, big.NewInt(f))
		}
	}
	return m, rest
}

// squareRoot writes d = w^2*root, with root = nil for a square and -root when negated is set. The
// functions C and S of ilField are even in the root of d, so its sign is free.
func (p *ilPrinter) squareRoot(d ilFrac) (w ilFrac, root *spPoly, negated bool) {
	product := p.mulPoly(d.num, d.den)
	unit := spPrimitiveScale(product, p.g)
	factors, ok := p.irreducibles(product)
	if !ok {
		factors = []spPolyFactor{{p.primitive(product), 1}}
	}
	size := new(big.Int).Mul(new(big.Int).Abs(unit.Num()), unit.Denom())
	m, rest := splitSquare(size)
	w = p.rat(new(big.Rat).SetFrac(m, unit.Denom()))
	root = spConst(new(big.Rat).SetInt(rest))
	for _, f := range factors {
		w = p.mul(w, ilFrac{p.must(f.poly.pow(f.mult / 2)), spConst(dfOneRat)})
		if f.mult%2 == 1 {
			root = p.mulPoly(root, f.poly)
		}
	}
	w = p.div(w, ilFrac{d.den, spConst(dfOneRat)})
	if spPrimitiveScale(w.num, p.g).Sign() < 0 {
		w = p.neg(w)
	}
	if unit.Sign() < 0 {
		root = root.neg()
	}
	if c, constant := spRationalConstant(root); constant {
		if c.Sign() < 0 {
			root, negated = root.neg(), true
		}
		if c.Cmp(dfOneRat) == 0 {
			root = nil
		}
		return w, root, negated
	}
	signs := p.signs(root)
	switch {
	case signs&dfNeg == 0:
	case signs&dfPos == 0:
		negated = true
	default:
		negated = unit.Sign() < 0
		if p.real {
			chosen := root
			if negated {
				chosen = root.neg()
			}
			p.positive = appendNewPoly(p.positive, chosen)
		}
	}
	if negated {
		root = root.neg()
	}
	return w, root, negated
}

// signs are the possible signs of a polynomial in the symbols: what the assumptions say of it as it
// stands, and of the product of its factors. (w > c > 0 settles c^2 - w^2 only as (c - w)*(c + w).)
func (k *ilField) signs(q *spPoly) int {
	set := k.formSigns(q)
	if set == dfPos || set == dfNeg || set == dfNil {
		return set
	}
	factors, ok := k.irreducibles(q)
	if !ok || len(factors) == 0 {
		return set
	}
	product := 1 << (spPrimitiveScale(q, k.g).Sign() + 1)
	for _, f := range factors {
		one := k.formSigns(f.poly)
		if one == dfSome && !k.isReal(f.poly) {
			return set
		}
		for i := 0; i < f.mult; i++ {
			product = dfMulSigns(product, one)
		}
	}
	return set & product
}

func (k *ilField) isReal(q *spPoly) bool {
	form, ok := k.env.readForm(k.polyText(q))
	return ok && k.env.isReal(form)
}

func (k *ilField) formSigns(q *spPoly) int {
	form, ok := k.env.readForm(k.polyText(q))
	if !ok || !k.env.isReal(form) {
		return dfSome
	}
	return k.env.signSet(form)
}

// ---- sums ----

// items are the terms of a function.
func (p *ilPrinter) items(f []ilMode, at ilTime) []ilItem {
	var out []ilItem
	for _, m := range f {
		exp := ""
		if !m.r.isZero() {
			exp = "exp(" + p.argument(m.r, nil, at) + ")"
		}
		power := func(j int) string {
			switch j {
			case 0:
				return ""
			case 1:
				return spParen(p.timeText(at))
			}
			return spParen(p.timeText(at)) + "^" + strconv.Itoa(j)
		}
		if !m.quadratic {
			for j, c := range m.c {
				if !c.isZero() {
					out = append(out, ilItem{c: c, power: power(j), exp: exp})
				}
			}
			continue
		}
		w, root, negated := p.squareRoot(m.d)
		cos, sin := "cos(", "sin("
		if negated {
			cos, sin = "cosh(", "sinh("
		}
		arg := p.argument(w, root, at) + ")"
		for j, c := range m.c {
			if !c.isZero() {
				out = append(out, ilItem{c: c, power: power(j), exp: exp, body: []string{cos + arg}})
			}
		}
		for j, q := range m.q {
			if q.isZero() {
				continue
			}
			it := ilItem{c: p.div(q, w), power: power(j), exp: exp, body: []string{sin + arg}}
			if root != nil {
				it.root, it.rootExp = root, -1
				if rest, ok := p.quotient(it.c.num, root); ok && spIntegral(rest) {
					it.c, it.rootExp = p.frac(rest, it.c.den), 1
				}
			}
			out = append(out, it)
		}
	}
	return out
}

func spIntegral(p *spPoly) bool {
	p.normalize()
	return p.den.IsInt64() && p.den.Int64() == 1
}

// compress writes a sum of items as one item: a common factor times a sum in parentheses.
func (p *ilPrinter) compress(items []ilItem) ilItem {
	one := spConst(dfOneRat)
	isOne := func(q *spPoly) bool { return spEqual(q, one) }
	den := one
	for _, it := range items {
		if isOne(it.c.den) {
			den = one
			break
		}
		if _, ok := p.quotient(it.c.den, den); ok {
			den = it.c.den
		}
	}
	for _, it := range items {
		if _, ok := p.quotient(den, it.c.den); !ok {
			den = one
		}
	}
	var num *spPoly
	n, d := new(big.Int), big.NewInt(1)
	sameDen := true
	for i, it := range items {
		scale := spPrimitiveScale(it.c.num.clone(), p.g)
		n.GCD(nil, nil, n, new(big.Int).Abs(scale.Num()))
		if i > 0 && scale.Denom().Cmp(d) != 0 {
			sameDen = false
		}
		d = new(big.Int).Mul(d, new(big.Int).Quo(scale.Denom(), new(big.Int).GCD(nil, nil, d, scale.Denom())))
		if primitive := p.primitive(it.c.num); num == nil {
			num = primitive
		} else {
			num = p.gcd(num, primitive)
		}
	}
	if !sameDen && isOne(den) {
		d = big.NewInt(1)
	}
	h := p.mul(p.rat(new(big.Rat).SetFrac(n, d)), ilFrac{num, den})
	inner := make([]ilItem, len(items))
	negative := true
	for i, it := range items {
		it.c = p.div(it.c, h)
		inner[i] = it
		negative = negative && spPrimitiveScale(it.c.num.clone(), p.g).Sign() < 0
	}
	if negative {
		h = p.neg(h)
		for i := range inner {
			inner[i].c = p.neg(inner[i].c)
		}
	}
	return ilItem{c: h, body: []string{"(" + p.sum(inner) + ")"}}
}

// sum writes items as a text.
func (p *ilPrinter) sum(items []ilItem) string { return ilJoin(p.terms(items)) }

func (p *ilPrinter) terms(items []ilItem) []ilTerm {
	items = p.joinDenominators(p.joinExponentials(items))
	if len(items) > 1 {
		num := p.primitive(items[0].c.num)
		for _, it := range items[1:] {
			num = p.gcd(num, p.primitive(it.c.num))
		}
		if _, constant := spRationalConstant(num); !constant {
			items = []ilItem{p.compress(items)}
		}
	}
	terms := make([]ilTerm, len(items))
	for i, it := range items {
		terms[i] = p.write(it)
	}
	return terms
}

// write is term for the final text: what it divides by is noted.
func (p *ilPrinter) write(it ilItem) ilTerm {
	p.need(it.c.den)
	if it.rootExp < 0 {
		p.need(it.root)
	}
	return p.term(it)
}

// single writes items as one item.
func (p *ilPrinter) single(items []ilItem) ilItem {
	items = p.joinDenominators(p.joinExponentials(items))
	if len(items) == 1 {
		return items[0]
	}
	return p.compress(items)
}

// joinExponentials writes terms with the same exponential as one.
func (p *ilPrinter) joinExponentials(items []ilItem) []ilItem {
	var out []ilItem
	done := map[string]bool{}
	for _, it := range items {
		if it.exp == "" {
			out = append(out, it)
			continue
		}
		if done[it.exp] {
			continue
		}
		done[it.exp] = true
		var same []ilItem
		for _, other := range items {
			if other.exp == it.exp {
				other.exp = ""
				same = append(same, other)
			}
		}
		if len(same) > 1 {
			one := p.compress(same)
			one.exp = it.exp
			it = one
		}
		out = append(out, it)
	}
	return out
}

// joinDenominators writes the terms whose denominators divide one with symbols over that one.
func (p *ilPrinter) joinDenominators(items []ilItem) []ilItem {
	for {
		var best []int
		for _, it := range items {
			if _, constant := spRationalConstant(it.c.den); constant {
				continue
			}
			var group []int
			for j, other := range items {
				if _, constant := spRationalConstant(other.c.den); constant {
					continue
				}
				if _, ok := p.quotient(it.c.den, other.c.den); ok {
					group = append(group, j)
				}
			}
			if len(group) > len(best) {
				best = group
			}
		}
		if len(best) < 2 {
			return items
		}
		var group, out []ilItem
		for _, j := range best {
			group = append(group, items[j])
		}
		for j, it := range items {
			switch {
			case j == best[0]:
				out = append(out, p.compress(group))
			case !containsInt(best, j):
				out = append(out, it)
			}
		}
		items = out
	}
}

// checkText evaluates the printed sum and its terms one by one, and declines when they differ. A
// function that has no numeric value (a constant like f(a)) passes: the algebra was checked exactly.
func (p *ilPrinter) checkText(items []ilItem, variable string) {
	joined := (&ilPrinter{ilField: p.ilField}).sum(items)
	var plain []string
	for _, it := range items {
		term := "(" + p.polyText(it.c.num) + ")/(" + p.polyText(it.c.den) + ")"
		it.c = p.int(1)
		plain = append(plain, term+"*("+p.term(it).text()+")")
	}
	single := strings.Join(plain, " + ")
	point := dsolveGenericBindings(variable, joined, single)
	for _, t := range []complex128{0.3719, 1.7327} {
		point[variable] = t
		a, okA := dsolveNumericValue(joined, variable, point)
		b, okB := dsolveNumericValue(single, variable, point)
		if okA && okB && cmplx.Abs(a-b) > 1e-9*(1+cmplx.Abs(b)) {
			p.env.fail("internal check failed: the printed function differs from the one that was found")
		}
	}
}

// conditions are the relations between the symbols that the printed text needs, without those that
// the assumptions settle and those that the input states itself by dividing.
func (p *ilPrinter) conditions() []string {
	var out []string
	add := func(relation string) {
		for _, s := range out {
			if s == relation {
				return
			}
		}
		out = append(out, relation)
	}
	implied := append([]*spPoly(nil), p.given...)
	for _, q := range p.positive {
		form, ok := p.env.readForm(p.polyText(q))
		if !ok {
			p.env.fail("the sign of " + p.polyText(q) + " could not be found")
		}
		add(p.env.relation(form, dfPos))
		if factors, ok := p.irreducibles(q); ok {
			for _, f := range factors {
				implied = appendNewPoly(implied, f.poly)
			}
		}
	}
	signs := len(out)
	for _, q := range p.nonzero {
		factors, ok := p.irreducibles(q)
		if !ok {
			factors = []spPolyFactor{{q, 1}}
		}
		for _, f := range factors {
			if len(appendNewPoly(implied, f.poly)) == len(implied) {
				continue
			}
			text := p.polyText(f.poly)
			form, ok := p.env.readForm(text)
			if !ok || form.isZero() {
				p.env.fail("it could not be decided whether " + text + " is zero")
			}
			if form.isConstant() {
				if value, ok := dfEvaluate(text, nil); !ok || cmplx.Abs(value) < 1e-9 {
					p.env.fail("it could not be decided whether " + text + " is zero")
				}
				continue
			}
			if p.env.isReal(form) && p.env.signSet(form)&dfNil == 0 {
				continue
			}
			add(p.env.relation(form, dfPos|dfNeg))
		}
	}
	sort.Strings(out[signs:])
	return out
}
