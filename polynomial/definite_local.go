package polynomial

import (
	"math/big"
	"sort"
)

// One-sided limits of a form (definite_form.go) at a point or at infinity, for the fundamental
// theorem on an interval with singular points. `limit` decides many single terms, but not a sum of
// terms that each diverge (x*log(x) - x at 0), a special function at infinity, or an expression with
// a parameter; these are the shapes antiderivatives have.
//
// With x = s + t, x = s - t or x = 1/t, -1/t and t -> 0+, a form is expanded into a finite sum of
// terms
//
//	c * t^p * M^l * log(M)^m * exp(q),  M = -log(t) -> +infinity,
//
// and an error of known order. c and p may hold parameters, l and m are rational, and q is a finite
// sum of terms of the same shape that tend to infinity. The terms are ordered by size, and the
// largest ones decide the limit. An open comparison (t^(p-1) for a parameter p) assumes a sign,
// which the conditions of the answer then state.
//
// Each expansion is the substitution of a convergent series into another, or one of the expansions
// at infinity cited at dsEnv.callAt. The branch of a power or logarithm on the negative axis is the
// principal one, reached from the side on which the expansion runs.

type dsTerm struct {
	c    *dfForm
	p    *dfForm
	l, m *big.Rat
	q    *dsPolar
}

// dsPolar is the argument of an exponential factor: terms without one of their own that tend to
// infinity, largest first.
type dsPolar struct {
	terms []dsTerm
	k     string
}

type dsSeries struct {
	terms []dsTerm // largest first
	err   []dsTerm // the error is bounded by a multiple of the sum of these; c is not used
	real  bool
}

type dsEnv struct {
	v     *dfEnv
	x     *dsSeries
	name  string
	keep  int
	cache map[string]*dsSeries
}

// dsOrder is the reason of an abort that a longer expansion may cure.
const dsOrder = "the expansion at a singular point needs more terms"

var dsZeroRat = new(big.Rat)

func dsConst(c *dfForm) dsTerm {
	return dsTerm{c: c, p: dfZeroForm, l: dsZeroRat, m: dsZeroRat}
}

func (q *dsPolar) key() string {
	if q == nil {
		return ""
	}
	if q.k == "" {
		var parts []string
		for _, t := range q.terms {
			parts = append(parts, t.key()+"$"+t.c.key())
		}
		sort.Strings(parts)
		for _, p := range parts {
			q.k += p + ";"
		}
	}
	return q.k
}

func (t dsTerm) key() string {
	return t.p.key() + "|" + t.l.RatString() + "|" + t.m.RatString() + "|" + t.q.key()
}

// dsLimit is the outcome of a one-sided limit.
type dsLimit struct {
	value *dfForm // a finite limit
	sign  int     // 1 or -1 for an infinite one; 0 with a nil value when there is no limit
}

// limit is the one-sided limit of u where the variable tends to the point: finite point s from
// above (dir 1) or below (dir -1), or infinity in the direction dir when s is nil. It aborts when
// the limit could not be determined.
func (v *dfEnv) limit(u *dfForm, name string, s *dfForm, dir int64) dsLimit {
	if !u.hasSymbol(name) {
		return dsLimit{value: u}
	}
	var why string
	for _, keep := range []int{4, 9, 18} {
		var out dsLimit
		before := v.facts.clone()
		reason, ok := dfTry(func() {
			d := &dsEnv{v: v, name: name, keep: keep, cache: map[string]*dsSeries{}}
			d.x = d.variable(s, dir)
			out = d.outcome(d.expand(u))
		})
		if ok {
			return out
		}
		why = reason
		if reason != dsOrder {
			break
		}
		*v.facts = *before
	}
	if why == dsOrder {
		why = "the limit of the antiderivative at a singular point could not be determined"
	}
	v.fail(why)
	return dsLimit{}
}

func (d *dsEnv) variable(s *dfForm, dir int64) *dsSeries {
	if s == nil {
		return &dsSeries{terms: []dsTerm{{c: dfIntForm(dir), p: dfIntForm(-1), l: dsZeroRat, m: dsZeroRat}}, real: true}
	}
	out := &dsSeries{real: true}
	if !s.isZero() {
		out.terms = append(out.terms, dsConst(s))
	}
	out.terms = append(out.terms, dsTerm{c: dfIntForm(dir), p: dfOneForm, l: dsZeroRat, m: dsZeroRat})
	return out
}

// outcome reads the limit off an expansion.
func (d *dsEnv) outcome(s *dsSeries) dsLimit {
	v := d.v
	one := dsConst(dfOneForm)
	if len(s.terms) == 0 {
		for _, e := range s.err {
			if d.compare(e, one) >= 0 {
				v.fail(dsOrder)
			}
		}
		return dsLimit{value: dfZeroForm}
	}
	lead := s.terms[0]
	top := 1
	for top < len(s.terms) && d.compare(s.terms[top], lead) == 0 {
		top++
	}
	size := d.compare(lead, one)
	if size > 0 || size == 0 && lead.q != nil {
		d.requireLeading(s) // a limit of 0, or a sum of constants, needs no such thing
	}
	if size > 0 || (size == 0 && lead.q != nil) || top > 1 {
		oscillating := 0
		for _, t := range s.terms[:top] {
			if d.oscillates(t.q) {
				oscillating++
			}
		}
		for _, e := range s.err {
			if d.compare(e, lead) >= 0 {
				v.fail(dsOrder)
			}
		}
		switch {
		case size >= 0 && oscillating == top:
			// Distinct phases that tend to infinity: no limit, finite or infinite, unless the
			// amplitude tends to 0.
			return dsLimit{}
		case size > 0 && oscillating > 0:
			v.fail("the antiderivative oscillates at a singular point and its size was not decided")
		case size > 0:
			if !v.isReal(lead.c) {
				re, im, ok := v.parts(lead.c)
				if !ok || !im.isZero() {
					return dsLimit{}
				}
				lead.c = re
			}
			return dsLimit{sign: v.chooseSign(lead.c)}
		}
	}
	value := dfZeroForm
	for _, t := range s.terms {
		switch c := d.compare(t, one); {
		case c > 0:
			v.fail(dsOrder)
		case c == 0 && d.oscillates(t.q):
			return dsLimit{}
		case c == 0:
			value = v.add(value, t.c)
		}
	}
	for _, e := range s.err {
		if d.compare(e, one) >= 0 {
			v.fail(dsOrder)
		}
	}
	return dsLimit{value: value}
}

// requireLeading makes sure that the largest term has a nonzero coefficient.
func (d *dsEnv) requireLeading(s *dsSeries) {
	d.v.requireNonzeroValue(s.terms[0].c)
}

// compare orders two terms by size: 1 when a/b tends to infinity, -1 when it tends to 0, 0 when it
// is bounded away from both.
//
// The size of a/b is decided by the largest term of
//
//	log|a/b| = Re(a.q - b.q) + (b.p - a.p)*M + (a.l - b.l)*log(M) + (a.m - b.m)*log(log(M)),
//
// which is Lemma 3.6 of D. Gruntz, On Computing Limits in a Symbolic Manipulation System, Diss. ETH
// 11432 (1996), pp. 34-35: f grows slower than g when log|f|/log|g| tends to 0. An exponential that
// tends to infinity is not larger than every power of t: exp(sqrt(M))*t tends to 0, because sqrt(M) is
// smaller than M. The terms of a polar argument tend to infinity faster than log(log(M)) does (exp
// takes a multiple of log(M) as a power of M), so the last term counts only without them.
func (d *dsEnv) compare(a, b dsTerm) int {
	var rate dsTerm // the largest real term of a.q - b.q
	growth := 0
	if a.q != nil || b.q != nil {
		rate, growth = d.growth(d.polarDifference(a.q, b.q))
	}
	if growth != 0 && d.compare(rate, dsTerm{p: dfZeroForm, l: dfOneRat, m: dsZeroRat}) > 0 {
		return growth
	}
	if gap := d.v.sub(b.p, a.p); !gap.isZero() {
		if s := d.v.chooseSign(gap); s != 0 {
			return s
		}
	}
	if growth != 0 && d.compare(rate, dsTerm{p: dfZeroForm, l: dsZeroRat, m: dfOneRat}) > 0 {
		return growth
	}
	if s := a.l.Cmp(b.l); s != 0 {
		return s
	}
	if growth != 0 {
		return growth
	}
	return a.m.Cmp(b.m)
}

// growth is the largest term of a polar argument with a nonzero real part, and the sign of that part.
func (d *dsEnv) growth(q *dsPolar) (dsTerm, int) {
	if q == nil {
		return dsTerm{}, 0
	}
	for _, t := range q.terms {
		re, _, ok := d.v.parts(t.c)
		if !ok {
			d.v.fail("an exponential with a complex rate could not be expanded")
		}
		if re.isZero() {
			continue
		}
		if s := d.v.chooseSign(re); s != 0 {
			return t, s
		}
	}
	return dsTerm{}, 0
}

// oscillates reports whether exp(q) has a phase that tends to infinity.
func (d *dsEnv) oscillates(q *dsPolar) bool {
	if q == nil {
		return false
	}
	for _, t := range q.terms {
		if _, im, ok := d.v.parts(t.c); !ok || !im.isZero() {
			return true
		}
	}
	return false
}

func (d *dsEnv) polarSum(qs ...*dsPolar) *dsPolar {
	s := &dsSeries{}
	for _, q := range qs {
		if q != nil {
			s.terms = append(s.terms, q.terms...)
		}
	}
	return d.polar(s.terms)
}

func (d *dsEnv) polar(terms []dsTerm) *dsPolar {
	terms = d.collect(terms)
	if len(terms) == 0 {
		return nil
	}
	return &dsPolar{terms: terms}
}

func (d *dsEnv) polarDifference(a, b *dsPolar) *dsPolar {
	if a.key() == b.key() {
		return nil
	}
	return d.polarSum(a, d.polarScale(b, dfMinusOneRat))
}

func (d *dsEnv) polarScale(q *dsPolar, r *big.Rat) *dsPolar {
	if q == nil || r.Sign() == 0 {
		return nil
	}
	out := &dsPolar{}
	for _, t := range q.terms {
		t.c = d.v.scale(t.c, r)
		out.terms = append(out.terms, t)
	}
	return out
}

// collect merges equal terms and sorts by size, largest first.
func (d *dsEnv) collect(terms []dsTerm) []dsTerm {
	at := map[string]int{}
	var out []dsTerm
	for _, t := range terms {
		d.v.tick(2)
		k := t.key()
		if i, ok := at[k]; ok {
			out[i].c = d.v.add(out[i].c, t.c)
			continue
		}
		at[k] = len(out)
		out = append(out, t)
	}
	kept := out[:0]
	for _, t := range out {
		if !t.c.isZero() {
			kept = append(kept, t)
		}
	}
	out = kept
	sort.SliceStable(out, func(i, j int) bool { return d.compare(out[i], out[j]) > 0 })
	return out
}

// settle collects a series and cuts it to d.keep terms and to those above the error.
func (d *dsEnv) settle(s *dsSeries) *dsSeries {
	s.terms = d.collect(s.terms)
	var errs []dsTerm
	addErr := func(e dsTerm) {
		for i, f := range errs {
			switch d.compare(e, f) {
			case 0, -1:
				return
			case 1:
				errs[i] = e
				return
			}
		}
		errs = append(errs, e)
	}
	for _, e := range s.err {
		addErr(e)
	}
	for i, t := range s.terms {
		if i >= d.keep && d.compare(t, dsConst(dfOneForm)) < 0 {
			addErr(t)
			s.terms = s.terms[:i]
			break
		}
	}
	for i, t := range s.terms {
		cut := false
		for _, e := range errs {
			if d.compare(t, e) <= 0 {
				cut = true
			}
		}
		if cut {
			s.terms = s.terms[:i]
			break
		}
	}
	s.err = errs
	return s
}

func (d *dsEnv) sum(ss ...*dsSeries) *dsSeries {
	out := &dsSeries{real: true}
	for _, s := range ss {
		out.terms = append(out.terms, s.terms...)
		out.err = append(out.err, s.err...)
		out.real = out.real && s.real
	}
	return d.settle(out)
}

func (d *dsEnv) timesTerm(a, b dsTerm) dsTerm {
	v := d.v
	out := dsTerm{c: v.mul2(a.c, b.c), p: v.add(a.p, b.p), l: new(big.Rat).Add(a.l, b.l), m: new(big.Rat).Add(a.m, b.m)}
	switch {
	case a.q == nil:
		out.q = b.q
	case b.q == nil:
		out.q = a.q
	default:
		out.q = d.polarSum(a.q, b.q)
	}
	return out
}

func (d *dsEnv) times(a, b *dsSeries) *dsSeries {
	out := &dsSeries{real: a.real && b.real}
	one := dfOneForm
	bare := func(t dsTerm) dsTerm { t.c = one; return t }
	for _, s := range a.terms {
		for _, t := range b.terms {
			out.terms = append(out.terms, d.timesTerm(s, t))
		}
		for _, e := range b.err {
			out.err = append(out.err, d.timesTerm(bare(s), e))
		}
	}
	for _, e := range a.err {
		for _, t := range b.terms {
			out.err = append(out.err, d.timesTerm(e, bare(t)))
		}
		for _, f := range b.err {
			out.err = append(out.err, d.timesTerm(e, f))
		}
	}
	return d.settle(out)
}

func (d *dsEnv) scaled(s *dsSeries, c *dfForm) *dsSeries {
	if c.isZero() {
		return &dsSeries{real: true}
	}
	return d.times(d.constant(c), s)
}

func (d *dsEnv) constant(c *dfForm) *dsSeries {
	if c.isZero() {
		return &dsSeries{real: true}
	}
	return &dsSeries{terms: []dsTerm{dsConst(c)}, real: d.v.isReal(c)}
}

func (d *dsEnv) rational(q *big.Rat) *dsSeries { return d.constant(dfRatForm(q)) }

// expand is the expansion of a form in the variable.
func (d *dsEnv) expand(u *dfForm) *dsSeries {
	if !u.hasSymbol(d.name) {
		return d.constant(u)
	}
	if s, ok := d.cache[u.key()]; ok {
		return s
	}
	var parts []*dsSeries
	for _, t := range u.terms {
		p := d.rational(t.c)
		for _, f := range t.f {
			p = d.times(p, d.factor(f))
		}
		parts = append(parts, p)
	}
	s := d.sum(parts...)
	s.real = s.real || d.v.isReal(u)
	d.cache[u.key()] = s
	return s
}

func (d *dsEnv) factor(f dfFactor) *dsSeries {
	if !f.a.hasSymbol(d.name) {
		return d.constant(dfAtomForm(f.a, f.e))
	}
	switch f.a.kind {
	case dfSymbol:
		return d.power(d.x, f.e)
	case dfExp:
		return d.power(d.exp(d.expand(f.a.args[0])), f.e)
	case dfBase:
		return d.power(d.expand(f.a.args[0]), f.e)
	}
	return d.power(d.call(f.a), f.e)
}

// split writes s = lead*(1 + small) and returns the leading term and the expansion of small.
func (d *dsEnv) split(s *dsSeries) (dsTerm, *dsSeries) {
	if len(s.terms) == 0 {
		if len(s.err) == 0 {
			d.v.fail("division by zero")
		}
		d.v.fail(dsOrder)
	}
	d.requireLeading(s)
	lead := s.terms[0]
	if len(s.terms) > 1 && d.compare(s.terms[1], lead) == 0 {
		d.v.fail("the antiderivative oscillates at a singular point")
	}
	inverse := d.inverseTerm(lead)
	small := &dsSeries{real: s.real}
	for _, t := range s.terms[1:] {
		small.terms = append(small.terms, d.timesTerm(t, inverse))
	}
	bare := inverse
	bare.c = dfOneForm
	for _, e := range s.err {
		small.err = append(small.err, d.timesTerm(e, bare))
	}
	return lead, d.settle(small)
}

func (d *dsEnv) inverseTerm(t dsTerm) dsTerm {
	return dsTerm{
		c: d.v.inv(t.c), p: d.v.neg(t.p),
		l: new(big.Rat).Neg(t.l), m: new(big.Rat).Neg(t.m), q: d.polarScale(t.q, dfMinusOneRat),
	}
}

// below reports whether lead*(1 + small) lies just under the negative real axis. It is asked only
// where the side matters: for a leading coefficient that is real and negative.
func (d *dsEnv) below(lead dsTerm, small *dsSeries) bool {
	v := d.v
	if small.real {
		return false
	}
	for _, t := range small.terms {
		_, im, ok := v.parts(t.c)
		if !ok || d.oscillates(t.q) {
			v.fail("the branch of a power or logarithm at a singular point could not be decided")
		}
		if im.isZero() {
			continue
		}
		return v.chooseSign(im) > 0 // the imaginary part of c*(1 + small) has the sign of -im
	}
	v.fail(dsOrder)
	return false
}

// negativeAxis reports whether the constant c is a negative real number.
func (d *dsEnv) negativeAxis(c *dfForm) bool {
	v := d.v
	if v.isReal(c) {
		return v.chooseSign(c) < 0
	}
	re, im, ok := v.parts(c)
	if !ok {
		v.fail("the branch of a power or logarithm at a singular point could not be decided")
	}
	if !im.isZero() {
		if v.signSet(im)&dfNil != 0 {
			v.requireNonzero(im)
		}
		return false
	}
	return v.chooseSign(re) < 0
}

// powerSeries sums a[k]*small^k for k < len(a) and bounds the rest by the next power. Every
// coefficient after the listed ones must be bounded.
func (d *dsEnv) powerSeries(small *dsSeries, coefficient func(k int64) *dfForm) *dsSeries {
	d.requireSmall(small)
	parts := []*dsSeries{d.constant(coefficient(0))}
	power := d.constant(dfOneForm)
	if len(small.terms) == 0 && len(small.err) == 0 {
		return parts[0]
	}
	for k := int64(1); ; k++ {
		power = d.times(power, small)
		if k > int64(d.keep) {
			rest := &dsSeries{real: true}
			rest.err = append(append(rest.err, power.terms...), power.err...)
			parts = append(parts, rest)
			break
		}
		parts = append(parts, d.scaled(power, coefficient(k)))
	}
	return d.sum(parts...)
}

func (d *dsEnv) requireSmall(small *dsSeries) {
	one := dsConst(dfOneForm)
	for _, t := range small.terms {
		if d.compare(t, one) >= 0 {
			d.v.fail(dsOrder)
		}
	}
	for _, e := range small.err {
		if d.compare(e, one) >= 0 {
			d.v.fail(dsOrder)
		}
	}
}

func (d *dsEnv) power(s *dsSeries, r *big.Rat) *dsSeries {
	v := d.v
	if r.Cmp(dfOneRat) == 0 {
		return s
	}
	if r.IsInt() && r.Sign() > 0 && r.Num().Int64() <= 16 {
		out := s
		for k := int64(1); k < r.Num().Int64(); k++ {
			out = d.times(out, s)
		}
		return out
	}
	lead, small := d.split(s)
	c := v.pow(lead.c, r)
	if !r.IsInt() {
		if d.oscillates(lead.q) {
			v.fail("a root of an oscillating quantity stands at a singular point")
		}
		if !small.real && d.negativeAxis(lead.c) && d.below(lead, small) {
			// The argument is -pi, not pi: |c|^r*exp(-i*pi*r).
			c = v.mul2(v.pow(v.neg(lead.c), r), v.minusOnePower(new(big.Rat).Neg(r)))
		}
	}
	front := dsTerm{
		c: c, p: v.scale(lead.p, r), l: new(big.Rat).Mul(lead.l, r), m: new(big.Rat).Mul(lead.m, r),
		q: d.polarScale(lead.q, r),
	}
	binomial := big.NewRat(1, 1)
	last := int64(0)
	tail := d.powerSeries(small, func(k int64) *dfForm {
		for ; last < k; last++ {
			step := new(big.Rat).Sub(r, big.NewRat(last, 1))
			binomial = new(big.Rat).Mul(binomial, step.Quo(step, big.NewRat(last+1, 1)))
		}
		return dfRatForm(binomial)
	})
	out := d.times(&dsSeries{terms: []dsTerm{front}, real: v.isReal(c)}, tail)
	return out
}

func (d *dsEnv) log(s *dsSeries) *dsSeries {
	v := d.v
	lead, small := d.split(s)
	if lead.m.Sign() != 0 || d.oscillates(lead.q) {
		v.fail("a logarithm at a singular point could not be expanded")
	}
	c := v.logOfConstant(lead.c)
	if !small.real && d.negativeAxis(lead.c) && d.below(lead, small) {
		c = v.sub(v.log(v.neg(lead.c)), v.mul2(dfImagUnit, dfPiForm))
	}
	head := &dsSeries{real: v.isReal(c)}
	if !c.isZero() {
		head.terms = append(head.terms, dsConst(c))
	}
	if !lead.p.isZero() { // log(t^p) = -p*M
		head.terms = append(head.terms, dsTerm{c: v.neg(lead.p), p: dfZeroForm, l: dfOneRat, m: dsZeroRat})
	}
	if lead.l.Sign() != 0 { // log(M^l) = l*log(M)
		head.terms = append(head.terms, dsTerm{c: dfRatForm(lead.l), p: dfZeroForm, l: dsZeroRat, m: dfOneRat})
	}
	if lead.q != nil {
		head.terms = append(head.terms, lead.q.terms...)
	}
	tail := d.powerSeries(small, func(k int64) *dfForm {
		if k == 0 {
			return dfZeroForm
		}
		return dfRatForm(big.NewRat(1-2*((k+1)%2), k))
	})
	return d.sum(head, tail)
}

func (d *dsEnv) exp(s *dsSeries) *dsSeries {
	v := d.v
	one := dsConst(dfOneForm)
	front := dsConst(dfOneForm)
	small := &dsSeries{real: s.real, err: s.err}
	var polar []dsTerm
	constant := dfZeroForm
	for _, t := range s.terms {
		size := d.compare(t, one)
		switch {
		case size < 0:
			small.terms = append(small.terms, t)
		case t.q != nil:
			v.fail("an exponential of an exponential stands at a singular point")
		case size == 0:
			constant = v.add(constant, t.c)
		case t.p.isZero() && t.l.Cmp(dfOneRat) == 0 && t.m.Sign() == 0:
			// exp(c*M) = t^(-c) for a real c. The imaginary part of c is a phase, and stays in the
			// exponential, so that no term of a polar argument with a real part is a multiple of M.
			re, im, ok := v.parts(t.c)
			if !ok {
				v.fail("an exponential with a complex rate could not be expanded")
			}
			front.p = v.sub(front.p, re)
			if !im.isZero() {
				t.c = v.mul2(dfImagUnit, im)
				polar = append(polar, t)
			}
		case t.p.isZero() && t.l.Sign() == 0 && t.m.Cmp(dfOneRat) == 0:
			q, ok := t.c.rat()
			if !ok {
				v.fail("a power of a logarithm at a singular point could not be expanded")
			}
			front.l = new(big.Rat).Add(front.l, q)
		default:
			polar = append(polar, t)
		}
	}
	front.c = v.exp(constant)
	front.q = d.polar(polar)
	factorial := big.NewRat(1, 1)
	last := int64(0)
	tail := d.powerSeries(d.settle(small), func(k int64) *dfForm {
		for ; last < k; last++ {
			factorial = new(big.Rat).Quo(factorial, big.NewRat(last+1, 1))
		}
		return dfRatForm(factorial)
	})
	return d.times(&dsSeries{terms: []dsTerm{front}, real: s.real}, tail)
}

// valueAt splits an expansion with a finite limit into the limit and the rest.
func (d *dsEnv) valueAt(s *dsSeries) (*dfForm, *dsSeries, bool) {
	one := dsConst(dfOneForm)
	value := dfZeroForm
	small := &dsSeries{real: s.real, err: s.err}
	for _, t := range s.terms {
		switch d.compare(t, one) {
		case 1:
			return nil, nil, false
		case 0:
			if t.q != nil {
				return nil, nil, false
			}
			value = d.v.add(value, t.c)
		case -1:
			small.terms = append(small.terms, t)
		}
	}
	for _, e := range s.err {
		if d.compare(e, one) >= 0 {
			d.v.fail(dsOrder)
		}
	}
	return value, small, true
}

func (d *dsEnv) sinCos(s *dsSeries) (sin, cos *dsSeries) {
	v := d.v
	if at, small, ok := d.valueAt(s); ok {
		cosSmall := d.powerSeries(small, func(k int64) *dfForm { return dfTrigCoefficient(k, 0) })
		sinSmall := d.powerSeries(small, func(k int64) *dfForm { return dfTrigCoefficient(k, 1) })
		s0, c0 := v.trig("sin", at), v.trig("cos", at)
		return d.sum(d.scaled(cosSmall, s0), d.scaled(sinSmall, c0)),
			d.sum(d.scaled(cosSmall, c0), d.scaled(sinSmall, v.neg(s0)))
	}
	up, down := d.exp(d.scaled(s, dfImagUnit)), d.exp(d.scaled(s, v.neg(dfImagUnit)))
	half := dfRatForm(dfHalfRat)
	return d.sum(d.scaled(up, v.scale(dfImagUnit, big.NewRat(-1, 2))), d.scaled(down, v.scale(dfImagUnit, dfHalfRat))),
		d.sum(d.scaled(up, half), d.scaled(down, half))
}

// dfTrigCoefficient is the coefficient of w^k in cos(w) (parity 0) or sin(w) (parity 1).
func dfTrigCoefficient(k int64, parity int64) *dfForm {
	if k%2 != parity {
		return dfZeroForm
	}
	f := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).MulRange(1, k))
	if (k/2)%2 == 1 {
		f.Neg(f)
	}
	return dfRatForm(f)
}

func (d *dsEnv) call(a *dfAtom) *dsSeries {
	last := a.args[len(a.args)-1]
	if dfIsEllipticFE(a.name) {
		last = a.args[0]
	}
	for _, u := range a.args {
		if u != last && u.hasSymbol(d.name) {
			d.v.fail("a parameter of " + a.name + " depends on the variable")
		}
	}
	return d.callAt(a, last, d.expand(last))
}

// realOrImaginary writes an expansion that tends to infinity as i*w, where the leading coefficient of w
// is real, when its own leading coefficient is imaginary, and as itself otherwise.
func (d *dsEnv) realOrImaginary(s *dsSeries) (w *dsSeries, imaginary bool) {
	if s.real {
		return s, false
	}
	d.requireLeading(s)
	if re, _, ok := d.v.parts(s.terms[0].c); ok && !re.isZero() && !d.oscillates(s.terms[0].q) {
		return s, false // a fixed shift such as x - i, or a ray off the axes
	}
	turned := d.scaled(s, d.v.neg(dfImagUnit))
	turned.real = true
	for i, t := range turned.terms {
		if d.oscillates(t.q) || i == 0 && !d.v.isReal(t.c) {
			d.v.fail("a special function of a complex argument stands at a singular point")
		}
		turned.real = turned.real && d.v.isReal(t.c)
	}
	return turned, true
}

func (d *dsEnv) leadSign(s *dsSeries) int64 {
	d.requireLeading(s)
	return int64(d.v.chooseSign(s.terms[0].c))
}

// realPartSign is the sign of the real part of the leading coefficient.
func (d *dsEnv) realPartSign(s *dsSeries) int64 {
	d.requireLeading(s)
	re, _, ok := d.v.parts(s.terms[0].c)
	if !ok {
		d.v.fail("a special function of a complex argument stands at a singular point")
	}
	return int64(d.v.chooseSign(re))
}

// boundedBy is an expansion that holds only an error of the size of the largest term of s.
func (d *dsEnv) boundedBy(s *dsSeries) *dsSeries {
	out := &dsSeries{real: true}
	out.err = append(out.err, s.err...)
	if len(s.terms) > 0 {
		out.err = append(out.err, s.terms[0])
	}
	return d.settle(out)
}

func (d *dsEnv) negated(s *dsSeries) *dsSeries { return d.scaled(s, dfIntForm(-1)) }

// callAt expands name(..., u) where u has the expansion s. The expansions at infinity are those of
// the NIST Handbook: 7.12.1 (erf), 6.12.1 and 6.12.3-6.12.4 (Ei, Si, Ci), 8.11.2 and 8.7.3 (GammaInc),
// 7.5.3-7.5.4 with 7.12.2-7.12.3 (Fresnel), 13.2.23 and 13.7.2 (1F1), and the inversion of the
// polylogarithm in definite_local_complex.go; at 0, 6.6.1-6.6.6.
func (d *dsEnv) callAt(a *dfAtom, u *dfForm, s *dsSeries) *dsSeries {
	v := d.v
	one := d.constant(dfOneForm)
	inverse := func(w *dsSeries) *dsSeries { return d.power(w, dfMinusOneRat) }
	switch a.name {
	case "log":
		return d.log(s)
	case "sin":
		sin, _ := d.sinCos(s)
		return sin
	case "cos":
		_, cos := d.sinCos(s)
		return cos
	case "tan", "cot", "sec", "csc":
		sin, cos := d.sinCos(s)
		switch a.name {
		case "tan":
			return d.times(sin, inverse(cos))
		case "cot":
			return d.times(cos, inverse(sin))
		case "sec":
			return inverse(cos)
		}
		return inverse(sin)
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		up, down := d.exp(s), d.exp(d.negated(s))
		half := dfRatForm(dfHalfRat)
		sinh := d.scaled(d.sum(up, d.negated(down)), half)
		cosh := d.scaled(d.sum(up, down), half)
		switch a.name {
		case "sinh":
			return sinh
		case "cosh":
			return cosh
		case "tanh":
			return d.times(sinh, inverse(cosh))
		case "coth":
			return d.times(cosh, inverse(sinh))
		case "sech":
			return inverse(cosh)
		}
		return inverse(sinh)
	case "abs":
		if !s.real {
			v.fail("the absolute value of a complex quantity stands at a singular point")
		}
		if v.keepAbs { // abs is continuous, and abs(c + w) - abs(c) is at most abs(w)
			if at, small, finite := d.valueAt(s); finite && !at.isZero() && v.sign(at) == 0 {
				return d.sum(d.constant(v.call("abs", []*dfForm{at})), d.boundedBy(small))
			}
		}
		return d.scaled(s, dfIntForm(d.leadSign(s)))
	case "sign":
		return d.constant(dfIntForm(d.leadSign(s)))
	case "arctanh": // (log(1 + u) - log(1 - u))/2, NIST Handbook 4.37.24
		half := dfRatForm(dfHalfRat)
		return d.sum(d.scaled(d.log(d.sum(one, s)), half), d.scaled(d.log(d.sum(one, d.negated(s))), v.neg(half)))
	case "li":
		return d.callAt(&dfAtom{kind: dfCall, name: "Ei"}, nil, d.log(s))
	}

	at, small, finite := d.valueAt(s)
	if !finite {
		return d.callAtInfinity(a, s)
	}
	if !small.real && len(small.terms)+len(small.err) > 0 && d.onCut(a, at) {
		// The value beside the cut depends on the side, and the principal value belongs to one side only.
		if a.name != "polylog" {
			v.fail(a.name + " reaches its branch cut from a complex direction")
		}
		return d.polylogAtInfinity(a, s) // the inversion formula holds here too, and dsEnv.log finds the side
	}
	if special := d.callAtSpecial(a, s, at, small); special != nil {
		return special
	}
	// A regular point: Taylor's series, with the derivatives taken from the table.
	if !v.regularAt(a, at) {
		v.fail(a.name + " stands at a singular point of its own")
	}
	args := append([]*dfForm(nil), a.args...)
	place := len(args) - 1
	if dfIsEllipticFE(a.name) {
		place = 0
	}
	args[place] = at
	value := v.call(a.name, args)
	if len(small.terms) == 0 && len(small.err) == 0 {
		return d.constant(value)
	}
	args = append([]*dfForm(nil), args...) // value may hold the slice
	args[place] = dfSymbolForm(dfLocalName)
	derivative, known := v.callDerivative(a.name, args)
	if !known {
		return d.sum(d.constant(value), d.boundedBy(small))
	}
	factorial := big.NewRat(1, 1)
	next := int64(1)
	return d.powerSeries(small, func(k int64) *dfForm {
		if k == 0 {
			return value
		}
		for ; next < k; next++ {
			derivative = v.derivative(derivative, dfLocalName)
		}
		factorial = new(big.Rat).Quo(factorial, big.NewRat(k, 1))
		return v.scale(v.substitute(derivative, dfLocalName, at), factorial)
	})
}

// onCut reports whether the finite argument at lies inside a branch cut on the real axis of a function that
// callAt expands by Taylor's series: u > 1 for a polylogarithm, u < 0 for the exponential integrals, the
// incomplete gamma function and a Bessel function that is not entire, abs(u) > 1 for arcsin and arccos, and
// u < 1 for arccosh. The logarithm, and what is written with it, takes its side from dsEnv.log.
func (d *dsEnv) onCut(a *dfAtom, at *dfForm) bool {
	v := d.v
	var inside []*dfForm // the cut is where one of them is positive
	switch a.name {
	case "polylog":
		inside = []*dfForm{v.sub(at, dfOneForm)}
	case "Ei", "Ci", "Chi", "GammaInc":
		inside = []*dfForm{v.neg(at)}
	case "arcsin", "arccos":
		inside = []*dfForm{v.sub(at, dfOneForm), v.sub(dfIntForm(-1), at)}
	case "arccosh":
		inside = []*dfForm{v.sub(dfOneForm, at)}
	default:
		if dfBesselKind(a.name) == 0 || dfBesselEntire(a.name, a.args[0]) {
			return false
		}
		inside = []*dfForm{v.neg(at)}
	}
	if !v.isReal(at) {
		return false
	}
	for _, u := range inside {
		if !u.isZero() && v.chooseSign(u) > 0 {
			return true
		}
	}
	return false
}

// callAtSpecial expands a function at a finite point where Taylor's series with the tabulated
// derivatives does not apply. It returns nil elsewhere.
func (d *dsEnv) callAtSpecial(a *dfAtom, s *dsSeries, at *dfForm, small *dsSeries) *dsSeries {
	v := d.v
	half := dfRatForm(dfHalfRat)
	switch a.name {
	case "floor":
		if q, ok := at.rat(); ok && q.IsInt() {
			if len(small.terms) == 0 {
				if len(small.err) > 0 {
					v.fail(dsOrder)
				}
				return d.constant(at)
			}
			if d.leadSign(small) < 0 {
				return d.constant(v.sub(at, dfOneForm))
			}
			return d.constant(at)
		}
		n, ok := v.floorOfConstant(at)
		if !ok {
			v.fail("the floor of a quantity at a singular point could not be decided")
		}
		return d.constant(dfRatForm(new(big.Rat).SetInt(n)))
	case "arcsin", "arccos":
		// arcsin(u) = pi/2 - 2*arcsin(sqrt((1 - u)/2)), arcsin(-u) = -arcsin(u).
		sign := int64(0)
		if at.isOne() {
			sign = 1
		} else if v.neg(at).isOne() {
			sign = -1
		}
		if sign == 0 {
			return nil
		}
		gap := d.scaled(d.sum(d.constant(dfOneForm), d.scaled(s, dfIntForm(-sign))), half)
		inner := d.callAt(&dfAtom{kind: dfCall, name: "arcsin", args: []*dfForm{dfZeroForm}}, nil, d.power(gap, dfHalfRat))
		quarter := v.scale(dfPiForm, dfHalfRat)
		arcsin := d.scaled(d.sum(d.constant(quarter), d.scaled(inner, dfIntForm(-2))), dfIntForm(sign))
		if a.name == "arcsin" {
			return arcsin
		}
		return d.sum(d.constant(quarter), d.negated(arcsin))
	case "arccosh":
		if !at.isOne() {
			return nil
		}
		gap := d.scaled(d.sum(s, d.rational(dfMinusOneRat)), half)
		return d.scaled(d.callAt(&dfAtom{kind: dfCall, name: "arcsinh", args: []*dfForm{dfZeroForm}}, nil, d.power(gap, dfHalfRat)), dfIntForm(2))
	case "Si", "Shi", "Ti_2":
		if !at.isZero() {
			return nil
		}
		return d.powerSeries(small, func(k int64) *dfForm {
			if k%2 == 0 {
				return dfZeroForm
			}
			c := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Mul(big.NewInt(k), new(big.Int).MulRange(1, k)))
			if a.name == "Ti_2" {
				c = big.NewRat(1, k*k)
			}
			if a.name != "Shi" && k%4 == 3 {
				c.Neg(c)
			}
			return dfRatForm(c)
		})
	case "polylog":
		n, ok := a.args[0].rat()
		if !ok || !n.IsInt() || !n.Num().IsInt64() || n.Num().Int64() < 2 {
			v.fail("a polylogarithm of an order that is not an integer stands at a singular point")
		}
		order := n.Num().Int64()
		switch {
		case at.isZero():
			return d.powerSeries(small, func(k int64) *dfForm {
				if k == 0 {
					return dfZeroForm
				}
				return dfRatForm(new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Exp(big.NewInt(k), big.NewInt(order), nil)))
			})
		case at.isOne():
			gap := d.negated(small)
			if order == 2 { // Li2(u) = pi^2/6 - log(u)*log(1 - u) - Li2(1 - u)
				if len(small.terms) == 0 {
					return d.constant(v.call("zeta", []*dfForm{dfIntForm(2)}))
				}
				return d.sum(d.constant(v.call("zeta", []*dfForm{dfIntForm(2)})),
					d.negated(d.times(d.log(s), d.log(gap))),
					d.negated(d.callAt(&dfAtom{kind: dfCall, name: "polylog", args: []*dfForm{dfIntForm(2), dfZeroForm}}, nil, gap)))
			}
			return d.sum(d.constant(v.call("zeta", []*dfForm{a.args[0]})), d.boundedBy(small))
		}
	case "besselj", "bessely", "besseli", "besselk":
		if !at.isZero() {
			return nil
		}
		return d.besselAtZero(a, small)
	case "Ei", "Ci", "Chi":
		if !at.isZero() {
			return nil
		}
		// gamma + log|u| + u + O(u^2), and without the odd terms for Ci and Chi.
		sign := d.leadSign(small)
		if sign < 0 && a.name != "Ei" {
			v.fail(a.name + " of a negative argument stands at a singular point")
		}
		out := d.sum(d.constant(v.eulerGamma()), d.log(d.scaled(small, dfIntForm(sign))))
		if a.name == "Ei" {
			return d.sum(out, d.powerSeries(small, func(k int64) *dfForm {
				if k == 0 {
					return dfZeroForm
				}
				return dfRatForm(new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Mul(big.NewInt(k), new(big.Int).MulRange(1, k))))
			}))
		}
		return d.sum(out, d.boundedBy(d.times(small, small)))
	case "GammaInc":
		if !at.isZero() {
			return nil
		}
		order := a.args[0]
		if order.isZero() { // E1(u) = -gamma - log(u) + O(u)
			return d.sum(d.constant(v.neg(v.eulerGamma())), d.negated(d.log(small)), d.boundedBy(small))
		}
		if q, ok := order.rat(); ok && q.Sign() < 0 && q.IsInt() {
			v.fail("an incomplete gamma function of a negative integer order stands at a singular point")
		}
		// Gamma(s) - u^s/s + O(u^(s+1)).
		lower := d.times(d.formPower(small, order), d.constant(v.inv(order)))
		return d.sum(d.constant(v.call("Gamma", []*dfForm{order})), d.negated(lower), d.boundedBy(d.times(lower, small)))
	}
	return nil
}

// formPower is s^r for an exponent that may hold parameters and s > 0.
func (d *dsEnv) formPower(s *dsSeries, r *dfForm) *dsSeries {
	if q, ok := r.rat(); ok {
		return d.power(s, q)
	}
	return d.exp(d.scaled(d.log(s), r))
}

// eulerGamma is Euler's constant as -Digamma(1), the spelling of the exact library: EulerGamma would
// be read back as a symbol.
func (v *dfEnv) eulerGamma() *dfForm {
	return v.neg(dfAtomForm(newDfAtom(dfCall, "Digamma", nil, dfOneForm), dfOneRat))
}

func (d *dsEnv) callAtInfinity(a *dfAtom, s *dsSeries) *dsSeries {
	v := d.v
	inverse := func(w *dsSeries) *dsSeries { return d.power(w, dfMinusOneRat) }
	quarter := v.scale(dfPiForm, dfHalfRat)
	fail := func() *dsSeries {
		v.fail(a.name + " of an argument that tends to infinity could not be expanded")
		return nil
	}
	argument := func(name string, w *dsSeries) *dsSeries {
		return d.callAt(&dfAtom{kind: dfCall, name: name, args: []*dfForm{dfZeroForm}}, nil, w)
	}
	switch a.name {
	case "erf", "erfi":
		w, imaginary := d.realOrImaginary(s)
		name := a.name
		if imaginary { // erf(i*w) = i*erfi(w), erfi(i*w) = i*erf(w)
			name = map[string]string{"erf": "erfi", "erfi": "erf"}[name]
		}
		square := d.times(w, w)
		if name == "erf" {
			square = d.negated(square)
		}
		tail := d.scaled(d.times(d.exp(square), inverse(w)), v.pow(dfPiForm, big.NewRat(-1, 2)))
		// 1 -+ 1/(2*w^2) + O(w^-4)
		w2 := inverse(d.times(w, w))
		sign := big.NewRat(-1, 2)
		if name == "erfi" {
			sign = dfHalfRat
		}
		tail = d.times(tail, d.sum(d.constant(dfOneForm), d.scaled(w2, dfRatForm(sign)), d.boundedBy(d.times(w2, w2))))
		out := tail
		if name == "erf" {
			// 7.12.1 holds for abs(ph w) < 3*pi/4 and erf is odd: both half-planes are covered.
			out = d.sum(d.constant(dfIntForm(d.realPartSign(w))), d.negated(tail))
		}
		if imaginary {
			out = d.scaled(out, dfImagUnit)
		}
		return out
	}
	if a.name == "polylog" {
		return d.polylogAtInfinity(a, s)
	}
	if !s.real {
		return d.complexIntegralsAtInfinity(a, s) // definite_local_complex.go
	}
	if dfBesselKind(a.name) != 0 {
		return d.besselAtInfinity(a, s)
	}
	sign := d.leadSign(s)
	size := d.scaled(s, dfIntForm(sign))
	switch a.name {
	case "arctan":
		return d.sum(d.constant(v.scale(quarter, big.NewRat(sign, 1))), d.negated(argument("arctan", inverse(s))))
	case "arcsinh": // log(w + sqrt(w^2 + 1)) for w > 0
		root := d.power(d.sum(d.times(s, s), d.constant(dfOneForm)), dfHalfRat)
		return d.scaled(d.log(d.sum(size, root)), dfIntForm(sign))
	case "arccosh":
		if sign < 0 {
			return fail()
		}
		root := d.power(d.sum(d.times(s, s), d.rational(dfMinusOneRat)), dfHalfRat)
		return d.log(d.sum(size, root))
	case "FresnelS", "FresnelC":
		return d.sum(d.rational(big.NewRat(sign, 2)), d.boundedBy(inverse(s)))
	case "Si":
		return d.sum(d.constant(v.scale(quarter, big.NewRat(sign, 1))), d.boundedBy(inverse(s)))
	case "Ci":
		if sign < 0 {
			return fail()
		}
		return d.boundedBy(inverse(s))
	case "Shi", "Chi":
		if sign < 0 && a.name == "Chi" {
			return fail()
		}
		tail := d.scaled(d.times(d.exp(size), inverse(size)), dfRatForm(big.NewRat(sign, 2)))
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(s))))
	case "Ei":
		if sign < 0 {
			return d.negated(d.callAtInfinity(&dfAtom{kind: dfCall, name: "GammaInc", args: []*dfForm{dfZeroForm, dfZeroForm}}, size))
		}
		tail := d.times(d.exp(s), inverse(s))
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(s))))
	case "GammaInc":
		if sign < 0 {
			return fail()
		}
		tail := d.times(d.exp(d.negated(s)), d.formPower(s, v.sub(a.args[0], dfOneForm)))
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(s))))
	case "Ti_2": // Ti2(w) = Ti2(1/w) + pi/2*log(w) for w > 0
		return d.scaled(d.sum(argument("Ti_2", inverse(size)), d.scaled(d.log(size), quarter)), dfIntForm(sign))
	case "Hypergeometric1F1":
		p, q := a.args[0], a.args[1]
		gammaRatio := func(top, bottom *dfForm) *dfForm {
			v.requirePositive(top)
			if r, ok := bottom.rat(); ok && r.IsInt() && r.Sign() <= 0 {
				return dfZeroForm
			}
			return v.div(v.call("Gamma", []*dfForm{top}), v.call("Gamma", []*dfForm{bottom}))
		}
		var tail *dsSeries
		if sign < 0 {
			c := gammaRatio(q, v.sub(q, p))
			if c.isZero() {
				return fail()
			}
			tail = d.scaled(d.formPower(size, v.neg(p)), c)
		} else {
			c := gammaRatio(q, p)
			if c.isZero() {
				return fail()
			}
			tail = d.scaled(d.times(d.exp(s), d.formPower(s, v.sub(p, q))), c)
		}
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(s))))
	case "Gamma": // exp((s - 1/2)*log(s) - s + log(2*pi)/2 + 1/(12*s) - ...), NIST Handbook 5.11.1
		if sign < 0 {
			return fail()
		}
		log, reciprocal := d.log(s), inverse(s)
		exponent := []*dsSeries{d.times(d.sum(s, d.rational(big.NewRat(-1, 2))), log), d.negated(s),
			d.constant(v.scale(v.log(v.scale(dfPiForm, big.NewRat(2, 1))), dfHalfRat))}
		power, square := reciprocal, d.times(reciprocal, reciprocal)
		for k := int64(1); k <= int64(d.keep); k++ {
			b, err := BernoulliNumber(int(2 * k))
			if err != nil {
				return fail()
			}
			exponent = append(exponent, d.scaled(power, dfRatForm(new(big.Rat).Quo(b, big.NewRat(2*k*(2*k-1), 1)))))
			power = d.times(power, square)
		}
		return d.exp(d.sum(append(exponent, d.boundedBy(power))...))
	}
	return fail()
}

// derivative is the derivative of u with respect to a symbol.
func (v *dfEnv) derivative(u *dfForm, name string) *dfForm {
	s := v.newSum()
	for _, t := range u.terms {
		for i, f := range t.f {
			if !f.a.hasSymbol(name) {
				continue
			}
			rest := dfRatForm(t.c)
			for j, g := range t.f {
				if j != i {
					rest = v.mul2(rest, dfAtomForm(g.a, g.e))
				}
			}
			s.addForm(v.mul2(rest, v.factorDerivative(f, name)), dfOneRat)
		}
	}
	return s.form()
}

func (v *dfEnv) factorDerivative(f dfFactor, name string) *dfForm {
	var inner *dfForm // the derivative of the value of the atom
	value := dfAtomForm(f.a, dfOneRat)
	switch f.a.kind {
	case dfSymbol:
		inner = dfOneForm
	case dfExp:
		inner = v.mul2(value, v.derivative(f.a.args[0], name))
	case dfBase:
		value = f.a.args[0]
		inner = v.derivative(value, name)
	default:
		place := len(f.a.args) - 1
		if dfIsEllipticFE(f.a.name) {
			place = 0
		}
		for i, u := range f.a.args {
			if i != place && u.hasSymbol(name) {
				v.fail("a parameter of " + f.a.name + " depends on the variable")
			}
		}
		outer, ok := v.callDerivative(f.a.name, f.a.args)
		if !ok {
			v.fail("the derivative of " + f.a.name + " is not known")
		}
		inner = v.mul2(outer, v.derivative(f.a.args[place], name))
	}
	if f.e.Cmp(dfOneRat) == 0 {
		return inner
	}
	lower := new(big.Rat).Sub(f.e, dfOneRat)
	var outer *dfForm
	if f.a.kind == dfBase {
		outer = v.pow(value, lower)
	} else {
		outer = dfAtomForm(f.a, lower)
	}
	return v.scale(v.mul2(outer, inner), f.e)
}
