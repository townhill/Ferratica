package polynomial

import (
	"math/big"
	"sort"
	"strings"
	"time"

	"ferratica/ast"
)

// The normal form behind the improper, parametric and iterated definite integrals
// (definite_improper.go). An antiderivative is substituted at a bound, expanded around a singular
// point, tested for zero and printed; the simplifier used elsewhere rewrites sin(y) and cos(y) in
// tan(y/2), which has no value at y = pi, and merges radicals across branch cuts. This form does
// neither.
//
// A dfForm is a sum of terms. A term is a rational number times a product of atoms with rational
// exponents: the primes (for radicals of rationals), -1 with a fractional exponent (so i is
// (-1)^(1/2)), symbols, exp of a form, a power of a form that is not a product, and calls of named
// functions whose arguments are forms.
//
// Every rewrite is an identity of the principal values (Corless and Jeffrey, The Unwinding Number:
// the branch is -pi < arg <= pi) for real values of the symbols, wherever both sides are defined:
//
//   - u^r*u^s = u^(r+s) for all rational r and s;
//   - (u*v)^r = u^r*v^r only when u is positive, which dfEnv.positive must establish;
//   - (u^s)^r = u^(r*s) only for an integer r, a positive u, or -1 < s <= 1;
//   - log(u*v) = log(u) + log(v) only when u is positive;
//   - exp(r*log(u)) = u^r for a rational r, which is the definition of the power;
//   - the values of the trigonometric functions at rational multiples of pi, their shifts by
//     multiples of pi/2 and their parity (definite_form_calls.go).

type dfKind int

const (
	dfMinusOne dfKind = iota
	dfPrime           // a positive integer, prime unless it is too large to factor
	dfSymbol
	dfExp  // exp(args[0])
	dfBase // args[0], raised to the exponent of the factor
	dfCall // name(args...)
)

type dfAtom struct {
	key  string
	kind dfKind
	name string
	n    *big.Int
	args []*dfForm
}

type dfFactor struct {
	a *dfAtom
	e *big.Rat
}

type dfTerm struct {
	c *big.Rat
	f []dfFactor // sorted by atom key, no exponent 0, at most one dfExp
}

type dfForm struct {
	terms []dfTerm // in order of first appearance, no coefficient 0, distinct products
	k     string
}

// dfAbort ends a computation that the form cannot carry out: a division by zero, a construct it does
// not know, or the work limit. Entry points recover it (dfTry).
type dfAbort struct{ why string }

const (
	dfWorkLimit  = 6000000
	dfTermLimit  = 600
	dfPowerLimit = 64
)

// dfEnv carries the facts about the symbols that branch rewrites may use, and the work counter.
type dfEnv struct {
	facts *dfFacts
	work  int
	until time.Time      // when the computation has to end, like the work limit; zero for no such time
	ticks int            // calls of tick, for a look at the clock now and then
	depth int            // recursion guard of the sign rules
	chain int            // the number of facts combined so far (linearSign)
	signs map[string]int // signs of constants, which do not depend on the facts
	// complexSymbols says that a symbol stands for a complex number unless realNames holds it
	// (assumption_rewrite.go). Otherwise every symbol is real, as in a definite integral.
	complexSymbols bool
	realNames      map[string]bool
	// readLiterals: a complex literal such as i is read, as an antiderivative holds it. Elsewhere it ends the reading:
	// the integrator would otherwise get (-1)^(1/5) for exp(i*pi/5), which its fields do not invert.
	readLiterals bool
	// integerNames holds the symbols that stand for an integer (definite_integers.go).
	integerNames map[string]bool
	// keepAbs: abs(c) of a constant with an undecided sign stays, where an integral states a condition.
	keepAbs bool
}

// realSymbol reports whether the symbol stands for a real number.
func (v *dfEnv) realSymbol(name string) bool {
	return !v.complexSymbols || name == "pi" || v.realNames[name]
}

func newDfEnv() *dfEnv { return &dfEnv{facts: &dfFacts{}, signs: map[string]int{}} }

func (v *dfEnv) fail(why string) { panic(dfAbort{why}) }

func (v *dfEnv) tick(n int) {
	v.work += n
	if v.work > dfWorkLimit {
		v.fail("the expression is too large to analyse")
	}
	if v.ticks++; v.ticks&63 == 0 && !v.until.IsZero() && time.Now().After(v.until) {
		v.fail("the time is over")
	}
}

// dfTry runs f and reports the reason of an abort.
func dfTry(f func()) (why string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if a, isAbort := r.(dfAbort); isAbort {
				why, ok = a.why, false
				return
			}
			panic(r)
		}
	}()
	f()
	return "", true
}

func dfAtomKey(kind dfKind, name string, n *big.Int, args []*dfForm) string {
	var b strings.Builder
	switch kind {
	case dfMinusOne:
		return "0#"
	case dfPrime:
		return "1#" + n.String()
	case dfSymbol:
		return "2#" + name
	case dfExp:
		b.WriteString("3#exp(")
	case dfBase:
		b.WriteString("4#(")
	case dfCall:
		b.WriteString("5#" + name + "(")
	}
	for i, a := range args {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(a.key())
	}
	b.WriteByte(')')
	return b.String()
}

func newDfAtom(kind dfKind, name string, n *big.Int, args ...*dfForm) *dfAtom {
	return &dfAtom{key: dfAtomKey(kind, name, n, args), kind: kind, name: name, n: n, args: args}
}

var (
	dfOneRat      = big.NewRat(1, 1)
	dfMinusOneRat = big.NewRat(-1, 1)
	dfHalfRat     = big.NewRat(1, 2)
	dfMinusAtom   = newDfAtom(dfMinusOne, "", nil)
	dfPiAtom      = newDfAtom(dfSymbol, "pi", nil)
	dfZeroForm    = &dfForm{k: "0"}
	dfOneForm     = dfRatForm(big.NewRat(1, 1))
	dfImagUnit    = dfAtomForm(dfMinusAtom, dfHalfRat)
	dfPiForm      = dfAtomForm(dfPiAtom, dfOneRat)
)

func dfRatForm(q *big.Rat) *dfForm {
	if q.Sign() == 0 {
		return dfZeroForm
	}
	u := &dfForm{terms: []dfTerm{{c: new(big.Rat).Set(q)}}}
	u.key()
	return u
}

func dfIntForm(n int64) *dfForm { return dfRatForm(big.NewRat(n, 1)) }

func dfAtomForm(a *dfAtom, e *big.Rat) *dfForm {
	if e.Sign() == 0 {
		return dfOneForm
	}
	u := &dfForm{terms: []dfTerm{{c: big.NewRat(1, 1), f: []dfFactor{{a, e}}}}}
	u.key()
	return u
}

func dfTermForm(t dfTerm) *dfForm {
	if t.c.Sign() == 0 {
		return dfZeroForm
	}
	return &dfForm{terms: []dfTerm{t}}
}

func dfSymbolForm(name string) *dfForm {
	return dfAtomForm(newDfAtom(dfSymbol, name, nil), dfOneRat)
}

func (t dfTerm) productKey() string {
	if len(t.f) == 0 {
		return ""
	}
	var b strings.Builder
	for _, f := range t.f {
		b.WriteString(f.a.key)
		if f.e.Cmp(dfOneRat) != 0 {
			b.WriteByte('^')
			b.WriteString(f.e.RatString())
		}
		b.WriteByte('*')
	}
	return b.String()
}

func (u *dfForm) key() string {
	if u.k != "" {
		return u.k
	}
	parts := make([]string, len(u.terms))
	for i, t := range u.terms {
		parts[i] = t.productKey() + t.c.RatString()
	}
	sort.Strings(parts)
	u.k = strings.Join(parts, "+")
	if u.k == "" {
		u.k = "0"
	}
	return u.k
}

func (u *dfForm) isZero() bool { return len(u.terms) == 0 }

func (u *dfForm) equal(w *dfForm) bool { return u == w || u.key() == w.key() }

// rat is u as a rational number.
func (u *dfForm) rat() (*big.Rat, bool) {
	switch {
	case len(u.terms) == 0:
		return new(big.Rat), true
	case len(u.terms) == 1 && len(u.terms[0].f) == 0:
		return u.terms[0].c, true
	}
	return nil, false
}

func (u *dfForm) isOne() bool {
	q, ok := u.rat()
	return ok && q.Cmp(dfOneRat) == 0
}

// atom is u when it is one atom to the power 1.
func (u *dfForm) atom() (*dfAtom, bool) {
	if len(u.terms) == 1 && len(u.terms[0].f) == 1 && u.terms[0].c.Cmp(dfOneRat) == 0 &&
		u.terms[0].f[0].e.Cmp(dfOneRat) == 0 {
		return u.terms[0].f[0].a, true
	}
	return nil, false
}

// dfSum collects terms in order of first appearance.
type dfSum struct {
	v     *dfEnv
	order []string
	at    map[string]*dfTerm
}

func (v *dfEnv) newSum() *dfSum { return &dfSum{v: v, at: map[string]*dfTerm{}} }

func (s *dfSum) add(t dfTerm, scale *big.Rat) {
	s.v.tick(1 + len(t.f))
	k := t.productKey()
	if have, ok := s.at[k]; ok {
		have.c = new(big.Rat).Add(have.c, new(big.Rat).Mul(t.c, scale))
		return
	}
	s.at[k] = &dfTerm{c: new(big.Rat).Mul(t.c, scale), f: t.f}
	s.order = append(s.order, k)
	if len(s.order) > 8*dfTermLimit {
		s.v.fail("the expression has too many terms to analyse")
	}
}

func (s *dfSum) addForm(u *dfForm, scale *big.Rat) {
	for _, t := range u.terms {
		s.add(t, scale)
	}
}

func (s *dfSum) form() *dfForm {
	out := &dfForm{}
	for _, k := range s.order {
		if t := s.at[k]; t.c.Sign() != 0 {
			out.terms = append(out.terms, *t)
		}
	}
	return out
}

func (v *dfEnv) add(us ...*dfForm) *dfForm {
	s := v.newSum()
	for _, u := range us {
		s.addForm(u, dfOneRat)
	}
	return s.form()
}

func (v *dfEnv) sub(u, w *dfForm) *dfForm {
	s := v.newSum()
	s.addForm(u, dfOneRat)
	s.addForm(w, dfMinusOneRat)
	return s.form()
}

func (v *dfEnv) scale(u *dfForm, q *big.Rat) *dfForm {
	if q.Sign() == 0 {
		return dfZeroForm
	}
	if q.Cmp(dfOneRat) == 0 {
		return u
	}
	out := &dfForm{terms: make([]dfTerm, len(u.terms))}
	for i, t := range u.terms {
		out.terms[i] = dfTerm{c: new(big.Rat).Mul(t.c, q), f: t.f}
	}
	return out
}

func (v *dfEnv) neg(u *dfForm) *dfForm { return v.scale(u, dfMinusOneRat) }

func (v *dfEnv) mul(us ...*dfForm) *dfForm {
	out := dfOneForm
	for _, u := range us {
		out = v.mul2(out, u)
	}
	return out
}

func (v *dfEnv) mul2(u, w *dfForm) *dfForm {
	if u.isZero() || w.isZero() {
		return dfZeroForm
	}
	if q, ok := u.rat(); ok {
		return v.scale(w, q)
	}
	if q, ok := w.rat(); ok {
		return v.scale(u, q)
	}
	if len(u.terms)*len(w.terms) > 16*dfTermLimit {
		v.fail("the expression has too many terms to analyse")
	}
	s := v.newSum()
	for _, a := range u.terms {
		for _, b := range w.terms {
			t, rest := v.mulTerms(a, b)
			if rest == nil {
				s.add(t, dfOneRat)
				continue
			}
			s.addForm(v.mul2(dfTermForm(t), rest), dfOneRat)
		}
	}
	return s.form()
}

// mulTerms multiplies two terms. A product may stop being a term: a power of a sum whose exponent
// becomes a positive integer is expanded, and exp(a)*exp(b) = exp(a + b) may fold. Such factors are
// returned apart, as a form to multiply the term with.
func (v *dfEnv) mulTerms(a, b dfTerm) (dfTerm, *dfForm) {
	v.tick(1 + len(a.f) + len(b.f))
	out := dfTerm{c: new(big.Rat).Mul(a.c, b.c)}
	var rest *dfForm
	extra := func(u *dfForm) {
		if rest == nil {
			rest = u
		} else {
			rest = v.mul2(rest, u)
		}
	}
	var expo *dfForm // the sum of the arguments of the exponentials met so far
	expoCount := 0
	var expoFactor dfFactor
	push := func(f dfFactor, merged bool) {
		if f.e.Sign() == 0 {
			return
		}
		switch f.a.kind {
		case dfExp:
			arg := f.a.args[0]
			if f.e.Cmp(dfOneRat) != 0 {
				arg = v.scale(arg, f.e)
			}
			if expo == nil {
				expo, expoFactor = arg, f
			} else {
				expo = v.add(expo, arg)
			}
			expoCount++
			return
		case dfMinusOne, dfPrime:
			if merged {
				c, e := v.settleConstantPower(f.a, f.e)
				out.c.Mul(out.c, c)
				if e.Sign() == 0 {
					return
				}
				f = dfFactor{f.a, e}
			}
		case dfCall:
			if f.a.name == dfParityName {
				if f.e = dfParityExponent(f.e); f.e.Sign() == 0 {
					return
				}
			}
		case dfBase:
			if f.e.IsInt() && (merged || f.e.Sign() > 0) {
				extra(v.powInt(f.a.args[0], f.e.Num().Int64()))
				return
			}
		}
		out.f = append(out.f, f)
	}
	i, j := 0, 0
	for i < len(a.f) || j < len(b.f) {
		switch {
		case j >= len(b.f) || (i < len(a.f) && a.f[i].a.key < b.f[j].a.key):
			push(a.f[i], false)
			i++
		case i >= len(a.f) || b.f[j].a.key < a.f[i].a.key:
			push(b.f[j], false)
			j++
		default:
			if a.f[i].a.kind == dfExp {
				push(a.f[i], false)
				push(b.f[j], false)
			} else {
				push(dfFactor{a.f[i].a, new(big.Rat).Add(a.f[i].e, b.f[j].e)}, true)
			}
			i++
			j++
		}
	}
	if expoCount == 1 {
		out.f = append(out.f, expoFactor)
		sort.Slice(out.f, func(i, j int) bool { return out.f[i].a.key < out.f[j].a.key })
	} else if expoCount > 1 {
		extra(v.exp(expo))
	}
	if t, u, changed := v.mergeOppositeBases(out); changed {
		out = t
		extra(u)
	}
	return out, rest
}

// mergeOppositeBases rewrites a^n with an integer n beside (-a)^r as (-1)^n*(-a)^(n+r): powInt
// writes a sum with a positive leading term, and a radical keeps the sign of its radicand.
func (v *dfEnv) mergeOppositeBases(t dfTerm) (dfTerm, *dfForm, bool) {
	hasRadical := false
	for _, f := range t.f {
		hasRadical = hasRadical || f.a.kind == dfBase && !f.e.IsInt()
	}
	if !hasRadical || len(t.f) < 2 {
		return t, nil, false
	}
	for i, f := range t.f {
		if !f.e.IsInt() || f.a.kind != dfBase && f.a.kind != dfSymbol && f.a.kind != dfCall {
			continue
		}
		opposite := newDfAtom(dfBase, "", nil, v.neg(f.a.base()))
		for j, g := range t.f {
			if j == i || g.a.kind != dfBase || g.e.IsInt() || g.a.key != opposite.key {
				continue
			}
			out := dfTerm{c: new(big.Rat).Set(t.c)}
			if f.e.Num().Bit(0) == 1 {
				out.c.Neg(out.c)
			}
			for k, h := range t.f {
				switch k {
				case i:
				case j:
					out.f = append(out.f, dfFactor{g.a, new(big.Rat).Add(g.e, f.e)})
				default:
					out.f = append(out.f, h)
				}
			}
			return out, dfOneForm, true
		}
	}
	return t, nil, false
}

// settleConstantPower writes p^e (p a prime or -1) as c*p^e' with 0 <= e' < 1.
func (v *dfEnv) settleConstantPower(a *dfAtom, e *big.Rat) (*big.Rat, *big.Rat) {
	whole := new(big.Int).Div(e.Num(), e.Denom()) // the floor, as the denominator is positive
	frac := new(big.Rat).Sub(e, new(big.Rat).SetInt(whole))
	if a.kind == dfMinusOne {
		if whole.Bit(0) == 1 {
			return big.NewRat(-1, 1), frac
		}
		return big.NewRat(1, 1), frac
	}
	if !whole.IsInt64() || whole.Int64() > 4096 || whole.Int64() < -4096 {
		v.fail("a power of a number is too large")
	}
	return dfRatPowInt(new(big.Rat).SetInt(a.n), whole.Int64()), frac
}

func dfRatPowInt(q *big.Rat, n int64) *big.Rat {
	abs := n
	if abs < 0 {
		abs = -abs
	}
	e := big.NewInt(abs)
	num, den := new(big.Int).Exp(q.Num(), e, nil), new(big.Int).Exp(q.Denom(), e, nil)
	if n < 0 {
		num, den = den, num
	}
	return new(big.Rat).SetFrac(num, den)
}

// ratPower is q^r for a positive rational q, in primes.
func (v *dfEnv) ratPower(q, r *big.Rat) *dfForm {
	if q.Cmp(dfOneRat) == 0 {
		return dfOneForm
	}
	out := dfTerm{c: big.NewRat(1, 1)}
	for _, part := range []struct {
		n    *big.Int
		sign int64
	}{{q.Num(), 1}, {q.Denom(), -1}} {
		for _, pf := range v.factorInteger(part.n) {
			a := newDfAtom(dfPrime, "", pf.p)
			c, e := v.settleConstantPower(a, new(big.Rat).Mul(big.NewRat(part.sign*pf.k, 1), r))
			out.c.Mul(out.c, c)
			if e.Sign() != 0 {
				out.f = append(out.f, dfFactor{a, e})
			}
		}
	}
	sort.Slice(out.f, func(i, j int) bool { return out.f[i].a.key < out.f[j].a.key })
	return dfTermForm(out)
}

type dfPrimePower struct {
	p *big.Int
	k int64
}

// factorInteger factors a positive integer by trial division up to 2^16. A cofactor that may be
// composite is kept whole: it then stands for itself as one atom, which is correct and only misses
// simplifications.
func (v *dfEnv) factorInteger(n *big.Int) []dfPrimePower {
	var out []dfPrimePower
	rest := new(big.Int).Set(n)
	q, r := new(big.Int), new(big.Int)
	for p := int64(2); p < 1<<16 && rest.Cmp(big.NewInt(1)) > 0; p++ {
		bp := big.NewInt(p)
		if new(big.Int).Mul(bp, bp).Cmp(rest) > 0 {
			break
		}
		var k int64
		for q.QuoRem(rest, bp, r); r.Sign() == 0; q.QuoRem(rest, bp, r) {
			rest.Set(q)
			k++
		}
		if k > 0 {
			out = append(out, dfPrimePower{bp, k})
		}
	}
	v.tick(64)
	if rest.Cmp(big.NewInt(1)) > 0 {
		out = append(out, dfPrimePower{rest, 1})
	}
	return out
}

func (v *dfEnv) inv(u *dfForm) *dfForm { return v.powInt(u, -1) }

func (v *dfEnv) div(u, w *dfForm) *dfForm { return v.mul2(u, v.inv(w)) }

// powInt is u^n. A sum to a negative power has its common factors and its rational content taken
// out, so that equal denominators are written alike.
func (v *dfEnv) powInt(u *dfForm, n int64) *dfForm {
	switch {
	case n == 0:
		return dfOneForm
	case n == 1:
		return u
	case u.isZero():
		if n < 0 {
			v.fail("division by zero")
		}
		return dfZeroForm
	}
	if q, ok := u.rat(); ok {
		if n > 4096 || n < -4096 || (q.Num().BitLen()+q.Denom().BitLen())*max(int(n), int(-n)) > 1<<16 {
			v.fail("a power of a number is too large")
		}
		return dfRatForm(dfRatPowInt(q, n))
	}
	if len(u.terms) == 1 && n <= 4096 && n >= -4096 && (u.terms[0].c.Num().BitLen()+u.terms[0].c.Denom().BitLen())*max(int(n), int(-n)) <= 1<<16 {
		return v.termPowInt(u.terms[0], n) // a sum in it meets the limit below
	}
	if n > dfPowerLimit || n < -dfPowerLimit {
		v.fail("an exponent is too large")
	}
	if n > 0 {
		out := u
		for i := int64(1); i < n; i++ {
			out = v.mul2(out, u)
			if len(out.terms) > dfTermLimit {
				v.fail("the expression has too many terms to analyse")
			}
		}
		return out
	}
	m, s := v.splitContent(u, func(dfFactor) bool { return true })
	if len(s.terms) == 1 {
		return v.mul2(v.termPowInt(m, n), v.termPowInt(s.terms[0], n))
	}
	if w, c, ok := v.perfectSquare(s); ok {
		return v.mul2(v.termPowInt(m, n), v.mul2(v.powInt(c, n), v.powInt(w, 2*n)))
	}
	return v.mul2(v.termPowInt(m, n), dfAtomForm(newDfAtom(dfBase, "", nil, s), big.NewRat(n, 1)))
}

func (v *dfEnv) termPowInt(t dfTerm, n int64) *dfForm {
	out := dfTerm{c: dfRatPowInt(t.c, n)}
	rest := dfOneForm
	for _, f := range t.f {
		e := new(big.Rat).Mul(f.e, big.NewRat(n, 1))
		switch f.a.kind {
		case dfMinusOne, dfPrime:
			k, e2 := v.settleConstantPower(f.a, e)
			out.c.Mul(out.c, k)
			if e2.Sign() != 0 {
				out.f = append(out.f, dfFactor{f.a, e2})
			}
		case dfExp:
			rest = v.mul2(rest, v.exp(v.scale(f.a.args[0], e)))
		case dfBase:
			if e.IsInt() && (e.Sign() > 0 || !f.e.IsInt()) {
				rest = v.mul2(rest, v.powInt(f.a.args[0], e.Num().Int64()))
				continue
			}
			out.f = append(out.f, dfFactor{f.a, e})
		default:
			if f.a.kind == dfCall && f.a.name == dfParityName {
				if e = dfParityExponent(e); e.Sign() == 0 {
					continue
				}
			}
			out.f = append(out.f, dfFactor{f.a, e})
		}
	}
	return v.mul2(dfTermForm(out), rest)
}

// splitContent writes u = m*s, where the term m holds the rational content of u, with the sign of
// its leading term, and the factors common to all terms that take allows, each with its least
// exponent. A factor with a negative exponent in some term is common to all of them.
func (v *dfEnv) splitContent(u *dfForm, take func(dfFactor) bool) (dfTerm, *dfForm) {
	num, den := new(big.Int), big.NewInt(1)
	for _, t := range u.terms {
		num.GCD(nil, nil, num, new(big.Int).Abs(t.c.Num()))
		g := new(big.Int).GCD(nil, nil, den, t.c.Denom())
		den.Mul(den, new(big.Int).Quo(t.c.Denom(), g))
	}
	m := dfTerm{c: new(big.Rat).SetFrac(num, den)}
	least := map[string]dfFactor{}
	count := map[string]int{}
	for _, t := range u.terms {
		for _, f := range t.f {
			switch f.a.kind {
			case dfExp, dfPrime, dfMinusOne:
				continue
			}
			count[f.a.key]++
			if have, ok := least[f.a.key]; !ok || f.e.Cmp(have.e) < 0 {
				least[f.a.key] = f
			}
		}
	}
	for k, f := range least {
		if (count[k] == len(u.terms) || f.e.Sign() < 0) && take(f) {
			m.f = append(m.f, f)
		}
	}
	sort.Slice(m.f, func(i, j int) bool { return m.f[i].a.key < m.f[j].a.key })
	if dfLeadingTerm(u).c.Sign() < 0 {
		m.c.Neg(m.c)
	}
	if len(m.f) == 0 && m.c.Cmp(dfOneRat) == 0 {
		return m, u
	}
	inverse := dfTerm{c: new(big.Rat).Inv(m.c)}
	for _, f := range m.f {
		inverse.f = append(inverse.f, dfFactor{f.a, new(big.Rat).Neg(f.e)})
	}
	return m, v.mul2(u, dfTermForm(inverse))
}

// dfLeadingTerm is the term whose sign fixes the sign of a sum: the one with the greatest key, so
// that symbols and calls come before constants. It depends on the value only, not on the order of
// the terms.
func dfLeadingTerm(u *dfForm) dfTerm {
	best, bestKey := u.terms[0], u.terms[0].productKey()
	for _, t := range u.terms[1:] {
		if k := t.productKey(); k > bestKey {
			best, bestKey = t, k
		}
	}
	return best
}

// pow is the principal power u^r.
func (v *dfEnv) pow(u *dfForm, r *big.Rat) *dfForm {
	if r.IsInt() {
		if !r.Num().IsInt64() {
			v.fail("an exponent is too large")
		}
		return v.powInt(u, r.Num().Int64())
	}
	if u.isZero() {
		if r.Sign() < 0 {
			v.fail("division by zero")
		}
		return dfZeroForm
	}
	if len(u.terms) == 1 {
		return v.termPow(u.terms[0], r)
	}
	if v.isReal(u) && v.sign(u) < 0 {
		return v.mul2(v.minusOnePower(r), v.pow(v.neg(u), r))
	}
	m, s := v.splitContent(u, func(f dfFactor) bool { return v.positive(dfAtomForm(f.a, f.e)) })
	// The sign stays with the sum: (-u)^r is not (-1)^r*u^r.
	if m.c.Sign() < 0 {
		m.c.Neg(m.c)
		s = v.neg(s)
	}
	outer := v.ratPower(m.c, r)
	for _, f := range m.f {
		outer = v.mul2(outer, v.positivePower(f, r))
	}
	if len(s.terms) == 1 {
		return v.mul2(outer, v.termPow(s.terms[0], r))
	}
	if w, c, ok := v.perfectSquare(s); ok && v.isRealShape(w) && (!v.complexSymbols || v.isReal(w)) && v.positive(c) {
		size := v.call("abs", []*dfForm{w}) // (w^2)^r = abs(w)^(2*r) for a real w
		return v.mul2(outer, v.mul2(v.pow(c, r), v.pow(size, new(big.Rat).Add(r, r))))
	}
	return v.mul2(outer, dfAtomForm(newDfAtom(dfBase, "", nil, s), r))
}

// perfectSquare writes a sum that is quadratic in a symbol, with discriminant 0, as c*w^2.
func (v *dfEnv) perfectSquare(u *dfForm) (w, c *dfForm, ok bool) {
	if len(u.terms) < 3 || len(u.terms) > 10 {
		return nil, nil, false
	}
	names := map[string]bool{}
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfSymbol {
				names[f.a.name] = true
			}
		}
	}
	for _, name := range dfSortedNames(names) {
		p, polynomial := v.polynomialIn(u, name)
		if !polynomial || len(p) != 3 {
			continue
		}
		if !v.sub(v.mul2(p[1], p[1]), v.scale(v.mul2(p[0], p[2]), big.NewRat(4, 1))).isZero() {
			return nil, nil, false // it is no square, whichever symbol is looked at
		}
		// c2*x^2 + c1*x + c0 = (2*c2*x + c1)^2/(4*c2)
		w = v.add(v.scale(v.mul2(p[2], dfSymbolForm(name)), big.NewRat(2, 1)), p[1])
		m, s := v.splitContent(w, func(dfFactor) bool { return true })
		if len(s.terms) < 2 {
			return nil, nil, false
		}
		c = v.div(v.mul2(dfTermForm(m), dfTermForm(m)), v.scale(p[2], big.NewRat(4, 1)))
		return s, c, true
	}
	return nil, nil, false
}

// minusOnePower is (-1)^r = exp(i*pi*r).
func (v *dfEnv) minusOnePower(r *big.Rat) *dfForm {
	c, e := v.settleConstantPower(dfMinusAtom, r)
	t := dfTerm{c: c}
	if e.Sign() != 0 {
		t.f = []dfFactor{{dfMinusAtom, e}}
	}
	return dfTermForm(t)
}

// atomBase is the value an atom stands for at exponent 1.
func (a *dfAtom) base() *dfForm {
	if a.kind == dfBase {
		return a.args[0]
	}
	return dfAtomForm(a, dfOneRat)
}

// positivePower is (a^e)^r for a factor a^e known to be positive.
func (v *dfEnv) positivePower(f dfFactor, r *big.Rat) *dfForm {
	er := new(big.Rat).Mul(f.e, r)
	switch f.a.kind {
	case dfPrime:
		return v.ratPower(new(big.Rat).SetInt(f.a.n), er)
	case dfExp:
		return v.exp(v.scale(f.a.args[0], er))
	}
	// If a is positive, (a^e)^r = a^(e*r). Otherwise a is real and e even, and the value is
	// |a|^(e*r): (-a)^(e*r) for a negative a, a^(e*r) for an even integer e*r, and (a^2)^(e*r/2) when
	// the sign is open.
	base := f.a.base()
	switch v.sign(base) {
	case 1:
		if er.IsInt() || f.a.kind != dfBase {
			return v.powOfAtom(f.a, er)
		}
		return dfAtomForm(f.a, er)
	case -1:
		return v.negatedPower(f.a, er)
	}
	half := new(big.Rat).Mul(er, dfHalfRat)
	if half.IsInt() {
		return v.powOfAtom(f.a, er)
	}
	square := v.powInt(base, 2)
	if len(square.terms) == 1 {
		// The square of a product: (a^2)^(e*r/2) as one radical.
		return dfAtomForm(newDfAtom(dfBase, "", nil, square), half)
	}
	return dfAtomForm(newDfAtom(dfBase, "", nil, square), half)
}

// negatedPower is (-a)^e for an atom with a negative value.
func (v *dfEnv) negatedPower(a *dfAtom, e *big.Rat) *dfForm {
	w := v.neg(a.base())
	if a.kind == dfBase || e.IsInt() {
		return v.pow(w, e)
	}
	return dfAtomForm(newDfAtom(dfBase, "", nil, w), e)
}

// negatedLog is log(-a) for an atom with a negative value.
func (v *dfEnv) negatedLog(a *dfAtom) *dfForm {
	w := v.neg(a.base())
	if a.kind == dfBase {
		return v.log(w)
	}
	return v.logAtom(w)
}

// powOfAtom is a^e where the value of a is that of a single atom.
func (v *dfEnv) powOfAtom(a *dfAtom, e *big.Rat) *dfForm {
	if a.kind == dfBase && e.IsInt() {
		return v.powInt(a.args[0], e.Num().Int64())
	}
	return dfAtomForm(a, e)
}

func (v *dfEnv) termPow(t dfTerm, r *big.Rat) *dfForm {
	out := v.ratPower(new(big.Rat).Abs(t.c), r)
	rest := dfTerm{c: big.NewRat(int64(t.c.Sign()), 1)}
	for _, f := range t.f {
		if f.a.kind == dfMinusOne {
			rest.f = append(rest.f, f)
			continue
		}
		u := dfAtomForm(f.a, f.e)
		switch v.sign(u) {
		case 1:
			out = v.mul2(out, v.positivePower(f, r))
		case -1:
			rest.c.Neg(rest.c)
			// -a^e = (-a)^e for a negative real a and an odd e.
			out = v.mul2(out, v.negatedPower(f.a, new(big.Rat).Mul(f.e, r)))
		default:
			rest.f = append(rest.f, f)
		}
	}
	switch {
	case len(rest.f) == 0 && rest.c.Sign() > 0:
		return out
	case len(rest.f) == 0:
		return v.mul2(out, v.minusOnePower(r))
	case len(rest.f) == 1 && rest.f[0].a.kind == dfMinusOne:
		// (-1)^e has the argument pi*e, and -(-1)^e = (-1)^(e-1), as 0 < e < 1.
		e := new(big.Rat).Set(rest.f[0].e)
		if rest.c.Sign() < 0 {
			e.Sub(e, dfOneRat)
		}
		return v.mul2(out, v.minusOnePower(e.Mul(e, r)))
	case len(rest.f) == 1 && rest.c.Sign() > 0:
		f := rest.f[0]
		// An exponential that is not positive keeps its own atom under the root: exp(z)^(1/2) is not
		// exp(z/2) for every complex z, and mulTerms joins the exponents of dfExp atoms.
		if f.a.kind != dfExp && f.e.Cmp(dfMinusOneRat) > 0 && f.e.Cmp(dfOneRat) <= 0 {
			return v.mul2(out, dfAtomForm(f.a, new(big.Rat).Mul(f.e, r)))
		}
	}
	return v.mul2(out, dfAtomForm(newDfAtom(dfBase, "", nil, dfTermForm(rest)), r))
}

// isImaginaryPi reports whether t is a rational multiple of i*pi.
func (t dfTerm) isImaginaryPi() bool {
	return len(t.f) == 2 && t.f[0].a.kind == dfMinusOne && t.f[0].e.Cmp(dfHalfRat) == 0 &&
		t.f[1].a.key == dfPiAtom.key && t.f[1].e.Cmp(dfOneRat) == 0
}

// exp is exp(u): rational multiples of logarithms and of i*pi are folded into powers.
func (v *dfEnv) exp(u *dfForm) *dfForm {
	out := dfOneForm
	if rest, parity, ok := v.takeWholeTurns(u, dfImagUnit, 2); ok {
		u, out = rest, parity
	}
	arg := &dfForm{}
	for _, t := range u.terms {
		switch {
		case len(t.f) == 1 && t.f[0].a.kind == dfCall && t.f[0].a.name == "log" && t.f[0].e.Cmp(dfOneRat) == 0:
			out = v.mul2(out, v.pow(t.f[0].a.args[0], t.c))
		case t.isImaginaryPi():
			out = v.mul2(out, v.minusOnePower(t.c))
		default:
			arg.terms = append(arg.terms, t)
		}
	}
	if arg.isZero() {
		return out
	}
	return v.mul2(out, dfAtomForm(newDfAtom(dfExp, "", nil, arg), dfOneRat))
}

// log is the principal logarithm of u.
func (v *dfEnv) log(u *dfForm) *dfForm {
	if u.isZero() {
		v.fail("the logarithm of zero")
	}
	imaginary := func(e *big.Rat) *dfForm { return v.scale(v.mul2(dfImagUnit, dfPiForm), e) }
	if len(u.terms) == 1 {
		t := u.terms[0]
		out := v.logRat(new(big.Rat).Abs(t.c))
		rest := dfTerm{c: big.NewRat(int64(t.c.Sign()), 1)}
		for _, f := range t.f {
			w := dfAtomForm(f.a, f.e)
			if f.a.kind == dfMinusOne || v.sign(w) == 0 {
				rest.f = append(rest.f, f)
				continue
			}
			if v.sign(w) < 0 {
				// log(-a^e) = e*log(-a) for a negative real a and an odd e.
				rest.c.Neg(rest.c)
				out = v.add(out, v.scale(v.negatedLog(f.a), f.e))
				continue
			}
			switch f.a.kind {
			case dfExp:
				out = v.add(out, v.scale(f.a.args[0], f.e))
			case dfPrime:
				out = v.add(out, v.scale(v.logAtom(dfRatForm(new(big.Rat).SetInt(f.a.n))), f.e))
			default:
				base := f.a.base()
				switch v.sign(base) {
				case 1:
					out = v.add(out, v.scale(v.logAtom(base), f.e))
				case -1:
					out = v.add(out, v.scale(v.negatedLog(f.a), f.e))
				default:
					out = v.add(out, v.logAtom(w))
				}
			}
		}
		switch {
		case len(rest.f) == 0 && rest.c.Sign() > 0:
			return out
		case len(rest.f) == 0:
			return v.add(out, imaginary(dfOneRat))
		case len(rest.f) == 1 && rest.f[0].a.kind == dfMinusOne:
			e := new(big.Rat).Set(rest.f[0].e)
			if rest.c.Sign() < 0 {
				e.Sub(e, dfOneRat)
			}
			return v.add(out, imaginary(e))
		case len(rest.f) == 1 && rest.c.Sign() > 0 &&
			rest.f[0].e.Cmp(dfMinusOneRat) > 0 && rest.f[0].e.Cmp(dfOneRat) < 0:
			return v.add(out, v.scale(v.log(rest.f[0].a.base()), rest.f[0].e))
		}
		return v.add(out, v.logAtom(dfTermForm(rest)))
	}
	if v.isReal(u) && v.sign(u) < 0 {
		return v.add(v.log(v.neg(u)), imaginary(dfOneRat))
	}
	m, s := v.splitContent(u, func(f dfFactor) bool { return v.positive(dfAtomForm(f.a, f.e)) })
	if m.c.Sign() < 0 {
		m.c.Neg(m.c)
		s = v.neg(s)
	}
	out := v.logRat(m.c)
	if len(m.f) > 0 {
		out = v.add(out, v.log(dfTermForm(dfTerm{c: big.NewRat(1, 1), f: m.f})))
	}
	if len(s.terms) == 1 {
		return v.add(out, v.log(s))
	}
	return v.add(out, v.logAtom(s))
}

func (v *dfEnv) logAtom(u *dfForm) *dfForm {
	if u.isOne() {
		return dfZeroForm
	}
	return dfAtomForm(newDfAtom(dfCall, "log", nil, u), dfOneRat)
}

func (v *dfEnv) logRat(q *big.Rat) *dfForm {
	s := v.newSum()
	for _, part := range []struct {
		n    *big.Int
		sign int64
	}{{q.Num(), 1}, {q.Denom(), -1}} {
		for _, pf := range v.factorInteger(part.n) {
			s.addForm(v.logAtom(dfRatForm(new(big.Rat).SetInt(pf.p))), big.NewRat(part.sign*pf.k, 1))
		}
	}
	return s.form()
}

// symbols adds the names of the symbols of u to out; pi is a constant and is left out.
func (u *dfForm) symbols(out map[string]bool) {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfSymbol && f.a.name != "pi" {
				out[f.a.name] = true
			}
			for _, a := range f.a.args {
				a.symbols(out)
			}
		}
	}
}

// hasImaginaryUnit reports whether a power of -1 stands in a term of u: the value is written with i.
func (u *dfForm) hasImaginaryUnit() bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfMinusOne || f.a.kind == dfExp && f.a.args[0].hasImaginaryUnit() {
				return true
			}
		}
	}
	return false
}

func (u *dfForm) hasSymbol(name string) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.hasSymbol(name) {
				return true
			}
		}
	}
	return false
}

func (a *dfAtom) hasSymbol(name string) bool {
	if a.kind == dfSymbol {
		return a.name == name
	}
	for _, u := range a.args {
		if u.hasSymbol(name) {
			return true
		}
	}
	return false
}

// isConstant reports whether u names no symbol but pi.
func (u *dfForm) isConstant() bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfSymbol && f.a.name != "pi" {
				return false
			}
			for _, a := range f.a.args {
				if !a.isConstant() {
					return false
				}
			}
		}
	}
	return true
}

// substitute replaces a symbol by a form and normalises again.
func (v *dfEnv) substitute(u *dfForm, name string, w *dfForm) *dfForm {
	if !u.hasSymbol(name) {
		return u
	}
	return v.rebuild(u, func(a *dfAtom) *dfForm {
		if a.kind == dfSymbol && a.name == name {
			return w
		}
		return nil
	})
}

// rebuild builds u again from its atoms, which replace may exchange (nil keeps an atom). The
// arguments of an atom are rebuilt first; replace sees the atom as it was. Facts added since u was
// built are used.
func (v *dfEnv) rebuild(u *dfForm, replace func(*dfAtom) *dfForm) *dfForm {
	s := v.newSum()
	for _, t := range u.terms {
		p := dfRatForm(t.c)
		for _, f := range t.f {
			v.tick(4)
			p = v.mul2(p, v.rebuildFactor(f, replace))
		}
		s.addForm(p, dfOneRat)
	}
	return s.form()
}

func (v *dfEnv) rebuildFactor(f dfFactor, replace func(*dfAtom) *dfForm) *dfForm {
	if w := replace(f.a); w != nil {
		return v.pow(w, f.e)
	}
	switch f.a.kind {
	case dfMinusOne:
		return v.minusOnePower(f.e)
	case dfPrime:
		return v.ratPower(new(big.Rat).SetInt(f.a.n), f.e)
	case dfExp:
		return v.pow(v.exp(v.rebuild(f.a.args[0], replace)), f.e)
	case dfBase:
		return v.pow(v.rebuild(f.a.args[0], replace), f.e)
	case dfCall:
		args := make([]*dfForm, len(f.a.args))
		for i, a := range f.a.args {
			args[i] = v.rebuild(a, replace)
		}
		return v.pow(v.call(f.a.name, args), f.e)
	}
	return dfAtomForm(f.a, f.e)
}

// refresh rebuilds u under the present facts.
func (v *dfEnv) refresh(u *dfForm) *dfForm {
	return v.rebuild(u, func(*dfAtom) *dfForm { return nil })
}

// inverseFromAST is 1/e. A denominator that is written as a product or a power keeps its factors:
// their zeros are easier to find than those of the product multiplied out.
func (v *dfEnv) inverseFromAST(e ast.Expr) *dfForm {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			return v.neg(v.inverseFromAST(n.Expr))
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		switch n.Op {
		case ast.BinaryMul:
			return v.mul2(v.inverseFromAST(n.Left), v.inverseFromAST(n.Right))
		case ast.BinaryDiv:
			return v.mul2(v.inverseFromAST(n.Left), v.fromAST(n.Right))
		case ast.BinaryPow:
			if q, ok := v.fromAST(n.Right).rat(); ok && q.IsInt() {
				return v.pow(v.fromAST(n.Left), new(big.Rat).Neg(q))
			}
		}
	}
	return v.inv(v.fromAST(e))
}

// fromAST reads an expression. It aborts on a construct the form has no meaning for.
func (v *dfEnv) fromAST(e ast.Expr) *dfForm {
	v.tick(1)
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil {
			return dfRatForm(n.Value)
		}
	case *ast.ComplexLiteral:
		// The parts are floating-point numbers: a whole one below 2^53 is the number that was written.
		whole := func(x *big.Float) bool {
			return x != nil && x.IsInt() && (v.complexSymbols || v.readLiterals && x.MantExp(nil) <= 53)
		}
		if n != nil && whole(n.Real) && whole(n.Imag) {
			re, _ := n.Real.Rat(nil)
			im, _ := n.Imag.Rat(nil)
			return v.add(dfRatForm(re), v.scale(dfImagUnit, im))
		}
	case *ast.Symbol:
		if n == nil || n.Name == "" {
			break
		}
		if v.complexSymbols {
			if _, constant := IsBuiltinConstantName(n.Name); !constant && !isInfiniteBound(n.Name) {
				return dfSymbolForm(n.Name) // E and Pi are ordinary symbols of the simplifier
			}
		}
		switch n.Name {
		case "pi", "Pi", "PI", "π":
			return dfPiForm
		case "e", "E":
			return v.exp(dfOneForm)
		case "i", "I":
			return dfImagUnit
		}
		if ast.IsCatalanName(n.Name) {
			return v.call(dfTi2, []*dfForm{dfOneForm})
		}
		if isInfiniteBound(n.Name) {
			v.fail("an infinite value stands inside an expression")
		}
		return dfSymbolForm(n.Name)
	case *ast.UnaryExpr:
		if n == nil {
			break
		}
		switch n.Op {
		case ast.UnaryPlus:
			return v.fromAST(n.Expr)
		case ast.UnaryMinus:
			return v.neg(v.fromAST(n.Expr))
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		if n.Op == ast.BinaryDiv {
			return v.mul2(v.fromAST(n.Left), v.inverseFromAST(n.Right))
		}
		l, r := v.fromAST(n.Left), v.fromAST(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			return v.add(l, r)
		case ast.BinarySub:
			return v.sub(l, r)
		case ast.BinaryMul:
			return v.mul2(l, r)
		case ast.BinaryPow:
			return v.power(l, r)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			break
		}
		if ast.IsRootNumber(n) {
			return v.rootNumberForm(n)
		}
		args := make([]*dfForm, len(n.Args))
		for i, a := range n.Args {
			args[i] = v.fromAST(a)
		}
		return v.call(n.Callee.Name, args)
	}
	v.fail("the expression holds a construct that is not analysed")
	return nil
}

// power is l^r: a rational exponent is a principal power, any other is exp(r*log(l)).
func (v *dfEnv) power(l, r *dfForm) *dfForm {
	if q, ok := r.rat(); ok {
		return v.pow(l, q)
	}
	if v.neg(l).isOne() && v.isIntegerForm(r) {
		return v.parity(r)
	}
	if l.isZero() {
		v.fail("a power of zero with an exponent that is not a number")
	}
	return v.exp(v.mul2(r, v.log(l)))
}
