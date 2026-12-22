package polynomial

import (
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

// Where the condition u != 0 of an inner integral fails.
//
// The value of an inner integral may need u != 0 for a quantity u in the outer variables. The outer
// integrals do not see the values of an integrand on a null set, so the condition can be dropped when
// the zeros of u form a null set of the box of the outer variables. That is a property to prove:
// abs(y) - y is not the zero function, and is 0 for every y > 0.
//
// The proof takes u apart:
//   - a product is 0 where a factor is;
//   - a polynomial in one outer variable, or in one function g of the outer variables, whose
//     coefficients are not all 0 has finitely many roots, so its zeros are null when the level sets of
//     g are (levels). This is applied for almost every value of the other outer variables (Fubini);
//   - abs(g) is g or -g and sign(g) is 1 or -1 (or g is 0), and the zeros have to be null for both;
//   - b*floor(w) + c has no zero where it has one sign at w - 1 and at w, in place of floor(w);
//   - the zeros of A + B*sqrt(g) are zeros of A^2 - B^2*g, for either branch of the root;
//   - a function that is analytic on a connected set and is not 0 at one point of it has null zeros. A
//     function put together from polynomials and meromorphic functions is analytic on a connected
//     subset of C^n, whose complement is null. Functions with a branch cut are admitted when their
//     arguments stay away from the cut for all values between the bounds.
//
// What none of this settles is not proved, and the integral is declined.

type dfNullSets struct {
	v      *dfEnv // its facts say that the outer variables lie between their bounds
	outer  []IntegrationRange
	region int // whether the bounds leave one connected region: 0 open, 1 yes, -1 no
	depth  int
}

const dfNullDepth = 24

// nullZeros reports whether the zeros of u form a null set of the outer variables. needs are the
// quantities, free of these variables, that must not be 0 for it.
func (v *dfEnv) nullZeros(u *dfForm, outer []IntegrationRange) (needs []*dfForm, ok bool) {
	z := &dfNullSets{v: v, outer: outer}
	if _, done := dfTry(func() { needs, ok = z.null(u) }); !done {
		return nil, false
	}
	return needs, ok
}

func (z *dfNullSets) dependsOn(has func(string) bool) bool {
	for _, r := range z.outer {
		if has(r.Variable) {
			return true
		}
	}
	return false
}

func (z *dfNullSets) varies(u *dfForm) bool     { return z.dependsOn(u.hasSymbol) }
func (z *dfNullSets) variesAtom(a *dfAtom) bool { return z.dependsOn(a.hasSymbol) }

// firstOf settles one of several alternatives, one that needs nothing before the others.
func (z *dfNullSets) firstOf(us []*dfForm) (needs []*dfForm, ok bool) {
	for _, u := range us {
		n, null := z.null(u)
		if null && len(n) == 0 {
			return nil, true
		}
		if null && !ok {
			needs, ok = n, true
		}
	}
	return needs, ok
}

// allOf settles several requirements together.
func (z *dfNullSets) allOf(check func(*dfForm) ([]*dfForm, bool), us ...*dfForm) (needs []*dfForm, ok bool) {
	for _, u := range us {
		n, null := check(u)
		if !null {
			return nil, false
		}
		needs = append(needs, n...)
	}
	return needs, true
}

func (z *dfNullSets) null(u *dfForm) (needs []*dfForm, ok bool) {
	v := z.v
	if z.depth++; z.depth > dfNullDepth {
		v.fail("the condition is too deep")
	}
	defer func() { z.depth-- }()
	if u.isZero() {
		return nil, false
	}
	if z.varies(u) || len(u.terms) == 1 {
		if needs, ok = z.nullProduct(u); ok && len(needs) == 0 {
			return nil, true
		}
	} else if u.isConstant() {
		return nil, z.nonzeroAt(u, nil)
	} else {
		needs, ok = []*dfForm{u}, v.isReal(u)
	}
	if v.isReal(u) && v.signSet(u)&dfNil == 0 || z.clearOfSteps(u) { // dearer, and needs nothing
		return nil, true
	}
	return needs, ok
}

// nullProduct is null for u by its factors: those common to all terms and the sum that is left. A
// negative power is never 0.
func (z *dfNullSets) nullProduct(u *dfForm) (needs []*dfForm, ok bool) {
	if len(u.terms) == 1 {
		return z.nullFactors(u.terms[0])
	}
	m, s := z.v.splitContent(u, func(dfFactor) bool { return true })
	if len(m.f) == 0 {
		return z.nullSum(u)
	}
	if needs, ok = z.nullFactors(m); !ok {
		return nil, false
	}
	var more []*dfForm
	if len(s.terms) < 2 {
		more, ok = z.null(s)
	} else {
		more, ok = z.nullSum(s)
	}
	return append(needs, more...), ok
}

func (z *dfNullSets) nullFactors(t dfTerm) (needs []*dfForm, ok bool) {
	for _, f := range t.f {
		if f.e.Sign() < 0 {
			continue
		}
		n, null := z.nullAtom(f.a)
		if !null {
			return nil, false
		}
		needs = append(needs, n...)
	}
	return needs, true
}

func (z *dfNullSets) nullAtom(a *dfAtom) (needs []*dfForm, ok bool) {
	u := dfAtomForm(a, dfOneRat)
	switch {
	case a.kind == dfMinusOne || a.kind == dfPrime || a.kind == dfExp:
		return nil, true
	case a.kind == dfBase || a.kind == dfCall && (a.name == "abs" || a.name == "sign"):
		return z.null(a.args[0])
	case !z.variesAtom(a):
		if u.isConstant() {
			return nil, z.nonzeroAt(u, nil)
		}
		if !z.v.isReal(u) || z.v.signSet(u)&dfNil == 0 {
			return nil, z.v.isReal(u)
		}
		return []*dfForm{u}, true
	}
	if needs, ok = z.levelsOfAtom(a); ok && len(needs) == 0 || z.nonzeroSomewhere(u) ||
		z.v.isReal(u) && z.v.signSet(u)&dfNil == 0 || z.clearOfSteps(u) {
		return nil, true
	}
	return needs, ok
}

// clearOfSteps reports whether u = b*floor(w) + c is never 0: floor(w) lies between w - 1 and w, and u
// has one sign at both.
func (z *dfNullSets) clearOfSteps(u *dfForm) bool {
	v := z.v
	a := z.findAtom(u, func(f dfFactor) bool { return f.a.kind == dfCall && f.a.name == "floor" })
	if a == nil || !v.isReal(u) {
		return false
	}
	ends := [2]*dfForm{}
	for i, value := range []*dfForm{a.args[0], v.sub(a.args[0], dfOneForm)} {
		s := v.newSum()
		for _, t := range u.terms {
			p := dfRatForm(t.c)
			for _, f := range t.f {
				switch {
				case f.a.key != a.key:
					for _, w := range f.a.args {
						if z.findAtom(w, func(g dfFactor) bool { return g.a.key == a.key }) != nil {
							return false
						}
					}
					p = v.mul2(p, dfTermForm(dfTerm{c: dfOneRat, f: []dfFactor{f}}))
				case f.e.Cmp(dfOneRat) == 0:
					p = v.mul2(p, value)
				default:
					return false
				}
			}
			s.addForm(p, dfOneRat)
		}
		ends[i] = s.form()
	}
	set := v.signSet(ends[0])
	return (set == dfPos || set == dfNeg) && v.signSet(ends[1]) == set
}

// nullSum is null for a sum of two or more terms without a common factor.
func (z *dfNullSets) nullSum(u *dfForm) (needs []*dfForm, ok bool) {
	v := z.v
	settle := func(n []*dfForm, null bool) bool {
		if null && (!ok || len(n) < len(needs)) {
			needs, ok = n, true
		}
		return ok && len(needs) == 0
	}
	if a, powers := z.kernel(u); a != nil {
		if level, null := z.levelsOfAtom(a); null {
			if n, some := z.firstOf(powers.all()); some && settle(append(level, n...), true) {
				return needs, ok
			}
		}
	}
	for _, r := range z.outer {
		if p, polynomial := v.polynomialIn(u, r.Variable); polynomial && len(p) > 1 {
			if settle(z.firstOf(dfNonzeroDescending(p))) {
				return needs, ok
			}
		}
	}
	if ok {
		return needs, ok
	}
	if cases, more := z.split(u); cases != nil {
		return z.allOf(z.null, append(cases, more...)...)
	}
	if w := z.conjugate(u); w != nil {
		return z.null(v.mul2(u, w))
	}
	return nil, z.nonzeroSomewhere(u)
}

func dfNonzeroDescending(p []*dfForm) (out []*dfForm) {
	for k := len(p) - 1; k >= 0; k-- {
		if !p[k].isZero() {
			out = append(out, p[k])
		}
	}
	return out
}

// dfPowers are the coefficients of the powers of one atom, the highest first.
type dfPowers struct {
	e []*big.Rat
	c []*dfForm
}

func (p *dfPowers) all() []*dfForm { return p.c }

func (p *dfPowers) notConstant() (out []*dfForm) {
	for i, e := range p.e {
		if e.Sign() != 0 {
			out = append(out, p.c[i])
		}
	}
	return out
}

// kernel writes u as a sum of powers of one atom with coefficients free of the outer variables, where
// one atom is the only factor of u that varies.
func (z *dfNullSets) kernel(u *dfForm) (*dfAtom, *dfPowers) {
	var a *dfAtom
	sums, exponents := map[string]*dfSum{}, map[string]*big.Rat{}
	for _, t := range u.terms {
		rest, e := dfTerm{c: t.c}, new(big.Rat)
		for _, f := range t.f {
			if !z.variesAtom(f.a) {
				rest.f = append(rest.f, f)
				continue
			}
			if a != nil && a.key != f.a.key || e.Sign() != 0 {
				return nil, nil
			}
			a, e = f.a, f.e
		}
		k := e.RatString()
		if sums[k] == nil {
			sums[k], exponents[k] = z.v.newSum(), e
		}
		sums[k].add(rest, dfOneRat)
	}
	if a == nil {
		return nil, nil
	}
	p := &dfPowers{}
	for _, e := range exponents {
		p.e = append(p.e, e)
	}
	sort.Slice(p.e, func(i, j int) bool { return p.e[i].Cmp(p.e[j]) > 0 })
	kept := p.e[:0]
	for _, e := range p.e {
		if c := sums[e.RatString()].form(); !c.isZero() {
			kept = append(kept, e)
			p.c = append(p.c, c)
		}
	}
	p.e = kept
	return a, p
}

// levels reports whether h = c has a null set of solutions for every constant c.
func (z *dfNullSets) levels(h *dfForm) (needs []*dfForm, ok bool) {
	v := z.v
	if z.depth++; z.depth > dfNullDepth {
		v.fail("the condition is too deep")
	}
	defer func() { z.depth-- }()
	if !z.varies(h) {
		return nil, false
	}
	if a, powers := z.kernel(h); a != nil {
		if level, null := z.levelsOfAtom(a); null {
			if n, some := z.firstOf(powers.notConstant()); some {
				return append(level, n...), true
			}
		}
	}
	for _, r := range z.outer {
		if p, polynomial := v.polynomialIn(h, r.Variable); polynomial && len(p) > 1 {
			if n, some := z.firstOf(dfNonzeroDescending(p[1:])); some {
				return n, true
			}
		}
	}
	if cases, more := z.split(h); cases != nil {
		needs, ok = z.allOf(z.levels, cases...)
		if !ok {
			return nil, false
		}
		n, null := z.allOf(z.null, more...)
		return append(needs, n...), null
	}
	return nil, z.differsSomewhere(h)
}

// levelsOfAtom is levels for the value an atom stands for. The functions here take a value at
// countably many arguments, whatever their branches: only floor and sign are constant on an interval,
// and abs on a circle, so its argument has to be real.
func (z *dfNullSets) levelsOfAtom(a *dfAtom) (needs []*dfForm, ok bool) {
	switch {
	case a.kind == dfSymbol:
		return nil, z.variesAtom(a)
	case a.kind == dfExp || a.kind == dfBase:
		return z.levels(a.args[0])
	case a.kind != dfCall || len(a.args) != 1 || a.name == "floor" || a.name == "sign",
		a.name == "abs" && !z.v.isReal(a.args[0]):
		return nil, false
	}
	return z.levels(a.args[0])
}

// split replaces an abs or sign of a real g that varies, wherever it stands in u, by its values for
// g > 0 and g < 0. more holds what must have null zeros besides: g, for sign(g) is 0 where g is.
func (z *dfNullSets) split(u *dfForm) (cases, more []*dfForm) {
	a := z.findAtom(u, func(f dfFactor) bool {
		return f.a.kind == dfCall && (f.a.name == "abs" || f.a.name == "sign") && z.v.isReal(f.a.args[0])
	})
	if a == nil {
		return nil, nil
	}
	g := a.args[0]
	values := []*dfForm{g, z.v.neg(g)}
	if a.name == "sign" {
		values = []*dfForm{dfOneForm, z.v.neg(dfOneForm)}
		more = []*dfForm{g}
	}
	for _, value := range values {
		cases = append(cases, z.v.rebuild(u, func(b *dfAtom) *dfForm {
			if b.key == a.key {
				return value
			}
			return nil
		}))
	}
	return cases, more
}

// findAtom is an atom that varies and passes the test, the innermost first.
func (z *dfNullSets) findAtom(u *dfForm, test func(dfFactor) bool) *dfAtom {
	for _, t := range u.terms {
		for _, f := range t.f {
			if !z.variesAtom(f.a) {
				continue
			}
			for _, w := range f.a.args {
				if a := z.findAtom(w, test); a != nil {
					return a
				}
			}
			if test(f) {
				return f.a
			}
		}
	}
	return nil
}

// conjugate is u with the other sign of a square root of a quantity that is not known to be positive;
// the root then drops out of the product of the two. It is nil when there is none.
func (z *dfNullSets) conjugate(u *dfForm) *dfForm {
	var root *dfAtom
	for _, t := range u.terms {
		for _, f := range t.f {
			if root == nil && z.variesAtom(f.a) && !f.e.IsInt() && !z.v.positive(f.a.base()) {
				root = f.a
			}
		}
	}
	if root == nil {
		return nil
	}
	s := z.v.newSum()
	odd := false
	for _, t := range u.terms {
		sign := dfOneRat
		for _, f := range t.f {
			if f.a.key != root.key || f.e.IsInt() {
				continue
			}
			if f.e.Denom().Cmp(big.NewInt(2)) != 0 {
				return nil
			}
			sign, odd = dfMinusOneRat, true
		}
		s.add(t, sign)
	}
	if !odd {
		return nil
	}
	return s.form()
}

// The functions that are meromorphic in the plane, beside dfEntireFunctions.
var dfMeromorphicFunctions = map[string]bool{
	"tan": true, "cot": true, "sec": true, "csc": true, "tanh": true, "coth": true, "sech": true, "csch": true,
	"Gamma": true, "Digamma": true, "zeta": true,
}

// analytic reports whether u is analytic on a connected set that holds almost every point between the
// bounds. inside is set when only points between the bounds are known to belong to it.
func (z *dfNullSets) analytic(u *dfForm, inside *bool) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if !z.variesAtom(f.a) {
				continue
			}
			whole := false
			switch f.a.kind {
			case dfSymbol:
				whole = f.e.IsInt()
			case dfExp:
				whole = z.analytic(f.a.args[0], inside)
			case dfBase:
				whole = f.e.IsInt() && z.analytic(f.a.args[0], inside)
			case dfCall:
				n := len(f.a.args) - 1
				whole = f.e.IsInt() && (dfEntireFunctions[f.a.name] || dfMeromorphicFunctions[f.a.name]) &&
					z.analytic(f.a.args[n], inside)
				for _, w := range f.a.args[:n] {
					whole = whole && !z.varies(w)
				}
			}
			if whole {
				continue
			}
			if !z.connected() || !z.regularFactor(f) {
				return false
			}
			*inside = true
		}
	}
	return true
}

// regular reports whether u is analytic at every point between the bounds.
func (z *dfNullSets) regular(u *dfForm) bool {
	for _, t := range u.terms {
		for _, f := range t.f {
			if z.variesAtom(f.a) && !z.regularFactor(f) {
				return false
			}
		}
	}
	return true
}

func (z *dfNullSets) regularFactor(f dfFactor) bool {
	v := z.v
	switch f.a.kind {
	case dfExp:
		return z.regular(f.a.args[0])
	case dfBase:
		if !z.regular(f.a.args[0]) {
			return false
		}
	case dfCall:
		if !z.regularCall(f.a) {
			return false
		}
	}
	switch {
	case f.e.IsInt() && f.e.Sign() > 0:
		return true
	case f.e.IsInt():
		return v.sign(f.a.base()) != 0
	}
	return v.positive(f.a.base())
}

func (z *dfNullSets) regularCall(a *dfAtom) bool {
	v := z.v
	n := len(a.args) - 1
	for _, w := range a.args[:n] {
		if z.varies(w) {
			return false
		}
	}
	u := a.args[n]
	if !z.regular(u) {
		return false
	}
	if dfEntireFunctions[a.name] {
		return true
	}
	if !v.isReal(u) {
		return false
	}
	switch a.name {
	case "arctan", "arcsinh", "tanh", "sech":
		return true
	case "abs", "sign":
		return v.sign(u) != 0
	case "log", "Ci", "Chi", "Gamma", "Digamma":
		return v.positive(u)
	case "arcsin", "arccos", "arctanh":
		return v.positive(v.sub(dfOneForm, u)) && v.positive(v.add(dfOneForm, u))
	case "arccosh":
		return v.positive(v.sub(u, dfOneForm))
	}
	return false
}

// connected reports whether the points that satisfy the facts about the outer variables form a
// connected set. They do when the bounds are continuous: floor(z) as a bound of y would cut it.
func (z *dfNullSets) connected() bool {
	if z.region == 0 {
		z.region = 1
		for _, r := range z.outer {
			for _, bound := range []string{r.Lower, r.Upper} {
				if isInfiniteBound(bound) {
					continue
				}
				if b, ok := z.v.readForm(bound); !ok || !z.regular(b) {
					z.region = -1
				}
			}
		}
	}
	return z.region > 0
}

// dfInnerShares place the sample points between the bounds.
var dfInnerShares = []*big.Rat{big.NewRat(1, 2), big.NewRat(11, 32), big.NewRat(23, 32), big.NewRat(5, 64), big.NewRat(59, 64), big.NewRat(13, 32)}

// points are rational values of the outer variables. Where they must lie between the bounds and
// that cannot be arranged, there are none.
func (z *dfNullSets) points(inside bool) (out []map[string]*big.Rat) {
	v := z.v
	for i := range dfInnerShares {
		point := map[string]*big.Rat{}
		good := true
		for j := len(z.outer) - 1; j >= 0; j-- { // a bound may use the variables of the later ranges
			r := z.outer[j]
			share := dfInnerShares[(i+j)%len(dfInnerShares)]
			var at *big.Rat
			dfTry(func() {
				var ends [2]*dfForm
				infinite := [2]bool{}
				for k, bound := range []string{r.Lower, r.Upper} {
					if infinite[k] = isInfiniteBound(bound); infinite[k] {
						continue
					}
					end, ok := v.readForm(bound)
					if !ok {
						return
					}
					for name, value := range point {
						end = v.substitute(end, name, dfRatForm(value))
					}
					if !end.isConstant() {
						return
					}
					ends[k] = end
				}
				turned := infinite[1] && strings.HasPrefix(strings.TrimSpace(r.Upper), "-") ||
					infinite[0] && !strings.HasPrefix(strings.TrimSpace(r.Lower), "-") ||
					!infinite[0] && !infinite[1] && v.sign(v.sub(ends[1], ends[0])) < 0
				if turned {
					ends[0], ends[1] = ends[1], ends[0]
				}
				if q, ok := v.interiorPoint(dfRange{ends[0], ends[1]}, share); ok {
					at = q
				}
			})
			if at == nil {
				if inside {
					good = false
					break
				}
				at = new(big.Rat).Add(share, big.NewRat(int64(j), 1))
			}
			point[r.Variable] = at
		}
		if good {
			out = append(out, point)
		}
	}
	return out
}

// samples are the points at which u may show that it is not 0, or not constant: none when u is not
// known to be analytic, or has other symbols.
func (z *dfNullSets) samples(u *dfForm) []map[string]*big.Rat {
	names := map[string]bool{}
	u.symbols(names)
	for _, r := range z.outer {
		delete(names, r.Variable)
	}
	inside := false
	if len(names) > 0 || !z.analytic(u, &inside) {
		return nil
	}
	return z.points(inside)
}

func (z *dfNullSets) nonzeroSomewhere(u *dfForm) bool {
	for _, p := range z.samples(u) {
		if z.nonzeroAt(u, p) {
			return true
		}
	}
	return false
}

func (z *dfNullSets) differsSomewhere(u *dfForm) bool {
	points := z.samples(u)
	for i := 1; i < len(points); i++ {
		if z.separated(u, points[0], points[i]) {
			return true
		}
	}
	return false
}

// nonzeroAt reports whether u is not 0 at a point, by an enclosure or, for a function the enclosures
// lack, by the answer evaluator as in constantSign.
func (z *dfNullSets) nonzeroAt(u *dfForm, point map[string]*big.Rat) bool {
	return z.separated(u, point, nil)
}

// separated reports whether the values of u at two points differ. Without a second point the first
// value is compared with 0.
func (z *dfNullSets) separated(u *dfForm, p, q map[string]*big.Rat) bool {
	z.v.tick(200)
	e := z.v.enclosableAST(u)
	for _, prec := range constantEnclosurePrecisions[:2] {
		a, ok := constantEnclosure(e, p, prec)
		if !ok {
			return z.separatedByValue(u, p, q)
		}
		if q == nil {
			if a.lo.Sign() > 0 || a.hi.Sign() < 0 {
				return true
			}
			continue
		}
		b, ok := constantEnclosure(e, q, prec)
		if !ok {
			return z.separatedByValue(u, p, q)
		}
		if a.disjointFrom(b) {
			return true
		}
	}
	return false
}

func (z *dfNullSets) separatedByValue(u *dfForm, p, q map[string]*big.Rat) bool {
	text := ast.Format(z.v.sumAST(u))
	value := func(point map[string]*big.Rat) (complex128, bool) {
		at := map[string]complex128{}
		for name, x := range point {
			f, _ := x.Float64()
			at[name] = complex(f, 0)
		}
		return dfEvaluate(text, at)
	}
	a, ok := value(p)
	if !ok {
		return false
	}
	b := complex128(0)
	if q != nil {
		if b, ok = value(q); !ok {
			return false
		}
	}
	return cmplx.Abs(a-b) > 1e-9*(1+cmplx.Abs(a))
}
