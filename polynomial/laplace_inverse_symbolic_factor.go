package polynomial

import (
	"container/heap"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Factoring the polynomials in the symbols that inverse transforms and systems of equations divide by
// (laplace_inverse_symbolic.go).
//
// spFactorize sends a polynomial in n variables to one variable (Kronecker), so its cost grows with
// the product of the degrees: (a - b)*(a - c)*(a - d) is slow and four symbols more are out of reach.
// But these polynomials nearly always have degree 1 or 2 in one of the symbols, and then no search is
// needed. Let R = Q[the other symbols], which is factorial, and let p in R[v] be primitive, that is,
// its coefficients have no common factor. By Gauss's lemma (Lang, Algebra, Ch. IV Thm 2.3, p. 182) p is
// irreducible in R[v] exactly when it is irreducible over the field of fractions of R. Therefore
//
//   - a primitive p of degree 1 in v is irreducible;
//   - a primitive A*v^2 + B*v + C is reducible exactly when B^2 - 4*A*C is a square in that field,
//     and so in R, which is integrally closed. With B^2 - 4*A*C = q^2 its factors are the primitive
//     parts of 2*A*v + B + q and 2*A*v + B - q.
//
// The content is factored in the same way. From degree 3 on in every symbol, the repeated factors are
// taken out by the gcd with the derivative and spFactorize does the rest: without a limit of its own
// for a divisor, whose factors the answer is made of, and up to ilShownDegree for a polynomial that is
// only written down, which is printed expanded beyond that.

// ilShownDegree bounds the degree of the image in one variable of a polynomial factored for display.
const ilShownDegree = 64

// allIrreducibles is irreducibles without the bound ilShownDegree.
func (k *ilField) allIrreducibles(p *spPoly) ([]spPolyFactor, bool) {
	before := k.thorough
	k.thorough = true
	defer func() { k.thorough = before }()
	return k.irreducibles(p)
}

// irreducibles are the irreducible factors of p over Q with their multiplicities, without the unit.
// They are primitive with a positive leading term. It reports false when p could not be factored.
func (k *ilField) irreducibles(p *spPoly) ([]spPolyFactor, bool) {
	if p.isZero() {
		return nil, false
	}
	p = k.primitive(p)
	key := ilPolyKey(p)
	if known, ok := k.factorings[key]; ok && (known.ok || !k.thorough) {
		return known.factors, known.ok
	}
	factors, ok := k.findIrreducibles(p)
	if k.factorings == nil {
		k.factorings = map[string]ilFactored{}
	}
	k.factorings[key] = ilFactored{factors, ok}
	return factors, ok
}

type ilFactored struct {
	factors []spPolyFactor
	ok      bool
}

// splitByKnown factors p by the irreducible polynomials found so far, or reports false when they are
// not enough.
func (k *ilField) splitByKnown(p *spPoly) ([]spPolyFactor, bool) {
	p = k.primitive(p)
	key := ilPolyKey(p)
	if found, ok := k.splits[key]; ok {
		return found.factors, true
	}
	if found, ok := k.factorings[key]; ok && found.ok {
		return found.factors, true
	}
	var out []spPolyFactor
	divide := func(f *spPoly) {
		n := 0
		for {
			q, ok := k.quotient(p, f)
			if !ok {
				break
			}
			p = q
			n++
		}
		if n > 0 {
			out = append(out, spPolyFactor{f, n})
		}
	}
	vars, _ := spVarDegrees(p)
	for _, v := range vars {
		divide(spGen(v))
	}
	for _, list := range [][]*spPoly{k.given, k.known, k.hints} {
		for _, f := range list {
			divide(f)
		}
	}
	if _, constant := spRationalConstant(p); !constant {
		return nil, false
	}
	if k.splits == nil {
		k.splits = map[string]ilFactored{}
	}
	k.splits[key] = ilFactored{out, true}
	return out, true
}

func ilPolyKey(p *spPoly) string {
	keys := make([]string, 0, len(p.terms))
	for key := range p.terms {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	var b strings.Builder
	for _, key := range keys {
		b.WriteString(key + ":" + p.terms[key].String() + ";")
	}
	return b.String()
}

func (k *ilField) findIrreducibles(p *spPoly) ([]spPolyFactor, bool) {
	vars, degs := spVarDegrees(p)
	if len(vars) == 0 {
		return nil, true
	}
	k.env.tick(len(p.terms))
	for _, h := range k.hints {
		if len(p.terms) <= len(h.terms) {
			continue
		}
		n := 0
		for {
			q, ok := k.quotient(p, h)
			if !ok {
				break
			}
			p = q
			n++
		}
		if n > 0 {
			rest, ok := k.irreducibles(p)
			return append([]spPolyFactor{{h, n}}, rest...), ok
		}
	}
	v, n := vars[0], degs[0]
	for i := range vars {
		if degs[i] < n {
			v, n = vars[i], degs[i]
		}
	}
	coeffs, _ := spCoefficientsIn(p, v)
	low := n
	var content *spPoly
	for d := n; d >= 0; d-- {
		c := coeffs[d]
		if c == nil {
			continue
		}
		low = d
		if content == nil {
			content = c
			continue
		}
		var ok bool
		if content, ok = k.decidedGCD(content, c); !ok {
			return nil, false
		}
	}
	out, ok := k.irreducibles(content)
	if !ok {
		return nil, false
	}
	out = append([]spPolyFactor(nil), out...)
	if low > 0 {
		out = append(out, spPolyFactor{spGen(v), low})
		content = k.mulPoly(content, k.must(spGen(v).pow(low)))
	}
	rest, ok := k.quotient(p, content)
	if !ok {
		return nil, false
	}
	rest = k.primitive(rest)
	switch n - low {
	case 0:
		return out, true
	case 1:
		return append(out, spPolyFactor{rest, 1}), true
	case 2:
		factors, ok := k.splitQuadratic(rest, v)
		return append(out, factors...), ok
	}
	factors, ok := k.splitHigher(rest, v)
	return append(out, factors...), ok
}

// splitQuadratic factors a primitive polynomial of degree 2 in v.
func (k *ilField) splitQuadratic(p *spPoly, v int) ([]spPolyFactor, bool) {
	coeffs, _ := spCoefficientsIn(p, v)
	coefficient := func(d int) *spPoly {
		if c := coeffs[d]; c != nil {
			return c
		}
		return spZero()
	}
	a, b, c := coefficient(2), coefficient(1), coefficient(0)
	four := k.mulPoly(a, c)
	four.scaleBy(big.NewRat(4, 1))
	root, ok := k.polySqrt(k.mulPoly(b, b).add(four, -1))
	if !ok {
		return []spPolyFactor{{p, 1}}, true
	}
	line := k.mulPoly(a, spGen(v))
	line.scaleBy(big.NewRat(2, 1))
	line = line.add(b, 1)
	var out []spPolyFactor
	for _, sign := range []int{1, -1} {
		f, ok := k.primitivePartIn(line.add(root, sign), v)
		if !ok {
			return nil, false
		}
		if len(out) == 1 && spEqual(out[0].poly, f) {
			out[0].mult = 2
			continue
		}
		out = append(out, spPolyFactor{f, 1})
	}
	return out, true
}

// splitHigher factors a primitive polynomial of degree 3 or more in v.
func (k *ilField) splitHigher(p *spPoly, v int) ([]spPolyFactor, bool) {
	repeated, ok := k.decidedGCD(p, k.derivativeIn(p, v))
	if !ok {
		return nil, false
	}
	if _, constant := spRationalConstant(repeated); constant {
		if !k.thorough && ilImageDegree(p) > ilShownDegree {
			return nil, false
		}
		_, factors, err := spFactorize(p, k.g)
		return factors, err == nil
	}
	simple, ok := k.quotient(p, repeated)
	if !ok {
		return nil, false
	}
	factors, ok := k.irreducibles(simple)
	if !ok {
		return nil, false
	}
	var out []spPolyFactor
	for _, f := range factors {
		n := 1
		for {
			q, ok := k.quotient(repeated, f.poly)
			if !ok {
				break
			}
			repeated = q
			n++
		}
		out = append(out, spPolyFactor{f.poly, n})
	}
	_, constant := spRationalConstant(repeated)
	return out, constant
}

// ilImageDegree is the degree of the polynomial in one variable that spFactorize factors for p.
func ilImageDegree(p *spPoly) int {
	_, degs := spVarDegrees(p)
	base := 0
	for _, d := range degs {
		base = max(base, d+1)
	}
	total, power := 0, 1
	for _, d := range degs {
		total += d * power
		if total > ilShownDegree {
			break
		}
		power *= base
	}
	return total
}

// primitivePartIn is p without the factors that are free of v.
func (k *ilField) primitivePartIn(p *spPoly, v int) (*spPoly, bool) {
	coeffs, deg := spCoefficientsIn(p, v)
	content := coeffs[deg]
	for d := deg - 1; d >= 0; d-- {
		if c := coeffs[d]; c != nil {
			var ok bool
			if content, ok = k.decidedGCD(content, c); !ok {
				return nil, false
			}
		}
	}
	part, ok := k.quotient(p, content)
	if !ok {
		return nil, false
	}
	return k.primitive(part), true
}

// decidedGCD is the greatest common divisor, or false when it is not known to be the greatest.
func (k *ilField) decidedGCD(a, b *spPoly) (*spPoly, bool) {
	k.env.tick(len(a.terms) + len(b.terms))
	if _, constant := spRationalConstant(a); constant {
		return spConst(dfOneRat), true
	}
	if _, constant := spRationalConstant(b); constant {
		return spConst(dfOneRat), true
	}
	names := k.plainNames()
	found, ok := polyMVGCDDecided(spToPolyMV(a, names), spToPolyMV(b, names))
	if !ok || found == nil || found.IsZero() {
		return nil, false
	}
	g, err := spFromPolyMV(found, names)
	if err != nil {
		return nil, false
	}
	return k.primitive(g), true
}

// quotient is a/b when b divides a: division by the leading term in the lexicographic order. With b
// primitive and a over the integers the quotient is over the integers too (Gauss's lemma), so a
// leading term that is not divisible shows that b does not divide a.
func (k *ilField) quotient(a, b *spPoly) (*spPoly, bool) {
	if a.isZero() || b.isZero() {
		return a, !b.isZero()
	}
	unit := spPrimitiveScale(b, k.g)
	b = b.clone()
	b.scaleBy(new(big.Rat).Inv(unit))
	place := map[int]int{} // of a generator in an exponent vector
	vars, degs := spVarDegrees(a)
	for i, v := range vars {
		place[v] = i
	}
	inB, degsB := spVarDegrees(b)
	for i, v := range inB {
		if at, ok := place[v]; !ok || degs[at] < degsB[i] {
			return nil, false
		}
	}
	vector := func(key string) string {
		out := make([]byte, 2*len(vars))
		idx, exp := spKeyPairs(key)
		for j, v := range idx {
			out[2*place[v]], out[2*place[v]+1] = byte(exp[j]>>8), byte(exp[j])
		}
		return string(out)
	}
	exponents := func(vector string) []int {
		out := make([]int, len(vars))
		for i := range out {
			out[i] = int(vector[2*i])<<8 | int(vector[2*i+1])
		}
		return out
	}
	type term struct {
		exp   []int
		coeff *big.Int
	}
	rest, order := map[string]*big.Int{}, make(ilVectors, 0, len(a.terms))
	for key, c := range a.terms {
		at := vector(key)
		rest[at] = new(big.Int).Set(c)
		order = append(order, at)
	}
	heap.Init(&order)
	divisor, lead := make([]term, 0, len(b.terms)), 0
	first := ""
	for key, c := range b.terms {
		at := vector(key)
		if at > first || len(divisor) == 0 {
			first, lead = at, len(divisor)
		}
		divisor = append(divisor, term{exponents(at), c})
	}
	out := &spPoly{terms: map[string]*big.Int{}, den: new(big.Int).Set(a.den)}
	shift, total := make([]int, len(vars)), make([]byte, 2*len(vars))
	for len(order) > 0 {
		at := heap.Pop(&order).(string)
		c := rest[at]
		if c.Sign() == 0 {
			delete(rest, at)
			continue
		}
		q, r := new(big.Int).QuoRem(c, divisor[lead].coeff, new(big.Int))
		if r.Sign() != 0 {
			return nil, false
		}
		var idx, exp []int
		for i, e := range exponents(at) {
			shift[i] = e - divisor[lead].exp[i]
			if shift[i] < 0 {
				return nil, false
			}
			if shift[i] > 0 {
				idx, exp = append(idx, vars[i]), append(exp, shift[i])
			}
		}
		k.env.tick(len(divisor))
		out.terms[spKey(idx, exp)] = q
		for _, t := range divisor {
			for i, e := range t.exp {
				e += shift[i]
				if e > degs[i] {
					return nil, false
				}
				total[2*i], total[2*i+1] = byte(e>>8), byte(e)
			}
			old := rest[string(total)]
			if old == nil {
				old = new(big.Int)
				rest[string(total)] = old
				heap.Push(&order, string(total))
			}
			old.Sub(old, new(big.Int).Mul(q, t.coeff))
		}
		delete(rest, at)
	}
	out.scaleBy(new(big.Rat).Inv(unit))
	return out, true
}

// ilVectors is a heap of exponent vectors, the lexicographically greatest first.
type ilVectors []string

func (h ilVectors) Len() int           { return len(h) }
func (h ilVectors) Less(i, j int) bool { return h[i] > h[j] }
func (h ilVectors) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *ilVectors) Push(x any)        { *h = append(*h, x.(string)) }
func (h *ilVectors) Pop() any {
	old := *h
	x := old[len(old)-1]
	*h = old[:len(old)-1]
	return x
}

// polySqrt is a polynomial q with q^2 = p, or false when p is not a square. The coefficients of q in
// one variable follow from the leading one downwards, and q^2 is compared with p.
func (k *ilField) polySqrt(p *spPoly) (*spPoly, bool) {
	if p.isZero() {
		return p, true
	}
	if c, constant := spRationalConstant(p); constant {
		root, ok := ratSqrtIfPerfectSquare(c)
		if !ok {
			return nil, false
		}
		return spConst(root), true
	}
	vars, _ := spVarDegrees(p)
	v := vars[0]
	coeffs, deg := spCoefficientsIn(p, v)
	if deg%2 == 1 {
		return nil, false
	}
	m := deg / 2
	q := make([]*spPoly, m+1)
	var ok bool
	if q[m], ok = k.polySqrt(coeffs[deg]); !ok {
		return nil, false
	}
	twice := q[m].clone()
	twice.scaleBy(big.NewRat(2, 1))
	for i := m - 1; i >= 0; i-- {
		rest := spZero()
		if c := coeffs[m+i]; c != nil {
			rest = c
		}
		for j := i + 1; j < m; j++ {
			rest = rest.add(k.mulPoly(q[j], q[m+i-j]), -1)
		}
		if rest.isZero() {
			q[i] = rest
			continue
		}
		if q[i], ok = k.quotient(rest, twice); !ok {
			return nil, false
		}
	}
	root := spZero()
	for i, c := range q {
		root = root.add(k.mulPoly(c, k.must(spGen(v).pow(i))), 1)
	}
	return root, k.mulPoly(root, root).add(p, -1).isZero()
}

// plainNames has a name of a variable for each generator: these include constants such as sqrt(2).
func (k *ilField) plainNames() *spGens {
	if k.plain == nil {
		k.plain = newSpGens()
	}
	for i := len(k.plain.names); i < len(k.g.names); i++ {
		k.plain.intern(fmt.Sprintf("generator%d", i), false, true)
	}
	return k.plain
}
