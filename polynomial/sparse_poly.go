package polynomial

import (
	"encoding/binary"
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// A sparse multivariate polynomial over Q in "generators": the symbols of an expression and its
// kernels, the subexpressions that are not polynomial (a function call, a power with a
// non-integer exponent, the reciprocal of a non-constant denominator). It backs the command-line
// expand, factor and gcd, where the collected-in-one-variable form of PolyMV is the wrong shape:
// expand must print a flat sum, and (x+y+z+w)^n has tens of thousands of terms.
//
// Representation. A monomial is the list of its (generator index, exponent) pairs with nonzero
// exponent, sorted by index and packed two uint16 per pair into a string, so it is a map key and a
// product of monomials is a merge. The coefficients are integers over ONE common denominator
// (terms[k]/den): a product then costs one big.Int multiplication per pair of terms and no gcd.

// spGens is the generator table of one computation.
type spGens struct {
	names   []string // how the generator prints
	inverse []bool   // the generator is 1/names[i], and prints in a denominator
	atomic  []bool   // names[i] needs no parentheses
	index   map[string]int
	// reduceRoots: whole powers of roots of numbers are reduced (reduceNumberRoots), in arguments and denominators too.
	reduceRoots bool
}

func newSpGens() *spGens { return &spGens{index: map[string]int{}} }

func (g *spGens) intern(name string, inverse, atomic bool) (int, error) {
	key := name
	if inverse {
		key = "1/" + name
	}
	if i, ok := g.index[key]; ok {
		return i, nil
	}
	if len(g.names) >= 1<<16-1 {
		return 0, fmt.Errorf("too many distinct subexpressions")
	}
	g.names = append(g.names, name)
	g.inverse = append(g.inverse, inverse)
	g.atomic = append(g.atomic, atomic)
	g.index[key] = len(g.names) - 1
	return len(g.names) - 1, nil
}

type spPoly struct {
	terms map[string]*big.Int
	den   *big.Int // positive
}

func spZero() *spPoly { return &spPoly{terms: map[string]*big.Int{}, den: big.NewInt(1)} }

func spConst(r *big.Rat) *spPoly {
	p := spZero()
	if r.Sign() != 0 {
		p.terms[""] = new(big.Int).Set(r.Num())
		p.den.Set(r.Denom())
	}
	return p
}

func spGen(i int) *spPoly {
	p := spZero()
	p.terms[spKey([]int{i}, []int{1})] = big.NewInt(1)
	return p
}

// spKey packs (index, exponent) pairs, which must be sorted by index.
func spKey(idx, exp []int) string {
	b := make([]byte, 0, 4*len(idx))
	for j := range idx {
		if exp[j] == 0 {
			continue
		}
		b = binary.BigEndian.AppendUint16(b, uint16(idx[j]))
		b = binary.BigEndian.AppendUint16(b, uint16(exp[j]))
	}
	return string(b)
}

// spKeyPairs decodes a monomial into its (index, exponent) pairs.
func spKeyPairs(k string) (idx, exp []int) {
	for j := 0; j+4 <= len(k); j += 4 {
		idx = append(idx, int(k[j])<<8|int(k[j+1]))
		exp = append(exp, int(k[j+2])<<8|int(k[j+3]))
	}
	return idx, exp
}

// spKeyMul merges two monomials; ok is false when an exponent leaves uint16.
func spKeyMul(buf []byte, a, b string) ([]byte, bool) {
	buf = buf[:0]
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		ia, ib := a[i:i+2], b[j:j+2]
		switch {
		case ia < ib:
			buf = append(buf, a[i:i+4]...)
			i += 4
		case ia > ib:
			buf = append(buf, b[j:j+4]...)
			j += 4
		default:
			e := (int(a[i+2])<<8 | int(a[i+3])) + (int(b[j+2])<<8 | int(b[j+3]))
			if e > 0xffff {
				return buf, false
			}
			buf = append(buf, a[i], a[i+1], byte(e>>8), byte(e))
			i += 4
			j += 4
		}
	}
	buf = append(buf, a[i:]...)
	buf = append(buf, b[j:]...)
	return buf, true
}

func (p *spPoly) isZero() bool { return len(p.terms) == 0 }

func (p *spPoly) clone() *spPoly {
	q := &spPoly{terms: make(map[string]*big.Int, len(p.terms)), den: new(big.Int).Set(p.den)}
	for k, c := range p.terms {
		q.terms[k] = new(big.Int).Set(c)
	}
	return q
}

func (p *spPoly) neg() *spPoly {
	q := p.clone()
	for _, c := range q.terms {
		c.Neg(c)
	}
	return q
}

// add returns p + s*q for s = ±1.
func (p *spPoly) add(q *spPoly, s int) *spPoly {
	r := &spPoly{terms: make(map[string]*big.Int, len(p.terms)+len(q.terms)), den: new(big.Int)}
	g := new(big.Int).GCD(nil, nil, p.den, q.den)
	mp := new(big.Int).Quo(q.den, g) // multiplier of p's terms
	mq := new(big.Int).Quo(p.den, g)
	r.den.Mul(p.den, mp)
	if s < 0 {
		mq.Neg(mq)
	}
	for k, c := range p.terms {
		r.terms[k] = new(big.Int).Mul(c, mp)
	}
	t := new(big.Int)
	for k, c := range q.terms {
		t.Mul(c, mq)
		if e, ok := r.terms[k]; ok {
			e.Add(e, t)
			if e.Sign() == 0 {
				delete(r.terms, k)
			}
		} else {
			r.terms[k] = new(big.Int).Set(t)
		}
	}
	return r
}

func (p *spPoly) mul(q *spPoly) (*spPoly, error) {
	if len(p.terms) < len(q.terms) {
		p, q = q, p
	}
	r := &spPoly{terms: make(map[string]*big.Int, len(p.terms)), den: new(big.Int).Mul(p.den, q.den)}
	var buf []byte
	var ok bool
	t := new(big.Int)
	for ka, ca := range p.terms {
		for kb, cb := range q.terms {
			if buf, ok = spKeyMul(buf, ka, kb); !ok {
				return nil, fmt.Errorf("exponent too large")
			}
			t.Mul(ca, cb)
			if e, found := r.terms[string(buf)]; found {
				e.Add(e, t)
			} else {
				r.terms[string(buf)] = new(big.Int).Set(t)
			}
		}
	}
	for k, c := range r.terms {
		if c.Sign() == 0 {
			delete(r.terms, k)
		}
	}
	return r, nil
}

// pow returns p^n. A power of a sum is built by repeated multiplication by the base, which keeps
// one factor small; squaring would multiply two large polynomials at the last step.
func (p *spPoly) pow(n int) (*spPoly, error) {
	if len(p.terms) == 1 { // a monomial: one term, whatever n is
		for k, c := range p.terms {
			idx, exp := spKeyPairs(k)
			for j := range exp {
				exp[j] *= n
				if exp[j] > 0xffff {
					return nil, fmt.Errorf("exponent too large")
				}
			}
			q := spZero()
			q.terms[spKey(idx, exp)] = new(big.Int).Exp(c, big.NewInt(int64(n)), nil)
			q.den.Exp(p.den, big.NewInt(int64(n)), nil)
			return q, nil
		}
	}
	r := spConst(big.NewRat(1, 1))
	var err error
	for i := 0; i < n; i++ {
		if r, err = r.mul(p); err != nil {
			return nil, err
		}
	}
	return r, nil
}

// normalize divides the numerators and the denominator by their common factor.
func (p *spPoly) normalize() {
	if len(p.terms) == 0 {
		p.den.SetInt64(1)
		return
	}
	if p.den.IsInt64() && p.den.Int64() == 1 {
		return
	}
	g := new(big.Int).Set(p.den)
	for _, c := range p.terms {
		g.GCD(nil, nil, g, new(big.Int).Abs(c))
		if g.IsInt64() && g.Int64() == 1 {
			return
		}
	}
	p.den.Quo(p.den, g)
	for _, c := range p.terms {
		c.Quo(c, g)
	}
}

// scaleBy multiplies p by a nonzero rational.
func (p *spPoly) scaleBy(r *big.Rat) {
	for _, c := range p.terms {
		c.Mul(c, r.Num())
	}
	p.den.Mul(p.den, r.Denom())
	if p.den.Sign() < 0 {
		p.den.Neg(p.den)
		for _, c := range p.terms {
			c.Neg(c)
		}
	}
	p.normalize()
}

// reduceImaginaryUnit applies i^2 = -1 to the generator at index gi.
func (p *spPoly) reduceImaginaryUnit(gi int) *spPoly {
	r := &spPoly{terms: make(map[string]*big.Int, len(p.terms)), den: new(big.Int).Set(p.den)}
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		c = new(big.Int).Set(c)
		for j := range idx {
			if idx[j] != gi {
				continue
			}
			if exp[j]%4 >= 2 {
				c.Neg(c)
			}
			exp[j] %= 2
		}
		nk := spKey(idx, exp)
		if e, ok := r.terms[nk]; ok {
			e.Add(e, c)
			if e.Sign() == 0 {
				delete(r.terms, nk)
			}
		} else if c.Sign() != 0 {
			r.terms[nk] = c
		}
	}
	return r
}

// spPrintTerm is one decoded term, for sorting and printing. Its pairs are in print (rank) order.
type spPrintTerm struct {
	idx, exp []int
	deg      int
	coeff    *big.Int
}

// generatorRank orders the generators for printing: plain symbols alphabetically, then kernels,
// then denominators. Monomials store their pairs by index; rank is only a print order.
func (g *spGens) generatorRank() []int {
	order := make([]int, len(g.names))
	for i := range order {
		order[i] = i
	}
	class := func(i int) int {
		switch {
		case g.inverse[i]:
			return 2
		case isStandaloneIdentifier(g.names[i]):
			return 0
		}
		return 1
	}
	sort.SliceStable(order, func(a, b int) bool {
		ca, cb := class(order[a]), class(order[b])
		if ca != cb {
			return ca < cb
		}
		return g.names[order[a]] < g.names[order[b]]
	})
	rank := make([]int, len(order))
	for r, i := range order {
		rank[i] = r
	}
	return rank
}

// sortedTerms returns the terms in graded order: higher total degree first, ties broken
// lexicographically on the exponents of the generators in rank order.
func (p *spPoly) sortedTerms(rank []int) []spPrintTerm {
	terms := make([]spPrintTerm, 0, len(p.terms))
	for k, c := range p.terms {
		t := spPrintTerm{coeff: c}
		t.idx, t.exp = spKeyPairs(k)
		sort.Sort(&spPairsByRank{t.idx, t.exp, rank})
		for _, e := range t.exp {
			t.deg += e
		}
		terms = append(terms, t)
	}
	sort.Slice(terms, func(a, b int) bool {
		ta, tb := terms[a], terms[b]
		if ta.deg != tb.deg {
			return ta.deg > tb.deg
		}
		i := 0
		for ; i < len(ta.idx) && i < len(tb.idx); i++ {
			if ra, rb := rank[ta.idx[i]], rank[tb.idx[i]]; ra != rb {
				return ra < rb // the term holding the earlier generator comes first
			}
			if ta.exp[i] != tb.exp[i] {
				return ta.exp[i] > tb.exp[i]
			}
		}
		return len(ta.idx) > len(tb.idx)
	})
	return terms
}

type spPairsByRank struct {
	idx, exp []int
	rank     []int
}

func (s *spPairsByRank) Len() int           { return len(s.idx) }
func (s *spPairsByRank) Less(a, b int) bool { return s.rank[s.idx[a]] < s.rank[s.idx[b]] }
func (s *spPairsByRank) Swap(a, b int) {
	s.idx[a], s.idx[b] = s.idx[b], s.idx[a]
	s.exp[a], s.exp[b] = s.exp[b], s.exp[a]
}

// format prints the polynomial as a flat sum, one term per monomial, in time linear in the output
// (after the sort). It returns the text and the number of terms.
func (p *spPoly) format(g *spGens) (string, int) {
	if p.isZero() {
		return "0", 0
	}
	p.normalize()
	terms := p.sortedTerms(g.generatorRank())
	var b strings.Builder
	denIsOne := p.den.IsInt64() && p.den.Int64() == 1
	num, cden, gcd := new(big.Int), new(big.Int), new(big.Int)
	for n, t := range terms {
		num.Abs(t.coeff)
		cden.Set(p.den)
		if !denIsOne {
			gcd.GCD(nil, nil, num, cden)
			num.Quo(num, gcd)
			cden.Quo(cden, gcd)
		}
		switch {
		case n == 0 && t.coeff.Sign() < 0:
			b.WriteString("-")
		case n > 0 && t.coeff.Sign() < 0:
			b.WriteString(" - ")
		case n > 0:
			b.WriteString(" + ")
		}
		cdenIsOne := cden.IsInt64() && cden.Int64() == 1
		wroteNumerator := false
		if !(cdenIsOne && num.IsInt64() && num.Int64() == 1) {
			b.WriteString(num.String())
			if !cdenIsOne {
				b.WriteString("/")
				b.WriteString(cden.String())
			}
			wroteNumerator = true
		}
		for j, gi := range t.idx {
			if g.inverse[gi] {
				continue
			}
			if wroteNumerator {
				b.WriteString("*")
			}
			writeSpPower(&b, g, gi, t.exp[j])
			wroteNumerator = true
		}
		if !wroteNumerator {
			b.WriteString("1")
		}
		for j, gi := range t.idx {
			if g.inverse[gi] {
				b.WriteString("/")
				writeSpPower(&b, g, gi, t.exp[j])
			}
		}
	}
	return b.String(), len(terms)
}

func writeSpPower(b *strings.Builder, g *spGens, gi, exp int) {
	if g.atomic[gi] {
		b.WriteString(g.names[gi])
	} else {
		b.WriteString("(")
		b.WriteString(g.names[gi])
		b.WriteString(")")
	}
	if exp != 1 {
		fmt.Fprintf(b, "^%d", exp)
	}
}

// spFromAST expands an expression into a sparse polynomial in the generators of g.
//
// kernels = true admits everything: a non-polynomial subexpression becomes a generator, named by
// its text with its own arguments expanded. kernels = false admits only polynomials in symbols
// with rational coefficients and reports anything else as an error (factor and gcd must not treat
// sin(x) and cos(x) as independent indeterminates).
func spFromAST(e ast.Expr, g *spGens, kernels bool) (*spPoly, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return spConst(n.Value), nil
	case *ast.Symbol:
		i, err := g.intern(n.Name, false, true)
		if err != nil {
			return nil, err
		}
		return spGen(i), nil
	case *ast.ComplexLiteral:
		if n.Real.Sign() == 0 && n.Imag.Cmp(big.NewFloat(1)) == 0 {
			if !kernels {
				return nil, fmt.Errorf("the imaginary unit is not a polynomial indeterminate")
			}
			i, err := g.intern("i", false, true)
			if err != nil {
				return nil, err
			}
			return spGen(i), nil
		}
		// a + b*i with exact rational a, b (Ferratica-3cyz1).
		if z, ok := complexLiteralExact(n); ok && kernels {
			i, err := g.intern("i", false, true)
			if err != nil {
				return nil, err
			}
			imag, err := spGen(i).mul(spConst(z.im))
			if err != nil {
				return nil, err
			}
			return spConst(z.re).add(imag, 1), nil
		}
		return nil, fmt.Errorf("unsupported numeric literal %s", ast.Format(e))
	case *ast.UnaryExpr:
		inner, err := spFromAST(n.Expr, g, kernels)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return inner.neg(), nil
		}
		return inner, nil
	case *ast.BinaryExpr:
		return spFromBinary(n, g, kernels)
	case *ast.CallExpr:
		if !kernels {
			return nil, fmt.Errorf("%s is not a polynomial", ast.Format(e))
		}
		if ast.IsRootNumber(n) {
			i, err := g.intern(ast.Format(n), false, true)
			if err != nil {
				return nil, err
			}
			return spGen(i), nil
		}
		args := make([]string, len(n.Args))
		for j, a := range n.Args {
			s, err := spExpandedTextIn(a, g.reduceRoots)
			if err != nil {
				return nil, err
			}
			args[j] = s
		}
		text := n.Callee.Name + "(" + strings.Join(args, ", ") + ")"
		if ast.IsListCall(n) {
			text = "[" + strings.Join(args, ", ") + "]"
		}
		if ast.IsDerivativeCall(n) {
			if orders, _, _ := ast.DerivativeParts(n); len(orders) > 1 {
				// Derivative(1, 0)(f)(x, y): the lists of orders and arguments print as groups.
				group := func(list string) string {
					return "(" + strings.TrimSuffix(strings.TrimPrefix(list, "["), "]") + ")"
				}
				text = n.Callee.Name + group(args[0]) + "(" + args[1] + ")" + group(args[2])
			}
		}
		i, err := g.intern(text, false, true)
		if err != nil {
			return nil, err
		}
		return spGen(i), nil
	}
	return nil, fmt.Errorf("unsupported expression %s", ast.Format(e))
}

// spExpandedText expands a subexpression on its own and prints it (a kernel argument).
func spExpandedText(e ast.Expr) (string, error) { return spExpandedTextIn(e, false) }

// spExpandedTextIn is spExpandedText with the option reduceRoots of spGens.
func spExpandedTextIn(e ast.Expr, reduceRoots bool) (string, error) {
	g := newSpGens()
	g.reduceRoots = reduceRoots
	p, err := spFromAST(e, g, true)
	if err != nil {
		return "", err
	}
	if reduceRoots {
		p = reduceNumberRoots(p, g)
	}
	if gi, ok := g.index["i"]; ok {
		p = p.reduceImaginaryUnit(gi)
	}
	s, _ := p.format(g)
	return s, nil
}

func spFromBinary(n *ast.BinaryExpr, g *spGens, kernels bool) (*spPoly, error) {
	if n.Op == ast.BinaryPow {
		return spFromPower(n, g, kernels)
	}
	left, err := spFromAST(n.Left, g, kernels)
	if err != nil {
		return nil, err
	}
	right, err := spFromAST(n.Right, g, kernels)
	if err != nil {
		return nil, err
	}
	switch n.Op {
	case ast.BinaryAdd:
		return left.add(right, 1), nil
	case ast.BinarySub:
		return left.add(right, -1), nil
	case ast.BinaryMul:
		return left.mul(right)
	case ast.BinaryDiv:
		inv, err := spReciprocal(right, g, kernels)
		if err != nil {
			return nil, err
		}
		return left.mul(inv)
	}
	return nil, fmt.Errorf("unsupported operator in %s", ast.Format(n))
}

// spReciprocal returns 1/d: exactly when d is a single term in numerator generators, and as a
// denominator generator (the expanded text of d) otherwise.
func spReciprocal(d *spPoly, g *spGens, kernels bool) (*spPoly, error) {
	if g.reduceRoots {
		d = reduceNumberRoots(d, g)
	}
	if d.isZero() {
		return nil, fmt.Errorf("division by zero")
	}
	if c, ok := d.terms[""]; ok && len(d.terms) == 1 {
		return spConst(new(big.Rat).SetFrac(d.den, c)), nil
	}
	if !kernels {
		return nil, fmt.Errorf("division by a non-constant")
	}
	d.normalize()
	if len(d.terms) != 1 {
		return spInverseGenerator(d, g)
	}
	// c*g1^e1*...: invert the coefficient, and each generator by name.
	var r *spPoly
	for k, c := range d.terms {
		r = spConst(new(big.Rat).SetFrac(d.den, c))
		idx, exp := spKeyPairs(k)
		for j, gi := range idx {
			if g.inverse[gi] {
				// The reciprocal of a denominator generator would need its numerator back; keep
				// such a monomial whole instead.
				return spInverseGenerator(d, g)
			}
			inv, err := g.intern(g.names[gi], true, g.atomic[gi])
			if err != nil {
				return nil, err
			}
			f, err := spGen(inv).pow(exp[j])
			if err != nil {
				return nil, err
			}
			if r, err = r.mul(f); err != nil {
				return nil, err
			}
		}
	}
	return r, nil
}

func spInverseGenerator(d *spPoly, g *spGens) (*spPoly, error) {
	// Print the denominator primitive with a positive leading coefficient, so that 2*x + 2 and
	// x + 1 are the same generator; the scalar moves into the coefficient.
	scale := spPrimitiveScale(d, g)
	prim := d.clone()
	prim.scaleBy(new(big.Rat).Inv(scale))
	text, _ := prim.format(g)
	i, err := g.intern(text, true, false)
	if err != nil {
		return nil, err
	}
	return spGen(i).mul(spConst(new(big.Rat).Inv(scale)))
}

// spPrimitiveScale returns the rational s with d = s * (primitive integer polynomial whose first
// printed term is positive). d must be nonzero.
func spPrimitiveScale(d *spPoly, g *spGens) *big.Rat {
	d.normalize()
	content := new(big.Int)
	for _, c := range d.terms {
		content.GCD(nil, nil, content, new(big.Int).Abs(c))
	}
	s := new(big.Rat).SetFrac(content, d.den)
	if lead := d.sortedTerms(g.generatorRank()); lead[0].coeff.Sign() < 0 {
		s.Neg(s)
	}
	return s
}

func spFromPower(n *ast.BinaryExpr, g *spGens, kernels bool) (*spPoly, error) {
	if exp, ok := spSmallInteger(n.Right); ok {
		base, err := spFromAST(n.Left, g, kernels)
		if err != nil {
			return nil, err
		}
		if exp >= 0 {
			return base.pow(exp)
		}
		inv, err := spReciprocal(base, g, kernels)
		if err != nil {
			return nil, err
		}
		return inv.pow(-exp)
	}
	if !kernels {
		return nil, fmt.Errorf("%s is not a polynomial", ast.Format(n))
	}
	base, err := spExpandedTextIn(n.Left, g.reduceRoots)
	if err != nil {
		return nil, err
	}
	exp, err := spExpandedTextIn(n.Right, g.reduceRoots)
	if err != nil {
		return nil, err
	}
	// A power kernel is never atomic: as the base of a further "^" it would re-associate.
	i, err := g.intern(spParen(base)+"^"+spParen(exp), false, false)
	if err != nil {
		return nil, err
	}
	return spGen(i), nil
}

// spParen parenthesises anything but an identifier or an unsigned integer.
func spParen(s string) string {
	if isStandaloneIdentifier(s) {
		return s
	}
	for _, r := range s {
		if r < '0' || r > '9' {
			return "(" + s + ")"
		}
	}
	return s
}

// spSmallInteger reads an integer exponent (possibly written with a unary minus).
func spSmallInteger(e ast.Expr) (int, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value.IsInt() && n.Value.Num().IsInt64() {
			if v := n.Value.Num().Int64(); v >= -0xffff && v <= 0xffff {
				return int(v), true
			}
		}
	case *ast.UnaryExpr:
		if v, ok := spSmallInteger(n.Expr); ok {
			if n.Op == ast.UnaryMinus {
				return -v, true
			}
			return v, true
		}
	}
	return 0, false
}

// ExpandFlatString fully expands an expression into a flat sum of monomials in its symbols and
// kernels, and returns the sum with its number of terms. Products are distributed over sums and
// integer powers are multiplied out, also inside function arguments; i^2 is reduced to -1.
// Nothing else is rewritten: expand is not simplify.
func ExpandFlatString(expr string) (string, int, error) {
	return expandFlat(expr, newSpGens())
}

// ExpandReducingRootsString is ExpandFlatString for the command expand, which also reduces whole powers of roots of numbers:
// (x + sqrt(2))^2 is x^2 + 2*x*sqrt(2) + 2.
func ExpandReducingRootsString(expr string) (string, int, error) {
	g := newSpGens()
	g.reduceRoots = true
	return expandFlat(expr, g)
}

func expandFlat(expr string, g *spGens) (string, int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", 0, err
	}
	p, err := spFromAST(parsed, g, true)
	if err != nil {
		return "", 0, err
	}
	if g.reduceRoots {
		p = reduceNumberRoots(p, g)
	}
	if gi, ok := g.index["i"]; ok {
		p = p.reduceImaginaryUnit(gi)
	}
	out, n := p.format(g)
	return out, n, nil
}
