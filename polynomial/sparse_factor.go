package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Factorization of multivariate polynomials (and rational functions) over Q for the command line,
// and the multivariate gcd.
//
// Method: Kronecker's. For a primitive f in Z[x_1..x_n] with partial degrees d_i, the
// substitution x_i -> t^((d_1+1)*...*(d_(i-1)+1)) is injective on the monomials within these degrees, so it maps f to a primitive F in
// Z[t], and every factorization f = g*h to F = G*H. Hence each irreducible factor of f maps to the
// product of a sub-multiset of the irreducible factors of F. The factors of F come from the
// certified univariate factorizer; a sub-multiset S is a factor of f exactly when the decoded
// product g of S and the decoded cofactor h satisfy g*h = f, which is checked by multiplication.
// Enumerating the sub-multisets that contain one fixed univariate factor by increasing size makes
// the first hit irreducible: a proper factor of it containing that univariate factor would be a
// smaller sub-multiset and would have been hit first. If no proper sub-multiset hits, what is left
// of f is irreducible.
//
// Before that, a variable is taken out for each grading of f (sparse_factor_grading.go).
//
// The recombination is exponential in the number of univariate factors and the image degree grows
// like the product of the d_i + 1, so two guardrails apply (CLAUDE.md §7 override; no tracking bead yet): the image
// degree is capped at factorKroneckerDegreeCap and the number of tested sub-multisets at
// factorRecombinationCap. Past either, and whenever the univariate factorization is not certified
// irreducible, the result is ErrFactorDeclined: never an unproven "irreducible". The complete
// algorithm would lift a bivariate or univariate image by Hensel's lemma (Wang's EEZ, or MCA
// Algorithm 15.22 generalised) instead of substituting.

// ErrFactorDeclined reports that the factorizer gave up without an answer.
var ErrFactorDeclined = errors.New("factorization declined")

const (
	factorKroneckerDegreeCap = 6000
	factorRecombinationCap   = 1 << 21
)

// FactorTerm is one irreducible factor with its multiplicity (negative in a denominator).
type FactorTerm struct {
	Factor       string
	Multiplicity int
}

// FactorResult is unit * prod Factor^Multiplicity; Text is that product written out.
type FactorResult struct {
	Unit    string
	Factors []FactorTerm
	Text    string
}

type spPolyFactor struct {
	poly *spPoly
	mult int
}

// spFraction is num/den with polynomial num and den (no kernels), not in lowest terms.
type spFraction struct{ num, den *spPoly }

// spLeaf converts a subexpression that is not to be split further; handled = false sends the
// walker into the arithmetic node instead.
type spLeaf func(e ast.Expr) (p *spPoly, handled bool, err error)

// spPolynomialLeaf admits polynomials in symbols only.
func spPolynomialLeaf(g *spGens) spLeaf {
	return func(e ast.Expr) (*spPoly, bool, error) {
		switch e.(type) {
		case *ast.UnaryExpr, *ast.BinaryExpr:
			return nil, false, nil
		}
		p, err := spFromAST(e, g, false)
		return p, true, err
	}
}

// spFractionFromAST writes e as a quotient of polynomials in the generators its leaves produce.
func spFractionFromAST(e ast.Expr, leaf spLeaf) (*spFraction, error) {
	one := func() *spPoly { return spConst(big.NewRat(1, 1)) }
	if p, handled, err := leaf(e); err != nil {
		return nil, err
	} else if handled {
		return &spFraction{p, one()}, nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		f, err := spFractionFromAST(n.Expr, leaf)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			f.num = f.num.neg()
		}
		return f, nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			exp, ok := spSmallInteger(n.Right)
			if !ok {
				return nil, fmt.Errorf("%s is not a rational function", ast.Format(e))
			}
			f, err := spFractionFromAST(n.Left, leaf)
			if err != nil {
				return nil, err
			}
			if exp < 0 {
				if f.num.isZero() {
					return nil, fmt.Errorf("division by zero")
				}
				f.num, f.den, exp = f.den, f.num, -exp
			}
			if f.num, err = f.num.pow(exp); err != nil {
				return nil, err
			}
			if f.den, err = f.den.pow(exp); err != nil {
				return nil, err
			}
			return f, nil
		}
		l, err := spFractionFromAST(n.Left, leaf)
		if err != nil {
			return nil, err
		}
		r, err := spFractionFromAST(n.Right, leaf)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			if n.Op == ast.BinaryDiv {
				if r.num.isZero() {
					return nil, fmt.Errorf("division by zero")
				}
				r.num, r.den = r.den, r.num
			}
			num, err := l.num.mul(r.num)
			if err != nil {
				return nil, err
			}
			den, err := l.den.mul(r.den)
			if err != nil {
				return nil, err
			}
			return &spFraction{num, den}, nil
		case ast.BinaryAdd, ast.BinarySub:
			sign := 1
			if n.Op == ast.BinarySub {
				sign = -1
			}
			if len(l.den.terms) == 1 && len(r.den.terms) == 1 && l.den.terms[""] != nil && r.den.terms[""] != nil {
				// Both denominators are constants: fold them into the numerators.
				ln, rn := l.num.clone(), r.num.clone()
				ln.scaleBy(new(big.Rat).SetFrac(l.den.den, l.den.terms[""]))
				rn.scaleBy(new(big.Rat).SetFrac(r.den.den, r.den.terms[""]))
				return &spFraction{ln.add(rn, sign), one()}, nil
			}
			a, err := l.num.mul(r.den)
			if err != nil {
				return nil, err
			}
			b, err := r.num.mul(l.den)
			if err != nil {
				return nil, err
			}
			den, err := l.den.mul(r.den)
			if err != nil {
				return nil, err
			}
			return &spFraction{a.add(b, sign), den}, nil
		}
		return nil, fmt.Errorf("unsupported operator in %s", ast.Format(e))
	}
	return nil, fmt.Errorf("unsupported expression %s", ast.Format(e))
}

// FactorExprString factors a polynomial, or a rational function, in any number of symbols into
// irreducible factors over Q.
func FactorExprString(expr string) (*FactorResult, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	g := newSpGens()
	frac, err := spFractionFromAST(parsed, spPolynomialLeaf(g))
	if err != nil {
		return nil, err
	}
	return factorFraction(frac, g)
}

// factorFraction factors a quotient of polynomials in the generators of g.
func factorFraction(frac *spFraction, g *spGens) (*FactorResult, error) {
	if frac.num.isZero() {
		return &FactorResult{Unit: "0", Factors: []FactorTerm{}, Text: "0"}, nil
	}
	unit, factors, err := spFactorize(frac.num, g)
	if err != nil {
		return nil, err
	}
	denUnit, denFactors, err := spFactorize(frac.den, g)
	if err != nil {
		return nil, err
	}
	unit.Quo(unit, denUnit)
	return factorResult(unit, "", factors, denFactors, g), nil
}

// factorResult writes unit * (product of factors) / (product of denFactors). unitText, when not empty, is the unit in place of unit.
func factorResult(unit *big.Rat, unitText string, factors, denFactors []spPolyFactor, g *spGens) *FactorResult {
	// Cancel the common factors: the same irreducible prints the same.
	type entry struct {
		text string
		spPolyFactor
	}
	byText := map[string]*entry{}
	var entries []*entry
	collect := func(fs []spPolyFactor, sign int) {
		for _, f := range fs {
			text, _ := f.poly.format(g)
			e := byText[text]
			if e == nil {
				e = &entry{text: text, spPolyFactor: spPolyFactor{poly: f.poly}}
				byText[text] = e
				entries = append(entries, e)
			}
			e.mult += sign * f.mult
		}
	}
	collect(factors, 1)
	collect(denFactors, -1)
	rank := g.generatorRank()
	degree := func(e *entry) int { return e.poly.sortedTerms(rank)[0].deg }
	sort.SliceStable(entries, func(a, b int) bool {
		ea, eb := entries[a], entries[b]
		if (ea.mult < 0) != (eb.mult < 0) {
			return eb.mult < 0
		}
		if da, db := degree(ea), degree(eb); da != db {
			return da < db
		}
		if len(ea.poly.terms) != len(eb.poly.terms) {
			return len(ea.poly.terms) < len(eb.poly.terms)
		}
		return ea.text < eb.text
	})
	res := &FactorResult{Unit: unit.RatString(), Factors: []FactorTerm{}}
	if unitText != "" {
		res.Unit = unitText
	}
	var num, den []string
	for _, e := range entries {
		if e.mult == 0 {
			continue
		}
		res.Factors = append(res.Factors, FactorTerm{Factor: e.text, Multiplicity: e.mult})
		m := e.mult
		if m < 0 {
			m = -m
		}
		// A factor always prints parenthesised unless it is a bare symbol: "-x" and "2*x" cannot
		// occur (factors are primitive with a positive leading term), but "x + 1" can.
		s := spParen(e.text)
		if m != 1 {
			s += fmt.Sprintf("^%d", m)
		}
		if e.mult > 0 {
			num = append(num, s)
		} else {
			den = append(den, s)
		}
	}
	one := big.NewRat(1, 1)
	var b strings.Builder
	switch {
	case unitText != "":
		// A product is read from the left, so only a sum needs parentheses.
		if strings.Contains(unitText, " ") {
			unitText = "(" + unitText + ")"
		}
		b.WriteString(unitText)
		if len(num) > 0 {
			b.WriteString("*")
		}
	case len(num) == 0:
		b.WriteString(unit.RatString())
	case unit.Cmp(one) == 0:
	case unit.Cmp(new(big.Rat).Neg(one)) == 0:
		b.WriteString("-")
	case unit.IsInt():
		b.WriteString(unit.RatString() + "*")
	default:
		b.WriteString("(" + unit.RatString() + ")*")
	}
	b.WriteString(strings.Join(num, "*"))
	for _, d := range den {
		b.WriteString("/" + d)
	}
	res.Text = b.String()
	return res
}

// spFactorize returns the unit and the irreducible factors (primitive, integer coefficients,
// positive leading term) of a nonzero polynomial.
func spFactorize(p *spPoly, g *spGens) (*big.Rat, []spPolyFactor, error) {
	unit := spPrimitiveScale(p, g)
	f := p.clone()
	f.scaleBy(new(big.Rat).Inv(unit))
	var out []spPolyFactor

	// The variables, and the monomial content.
	minExp := map[int]int{}
	first := true
	for k := range f.terms {
		idx, exp := spKeyPairs(k)
		seen := map[int]int{}
		for j, gi := range idx {
			seen[gi] = exp[j]
		}
		if first {
			minExp, first = seen, false
			continue
		}
		for gi, e := range minExp {
			if s := seen[gi]; s < e {
				minExp[gi] = s
			}
		}
	}
	var contentIdx, contentExp []int
	for gi, e := range minExp {
		if e > 0 {
			contentIdx = append(contentIdx, gi)
		}
	}
	sort.Ints(contentIdx)
	for _, gi := range contentIdx {
		contentExp = append(contentExp, minExp[gi])
		out = append(out, spPolyFactor{spGen(gi), minExp[gi]})
	}
	if len(contentIdx) > 0 {
		stripped := spZero()
		for k, c := range f.terms {
			idx, exp := spKeyPairs(k)
			for j, gi := range idx {
				exp[j] -= minExp[gi]
			}
			stripped.terms[spKey(idx, exp)] = c
		}
		f = stripped
	}
	vars, degs := spVarDegrees(f)
	if len(vars) == 0 {
		return unit, out, nil
	}
	if linearIrreducible(f, vars, degs) { // sparse_factor_linear.go
		if spPrimitiveScale(f, g).Sign() < 0 {
			f = f.neg()
			unit.Neg(unit)
		}
		return unit, append(out, spPolyFactor{f, 1}), nil
	}

	allVars := vars
	f, grading := spGradingReduce(f, allVars)
	vars, degs = spVarDegrees(f)

	// One variable: the univariate factorizer directly (Kronecker with n = 1 is the identity).
	radix := make([]int, len(degs))
	for j, d := range degs {
		radix[j] = d + 1
	}
	image, err := spKroneckerImage(f, vars, radix)
	if err != nil {
		return nil, nil, err
	}
	pool, err := factorIntegerUnivariateCertified(image)
	if err != nil {
		return nil, nil, err
	}
	tested := 0
	for len(pool) > 0 {
		g1, h1, rest, err := spKroneckerSplit(f, image, pool, vars, radix, &tested)
		if err != nil {
			return nil, nil, err
		}
		if g1 == nil { // no proper sub-multiset is a factor: f is irreducible
			g1, h1, rest = f, nil, nil
		}
		g1 = spGradingRestore(g1, allVars, grading)
		// Give the factor a positive leading term; the sign goes to the cofactor, or to the unit.
		if spPrimitiveScale(g1, g).Sign() < 0 {
			g1 = g1.neg()
			if h1 != nil {
				h1 = h1.neg()
			} else {
				unit.Neg(unit)
			}
		}
		merged := false
		for j := range out {
			if spEqual(out[j].poly, g1) {
				out[j].mult++
				merged = true
			}
		}
		if !merged {
			out = append(out, spPolyFactor{g1, 1})
		}
		if h1 == nil {
			break
		}
		f, pool = h1, rest
		if image, err = spKroneckerImage(f, vars, radix); err != nil {
			return nil, nil, err
		}
	}
	return unit, out, nil
}

func spEqual(a, b *spPoly) bool {
	if len(a.terms) != len(b.terms) || a.den.Cmp(b.den) != 0 {
		return false
	}
	for k, c := range a.terms {
		if d, ok := b.terms[k]; !ok || c.Cmp(d) != 0 {
			return false
		}
	}
	return true
}

// spVarDegrees returns the generators that occur in f, sorted, with their partial degrees.
func spVarDegrees(f *spPoly) (vars, degs []int) {
	deg := map[int]int{}
	for k := range f.terms {
		idx, exp := spKeyPairs(k)
		for j, gi := range idx {
			if exp[j] > deg[gi] {
				deg[gi] = exp[j]
			}
		}
	}
	for gi := range deg {
		vars = append(vars, gi)
	}
	sort.Ints(vars)
	for _, gi := range vars {
		degs = append(degs, deg[gi])
	}
	return vars, degs
}

// spKroneckerImage maps an integer polynomial f to its image under vars[i] -> t^(radix[0]*...*radix[i-1]), as the list
// of coefficients by degree.
func spKroneckerImage(f *spPoly, vars, radix []int) ([]*big.Int, error) {
	weight := map[int]int{}
	w := 1
	for j, gi := range vars {
		weight[gi] = w
		if w > factorKroneckerDegreeCap {
			return nil, fmt.Errorf("%w: the Kronecker image has degree above %d", ErrFactorDeclined, factorKroneckerDegreeCap)
		}
		w *= radix[j]
	}
	top := 0
	degOf := func(k string) int {
		idx, exp := spKeyPairs(k)
		d := 0
		for j, gi := range idx {
			d += exp[j] * weight[gi]
		}
		return d
	}
	for k := range f.terms {
		if d := degOf(k); d > top {
			top = d
		}
	}
	if top > factorKroneckerDegreeCap {
		return nil, fmt.Errorf("%w: the Kronecker image has degree %d, above %d", ErrFactorDeclined, top, factorKroneckerDegreeCap)
	}
	image := make([]*big.Int, top+1)
	for i := range image {
		image[i] = new(big.Int)
	}
	for k, c := range f.terms {
		image[degOf(k)].Set(c)
	}
	return image, nil
}

// spKroneckerDecode inverts spKroneckerImage; ok is false when a digit exceeds the partial degree
// bound, i.e. the univariate polynomial is not the image of a divisor of the polynomial bounded.
func spKroneckerDecode(image []*big.Int, vars, bound, radix []int) (*spPoly, bool) {
	p := spZero()
	exp := make([]int, len(vars))
	for d, c := range image {
		if c.Sign() == 0 {
			continue
		}
		e := d
		for j := range vars {
			exp[j] = e % radix[j]
			if exp[j] > bound[j] {
				return nil, false
			}
			e /= radix[j]
		}
		if e != 0 {
			return nil, false
		}
		p.terms[spKey(vars, exp)] = new(big.Int).Set(c)
	}
	return p, true
}

// spKroneckerSplit looks for an irreducible factor of f among the sub-multisets of pool that
// contain pool[0], smallest first. It returns the factor, the cofactor and the cofactor's pool,
// or a nil factor when f is irreducible.
func spKroneckerSplit(f *spPoly, image []*big.Int, pool [][]*big.Int, vars, radix []int, tested *int) (g1, h1 *spPoly, rest [][]*big.Int, err error) {
	_, bound := spVarDegreesFor(f, vars)
	n := len(pool)
	choice := make([]int, 0, n)
	var try func(start, need int, prod []*big.Int) bool
	try = func(start, need int, prod []*big.Int) bool {
		if need == 0 {
			*tested++
			if *tested > factorRecombinationCap {
				err = fmt.Errorf("%w: more than %d recombinations of the univariate factors", ErrFactorDeclined, factorRecombinationCap)
				return true
			}
			cand, ok := spKroneckerDecode(prod, vars, bound, radix)
			if !ok {
				return false
			}
			quo, exact := intPolyExactDiv(image, prod)
			if !exact {
				return false
			}
			cof, ok := spKroneckerDecode(quo, vars, bound, radix)
			if !ok {
				return false
			}
			check, mulErr := cand.mul(cof)
			if mulErr != nil || !spEqual(check, f) {
				return false
			}
			g1, h1 = cand, cof
			return true
		}
		for i := start; i <= n-need; i++ {
			choice = append(choice, i)
			if try(i+1, need-1, intPolyMul(prod, pool[i])) {
				return true
			}
			choice = choice[:len(choice)-1]
		}
		return false
	}
	for size := 1; size < n; size++ {
		choice = append(choice[:0], 0)
		if try(1, size-1, pool[0]) {
			if err != nil {
				return nil, nil, nil, err
			}
			used := map[int]bool{}
			for _, i := range choice {
				used[i] = true
			}
			for i := range pool {
				if !used[i] {
					rest = append(rest, pool[i])
				}
			}
			return g1, h1, rest, nil
		}
	}
	return nil, nil, nil, nil
}

func spVarDegreesFor(f *spPoly, vars []int) ([]int, []int) {
	have, degs := spVarDegrees(f)
	deg := map[int]int{}
	for j, gi := range have {
		deg[gi] = degs[j]
	}
	out := make([]int, len(vars))
	for j, gi := range vars {
		out[j] = deg[gi]
	}
	return vars, out
}

func intPolyMul(a, b []*big.Int) []*big.Int {
	out := make([]*big.Int, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Int)
	}
	t := new(big.Int)
	for i, x := range a {
		if x.Sign() == 0 {
			continue
		}
		for j, y := range b {
			out[i+j].Add(out[i+j], t.Mul(x, y))
		}
	}
	return out
}

// intPolyExactDiv returns a/b when b divides a in Z[t].
func intPolyExactDiv(a, b []*big.Int) ([]*big.Int, bool) {
	if len(b) == 0 || len(a) < len(b) {
		return nil, false
	}
	rem := make([]*big.Int, len(a))
	for i := range a {
		rem[i] = new(big.Int).Set(a[i])
	}
	lead := b[len(b)-1]
	quo := make([]*big.Int, len(a)-len(b)+1)
	t, m := new(big.Int), new(big.Int)
	for i := len(quo) - 1; i >= 0; i-- {
		q := new(big.Int)
		q.QuoRem(rem[i+len(b)-1], lead, m)
		if m.Sign() != 0 {
			return nil, false
		}
		quo[i] = q
		if q.Sign() == 0 {
			continue
		}
		for j, y := range b {
			rem[i+j].Sub(rem[i+j], t.Mul(q, y))
		}
	}
	for _, r := range rem {
		if r.Sign() != 0 {
			return nil, false
		}
	}
	return quo, true
}

// factorIntegerUnivariateCertified factors a primitive integer polynomial, given by its
// coefficients, into irreducibles over Q, each primitive with a positive leading coefficient and
// repeated by its multiplicity. A factorization that is not certified irreducible is declined.
func factorIntegerUnivariateCertified(coeffs []*big.Int) ([][]*big.Int, error) {
	rats := make([]*big.Rat, len(coeffs))
	for i, c := range coeffs {
		rats[i] = new(big.Rat).SetInt(c)
	}
	const tVar = "t"
	factors, certified, err := FactorUnivariateQCertified(buildPolyOverFieldFromRatCoeffs(rats, tVar))
	if err != nil {
		return nil, err
	}
	if !certified {
		return nil, fmt.Errorf("%w: the univariate factorization is not certified irreducible", ErrFactorDeclined)
	}
	var out [][]*big.Int
	for _, fac := range factors {
		if fac.Degree() < 1 {
			continue
		}
		rc, err := polyOverFieldDenseRatCoeffs(fac)
		if err != nil {
			return nil, err
		}
		// Clear denominators and content.
		lcm := big.NewInt(1)
		for _, r := range rc {
			d := r.Denom()
			lcm.Mul(lcm, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, lcm, d)))
		}
		ints := make([]*big.Int, len(rc))
		content := new(big.Int)
		for i, r := range rc {
			ints[i] = new(big.Int).Mul(r.Num(), new(big.Int).Quo(lcm, r.Denom()))
			content.GCD(nil, nil, content, new(big.Int).Abs(ints[i]))
		}
		if ints[len(ints)-1].Sign() < 0 {
			content.Neg(content)
		}
		for _, c := range ints {
			c.Quo(c, content)
		}
		out = append(out, ints)
	}
	return out, nil
}

// spToPolyMV converts through the dense monomial-map form.
func spToPolyMV(p *spPoly, g *spGens) *PolyMV {
	d := make(densePoly, len(p.terms))
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		m := make(map[string]int, len(idx))
		for j, gi := range idx {
			m[g.names[gi]] = exp[j]
		}
		d[encodeMonomial(m)] = new(big.Rat).SetFrac(c, p.den)
	}
	if len(d) == 0 {
		return NewPolyConst(new(big.Rat))
	}
	return densePolyToPolyMV(d)
}

func spFromPolyMV(p *PolyMV, g *spGens) (*spPoly, error) {
	out := spZero()
	for key, c := range polyMVToDense(p) {
		term := spConst(c)
		for name, e := range decodeMonomial(key) {
			gi, err := g.intern(name, false, true)
			if err != nil {
				return nil, err
			}
			f, err := spGen(gi).pow(e)
			if err != nil {
				return nil, err
			}
			if term, err = term.mul(f); err != nil {
				return nil, err
			}
		}
		out = out.add(term, 1)
	}
	return out, nil
}

// GCDExprString returns the greatest common divisor of two polynomials in any number of symbols
// over Q, primitive with a positive leading term. With a variable, the polynomials are read as
// univariate in it over the field of the other symbols, and the gcd is returned primitive in that
// variable (its content in the other symbols is a unit there).
func GCDExprString(pExpr, qExpr, variable string) (string, error) {
	g := newSpGens()
	var polys [2]*PolyMV
	var zero [2]bool
	for i, expr := range []string{pExpr, qExpr} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			return "", err
		}
		sp, err := spFromAST(parsed, g, false)
		if err != nil {
			return "", err
		}
		zero[i] = sp.isZero()
		polys[i] = spToPolyMV(sp, g)
	}
	var gcd *PolyMV
	switch {
	case zero[0] && zero[1]:
		return "0", nil
	case zero[0]:
		gcd = polys[1]
	case zero[1]:
		gcd = polys[0]
	default:
		gcd = PolyMVGCD(polys[0], polys[1])
	}
	if gcd == nil || gcd.IsZero() {
		return "", fmt.Errorf("gcd: no result")
	}
	// PolyMVGCD's result is a candidate until it divides both inputs (Brown 1971, Sec 4.3).
	for i := range polys {
		if zero[i] {
			continue
		}
		if _, err := PolyMVExactDiv(polys[i], gcd); err != nil {
			return "", fmt.Errorf("gcd: the candidate does not divide the input: %w", err)
		}
	}
	if variable != "" {
		if content := polyMVContentInVar(gcd, variable); content != nil && !content.IsConstant() {
			reduced, err := PolyMVExactDiv(gcd, content)
			if err != nil {
				return "", err
			}
			gcd = reduced
		}
	}
	sp, err := spFromPolyMV(gcd, g)
	if err != nil {
		return "", err
	}
	sp.scaleBy(new(big.Rat).Inv(spPrimitiveScale(sp, g)))
	text, _ := sp.format(g)
	return text, nil
}

// FactorGaussianString factors a univariate polynomial with rational coefficients over Q(i). The
// factors are monic, and Unit is the leading coefficient of the polynomial.
func FactorGaussianString(expr string) (*FactorResult, error) {
	symbols, _, err := ExprSymbolsString(expr)
	if err != nil {
		return nil, err
	}
	if len(symbols) != 1 {
		return nil, fmt.Errorf("factorization over Q(i) takes a polynomial in one variable, got %d symbols", len(symbols))
	}
	const unitVar = "gaussianUnitI"
	mainVar := symbols[0]
	f, err := parseStandalonePoly(expr, mainVar)
	if err != nil {
		return nil, err
	}
	minPoly := buildPolyOverFieldFromRatCoeffs([]*big.Rat{big.NewRat(1, 1), new(big.Rat), big.NewRat(1, 1)}, unitVar)
	factors, certified, err := FactorOverNumberFieldCertified(f, minPoly, unitVar, mainVar)
	if err != nil {
		return nil, err
	}
	if !certified {
		return nil, fmt.Errorf("%w: the factorization over Q(i) is not certified irreducible", ErrFactorDeclined)
	}
	// The certified factorization leaves the leading coefficient out.
	coeffs, err := polyOverFieldDenseRatCoeffs(f)
	if err != nil {
		return nil, err
	}
	unit := coeffs[len(coeffs)-1]
	res := &FactorResult{Unit: unit.RatString(), Factors: []FactorTerm{}}
	var parts []string
	for _, fac := range factors {
		text := strings.ReplaceAll(fac.String(), unitVar, "i")
		if fac.Degree() < 1 {
			return &FactorResult{Unit: text, Factors: []FactorTerm{}, Text: spParen(text)}, nil
		}
		if n := len(res.Factors); n > 0 && res.Factors[n-1].Factor == text {
			res.Factors[n-1].Multiplicity++
		} else {
			res.Factors = append(res.Factors, FactorTerm{Factor: text, Multiplicity: 1})
		}
	}
	for _, t := range res.Factors {
		s := spParen(t.Factor)
		if t.Multiplicity != 1 {
			s += fmt.Sprintf("^%d", t.Multiplicity)
		}
		parts = append(parts, s)
	}
	res.Text = strings.Join(parts, "*")
	switch {
	case unit.Cmp(big.NewRat(-1, 1)) == 0:
		res.Text = "-" + res.Text
	case unit.Cmp(big.NewRat(1, 1)) != 0:
		res.Text = res.Unit + "*" + res.Text
	}
	return res, nil
}
