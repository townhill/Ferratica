package polynomial

import (
	"fmt"
	"math/big"
	"slices"
)

// Factorization over the field of the roots in the coefficients.
//
// The products of the generators p^(1/L) that occur in the coefficients generate a finite group G modulo Q*, and the field
// K = Q(G) has the elements of G as a basis over Q (number_roots.go). FactorOverNumberFieldCertified wants K as Q(alpha) with the minimal
// polynomial of alpha. alpha is an element of G, or a sum of multiples of all, whose powers 1, alpha, ..., alpha^(n-1) are independent; these
// powers written in the basis give the minimal polynomial and the way back.

// maxRootFieldDegree bounds the degree of K.
const maxRootFieldDegree = 16

type rootField struct {
	roots *primeRoots
	basis []string // the elements of G as monomials, 1 first
	at    map[string]int
	// inPowers[j] writes basis[j] in the powers of alpha, and powers[k] is alpha^k in the generators.
	inPowers [][]*big.Rat
	powers   []*spPoly
	minimal  []*big.Rat // the coefficients of the minimal polynomial below the leading 1
}

// newRootField builds K for the roots in the terms of ps.
func newRootField(roots *primeRoots, ps ...*spPoly) (*rootField, error) {
	k := &rootField{roots: roots, basis: []string{""}, at: map[string]int{"": 0}}
	var generators []string
	for _, p := range ps {
		for term := range p.terms {
			if root, _ := roots.split(term); root != "" && !slices.Contains(generators, root) {
				generators = append(generators, root)
			}
		}
	}
	slices.Sort(generators)
	for next := 0; next < len(k.basis); next++ {
		for _, generator := range generators {
			product, err := rootMonomial(k.basis[next]).mul(rootMonomial(generator))
			if err != nil {
				return nil, err
			}
			for element := range roots.reduce(product).terms {
				if _, known := k.at[element]; !known {
					k.at[element] = len(k.basis)
					k.basis = append(k.basis, element)
				}
			}
			if len(k.basis) > maxRootFieldDegree {
				return nil, fmt.Errorf("%w: the roots in the coefficients need a field of degree above %d", ErrFactorDeclined, maxRootFieldDegree)
			}
		}
	}
	// One element, or all with different multiples.
	n := len(k.basis)
	var candidates []*spPoly
	for _, element := range k.basis[1:] {
		candidates = append(candidates, rootMonomial(element))
	}
	for step := range n {
		sum := spZero()
		for j, element := range k.basis[1:] {
			term := rootMonomial(element)
			term.scaleBy(big.NewRat(int64(1+j*step), 1))
			sum = sum.add(term, 1)
		}
		candidates = append(candidates, sum)
	}
	for _, alpha := range candidates {
		ok, err := k.generatedBy(alpha)
		if err != nil {
			return nil, err
		}
		if ok {
			return k, nil
		}
	}
	return nil, fmt.Errorf("%w: no generator of the field of the roots was found", ErrFactorDeclined)
}

func rootMonomial(key string) *spPoly {
	return &spPoly{terms: map[string]*big.Int{key: big.NewInt(1)}, den: big.NewInt(1)}
}

// coordinates writes an element of K in the basis.
func (k *rootField) coordinates(p *spPoly) []*big.Rat {
	out := make([]*big.Rat, len(k.basis))
	for j := range out {
		out[j] = new(big.Rat)
	}
	for key, c := range p.terms {
		out[k.at[key]].SetFrac(c, p.den)
	}
	return out
}

// generatedBy tries alpha as the generator of K, and fills the tables when it is one.
func (k *rootField) generatedBy(alpha *spPoly) (bool, error) {
	n := len(k.basis)
	power := spConst(big.NewRat(1, 1))
	k.powers = nil
	columns := make([][]*big.Rat, 0, n+1)
	for range n + 1 {
		k.powers = append(k.powers, power)
		columns = append(columns, k.coordinates(power))
		next, err := power.mul(alpha)
		if err != nil {
			return false, err
		}
		power = k.roots.reduce(next)
		power.normalize()
	}
	matrix := make([][]*big.Rat, n)
	for i := range matrix {
		matrix[i] = make([]*big.Rat, n)
		for j := range matrix[i] {
			matrix[i][j] = columns[j][i]
		}
	}
	k.inPowers = nil
	for j := range n {
		right := make([]*big.Rat, n)
		for i := range right {
			right[i] = new(big.Rat)
		}
		right[j].SetInt64(1)
		solution, err := SolveLinearSystemBigRat(matrix, right)
		if err != nil {
			return false, nil // the powers are dependent
		}
		k.inPowers = append(k.inPowers, solution)
	}
	last, err := SolveLinearSystemBigRat(matrix, columns[n])
	if err != nil {
		return false, nil
	}
	k.minimal = last
	for _, c := range k.minimal {
		c.Neg(c)
	}
	return true, nil
}

// inverse is 1/p for an element of K that is not 0.
func (k *rootField) inverse(p *spPoly) (*spPoly, error) {
	n := len(k.basis)
	matrix := make([][]*big.Rat, n)
	for i := range matrix {
		matrix[i] = make([]*big.Rat, n)
	}
	for j, element := range k.basis {
		product, err := p.mul(rootMonomial(element))
		if err != nil {
			return nil, err
		}
		for i, c := range k.coordinates(k.roots.reduce(product)) {
			matrix[i][j] = c
		}
	}
	one := make([]*big.Rat, n)
	for i := range one {
		one[i] = new(big.Rat)
	}
	one[0].SetInt64(1)
	solution, err := SolveLinearSystemBigRat(matrix, one)
	if err != nil {
		return nil, err
	}
	terms := map[string]*big.Rat{}
	for j, element := range k.basis {
		terms[element] = solution[j]
	}
	return spFromRatTerms(terms), nil
}

// factorOverRoots factors a fraction whose coefficients have roots of numbers in them.
func factorOverRoots(frac *spFraction, roots *primeRoots) (*FactorResult, error) {
	k, err := newRootField(roots, frac.num, frac.den)
	if err != nil {
		return nil, err
	}
	numUnit, factors, err := k.factorize(frac.num)
	if err != nil {
		return nil, err
	}
	denUnit, denFactors, err := k.factorize(frac.den)
	if err != nil {
		return nil, err
	}
	inverse, err := k.inverse(denUnit)
	if err != nil {
		return nil, err
	}
	unit, err := numUnit.mul(inverse)
	if err != nil {
		return nil, err
	}
	unit = roots.reduce(unit)
	unit.normalize()
	for _, list := range [][]spPolyFactor{factors, denFactors} {
		for i := range list {
			if list[i].poly, err = roots.display(list[i].poly); err != nil {
				return nil, err
			}
		}
	}
	if c := unit.terms[""]; c != nil && len(unit.terms) == 1 {
		return factorResult(new(big.Rat).SetFrac(c, unit.den), "", factors, denFactors, roots.g), nil
	}
	shown, err := roots.display(unit)
	if err != nil {
		return nil, err
	}
	text, _ := shown.format(roots.g)
	return factorResult(new(big.Rat), text, factors, denFactors, roots.g), nil
}

// factorize returns an element of K and the irreducible factors over K of p: each has the leading coefficient in Q, positive, and no
// rational number divides it.
func (k *rootField) factorize(p *spPoly) (*spPoly, []spPolyFactor, error) {
	var out []spPolyFactor
	var unknowns []int
	vars, _ := spVarDegrees(p)
	for _, gi := range vars {
		if _, isRoot := k.roots.primes[gi]; isRoot {
			continue
		}
		before := p
		if rest, divided := spWithoutPowerOf(p, gi); divided {
			_, high := spCoefficientsIn(before, gi)
			_, low := spCoefficientsIn(rest, gi)
			out = append(out, spPolyFactor{spGen(gi), high - low})
			p = rest
		}
		if spHasGenerator(p, gi) {
			unknowns = append(unknowns, gi)
		}
	}
	switch len(unknowns) {
	case 0:
		return p, out, nil
	case 1:
	default:
		return nil, nil, fmt.Errorf("%w: coefficients with roots of numbers are factored for a polynomial in one symbol or function, and this one has %d", ErrFactorDeclined, len(unknowns))
	}
	unknown := unknowns[0]
	coefficients, degree := spCoefficientsIn(p, unknown)
	unit := coefficients[degree]

	// In the powers of alpha, with plain names.
	const unknownName, alphaName = "factorUnknown", "factorAlpha"
	h := newSpGens()
	unknownAt, _ := h.intern(unknownName, false, true)
	alphaAt, _ := h.intern(alphaName, false, true)
	terms := map[string]*big.Rat{}
	for d, c := range coefficients {
		for key, n := range c.terms {
			value := new(big.Rat).SetFrac(n, c.den)
			for e, w := range k.inPowers[k.at[key]] {
				addRatTerm(terms, spKey([]int{unknownAt, alphaAt}, []int{d, e}), new(big.Rat).Mul(value, w))
			}
		}
	}
	text, _ := spFromRatTerms(terms).format(h)
	f, err := parseStandalonePoly(text, unknownName)
	if err != nil {
		return nil, nil, err
	}
	minimal := buildPolyOverFieldFromRatCoeffs(append(slices.Clone(k.minimal), big.NewRat(1, 1)), alphaName)
	found, certified, err := FactorOverNumberFieldCertified(f, minimal, alphaName, unknownName)
	if err != nil {
		return nil, nil, err
	}
	if !certified {
		return nil, nil, fmt.Errorf("%w: the factorization over the field of the roots is not certified irreducible", ErrFactorDeclined)
	}
	product := unit
	for _, factor := range found {
		parsed, err := parseStandaloneExpr(factor.String())
		if err != nil {
			return nil, nil, err
		}
		own, err := spFractionFromAST(parsed, spPolynomialLeaf(h))
		if err != nil {
			return nil, nil, err
		}
		if len(own.den.terms) != 1 || own.den.terms[""] == nil {
			return nil, nil, fmt.Errorf("%w: a factor has a denominator", ErrFactorDeclined)
		}
		own.num.scaleBy(new(big.Rat).SetFrac(own.den.den, own.den.terms[""]))
		back := spZero()
		for key, c := range own.num.terms {
			idx, exp := spKeyPairs(key)
			term := spConst(new(big.Rat).SetFrac(c, own.num.den))
			for j, gi := range idx {
				power := spGen(unknown)
				if gi == alphaAt {
					if exp[j] >= len(k.powers) {
						return nil, nil, fmt.Errorf("%w: a coefficient is not reduced", ErrFactorDeclined)
					}
					power = k.powers[exp[j]]
				} else if power, err = power.pow(exp[j]); err != nil {
					return nil, nil, err
				}
				if term, err = term.mul(power); err != nil {
					return nil, nil, err
				}
			}
			back = back.add(term, 1)
		}
		back = k.roots.reduce(back)
		back.normalize()
		content := new(big.Int)
		for _, c := range back.terms {
			content.GCD(nil, nil, content, new(big.Int).Abs(c))
		}
		if content.Sign() == 0 {
			return nil, nil, fmt.Errorf("%w: a factor is 0", ErrFactorDeclined)
		}
		scale := new(big.Rat).SetFrac(content, back.den)
		back.scaleBy(new(big.Rat).Inv(scale))
		unit = unit.clone()
		unit.scaleBy(scale)
		if product, err = product.mul(back); err != nil {
			return nil, nil, err
		}
		product = k.roots.reduce(product)
		product.scaleBy(scale)
		if at := slices.IndexFunc(out, func(o spPolyFactor) bool { return spEqual(o.poly, back) }); at >= 0 {
			out[at].mult++
		} else {
			out = append(out, spPolyFactor{back, 1})
		}
	}
	if difference := product.add(p, -1); !difference.isZero() {
		return nil, nil, fmt.Errorf("%w: the product of the factors is not the polynomial", ErrFactorDeclined)
	}
	return unit, out, nil
}
