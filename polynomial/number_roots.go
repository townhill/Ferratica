package polynomial

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Roots of rational numbers in expand and factor.
//
// A principal root satisfies (r^(p/q))^q = r^p for every rational r that is not 0, a negative one too, so whole powers of it are
// rational numbers: sqrt(2)^2 is 2. expand uses only this and keeps the root as it is written.
//
// factor needs to know when a sum of roots is 0. It writes each root of a positive number by the primes in it: sqrt(12) is
// 2*3^(1/2), and a prime p has one generator p^(1/L), L the common denominator of all its exponents. The products of these generators with
// exponents below L are linearly independent over Q (Kneser 1975, p. 307: the group of the roots has index prod L over Q, since
// p_1^(e_1)*...*p_k^(e_k) with 0 <= e_i < 1 is rational only when all e_i are 0, and the roots are real, so no root of unity but
// ±1 comes in). So a polynomial in them with every exponent below L is 0 exactly when it has no terms.

// rationalConstantOf is the value of an expression in rational numbers alone.
func rationalConstantOf(e ast.Expr) (*big.Rat, bool) {
	p, err := spFromAST(e, newSpGens(), false)
	if err != nil || len(p.terms) > 1 || len(p.terms) == 1 && p.terms[""] == nil {
		return nil, false
	}
	if p.isZero() {
		return new(big.Rat), true
	}
	return new(big.Rat).SetFrac(p.terms[""], p.den), true
}

// numberRootOf reads sqrt(r), cbrt(r) and r^(p/q), with r a rational number that is not 0 and p/q not an integer.
func numberRootOf(e ast.Expr) (r, exponent *big.Rat, ok bool) {
	var base ast.Expr
	switch n := e.(type) {
	case *ast.CallExpr:
		if len(n.Args) != 1 {
			return nil, nil, false
		}
		switch n.Callee.Name {
		case "sqrt":
			exponent = big.NewRat(1, 2)
		case "cbrt":
			exponent = big.NewRat(1, 3)
		default:
			return nil, nil, false
		}
		base = n.Args[0]
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, nil, false
		}
		if exponent, ok = rationalConstantOf(n.Right); !ok || exponent.IsInt() {
			return nil, nil, false
		}
		base = n.Left
	default:
		return nil, nil, false
	}
	r, ok = rationalConstantOf(base)
	return r, exponent, ok && r.Sign() != 0
}

// maxRootIndex bounds the index of a root whose powers are reduced, and the size of the power of the number under it.
const maxRootIndex = 1 << 10

// ratPower is r^n.
func ratPower(r *big.Rat, n int) *big.Rat {
	if n < 0 {
		r, n = new(big.Rat).Inv(r), -n
	}
	e := big.NewInt(int64(n))
	return new(big.Rat).SetFrac(new(big.Int).Exp(r.Num(), e, nil), new(big.Int).Exp(r.Denom(), e, nil))
}

// reduceNumberRoots replaces the whole powers of the generators that are roots of numbers, in the numerator and the denominator:
// sqrt(2)^3 is 2*sqrt(2), and 1/sqrt(2)^2 is 1/2.
func reduceNumberRoots(p *spPoly, g *spGens) *spPoly {
	type root struct {
		power        *big.Rat // the root to the power index
		index        int
		above, below int // the generators for the root and for its reciprocal, or -1
	}
	roots := map[string]*root{}
	byGenerator := map[int]*root{}
	for gi, name := range g.names {
		if !strings.HasPrefix(name, "sqrt(") && !strings.HasPrefix(name, "cbrt(") && !strings.Contains(name, "^(") {
			continue
		}
		found := roots[name]
		if found == nil {
			e, err := parseStandaloneExpr(name)
			if err != nil {
				continue
			}
			r, exponent, ok := numberRootOf(e)
			if !ok || !exponent.Num().IsInt64() || absInt64(exponent.Num().Int64()) > maxRootIndex || exponent.Denom().Cmp(big.NewInt(maxRootIndex)) > 0 {
				continue
			}
			found = &root{power: ratPower(r, int(exponent.Num().Int64())), index: int(exponent.Denom().Int64()), above: -1, below: -1}
			roots[name] = found
		}
		if g.inverse[gi] {
			found.below = gi
		} else {
			found.above = gi
		}
		byGenerator[gi] = found
	}
	if len(roots) == 0 {
		return p
	}
	terms := map[string]*big.Rat{}
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		coefficient := new(big.Rat).SetFrac(c, p.den)
		net := map[*root]int{}
		left := map[int]int{}
		for j, gi := range idx {
			switch r := byGenerator[gi]; {
			case r == nil:
				left[gi] = exp[j]
			case g.inverse[gi]:
				net[r] -= exp[j]
			default:
				net[r] += exp[j]
			}
		}
		for r, e := range net {
			coefficient.Mul(coefficient, ratPower(r.power, e/r.index))
			if e %= r.index; e > 0 {
				left[r.above] = e
			} else if e < 0 {
				left[r.below] = -e
			}
		}
		generators := slices.Sorted(maps.Keys(left))
		exponents := make([]int, len(generators))
		for j, gi := range generators {
			exponents[j] = left[gi]
		}
		addRatTerm(terms, spKey(generators, exponents), coefficient)
	}
	return spFromRatTerms(terms)
}

func addRatTerm(terms map[string]*big.Rat, key string, c *big.Rat) {
	if have := terms[key]; have != nil {
		have.Add(have, c)
		return
	}
	terms[key] = new(big.Rat).Set(c)
}

// spFromRatTerms is the polynomial with these terms, some of which may be 0.
func spFromRatTerms(terms map[string]*big.Rat) *spPoly {
	out := spZero()
	for _, c := range terms {
		d := c.Denom()
		out.den.Mul(out.den, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, out.den, d)))
	}
	for k, c := range terms {
		if c.Sign() != 0 {
			out.terms[k] = new(big.Int).Mul(c.Num(), new(big.Int).Quo(out.den, c.Denom()))
		}
	}
	return out
}

// primeRoots writes roots of numbers as products of powers of the generators p^(1/L).
type primeRoots struct {
	g      *spGens
	index  map[string]int // L by prime
	primes map[int]string // the prime of a generator
	unit   int            // the generator i, for square roots of negative numbers, or -1
}

// primeRootPrefix names the generators of primeRoots, which are not printed.
const primeRootPrefix = "\x00root:"

// maxRootDigits bounds the numbers under a root that are factored.
const maxRootDigits = 40

func newPrimeRoots(g *spGens) *primeRoots {
	return &primeRoots{g: g, index: map[string]int{}, primes: map[int]string{}, unit: -1}
}

// exponentsOf lists the primes of |r| with their exponents in |r|^exponent.
func (n *primeRoots) exponentsOf(r, exponent *big.Rat) (map[string]*big.Rat, error) {
	out := map[string]*big.Rat{}
	for sign, part := range []*big.Int{r.Num(), r.Denom()} {
		part = new(big.Int).Abs(part)
		if len(part.String()) > maxRootDigits {
			return nil, fmt.Errorf("%w: the number under a root has more than %d digits", ErrFactorDeclined, maxRootDigits)
		}
		factors, err := FactorIntMCA(part)
		if err != nil {
			return nil, err
		}
		for _, f := range factors {
			e := new(big.Rat).Mul(exponent, big.NewRat(int64(f.Exp), 1))
			if sign == 1 {
				e.Neg(e)
			}
			out[f.Prime.String()] = e
		}
	}
	return out, nil
}

// note records the indices of a root before any is written.
func (n *primeRoots) note(r, exponent *big.Rat) error {
	exponents, err := n.exponentsOf(r, exponent)
	if err != nil {
		return err
	}
	for prime, e := range exponents {
		d := e.Denom()
		have := big.NewInt(int64(max(n.index[prime], 1)))
		l := new(big.Int).Mul(have, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, have, d)))
		if l.Cmp(big.NewInt(maxRootIndex)) > 0 {
			return fmt.Errorf("%w: the roots of numbers have too high an index", ErrFactorDeclined)
		}
		n.index[prime] = int(l.Int64())
	}
	return nil
}

// write returns r^exponent as an expression in the generators, which are symbols there.
func (n *primeRoots) write(r, exponent *big.Rat) (ast.Expr, error) {
	exponents, err := n.exponentsOf(r, exponent)
	if err != nil {
		return nil, err
	}
	out := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	if r.Sign() < 0 {
		// The principal square root of a negative number is i times that of its absolute value.
		if exponent.Denom().Cmp(big.NewInt(2)) != 0 {
			return nil, fmt.Errorf("a root of the negative number %s is not a polynomial", r.RatString())
		}
		if n.unit, err = n.g.intern(primeRootPrefix+"i", false, true); err != nil {
			return nil, err
		}
		out = ast.NewPower(ast.NewVariable(primeRootPrefix+"i"), ast.NewNumberLiteral(new(big.Rat).SetInt(exponent.Num())))
	}
	for _, prime := range slices.Sorted(maps.Keys(exponents)) {
		e := new(big.Rat).Mul(exponents[prime], big.NewRat(int64(n.index[prime]), 1))
		base := ast.Expr(ast.NewVariable(primeRootPrefix + prime))
		if n.index[prime] == 1 {
			value, _ := new(big.Rat).SetString(prime)
			base = ast.NewNumberLiteral(value)
		} else {
			gi, err := n.g.intern(primeRootPrefix+prime, false, true)
			if err != nil {
				return nil, err
			}
			n.primes[gi] = prime
		}
		out = ast.NewMul(out, ast.NewPower(base, ast.NewNumberLiteral(e)))
	}
	return out, nil
}

// reduce brings the exponents of the generators below their index, and those of i below 2.
func (n *primeRoots) reduce(p *spPoly) *spPoly {
	if n.unit >= 0 {
		p = p.reduceImaginaryUnit(n.unit)
	}
	terms := map[string]*big.Rat{}
	changed := false
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		coefficient := new(big.Rat).SetFrac(c, p.den)
		for j, gi := range idx {
			prime, ok := n.primes[gi]
			if !ok || exp[j] < n.index[prime] {
				continue
			}
			value, _ := new(big.Rat).SetString(prime)
			coefficient.Mul(coefficient, ratPower(value, exp[j]/n.index[prime]))
			exp[j] %= n.index[prime]
			changed = true
		}
		addRatTerm(terms, spKey(idx, exp), coefficient)
	}
	if !changed {
		return p
	}
	return spFromRatTerms(terms)
}

// split separates a monomial into its part in the generators and the rest.
func (n *primeRoots) split(k string) (root, rest string) {
	idx, exp := spKeyPairs(k)
	var rootIdx, rootExp, restIdx, restExp []int
	for j, gi := range idx {
		if _, ok := n.primes[gi]; ok {
			rootIdx, rootExp = append(rootIdx, gi), append(rootExp, exp[j])
		} else {
			restIdx, restExp = append(restIdx, gi), append(restExp, exp[j])
		}
	}
	return spKey(rootIdx, rootExp), spKey(restIdx, restExp)
}

// occurIn reports that some term of p has a generator.
func (n *primeRoots) occurIn(p *spPoly) bool {
	for k := range p.terms {
		if root, _ := n.split(k); root != "" {
			return true
		}
	}
	return false
}

// display writes each product of generators as one root, sqrt(6) for 2^(1/2)*3^(1/2).
func (n *primeRoots) display(p *spPoly) (*spPoly, error) {
	terms := map[string]*big.Rat{}
	for k, c := range p.terms {
		root, rest := n.split(k)
		if root != "" {
			idx, exp := spKeyPairs(root)
			exponents := make([]*big.Rat, len(idx))
			q := big.NewInt(1)
			for j, gi := range idx {
				exponents[j] = big.NewRat(int64(exp[j]), int64(n.index[n.primes[gi]]))
				d := exponents[j].Denom()
				q.Mul(q, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, q, d)))
			}
			under := big.NewInt(1)
			for j, gi := range idx {
				prime, _ := new(big.Int).SetString(n.primes[gi], 10)
				e := new(big.Int).Quo(new(big.Int).Mul(exponents[j].Num(), q), exponents[j].Denom())
				under.Mul(under, prime.Exp(prime, e, nil))
			}
			name, atomic := under.String()+"^(1/"+q.String()+")", false
			switch q.Int64() {
			case 2:
				name, atomic = "sqrt("+under.String()+")", true
			case 3:
				name, atomic = "cbrt("+under.String()+")", true
			}
			gi, err := n.g.intern(name, false, atomic)
			if err != nil {
				return nil, err
			}
			idx, exp = spKeyPairs(rest)
			at, _ := slices.BinarySearch(idx, gi)
			rest = spKey(slices.Insert(idx, at, gi), slices.Insert(exp, at, 1))
		}
		addRatTerm(terms, rest, new(big.Rat).SetFrac(c, p.den))
	}
	return spFromRatTerms(terms), nil
}
