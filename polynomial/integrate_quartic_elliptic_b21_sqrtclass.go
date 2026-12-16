package polynomial

// Square roots of rational numbers in a tower of algebraic constants, kept INDEPENDENT. Q(sqrt(d1), sqrt(d2), ...) is
// a field of degree 2^k exactly when the square classes of the d_i (the squarefree parts) are independent in
// Q*/Q*^2 (Lang, Algebra, VI Thm 8.1 for m = 2, mu_2 in Q; the same square-class criterion as
// polynomial/radical_square_class.go). A generator g with g^2 = d whose class is a product of earlier classes would
// make the algebra a PRODUCT of fields with zero divisors, and the exact zero tests of the one-radical engine would
// then call a true zero (sqrt(-3) - sqrt(-3), two spellings of one number) nonzero. So a new radicand is reduced to
// c^2 m, m squarefree, and sqrt(d) = c sqrt(m); sqrt(m) is a new generator only when the class of m is independent of
// the earlier ones, and otherwise the product of the earlier generators divided by a rational (the product of the
// radicands, divided by m, is a rational square u^2).

import (
	"fmt"
	"math/big"
	"sort"

	"ferratica/ast"
)

const qtMaxTrial = 1000000

// qtSquarefree writes the integer n != 0 as s^2 * m with m squarefree (sign carried by m); ok=false when n is too
// large to factor by trial division.
func qtSquarefree(n *big.Int) (s *big.Int, m *big.Int, primes []int64, ok bool) {
	m = big.NewInt(1)
	if n.Sign() < 0 {
		m.Neg(m)
	}
	rest := new(big.Int).Abs(n)
	s = big.NewInt(1)
	for p := int64(2); p <= qtMaxTrial; p++ {
		bp := big.NewInt(p)
		if new(big.Int).Mul(bp, bp).Cmp(rest) > 0 {
			break
		}
		e := 0
		for new(big.Int).Mod(rest, bp).Sign() == 0 {
			rest.Div(rest, bp)
			e++
		}
		if e > 0 {
			for i := 0; i < e/2; i++ {
				s.Mul(s, bp)
			}
			if e%2 == 1 {
				m.Mul(m, bp)
				primes = append(primes, p)
			}
		}
	}
	if rest.Cmp(big.NewInt(1)) > 0 {
		if new(big.Int).Mul(big.NewInt(qtMaxTrial), big.NewInt(qtMaxTrial)).Cmp(rest) < 0 {
			// rest may still hold a square of a prime above the trial bound
			r := new(big.Int).Sqrt(rest)
			if new(big.Int).Mul(r, r).Cmp(rest) != 0 {
				return nil, nil, nil, false
			}
			s.Mul(s, r)
		} else if r := new(big.Int).Sqrt(rest); new(big.Int).Mul(r, r).Cmp(rest) == 0 {
			s.Mul(s, r)
		} else {
			m.Mul(m, rest)
			primes = append(primes, rest.Int64())
		}
	}
	return s, m, primes, true
}

// qtClass is one independent square class: the squarefree integer, its generator and its prime support (-1 for the sign).
type qtClass struct {
	m       *big.Int
	gen     *RationalFunc
	support map[int64]bool
}

// sqrtOfRational returns an element of K whose square is d (d a nonzero rational), adding a generator only for an
// independent square class.
func (b *qtBuilder) sqrtOfRational(d *big.Rat) (*RationalFunc, error) {
	n := new(big.Int).Mul(d.Num(), d.Denom())
	s, m, primes, ok := qtSquarefree(n)
	if !ok {
		return nil, errEllipticDecline
	}
	c := new(big.Rat).SetFrac(s, d.Denom()) // d = c^2 m
	if m.Cmp(big.NewInt(1)) == 0 {
		return qtRat(c), nil
	}
	support := map[int64]bool{}
	for _, p := range primes {
		support[p] = true
	}
	if m.Sign() < 0 {
		support[-1] = true
	}
	combo, found := b.solveClass(support)
	if !found {
		name := fmt.Sprintf("qeG%d", len(b.order)+1)
		g := b.tw.addGenerator(name, []*RationalFunc{qtRat(new(big.Rat).Neg(new(big.Rat).SetInt(m))), ekConst(0), ekConst(1)})
		b.rename[name] = ast.NewCall("sqrt", ast.NewInteger(new(big.Int).Set(m)))
		b.order = append(b.order, name)
		b.classes = append(b.classes, qtClass{m: m, gen: g, support: support})
		return b.mulRat(g, c), nil
	}
	// sqrt(m) = (prod of the generators in combo) / u with u^2 = (prod m_j) / m.
	prod := ekConst(1)
	pm := big.NewInt(1)
	for _, j := range combo {
		prod = b.mul(prod, b.classes[j].gen)
		pm.Mul(pm, b.classes[j].m)
	}
	u, okU := qtRatSqrt(new(big.Rat).SetFrac(pm, m))
	if !okU {
		return nil, errEllipticDecline
	}
	return b.mulRat(b.div(prod, qtRat(u)), c), nil
}

func (b *qtBuilder) mulRat(x *RationalFunc, c *big.Rat) *RationalFunc { return b.mul(x, qtRat(c)) }

// solveClass finds the subset of existing classes whose support (symmetric difference) equals target, by Gaussian
// elimination over GF(2) on the prime indices.
func (b *qtBuilder) solveClass(target map[int64]bool) ([]int, bool) {
	var primes []int64
	seen := map[int64]bool{}
	add := func(s map[int64]bool) {
		for p := range s {
			if !seen[p] {
				seen[p] = true
				primes = append(primes, p)
			}
		}
	}
	for _, c := range b.classes {
		add(c.support)
	}
	add(target)
	sort.Slice(primes, func(i, j int) bool { return primes[i] < primes[j] })
	idx := map[int64]int{}
	for i, p := range primes {
		idx[p] = i
	}
	type row struct {
		vec  *big.Int
		used *big.Int
	}
	vec := func(s map[int64]bool) *big.Int {
		v := new(big.Int)
		for p := range s {
			v.SetBit(v, idx[p], 1)
		}
		return v
	}
	var basis []row
	// reduce clears, in order of decreasing leading bit, every leading bit of the basis from r.
	reduce := func(r row) row {
		for _, o := range basis {
			if r.vec.Bit(topBit(o.vec)) == 1 {
				r.vec = new(big.Int).Xor(r.vec, o.vec)
				r.used = new(big.Int).Xor(r.used, o.used)
			}
		}
		return r
	}
	for i, c := range b.classes {
		r := reduce(row{vec(c.support), new(big.Int).SetBit(new(big.Int), i, 1)})
		if r.vec.Sign() != 0 {
			basis = append(basis, r)
			sort.Slice(basis, func(x, y int) bool { return topBit(basis[x].vec) > topBit(basis[y].vec) })
		}
	}
	t := reduce(row{vec(target), new(big.Int)})
	if t.vec.Sign() != 0 {
		return nil, false
	}
	var combo []int
	for i := range b.classes {
		if t.used.Bit(i) == 1 {
			combo = append(combo, i)
		}
	}
	return combo, true
}

func topBit(v *big.Int) int { return v.BitLen() - 1 }
