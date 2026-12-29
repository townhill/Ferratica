package polynomial

import (
	"fmt"
	"math/big"
	"math/bits"
	"sort"
	"strings"
)

// Polynomials over Z in at most four symbols, for the linear systems of creative telescoping (hyper_telescope.go). A monomial is a
// machine word with 16 bits for each exponent, so its order is the lexicographic one, multiplying two monomials adds two words, and an exact
// division is the schoolbook one. The degrees that occur are far below 2^16: hyperMaxDegree bounds them.

const (
	hyperSymbols   = 4
	hyperMaxDegree = 1 << 14
)

type packedTerm struct {
	e uint64
	c *big.Int
}

// packedPoly has its terms in decreasing order, without zero coefficients. nil is 0.
type packedPoly []packedTerm

func packedInt(n int64) packedPoly { return packedBig(big.NewInt(n)) }

func packedBig(n *big.Int) packedPoly {
	if n.Sign() == 0 {
		return nil
	}
	return packedPoly{{0, new(big.Int).Set(n)}}
}

func packedShift(symbol int) uint { return uint(16 * (hyperSymbols - 1 - symbol)) }

func packedSymbol(symbol int) packedPoly {
	return packedPoly{{1 << packedShift(symbol), big.NewInt(1)}}
}

func packedFrom(at map[uint64]*big.Int) packedPoly {
	out := make(packedPoly, 0, len(at))
	for e, c := range at {
		if c.Sign() != 0 {
			out = append(out, packedTerm{e, c})
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].e > out[j].e })
	return out
}

func (p packedPoly) isZero() bool { return len(p) == 0 }

// combine is p + s*q.
func (p packedPoly) combine(q packedPoly, s int64) packedPoly {
	out := make(packedPoly, 0, len(p)+len(q))
	scale := big.NewInt(s)
	for len(p) > 0 || len(q) > 0 {
		switch {
		case len(q) == 0 || len(p) > 0 && p[0].e > q[0].e:
			out = append(out, p[0])
			p = p[1:]
		case len(p) == 0 || q[0].e > p[0].e:
			out = append(out, packedTerm{q[0].e, new(big.Int).Mul(q[0].c, scale)})
			q = q[1:]
		default:
			c := new(big.Int).Mul(q[0].c, scale)
			if c.Add(c, p[0].c).Sign() != 0 {
				out = append(out, packedTerm{p[0].e, c})
			}
			p, q = p[1:], q[1:]
		}
	}
	return out
}

func (p packedPoly) add(q packedPoly) packedPoly { return p.combine(q, 1) }
func (p packedPoly) sub(q packedPoly) packedPoly { return p.combine(q, -1) }
func (p packedPoly) neg() packedPoly             { return packedPoly(nil).combine(p, -1) }

func (p packedPoly) scale(n *big.Int) packedPoly {
	if n.Sign() == 0 {
		return nil
	}
	out := make(packedPoly, len(p))
	for i, t := range p {
		out[i] = packedTerm{t.e, new(big.Int).Mul(t.c, n)}
	}
	return out
}

func (p packedPoly) mul(q packedPoly) packedPoly {
	if len(p) == 0 || len(q) == 0 {
		return nil
	}
	if len(p) > len(q) {
		p, q = q, p
	}
	if len(p) == 1 {
		out := make(packedPoly, len(q))
		for i, t := range q {
			out[i] = packedTerm{t.e + p[0].e, new(big.Int).Mul(t.c, p[0].c)}
		}
		return out
	}
	at := make(map[uint64]*big.Int, 2*len(q))
	product := new(big.Int)
	for _, a := range p {
		for _, b := range q {
			product.Mul(a.c, b.c)
			if c := at[a.e+b.e]; c != nil {
				c.Add(c, product)
			} else {
				at[a.e+b.e] = new(big.Int).Set(product)
			}
		}
	}
	return packedFrom(at)
}

func (p packedPoly) pow(n int) packedPoly {
	out := packedInt(1)
	for ; n > 0; n-- {
		out = out.mul(p)
	}
	return out
}

// quotient is p/q for a q that divides p over Z. ok is false when it does not.
func (p packedPoly) quotient(q packedPoly) (out packedPoly, ok bool) {
	if len(q) == 0 {
		return nil, false
	}
	divide := func(e uint64, c *big.Int) (packedTerm, bool) {
		for s := uint(0); s < 64; s += 16 {
			if e>>s&0xffff < q[0].e>>s&0xffff {
				return packedTerm{}, false
			}
		}
		n, r := new(big.Int).QuoRem(c, q[0].c, new(big.Int))
		return packedTerm{e - q[0].e, n}, r.Sign() == 0
	}
	if len(q) == 1 {
		out = make(packedPoly, len(p))
		for i, t := range p {
			if out[i], ok = divide(t.e, t.c); !ok {
				return nil, false
			}
		}
		return out, true
	}
	for rest := p; len(rest) > 0; {
		t, ok := divide(rest[0].e, rest[0].c)
		if !ok {
			return nil, false
		}
		out = append(out, t)
		rest = rest.sub(q.mul(packedPoly{t}))
	}
	return out, true
}

// degree is the degree in one symbol, -1 for 0.
func (p packedPoly) degree(symbol int) int {
	d := -1
	for _, t := range p {
		d = max(d, int(t.e>>packedShift(symbol)&0xffff))
	}
	return d
}

func (p packedPoly) equal(q packedPoly) bool { return p.sub(q).isZero() }

// integer is the value of a constant.
func (p packedPoly) integer() (*big.Int, bool) {
	switch {
	case len(p) == 0:
		return new(big.Int), true
	case len(p) == 1 && p[0].e == 0:
		return p[0].c, true
	}
	return nil, false
}

// polyMV is the polynomial for the rest of the package.
func (p packedPoly) polyMV(names []string) *PolyMV {
	d := make(densePoly, len(p))
	for _, t := range p {
		m := map[string]int{}
		for i, name := range names {
			if e := int(t.e >> packedShift(i) & 0xffff); e > 0 {
				m[name] = e
			}
		}
		d[encodeMonomial(m)] = new(big.Rat).SetInt(t.c)
	}
	if len(d) == 0 {
		return NewPolyConst(new(big.Rat))
	}
	return densePolyToPolyMV(d)
}

func (p packedPoly) rational(names []string) *RationalFunc {
	return NewRationalFunc(p.polyMV(names), polyOne)
}

// packedPrime is 2^61 - 1.
const packedPrime = 1<<61 - 1

func mulPrime(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	s := lo&packedPrime + (lo>>61 | hi<<3)
	if s >= packedPrime {
		s -= packedPrime
	}
	return s
}

func powPrime(a uint64, n uint64) uint64 {
	out := uint64(1)
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out = mulPrime(out, a)
		}
		a = mulPrime(a, a)
	}
	return out
}

// at is the value at a point modulo packedPrime.
func (p packedPoly) at(point [hyperSymbols]uint64) uint64 {
	prime := new(big.Int).SetUint64(packedPrime)
	sum, r := uint64(0), new(big.Int)
	for _, t := range p {
		v := r.Mod(t.c, prime).Uint64()
		for i := range point {
			if e := t.e >> packedShift(i) & 0xffff; e > 0 {
				v = mulPrime(v, powPrime(point[i], e))
			}
		}
		if sum += v; sum >= packedPrime {
			sum -= packedPrime
		}
	}
	return sum
}

// hyperPoly is a polynomial in the summation index with coefficients in the other symbols, lowest degree first.
type hyperPoly []packedPoly

func (p hyperPoly) trim() hyperPoly {
	for len(p) > 0 && p[len(p)-1].isZero() {
		p = p[:len(p)-1]
	}
	return p
}

func (p hyperPoly) degree() int { return len(p) - 1 }

func (p hyperPoly) add(q hyperPoly, s int64) hyperPoly {
	out := make(hyperPoly, max(len(p), len(q)))
	for i := range out {
		if i < len(p) {
			out[i] = p[i]
		}
		if i < len(q) {
			out[i] = out[i].combine(q[i], s)
		}
	}
	return out.trim()
}

func (p hyperPoly) mul(q hyperPoly) hyperPoly {
	if len(p) == 0 || len(q) == 0 {
		return nil
	}
	out := make(hyperPoly, len(p)+len(q)-1)
	for i := range p {
		for j := range q {
			out[i+j] = out[i+j].add(p[i].mul(q[j]))
		}
	}
	return out.trim()
}

func (p hyperPoly) scale(c packedPoly) hyperPoly { return p.mul(hyperPoly{c}) }

// compose is p(q).
func (p hyperPoly) compose(q hyperPoly) hyperPoly {
	var out hyperPoly
	for i := len(p) - 1; i >= 0; i-- {
		out = out.mul(q).add(hyperPoly{p[i]}, 1)
	}
	return out.trim()
}

// mapCoefficients applies a substitution of the other symbols.
func (p hyperPoly) mapCoefficients(f func(packedPoly) packedPoly) hyperPoly {
	out := make(hyperPoly, len(p))
	for i, c := range p {
		out[i] = f(c)
	}
	return out.trim()
}

// shifted is p with symbol replaced by symbol + by.
func (p packedPoly) shifted(symbol int, by int64) packedPoly {
	if by == 0 || p.degree(symbol) <= 0 {
		return p
	}
	step := packedSymbol(symbol).add(packedInt(by))
	powers := []packedPoly{packedInt(1)}
	at := make([]packedPoly, p.degree(symbol)+1)
	for _, t := range p {
		e := t.e >> packedShift(symbol) & 0xffff
		at[e] = append(at[e], packedTerm{t.e &^ (0xffff << packedShift(symbol)), t.c})
	}
	var out packedPoly
	for e, c := range at {
		if e > 0 {
			powers = append(powers, powers[e-1].mul(step))
		}
		out = out.add(c.mul(powers[e]))
	}
	return out
}

// hyperAffine is K*k + S·symbols + C with integers, for the summation index k.
type hyperAffine struct {
	K int64
	S [hyperSymbols]int64
	C int64
}

func (a hyperAffine) plus(b hyperAffine, s int64) hyperAffine {
	a.K += s * b.K
	a.C += s * b.C
	for i := range a.S {
		a.S[i] += s * b.S[i]
	}
	return a
}

func (a hyperAffine) isZero() bool { return a == hyperAffine{} }

// parameter reports a symbol other than the recurrence variable, which is symbol 0.
func (a hyperAffine) hasParameter() bool { return a.S[1] != 0 || a.S[2] != 0 || a.S[3] != 0 }

// constant is the form without k.
func (a hyperAffine) constant() packedPoly {
	out := packedInt(a.C)
	for i, s := range a.S {
		out = out.add(packedSymbol(i).scale(big.NewInt(s)))
	}
	return out
}

func (a hyperAffine) poly() hyperPoly {
	return hyperPoly{a.constant(), packedInt(a.K)}.trim()
}

// normal is the primitive form with a positive first coefficient, and the integer it was divided by.
func (a hyperAffine) normal() (hyperAffine, int64) {
	g := gcdInt64(a.K, a.C)
	first := a.K
	for _, s := range a.S {
		g = gcdInt64(g, s)
		if first == 0 {
			first = s
		}
	}
	if first == 0 {
		first = a.C
	}
	if g == 0 {
		return a, 1
	}
	if first < 0 {
		g = -g
	}
	a.K /= g
	a.C /= g
	for i := range a.S {
		a.S[i] /= g
	}
	return a, g
}

// text writes the form without the index: 2*n+m-1.
func (a hyperAffine) text(names []string) string {
	var b strings.Builder
	write := func(c int64, name string) {
		if c == 0 {
			return
		}
		switch {
		case c < 0:
			b.WriteByte('-')
			c = -c
		case b.Len() > 0:
			b.WriteByte('+')
		}
		switch {
		case name == "":
			fmt.Fprint(&b, c)
		case c == 1:
			b.WriteString(name)
		default:
			fmt.Fprintf(&b, "%d*%s", c, name)
		}
	}
	// The positive terms first, so that no form begins with a minus without need.
	for _, positive := range []bool{true, false} {
		for i, s := range a.S {
			if i < len(names) && (s > 0) == positive {
				write(s, names[i])
			}
		}
		if (a.C > 0) == positive {
			write(a.C, "")
		}
	}
	if b.Len() == 0 {
		return "0"
	}
	return b.String()
}

// readHyperPoly turns a polynomial of the package into one in k, times 1/den. ok is false when it has a symbol that is not listed or a
// degree out of range.
func readHyperPoly(p *PolyMV, k string, names []string) (out hyperPoly, den *big.Int, ok bool) {
	terms := polyMVToDense(p)
	den = big.NewInt(1)
	for _, c := range terms {
		den.Mul(den, new(big.Int).Quo(c.Denom(), new(big.Int).GCD(nil, nil, den, c.Denom())))
	}
	at := map[int]map[uint64]*big.Int{}
	degree := -1
	for key, c := range terms {
		if c.Sign() == 0 {
			continue
		}
		e, power := uint64(0), 0
		for name, exponent := range decodeMonomial(key) {
			if exponent < 0 || exponent > hyperMaxDegree {
				return nil, nil, false
			}
			if name == k {
				power = exponent
				continue
			}
			i := indexOfString(names, name)
			if i < 0 {
				return nil, nil, false
			}
			e |= uint64(exponent) << packedShift(i)
		}
		if at[power] == nil {
			at[power] = map[uint64]*big.Int{}
		}
		degree = max(degree, power)
		at[power][e] = new(big.Int).Mul(c.Num(), new(big.Int).Quo(den, c.Denom()))
	}
	out = make(hyperPoly, degree+1)
	for power, c := range at {
		out[power] = packedFrom(c)
	}
	return out, den, true
}

func indexOfString(list []string, s string) int {
	for i, v := range list {
		if v == s {
			return i
		}
	}
	return -1
}
