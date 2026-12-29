package polynomial

import (
	"math/big"
	"sort"
	"strings"
)

// Polynomials and points for the cylindrical algebraic decomposition of solve_cad.go: sparse polynomials
// over Q in at most four symbols, and points whose coordinates are real algebraic numbers, each given by its
// irreducible polynomial over Q and an isolating interval. There is no arithmetic in Q(a, b): whether a polynomial
// is 0 at a point is decided by a norm (cadSolver.sign).

// cadMaxSymbols are three unknowns and one auxiliary symbol, the last.
const cadMaxSymbols = 4

var cadNames = [cadMaxSymbols]string{"cva", "cvb", "cvc", "cvd"}

type cadExponents [cadMaxSymbols]int

// cadPoly maps exponents to nonzero coefficients. It is not changed after it was made.
type cadPoly map[cadExponents]*big.Rat

// cadStop ends a decomposition that cannot be completed; cadTry catches it.
type cadStop struct{ err error }

func cadFail(format string, args ...any) { panic(cadStop{declineCommand(format, args...)}) }

func cadTry(f func()) (err error) {
	defer func() {
		if r := recover(); r != nil {
			stop, ok := r.(cadStop)
			if !ok {
				panic(r)
			}
			err = stop.err
		}
	}()
	f()
	return nil
}

func cadConstant(q *big.Rat) cadPoly {
	if q.Sign() == 0 {
		return cadPoly{}
	}
	return cadPoly{cadExponents{}: q}
}

func cadSymbol(i int) cadPoly {
	e := cadExponents{}
	e[i] = 1
	return cadPoly{e: big.NewRat(1, 1)}
}

func (p cadPoly) plus(q cadPoly, factor *big.Rat) cadPoly {
	out := make(cadPoly, len(p)+len(q))
	for e, c := range p {
		out[e] = c
	}
	for e, c := range q {
		c = new(big.Rat).Mul(c, factor)
		if old, ok := out[e]; ok {
			c.Add(c, old)
		}
		if c.Sign() == 0 {
			delete(out, e)
		} else {
			out[e] = c
		}
	}
	return out
}

func (p cadPoly) times(q cadPoly) cadPoly {
	if len(p)*len(q) > cadMaxTerms*cadMaxTerms {
		cadFail("a polynomial of the inequalities has too many terms")
	}
	out := cadPoly{}
	for e, c := range p {
		for f, d := range q {
			g := e
			for i := range g {
				g[i] += f[i]
			}
			v := new(big.Rat).Mul(c, d)
			if old, ok := out[g]; ok {
				v.Add(v, old)
			}
			if v.Sign() == 0 {
				delete(out, g)
			} else {
				out[g] = v
			}
		}
	}
	return out
}

func (p cadPoly) power(n int) cadPoly {
	out := cadConstant(big.NewRat(1, 1))
	for ; n > 0; n-- {
		out = out.times(p)
	}
	return out
}

func (p cadPoly) equal(q cadPoly) bool { return len(p.plus(q, big.NewRat(-1, 1))) == 0 }

func (p cadPoly) isConstant() bool {
	_, ok := p[cadExponents{}]
	return len(p) == 0 || len(p) == 1 && ok
}

func (p cadPoly) constant() *big.Rat {
	if c, ok := p[cadExponents{}]; ok {
		return c
	}
	return new(big.Rat)
}

func (p cadPoly) degree(i int) int {
	d := 0
	for e := range p {
		d = max(d, e[i])
	}
	return d
}

// level is one more than the index of the last symbol in p, and 0 for a constant.
func (p cadPoly) level() int {
	for i := cadMaxSymbols - 1; i >= 0; i-- {
		if p.degree(i) > 0 {
			return i + 1
		}
	}
	return 0
}

// coefficients of p as a polynomial in the symbol i, lowest first.
func (p cadPoly) coefficients(i int) []cadPoly {
	out := make([]cadPoly, p.degree(i)+1)
	for k := range out {
		out[k] = cadPoly{}
	}
	for e, c := range p {
		k := e[i]
		e[i] = 0
		out[k][e] = c
	}
	return out
}

func cadFromCoefficients(coeffs []cadPoly, i int) cadPoly {
	out := cadPoly{}
	for k, c := range coeffs {
		for e, q := range c {
			e[i] = k
			out[e] = q
		}
	}
	return out
}

func (p cadPoly) derivative(i int) cadPoly {
	out := cadPoly{}
	for e, c := range p {
		if e[i] > 0 {
			k := int64(e[i])
			e[i]--
			out[e] = new(big.Rat).Mul(c, big.NewRat(k, 1))
		}
	}
	return out
}

// at substitutes a rational number for the symbol i.
func (p cadPoly) at(i int, q *big.Rat) cadPoly {
	coeffs := p.coefficients(i)
	out := cadPoly{}
	for k := len(coeffs) - 1; k >= 0; k-- {
		out = coeffs[k].plus(out, q)
	}
	return out
}

// modulo is the remainder of p by a monic polynomial in the symbol i alone.
func (p cadPoly) modulo(i int, monic []*big.Rat) cadPoly {
	coeffs := p.coefficients(i)
	n := len(monic) - 1
	for k := len(coeffs) - 1; k >= n; k-- {
		for j := 0; j < n; j++ {
			coeffs[k-n+j] = coeffs[k-n+j].plus(coeffs[k], new(big.Rat).Neg(monic[j]))
		}
	}
	return cadFromCoefficients(coeffs[:min(len(coeffs), n)], i)
}

// primitive is the associate of p with coprime integer coefficients and a positive first term, and the factor
// c with p = c*primitive.
func (p cadPoly) primitive() (cadPoly, *big.Rat) {
	num, den := new(big.Int), big.NewInt(1)
	for _, c := range p {
		num.GCD(nil, nil, num, new(big.Int).Abs(c.Num()))
		g := new(big.Int).GCD(nil, nil, den, c.Denom())
		den.Mul(den, new(big.Int).Quo(c.Denom(), g))
	}
	if num.Sign() == 0 {
		return p, big.NewRat(1, 1)
	}
	content := new(big.Rat).SetFrac(num, den)
	if p[p.order()[0]].Sign() < 0 {
		content.Neg(content)
	}
	return cadPoly{}.plus(p, new(big.Rat).Inv(content)), content
}

// order lists the exponents: a higher total degree first, then lexicographically.
func (p cadPoly) order() []cadExponents {
	out := make([]cadExponents, 0, len(p))
	for e := range p {
		out = append(out, e)
	}
	total := func(e cadExponents) (n int) {
		for _, k := range e {
			n += k
		}
		return n
	}
	sort.Slice(out, func(a, b int) bool {
		if s, t := total(out[a]), total(out[b]); s != t {
			return s > t
		}
		for i := range out[a] {
			if out[a][i] != out[b][i] {
				return out[a][i] > out[b][i]
			}
		}
		return false
	})
	return out
}

// text writes p, with a positive term first when it has one.
func (p cadPoly) text(names []string) string {
	if len(p) == 0 {
		return "0"
	}
	order := p.order()
	if p[order[0]].Sign() < 0 {
		for i, e := range order {
			if p[e].Sign() > 0 {
				copy(order[1:i+1], order[:i])
				order[0] = e
				break
			}
		}
	}
	var b strings.Builder
	for k, e := range order {
		c := p[e]
		switch {
		case k == 0 && c.Sign() < 0:
			b.WriteString("-")
		case k > 0 && c.Sign() < 0:
			b.WriteString(" - ")
		case k > 0:
			b.WriteString(" + ")
		}
		var factors []string
		if size := new(big.Rat).Abs(c); e == (cadExponents{}) || size.Cmp(big.NewRat(1, 1)) != 0 {
			number := size.RatString()
			if !size.IsInt() && e != (cadExponents{}) {
				number = "(" + number + ")"
			}
			factors = append(factors, number)
		}
		for i, n := range e {
			switch {
			case n == 1:
				factors = append(factors, names[i])
			case n > 1:
				factors = append(factors, names[i]+"^"+big.NewInt(int64(n)).String())
			}
		}
		b.WriteString(strings.Join(factors, "*"))
	}
	return b.String()
}

func (p cadPoly) key() string { return p.text(cadNames[:]) }

func (p cadPoly) multivariate() *PolyMV {
	out := NewPolyZero()
	for _, e := range p.order() {
		term := NewPolyConst(new(big.Rat).Set(p[e]))
		for i, n := range e {
			if n > 0 {
				term = term.Mul(NewPolyMVTerm(cadNames[i], n))
			}
		}
		out = out.Add(term)
	}
	return out
}

func cadFromMultivariate(p *PolyMV) cadPoly {
	terms, ok := polyMVMonomialTerms(p, cadNames[:])
	if !ok {
		cadFail("a resultant could not be read")
	}
	out := cadPoly{}
	for _, t := range terms {
		e := cadExponents{}
		copy(e[:], t.exps)
		out = out.plus(cadPoly{e: t.coeff}, big.NewRat(1, 1))
	}
	return out
}

// cadResultant is the resultant in the symbol i of two polynomials that both hold it, up to its sign.
func cadResultant(p, q cadPoly, i int) cadPoly {
	if p.degree(i)+q.degree(i) > cadMaxDegree {
		cadFail("the polynomials of the inequalities lead to a resultant of a degree above %d", cadMaxDegree)
	}
	r, ok := resultantInVar(p.multivariate(), q.multivariate(), cadNames[i]) // open_cad.go
	if !ok {
		cadFail("a resultant could not be computed")
	}
	if polyMVMaxCoeffBits(r) > cadMaxBits {
		cadFail("the coefficients of a resultant are too large")
	}
	return cadFromMultivariate(r)
}

func (p cadPoly) univariate(i int) []*big.Rat {
	coeffs := p.coefficients(i)
	out := make([]*big.Rat, len(coeffs))
	for k, c := range coeffs {
		if !c.isConstant() {
			cadFail("a polynomial holds an unexpected symbol")
		}
		out[k] = c.constant()
	}
	return out
}

// constants are the coefficients in the symbol i that are numbers; a coefficient with another symbol counts as 0.
func (p cadPoly) constants(i int) []*big.Rat {
	coeffs := p.coefficients(i)
	out := make([]*big.Rat, len(coeffs))
	for k, c := range coeffs {
		out[k] = c.constant()
	}
	return out
}

func cadFromUnivariate(p []*big.Rat, i int) cadPoly {
	out := cadPoly{}
	for k, c := range p {
		if c.Sign() != 0 {
			e := cadExponents{}
			e[i] = k
			out[e] = c
		}
	}
	return out
}

// irreducible lists the distinct irreducible factors of p over Q, primitive. The product of the factors is
// compared with p.
func (p cadPoly) irreducible() []cadPoly {
	if p.isConstant() {
		return nil
	}
	symbols, last := 0, 0
	for i := 0; i < cadMaxSymbols; i++ {
		if p.degree(i) > 0 {
			symbols, last = symbols+1, i
		}
	}
	var out []cadPoly
	if symbols == 1 {
		factors, err := cvFactorQ(p.univariate(last))
		if err != nil {
			cadFail("a polynomial was not factored: %v", err)
		}
		for _, f := range factors {
			g, _ := cadFromUnivariate(f, last).primitive()
			out = append(out, g)
		}
		return out
	}
	result, err := FactorExprString(p.key())
	if err != nil {
		cadFail("a polynomial was not factored: %v", err)
	}
	product := cadConstant(big.NewRat(1, 1))
	for _, f := range result.Factors {
		parsed, err := parseStandaloneExpr(f.Factor)
		if err != nil || f.Multiplicity < 1 {
			cadFail("a factor could not be read")
		}
		read := cadReader{names: cadNames[:]}
		num, den := read.fraction(parsed)
		if !den.isConstant() {
			cadFail("a factor could not be read")
		}
		g, _ := num.primitive()
		product = product.times(g.power(f.Multiplicity))
		out = append(out, g)
	}
	whole, _ := p.primitive()
	if product, _ = product.primitive(); !product.equal(whole) {
		cadFail("the factors of a polynomial do not multiply out to it")
	}
	return out
}

// cadInterval is a closed interval with rational ends.
type cadInterval struct{ lo, hi *big.Rat }

func (a cadInterval) plus(b cadInterval) cadInterval {
	return cadInterval{new(big.Rat).Add(a.lo, b.lo), new(big.Rat).Add(a.hi, b.hi)}
}

func (a cadInterval) times(b cadInterval) cadInterval {
	first := new(big.Rat).Mul(a.lo, b.lo)
	out := cadInterval{first, first}
	for _, q := range []*big.Rat{new(big.Rat).Mul(a.lo, b.hi), new(big.Rat).Mul(a.hi, b.lo), new(big.Rat).Mul(a.hi, b.hi)} {
		if q.Cmp(out.lo) < 0 {
			out.lo = q
		}
		if q.Cmp(out.hi) > 0 {
			out.hi = q
		}
	}
	return out
}

func (a cadInterval) sign() (int, bool) {
	switch {
	case a.lo.Sign() > 0:
		return 1, true
	case a.hi.Sign() < 0:
		return -1, true
	case a.lo.Sign() == 0 && a.hi.Sign() == 0:
		return 0, true
	}
	return 0, false
}

// inverse is 1/a for an interval without 0.
func (a cadInterval) inverse() (cadInterval, bool) {
	if s, ok := a.sign(); !ok || s == 0 {
		return cadInterval{}, false
	}
	return cadInterval{new(big.Rat).Inv(a.hi), new(big.Rat).Inv(a.lo)}, true
}

// root is the n-th root of the part of a in [0, oo), rounded outwards to multiples of 2^-bits.
func (a cadInterval) root(n int, bits uint) (cadInterval, bool) {
	if a.hi.Sign() < 0 {
		return cadInterval{}, false
	}
	lo := new(big.Rat)
	if a.lo.Sign() > 0 {
		lo = cadRootBelow(a.lo, n, bits)
	}
	step := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), bits))
	return cadInterval{lo, step.Add(step, cadRootBelow(a.hi, n, bits))}, true
}

// cadRootBelow is floor(2^bits*q^(1/n))/2^bits for q >= 0.
func cadRootBelow(q *big.Rat, n int, bits uint) *big.Rat {
	scaled := new(big.Int).Lsh(q.Num(), bits*uint(n))
	scaled.Quo(scaled, q.Denom())
	low, high := new(big.Int), new(big.Int).Lsh(big.NewInt(1), uint(scaled.BitLen()/n+1))
	one := big.NewInt(1)
	for new(big.Int).Sub(high, low).Cmp(one) > 0 { // low^n <= scaled < high^n
		middle := new(big.Int).Add(low, high)
		middle.Rsh(middle, 1)
		if new(big.Int).Exp(middle, big.NewInt(int64(n)), nil).Cmp(scaled) <= 0 {
			low = middle
		} else {
			high = middle
		}
	}
	return new(big.Rat).SetFrac(low, new(big.Int).Lsh(one, bits))
}

// cadNumber is a real algebraic number. Only its interval changes: refine makes it smaller.
type cadNumber struct{ inequalityRoot }

func cadRational(q *big.Rat) *cadNumber {
	return &cadNumber{inequalityRoot{factor: []*big.Rat{new(big.Rat).Neg(q), big.NewRat(1, 1)}, lo: q, hi: q}}
}

func (a *cadNumber) rational() (*big.Rat, bool) {
	if len(a.factor) != 2 {
		return nil, false
	}
	return new(big.Rat).Neg(new(big.Rat).Quo(a.factor[0], a.factor[1])), true
}

func (a *cadNumber) refine() {
	if _, ok := a.rational(); !ok {
		a.halve()
	}
}

func (a *cadNumber) interval() cadInterval {
	if q, ok := a.rational(); ok {
		return cadInterval{q, q}
	}
	return cadInterval{a.lo, a.hi}
}

func (a *cadNumber) key() string {
	return dsRPKey(a.factor) + "#" + big.NewInt(int64(a.index)).String()
}

// cadRealRoots are the real zeros of an irreducible polynomial over Q, in increasing order.
func cadRealRoots(f []*big.Rat) []*cadNumber {
	f = dsRPMonic(f)
	if len(f) == 2 {
		return []*cadNumber{cadRational(new(big.Rat).Neg(f[0]))}
	}
	intervals, err := isolateRealRootIntervals(polyOverFieldFromRatCoeffs(f, "x"))
	if err != nil {
		cadFail("the real zeros of a polynomial were not separated: %v", err)
	}
	sort.Slice(intervals, func(i, j int) bool { return intervals[i].Lo.Cmp(intervals[j].Lo) < 0 })
	out := make([]*cadNumber, len(intervals))
	for i, r := range intervals {
		out[i] = &cadNumber{inequalityRoot{factor: f, index: i, lo: new(big.Rat).Set(r.Lo), hi: new(big.Rat).Set(r.Hi)}}
	}
	return out
}

// enclose is an interval that holds p at the point.
func (p cadPoly) enclose(point []*cadNumber) cadInterval {
	zero := new(big.Rat)
	sum := cadInterval{zero, zero}
	for e, c := range p {
		term := cadInterval{c, c}
		for i, n := range e {
			for ; n > 0; n-- {
				term = term.times(point[i].interval())
			}
		}
		sum = sum.plus(term)
	}
	return sum
}

// reduced puts the rational coordinates into p and takes it modulo the polynomials of the others.
func (p cadPoly) reduced(point []*cadNumber) cadPoly {
	for i, a := range point {
		if p.degree(i) == 0 {
			continue
		}
		if q, ok := a.rational(); ok {
			p = p.at(i, q)
		} else {
			p = p.modulo(i, dsRPMonic(a.factor))
		}
	}
	return p
}

func cadRefine(point []*cadNumber, times int) {
	for ; times > 0; times-- {
		for _, a := range point {
			a.refine()
		}
	}
}

// cadSign is the sign of p at a point that has a coordinate for each symbol in p.
//
// The value is a zero of N(z), the resultant of z - p with the polynomials of the coordinates one after the other,
// which has rational coefficients. A zero of N other than 0 has the absolute value |c|/(|c| + max|d|) or more, where
// c is the lowest nonzero coefficient and d are the others (Cauchy's bound for the reversed polynomial). An interval
// for the value that lies inside of that bound therefore shows that it is 0.
func cadSign(p cadPoly, point []*cadNumber) int {
	p = p.reduced(point)
	if p.isConstant() {
		return p.constant().Sign()
	}
	symbols := 0
	for i := range point {
		if p.degree(i) > 0 {
			symbols++
		}
	}
	for try := 0; try < 8 || symbols == 1; try++ { // reduced by an irreducible polynomial, p in one symbol is not 0
		if s, ok := p.enclose(point).sign(); ok {
			return s
		}
		if try > cadMaxRefinements {
			cadFail("a sign could not be decided")
		}
		cadRefine(point, 4)
	}
	last := cadMaxSymbols - 1
	norm := cadSymbol(last).plus(p, big.NewRat(-1, 1))
	degree := 1
	for i, a := range point {
		if norm.degree(i) == 0 {
			continue
		}
		if degree *= len(a.factor) - 1; degree > cadMaxNormDegree {
			cadFail("a sample point has coordinates of too high a degree")
		}
		norm = cadResultant(cadFromUnivariate(a.factor, i), norm, i)
	}
	coeffs := norm.univariate(last)
	low := 0
	for low < len(coeffs) && coeffs[low].Sign() == 0 {
		low++
	}
	if low == len(coeffs) {
		cadFail("a norm is zero")
	}
	bound := new(big.Rat)
	if low > 0 {
		least, most := new(big.Rat).Abs(coeffs[low]), new(big.Rat)
		for _, c := range coeffs[low+1:] {
			if size := new(big.Rat).Abs(c); size.Cmp(most) > 0 {
				most = size
			}
		}
		bound.Quo(least, most.Add(most, least))
	}
	for try := 0; try < cadMaxRefinements; try++ {
		value := p.enclose(point)
		if s, ok := value.sign(); ok {
			return s
		}
		if low > 0 && value.hi.Cmp(bound) < 0 && value.lo.Cmp(new(big.Rat).Neg(bound)) > 0 {
			return 0
		}
		cadRefine(point, 4)
	}
	cadFail("a sign could not be decided")
	return 0
}

// cadBetween is the rational number with the least denominator in the open interval (a, b).
func cadBetween(a, b *big.Rat) *big.Rat {
	switch {
	case a.Sign() < 0 && b.Sign() > 0:
		return new(big.Rat)
	case b.Sign() <= 0:
		q := cadBetween(new(big.Rat).Neg(b), new(big.Rat).Neg(a))
		return q.Neg(q)
	}
	floor := new(big.Rat).SetInt(new(big.Int).Quo(a.Num(), a.Denom()))
	next := new(big.Rat).Add(floor, big.NewRat(1, 1))
	if next.Cmp(b) < 0 {
		return next
	}
	above := new(big.Rat).Inv(new(big.Rat).Sub(b, floor)) // 1/(b - floor) >= 1
	if a.Cmp(floor) == 0 {
		n := new(big.Int).Quo(above.Num(), above.Denom())
		return floor.Add(floor, new(big.Rat).SetFrac(big.NewInt(1), n.Add(n, big.NewInt(1))))
	}
	q := cadBetween(above, new(big.Rat).Inv(new(big.Rat).Sub(a, floor)))
	return floor.Add(floor, q.Inv(q))
}
