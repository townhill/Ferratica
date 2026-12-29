package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"slices"
	"strings"

	"ferratica/ast"
)

// Values of infinite series whose partial sums have no closed form (Gosper's algorithm), from power series
// that are known. A class of terms r(k)*c^k*F(k), with r rational, is split by partial fractions of r. Each
// part is, after a shift of the index, a polynomial times c^j*b(j) for one of the terms b of this list, or a
// pole of c^k alone:
//
//	1/j!                      exp(c)
//	1/(2j)!, 1/(2j+1)!        cosh(s), sinh(s)/s                                       c = s^2
//	1/C(2j,j)                 1/(1-y^2) + y*arcsin(y)/(1-y^2)^(3/2)                   c = 4*y^2
//	1/((2j+1)*C(2j,j))        arcsin(y)/(y*sqrt(1-y^2))                               c = 4*y^2
//	C(2j,j)                   1/sqrt(1-4c)
//	C(2j,j)/(2j+1)            arcsin(2s)/(2s)                                         c = s^2
//	C(2j,j)/(j+1)             (1-sqrt(1-4c))/(2c)
//	C(2j,j)/(2j-1)            -sqrt(1-4c)
//	1/j, 1/(2j+1)             -log(1-c), arctanh(s)/s                                 c = s^2
//
// Sources: NIST Handbook 4.2.19, 4.33.1-2 (exp, sinh, cosh), 4.6.1 and 4.38.5 (log, arctanh), 15.4.12 to 15.4.16
// (the others, as 2F1 with b(j+1)/b(j) for its ratio). For c = -s^2 the circular functions take the place of
// the hyperbolic ones and the other way round. For c = 1 the poles 1/(j+b) have values of the digamma function
// at integers and halves (5.4.14, 5.4.15), whose constants cancel because the series converges, and even powers of
// them have the even zeta values. Higher poles give zeta(m), its multiples, and polylog(m, c) for every other c.
//
// The polynomial is reduced first. With b(j+1)/b(j) = u(j)/v(j), the term q(j)*v(j-1)*b(j)*c^j has the
// difference (c*u(j)*q(j+1) - v(j-1)*q(j))*b(j)*c^j, so every power of j from max(deg u, deg v) on is a
// difference plus lower powers.
//
// The value is compared with the terms, summed by Levin's u-transform, before it is returned. It is a check
// of the reading and the printing, not a proof.

const (
	sumMaxPole     = 200 // the largest shift of a pole of the summand that is looked for
	sumLevinOrder  = 24
	sumLevinPrec   = 512
	sumLevinWanted = 1e-11 // the values are floating-point numbers of 16 digits
)

type sumPolynomial []*RationalFunc // lowest power first

func (a sumPolynomial) trim() sumPolynomial {
	n := len(a)
	for n > 0 && a[n-1].IsZero() {
		n--
	}
	return a[:n]
}

func (a sumPolynomial) at(x *big.Rat) *RationalFunc {
	out := rationalZero
	for i := len(a) - 1; i >= 0; i-- {
		out = out.Mul(NewRationalConst(x)).Add(a[i]).Simplify()
	}
	return out
}

func (a sumPolynomial) sub(b sumPolynomial, scale *RationalFunc) sumPolynomial {
	out := make(sumPolynomial, max(len(a), len(b)))
	for i := range out {
		out[i] = rationalZero
		if i < len(a) {
			out[i] = a[i]
		}
		if i < len(b) {
			out[i] = out[i].Sub(b[i].Mul(scale)).Simplify()
		}
	}
	return out.trim()
}

func (a sumPolynomial) mul(b sumPolynomial) sumPolynomial {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(sumPolynomial, len(a)+len(b)-1)
	for i := range out {
		out[i] = rationalZero
	}
	for i := range a {
		for j := range b {
			out[i+j] = out[i+j].Add(a[i].Mul(b[j]))
		}
	}
	for i := range out {
		out[i] = out[i].Simplify()
	}
	return out.trim()
}

// shifted is a(j + by).
func (a sumPolynomial) shifted(by *big.Rat) sumPolynomial {
	var out sumPolynomial
	step := sumPolynomialOf(by, big.NewRat(1, 1))
	for i := len(a) - 1; i >= 0; i-- {
		out = out.mul(step).sub(sumPolynomial{a[i]}, rationalOne.Neg())
	}
	return out
}

// over is a/(k + beta) for a multiple of it.
func (a sumPolynomial) over(beta *big.Rat) sumPolynomial {
	out := make(sumPolynomial, len(a)-1)
	carry := rationalZero
	for i := len(a) - 1; i > 0; i-- {
		carry = a[i].Sub(carry.Mul(NewRationalConst(beta))).Simplify()
		out[i-1] = carry
	}
	return out
}

func sumPolynomialOf(coeffs ...*big.Rat) sumPolynomial {
	out := make(sumPolynomial, len(coeffs))
	for i, c := range coeffs {
		out[i] = NewRationalConst(c)
	}
	return out
}

func sumPolynomialFrom(p *PolyOverField) sumPolynomial {
	out := make(sumPolynomial, sumDegree(p)+1)
	for i := range out {
		out[i] = getCoefficientForNonlinear(p, i).Simplify()
	}
	return out
}

// sumPole is coeff/(k + beta)^power.
type sumPole struct {
	beta  *big.Rat
	power int
	coeff *RationalFunc
}

// sumPartialFractions splits r into a polynomial in k and poles at integers and halves.
func sumPartialFractions(r *RationalFunc, k string) (whole sumPolynomial, poles []sumPole, ok bool) {
	n, d, err := sumPolyParts(r, k)
	if err != nil {
		return nil, nil, false
	}
	num, den := sumPolynomialFrom(n), sumPolynomialFrom(d)
	for twice := int64(-2 * sumMaxPole); twice <= 2*sumMaxPole && len(den) > 1; twice++ {
		beta := big.NewRat(twice, 2)
		at := new(big.Rat).Neg(beta)
		order := 0
		for len(den) > 1 && den.at(at).IsZero() {
			den = den.over(beta)
			order++
		}
		for ; order > 0; order-- {
			c := num.at(at).Div(den.at(at)).Simplify()
			if !c.IsZero() {
				poles = append(poles, sumPole{beta, order, c})
			}
			if num = num.sub(den, c); len(num) > 0 {
				num = num.over(beta)
			}
		}
	}
	if len(den) != 1 {
		return nil, nil, false
	}
	return sumPolynomial(nil).sub(num, den[0].Inv().Neg()), poles, true
}

// sumSeriesType is one of the terms b of the list above.
type sumSeriesType struct {
	u, v    sumPolynomial // b(j+1)/b(j)
	first   *big.Rat      // b(0)
	radius  *big.Rat      // of convergence in c; nil for every c
	atEdge  bool          // the series converges also where abs(c) is the radius
	moments func(s sumRoot) []string
}

// sumRoot is a square root of c, or of -c when minus is set, and the text of c.
type sumRoot struct {
	text, c string
	minus   bool
}

func (s sumRoot) pick(plus, minus string) string {
	if s.minus {
		plus = minus
	}
	return strings.NewReplacer("S", "("+s.text+")", "C", "("+s.c+")").Replace(plus)
}

func sumInts(coeffs ...int64) sumPolynomial {
	out := make(sumPolynomial, len(coeffs))
	for i, c := range coeffs {
		out[i] = NewRationalConst(big.NewRat(c, 1))
	}
	return out
}

var (
	sumSeriesExp = sumSeriesType{u: sumInts(1), v: sumInts(1, 1), first: big.NewRat(1, 1),
		moments: func(s sumRoot) []string { return []string{s.pick("exp(C)", "exp(C)")} }}
	sumSeriesEven = sumSeriesType{u: sumInts(1), v: sumInts(2, 6, 4), first: big.NewRat(1, 1),
		moments: func(s sumRoot) []string {
			return []string{s.pick("cosh(S)", "cos(S)"), s.pick("S*sinh(S)/2", "-S*sin(S)/2")}
		}}
	sumSeriesOdd = sumSeriesType{u: sumInts(1), v: sumInts(6, 10, 4), first: big.NewRat(1, 1),
		moments: func(s sumRoot) []string {
			return []string{s.pick("sinh(S)/S", "sin(S)/S"), s.pick("cosh(S)/2 - sinh(S)/(2*S)", "cos(S)/2 - sin(S)/(2*S)")}
		}}
	sumSeriesOverCentral = sumSeriesType{u: sumInts(1, 1), v: sumInts(2, 4), first: big.NewRat(1, 1), radius: big.NewRat(4, 1),
		moments: func(s sumRoot) []string {
			return []string{s.pick("4/(4-C) + (S/2)*arcsin(S/2)/(1-C/4)^(3/2)", "4/(4-C) - (S/2)*arcsinh(S/2)/(1-C/4)^(3/2)")}
		}}
	sumSeriesOverCentralOdd = sumSeriesType{u: sumInts(1, 1), v: sumInts(6, 4), first: big.NewRat(1, 1), radius: big.NewRat(4, 1),
		moments: func(s sumRoot) []string {
			return []string{s.pick("arcsin(S/2)/((S/2)*sqrt(1-C/4))", "arcsinh(S/2)/((S/2)*sqrt(1-C/4))")}
		}}
	sumSeriesCentral = sumSeriesType{u: sumInts(2, 4), v: sumInts(1, 1), first: big.NewRat(1, 1), radius: big.NewRat(1, 4),
		moments: func(s sumRoot) []string { return []string{s.pick("1/sqrt(1-4*C)", "1/sqrt(1-4*C)")} }}
	sumSeriesCentralOdd = sumSeriesType{u: sumInts(2, 8, 8), v: sumInts(3, 5, 2), first: big.NewRat(1, 1), radius: big.NewRat(1, 4), atEdge: true,
		moments: func(s sumRoot) []string { return []string{s.pick("arcsin(2*S)/(2*S)", "arcsinh(2*S)/(2*S)")} }}
	sumSeriesCatalan = sumSeriesType{u: sumInts(2, 4), v: sumInts(2, 1), first: big.NewRat(1, 1), radius: big.NewRat(1, 4), atEdge: true,
		moments: func(s sumRoot) []string {
			return []string{s.pick("(1-sqrt(1-4*C))/(2*C)", "(1-sqrt(1-4*C))/(2*C)")}
		}}
	sumSeriesCentralBefore = sumSeriesType{u: sumInts(-2, 4), v: sumInts(1, 1), first: big.NewRat(-1, 1), radius: big.NewRat(1, 4), atEdge: true,
		moments: func(s sumRoot) []string { return []string{s.pick("-sqrt(1-4*C)", "-sqrt(1-4*C)")} }}
	sumSeriesPowers = sumSeriesType{u: sumInts(1), v: sumInts(1), first: big.NewRat(1, 1), radius: big.NewRat(1, 1),
		moments: func(sumRoot) []string { return nil }}
)

var errSumNotKnown = errors.New("the series is not one of the known ones")

// sumValue is a value under construction: a rational function of the parameters and multiples of functions.
type sumValue struct {
	p     *sumProblem
	c     *RationalFunc
	root  sumRoot
	fixed *RationalFunc
	parts []string
}

func (w *sumValue) add(coeff *RationalFunc, text string) {
	if coeff = coeff.Simplify(); !coeff.IsZero() {
		w.parts = append(w.parts, "("+coeff.String()+")*("+text+")")
	}
}

// power is c^n.
func (w *sumValue) power(n int64) *RationalFunc { return rationalFuncPow(w.c, int(n)) }

// series adds the sum of n(j)*c^j*b(j) for j from j0 on, times scale.
func (w *sumValue) series(t *sumSeriesType, n sumPolynomial, j0 int64, scale *RationalFunc) error {
	if j0 < 0 {
		return errSumNotKnown
	}
	if err := w.converges(t); err != nil {
		return err
	}
	degree := max(len(t.u), len(t.v)) - 1
	b := func(j int64) *RationalFunc {
		out := NewRationalConst(t.first)
		for i := int64(0); i < j; i++ {
			at := big.NewRat(i, 1)
			out = out.Mul(t.u.at(at)).Div(t.v.at(at)).Simplify()
		}
		return out
	}
	before := t.v.shifted(big.NewRat(-1, 1))
	reduce := func(i int) sumPolynomial { // the difference of j^i*v(j-1)*b(j)*c^j over b(j)*c^j
		power := make(sumPolynomial, i+1)
		for l := range power {
			power[l] = rationalZero
		}
		power[i] = rationalOne
		return t.u.mul(power.shifted(big.NewRat(1, 1))).sub(nil, rationalZero).scaled(w.c).sub(before.mul(power), rationalOne)
	}
	start := big.NewRat(j0, 1)
	for len(n) > degree {
		i := len(n) - 1 - degree
		d := reduce(i)
		if len(d) != len(n) { // the leading terms cancel for this c
			return errSumNotKnown
		}
		q := n[len(n)-1].Div(d[len(d)-1]).Simplify()
		n = n.sub(d, q)
		lower := q.Mul(before.at(start)).Mul(b(j0)).Mul(w.power(j0)).Mul(scale)
		if i > 0 {
			lower = lower.Mul(rationalFuncPow(NewRationalConst(start), i))
		}
		w.fixed = w.fixed.Sub(lower).Simplify()
	}
	if len(n) == 0 {
		return nil
	}
	moments := t.moments(w.root)
	if len(moments) < len(n) {
		return errSumNotKnown
	}
	for i, a := range n {
		w.add(a.Mul(scale), moments[i])
	}
	for j := int64(0); j < j0; j++ {
		w.fixed = w.fixed.Sub(n.at(big.NewRat(j, 1)).Mul(b(j)).Mul(w.power(j)).Mul(scale)).Simplify()
	}
	return nil
}

func (a sumPolynomial) scaled(c *RationalFunc) sumPolynomial {
	return sumPolynomial(nil).sub(a, c.Neg())
}

// converges decides or requires that c is inside the radius of convergence.
func (w *sumValue) converges(t *sumSeriesType) error {
	if t.radius == nil {
		return nil
	}
	return w.within(t.radius, t.atEdge)
}

func (w *sumValue) within(radius *big.Rat, atEdge bool) error {
	if size, ok := w.p.numeric(w.c); ok {
		edge := new(big.Float).SetPrec(256).SetRat(radius)
		gap := new(big.Float).Sub(edge, size.Abs(size))
		if q, exact := rationalFuncAsRat(w.c); exact && new(big.Rat).Abs(q).Cmp(radius) == 0 {
			if atEdge {
				return nil
			}
		} else if gap.Sign() > 0 && sumClearlyNonzero(gap) {
			return nil
		}
		return errSumNotKnown
	}
	base := w.c.Div(NewRationalConst(radius)).Simplify()
	if root, _, square := sumExactRoot(base); square { // abs(s^2) < 1 and abs(-s^2) < 1 say abs(s) < 1
		base = root
	}
	for _, known := range w.p.absBelowOne {
		if known.Sub(base).Simplify().IsZero() {
			return nil
		}
	}
	w.p.absBelowOne = append(w.p.absBelowOne, base)
	return nil
}

// sumExactRoot is s with c = s^2, or c = -s^2 for minus, when s is a rational function.
func sumExactRoot(c *RationalFunc) (root *RationalFunc, minus, ok bool) {
	e, err := parseStandaloneExpr(c.String())
	if err != nil {
		return nil, false, false
	}
	g := newSpGens()
	frac, err := spFractionFromAST(e, spPolynomialLeaf(g))
	if err != nil {
		return nil, false, false
	}
	unit := big.NewRat(1, 1)
	text := [2]string{}
	for i, p := range []*spPoly{frac.num, frac.den} {
		u, factors, err := spFactorize(p, g)
		if err != nil {
			return nil, false, false
		}
		if i == 1 {
			u = new(big.Rat).Inv(u)
		}
		unit.Mul(unit, u)
		text[i] = "1"
		for _, f := range factors {
			if f.mult%2 != 0 {
				return nil, false, false
			}
			t, _ := f.poly.format(g)
			text[i] += fmt.Sprintf("*(%s)^%d", t, f.mult/2)
		}
	}
	minus = unit.Sign() < 0
	r, square := exactSqrtRat(unit.Abs(unit))
	if !square {
		return nil, false, false
	}
	rf, _, err := parseStandaloneRational("("+r.RatString()+")*("+text[0]+")/("+text[1]+")", "")
	if err != nil {
		return nil, false, false
	}
	return rf, minus, true
}

func sumRootOf(c *RationalFunc) sumRoot {
	out := sumRoot{c: c.String()}
	if root, minus, ok := sumExactRoot(c); ok {
		out.text, out.minus = root.String(), minus
		return out
	}
	if q, ok := rationalFuncAsRat(c); ok && q.Sign() < 0 {
		out.text, out.minus = "sqrt("+new(big.Rat).Neg(q).RatString()+")", true
		return out
	}
	out.text = "sqrt(" + out.c + ")"
	return out
}

// knownSeries is the value of the series, or errSumNotKnown.
func (p *sumProblem) knownSeries() (*SumReport, error) {
	if p.loInt == nil || *p.loInt > sumMaxPole || *p.loInt < -sumMaxPole {
		return nil, errSumNotKnown
	}
	p.absBelowOne, p.nonzero, p.upperBound, p.onEdge = nil, nil, nil, nil
	fixed := rationalZero
	var parts []string
	var zeros []*RationalFunc // the bases by which the value divides
	for _, g := range p.groups {
		w := &sumValue{p: p, c: g.kernel.base.Simplify(), fixed: rationalZero}
		if w.c.IsZero() {
			return nil, errSumNotKnown
		}
		w.root = sumRootOf(w.c)
		if err := w.class(g); err != nil {
			return nil, err
		}
		fixed = fixed.Add(w.fixed).Simplify()
		parts = append(parts, w.parts...)
		if p.hasParameters(w.c) {
			zeros = append(zeros, w.c)
		}
	}
	text := strings.Join(append(parts, "("+fixed.String()+")"), " + ")
	v := newDfEnv()
	if form, ok := v.readForm(text); ok {
		text = v.format(form)
	}
	if err := p.verifyKnown(text); err != nil {
		return nil, err
	}
	result := p.printed(text)
	if e, err := parseStandaloneExpr(result); err == nil && !containsVariable(p.term, "e") {
		result = sumEuler(e)
	}
	conditions := p.finalConditions(nil)
	for _, c := range zeros {
		if own, needed := p.dividesBy(c, text); needed && !strings.Contains(strings.Join(conditions, ","), own) {
			conditions = append(conditions, own)
		}
	}
	return &SumReport{Result: result, Conditions: conditions, Convergence: SumConvergent}, nil
}

// class adds the sum of one class of terms.
func (w *sumValue) class(g *sumGroup) error {
	k, lo := w.p.k, *w.p.loInt
	facts := map[int]int{}
	for a, m := range g.kernel.facts {
		facts[a] += m
	}
	for _, b := range g.kernel.binoms {
		if b.alpha != 2 || b.gamma != 1 || b.delta != 0 || !b.beta.IsZero() {
			return errSumNotKnown
		}
		facts[2] += b.mult
		facts[1] -= 2 * b.mult
	}
	for a, m := range facts {
		if m == 0 {
			delete(facts, a)
		}
	}
	whole, poles, ok := sumPartialFractions(g.r, k)
	if !ok {
		return errSumNotKnown
	}
	central := len(facts) == 2 && facts[1] == -2*facts[2]
	var base *sumSeriesType
	switch {
	case len(facts) == 0:
		if len(whole) > 0 {
			if err := w.series(&sumSeriesPowers, whole, 0, rationalOne); err != nil {
				return err
			}
			for j := int64(0); j < lo; j++ {
				w.fixed = w.fixed.Sub(whole.at(big.NewRat(j, 1)).Mul(w.power(j))).Simplify()
			}
			for j := lo; j < 0; j++ {
				w.fixed = w.fixed.Add(whole.at(big.NewRat(j, 1)).Mul(w.power(j))).Simplify()
			}
		}
		return w.poles(poles, lo)
	case len(facts) == 1 && facts[1] == -1:
		base = &sumSeriesExp
	case len(facts) == 1 && facts[2] == -1:
		base = &sumSeriesEven
	case central && facts[2] == 1:
		base = &sumSeriesCentral
	case central && facts[2] == -1:
		base = &sumSeriesOverCentral
	default:
		return errSumNotKnown
	}
	if len(whole) > 0 {
		if err := w.series(base, whole, lo, rationalOne); err != nil {
			return err
		}
	}
	for _, pole := range poles {
		if err := w.kernelPole(base, pole, lo); err != nil {
			return err
		}
	}
	return nil
}

// kernelPole adds the sum of coeff*c^k*b(k)/(k + beta).
func (w *sumValue) kernelPole(base *sumSeriesType, pole sumPole, lo int64) error {
	if pole.power != 1 {
		return errSumNotKnown
	}
	twice := new(big.Rat).Add(pole.beta, pole.beta).Num().Int64()
	half := NewRationalConst(big.NewRat(1, 2))
	switch base {
	case &sumSeriesExp: // 1/((k+m)*k!) = (k+1)...(k+m-1)/(k+m)!
		if twice%2 != 0 || twice < 2 {
			return errSumNotKnown
		}
		m := twice / 2
		n := sumInts(1)
		for i := int64(1); i < m; i++ {
			n = n.mul(sumInts(i-m, 1)) // k + i with k = j - m
		}
		return w.series(base, n, lo+m, pole.coeff.Mul(w.power(-m)))
	case &sumSeriesEven: // 1/((2k+m)*(2k)!) = (2k+1)...(2k+m-1)/(2k+m)!
		if twice < 1 {
			return errSumNotKnown
		}
		shift := twice / 2 // k = j - shift, for (2j)! or (2j+1)!
		n := sumInts(2)
		for i := int64(1); i < twice; i++ {
			n = n.mul(sumInts(i-2*shift, 2))
		}
		if twice%2 != 0 {
			base = &sumSeriesOdd
		}
		return w.series(base, n, lo+shift, pole.coeff.Mul(w.power(-shift)))
	case &sumSeriesCentral:
		switch twice {
		case 1:
			return w.series(&sumSeriesCentralOdd, sumInts(2), lo, pole.coeff)
		case 2:
			return w.series(&sumSeriesCatalan, sumInts(1), lo, pole.coeff)
		case -1:
			return w.series(&sumSeriesCentralBefore, sumInts(2), lo, pole.coeff)
		}
	case &sumSeriesOverCentral:
		switch twice {
		case 1:
			return w.series(&sumSeriesOverCentralOdd, sumInts(2), lo, pole.coeff)
		case 0: // k*C(2k,k) = 2*(2j+1)*C(2j,j) with k = j + 1
			return w.series(&sumSeriesOverCentralOdd, sumInts(1), lo-1, pole.coeff.Mul(half).Mul(w.c))
		}
	}
	return errSumNotKnown
}

// poles adds the sums of coeff*c^k/(k + beta)^power for k from lo on.
func (w *sumValue) poles(poles []sumPole, lo int64) error {
	if len(poles) == 0 {
		return nil
	}
	one := w.c.Sub(rationalOne).Simplify().IsZero()
	minusOne := w.c.Add(rationalOne).Simplify().IsZero()
	if !one && !minusOne {
		// Terms of size c^k/k^2 or less add up on the whole closed disc.
		edge := !slices.ContainsFunc(poles, func(pole sumPole) bool { return pole.power < 2 })
		if err := w.within(big.NewRat(1, 1), edge); err != nil {
			return err
		}
		if edge && w.p.hasParameters(w.c) {
			w.p.onEdge = append(w.p.onEdge, w.c)
		}
	}
	residues := rationalZero
	for _, pole := range poles {
		first := new(big.Rat).Add(pole.beta, big.NewRat(lo, 1)) // the argument of the first term
		whole := first.IsInt()
		switch {
		case whole && first.Sign() <= 0:
			return errSumNotKnown
		case pole.power == 1 && one:
			// minus digamma(first), without Euler's constant
			residues = residues.Add(pole.coeff).Simplify()
			at := big.NewRat(1, 1)
			if !whole {
				at = big.NewRat(1, 2)
				w.add(pole.coeff, "2*log(2)")
			}
			w.between(at, first, func(x *big.Rat) *RationalFunc { return NewRationalConst(new(big.Rat).Inv(x)) }, pole.coeff)
		case pole.power == 1 && whole: // c^(-beta) times the sum of c^j/j
			beta := pole.beta.Num().Int64()
			scale := pole.coeff.Mul(w.power(-beta))
			w.add(scale.Neg(), "log(1-("+w.root.c+"))")
			w.between(big.NewRat(1, 1), first, func(x *big.Rat) *RationalFunc {
				return w.power(x.Num().Int64()).Mul(NewRationalConst(new(big.Rat).Inv(x)))
			}, scale)
		case pole.power == 1: // 2*c^(1/2-beta) times the sum of c^j/(2j+1)
			shift := new(big.Rat).Sub(pole.beta, big.NewRat(1, 2)).Num().Int64()
			scale := pole.coeff.Mul(w.power(-shift)).Mul(NewRationalConst(big.NewRat(2, 1)))
			w.add(scale, w.root.pick("arctanh(S)/S", "arctan(S)/S"))
			w.between(big.NewRat(1, 2), first, func(x *big.Rat) *RationalFunc {
				j := new(big.Rat).Sub(x, big.NewRat(1, 2)).Num().Int64()
				return w.power(j).Mul(NewRationalConst(new(big.Rat).Inv(new(big.Rat).Add(x, x))))
			}, scale)
		case pole.power <= 40 && (one || minusOne && whole):
			// zeta(m), (2^m - 1)*zeta(m) from 1/2 on, and for c = -1 the sum of (-1)^j/j^m
			zeta := zetaText(pole.power)
			at, factor, scale := big.NewRat(1, 1), big.NewRat(1, 1), pole.coeff
			term := func(x *big.Rat) *RationalFunc {
				return rationalFuncPow(NewRationalConst(x), -pole.power)
			}
			switch {
			case minusOne:
				factor = new(big.Rat).SetFrac(new(big.Int).Lsh(big.NewInt(1), uint(pole.power-1)), big.NewInt(1))
				factor.Sub(new(big.Rat).Inv(factor), big.NewRat(1, 1))
				scale = scale.Mul(w.power(-pole.beta.Num().Int64()))
				plain := term
				term = func(x *big.Rat) *RationalFunc { return plain(x).Mul(w.power(x.Num().Int64())) }
			case !whole:
				at = big.NewRat(1, 2)
				factor = new(big.Rat).SetInt(new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(pole.power)), big.NewInt(1)))
			}
			w.add(scale.Mul(NewRationalConst(factor)), zeta)
			w.between(at, first, term, scale)
		case whole && pole.power <= 40: // c^(-beta) times the sum of c^j/j^m, polylog(m, c)
			scale := pole.coeff.Mul(w.power(-pole.beta.Num().Int64()))
			w.add(scale, fmt.Sprintf("polylog(%d, %s)", pole.power, w.root.c))
			w.between(big.NewRat(1, 1), first, func(x *big.Rat) *RationalFunc {
				return w.power(x.Num().Int64()).Mul(rationalFuncPow(NewRationalConst(x), -pole.power))
			}, scale)
		default:
			return errSumNotKnown
		}
	}
	if one && !residues.IsZero() {
		return errSumNotKnown
	}
	return nil
}

// between corrects a sum that starts at the argument from, for one that starts at first: it takes away the
// terms before first, or adds those from first on.
func (w *sumValue) between(from, first *big.Rat, term func(*big.Rat) *RationalFunc, scale *RationalFunc) {
	one := big.NewRat(1, 1)
	for x := new(big.Rat).Set(from); x.Cmp(first) < 0; x.Add(x, one) {
		w.fixed = w.fixed.Sub(term(new(big.Rat).Set(x)).Mul(scale)).Simplify()
	}
	for x := new(big.Rat).Set(first); x.Cmp(from) < 0; x.Add(x, one) {
		w.fixed = w.fixed.Add(term(new(big.Rat).Set(x)).Mul(scale)).Simplify()
	}
}

// dividesBy gives the condition c != 0 when the value has none for c = 0, although the series has one.
func (p *sumProblem) dividesBy(c *RationalFunc, value string) (string, bool) {
	e, err := parseStandaloneExpr(c.String())
	if err != nil {
		return "", false
	}
	names := map[string]bool{}
	collectSymbolNames(e, names)
	delete(names, "pi")
	at := map[string]complex128{}
	parsed, _ := parseStandaloneExpr(value)
	for _, name := range sumSortedSymbols(p.k, parsed, e) {
		at[name] = 0.3
	}
	text := c.String()
	if len(names) == 1 && c.Den.IsConstant() {
		for name := range names {
			at[name] = 0
			if v, ok := systemValue(text, at); ok && v == 0 {
				text = name
			}
		}
	} else {
		return p.printed(text) + " != 0", strings.Contains(value, "/")
	}
	_, defined := systemValue(value, at)
	return p.printed(text) + " != 0", !defined
}

// verifyKnown compares the value with the terms at values of the symbols inside the radius of convergence.
func (p *sumProblem) verifyKnown(value string) error {
	parsed, err := parseStandaloneExpr(value)
	if err != nil {
		return errSumNotKnown
	}
	constants := map[string]*big.Rat{}
	var names []string
	for _, name := range sumSortedSymbols(p.k, p.norm, parsed) {
		if (name == "pi" || name == "e") && !containsVariable(p.norm, name) {
			continue
		}
		if _, opaque := p.z.opaqueText[name]; opaque {
			v, ok := p.numeric(NewRationalFunc(NewPolyVar(name), polyOne))
			if !ok {
				return errSumNotKnown
			}
			constants[name], _ = v.Rat(nil)
			continue
		}
		names = append(names, name)
	}
	need := 3
	if len(names) == 0 {
		need = 1
	}
	passed := 0
	for attempt := 0; attempt < 60 && passed < need; attempt++ {
		env, point := map[string]*big.Rat{}, map[string]complex128{}
		for name, v := range constants {
			env[name] = v
		}
		for i, name := range names {
			env[name] = sumSmallRationals[(attempt*(i+1)+i*5)%len(sumSmallRationals)]
		}
		for name, v := range env {
			f, _ := v.Float64()
			point[name] = complex(f, 0)
		}
		inside := true
		for _, b := range p.absBelowOne {
			v, ok := systemValue(b.String(), point)
			inside = inside && ok && cmplx.Abs(v) < 0.7
		}
		if !inside {
			continue
		}
		want, ok := p.levin(env)
		if !ok {
			continue
		}
		got, ok := systemValue(value, point)
		if !ok {
			at := parsed
			for name, v := range env {
				at = substituteSymbolAST(at, name, ast.NewNumberLiteral(v))
			}
			re, im, known := constantDigits(at)
			if !known {
				continue
			}
			x, _ := re.Float64()
			y, _ := im.Float64()
			got = complex(x, y)
		}
		if cmplx.Abs(got-complex(want, 0)) > sumLevinWanted*(1+cmplx.Abs(got)) {
			return fmt.Errorf("internal check failed: the terms do not add up to %s", value)
		}
		passed++
	}
	if passed < need {
		return errSumNotKnown
	}
	return nil
}

// levin estimates the sum of the terms at env by Levin's u-transform of the partial sums. ok says that two
// orders of it agree.
func (p *sumProblem) levin(env map[string]*big.Rat) (float64, bool) {
	const skip = 3
	at := map[string]*big.Rat{}
	for name, v := range env {
		at[name] = v
	}
	float := func() *big.Float { return new(big.Float).SetPrec(sumLevinPrec) }
	partial := float()
	var sums, sizes []*big.Float
	for n := int64(0); n < skip+sumLevinOrder+2; n++ {
		at[p.k] = big.NewRat(*p.loInt+n, 1)
		v, err := sumEvalExact(p.norm, at)
		if err != nil {
			return 0, false
		}
		partial = float().Add(partial, float().SetRat(v))
		if n < skip {
			continue
		}
		if v.Sign() == 0 {
			return 0, false
		}
		sums = append(sums, partial)
		sizes = append(sizes, float().Mul(float().SetRat(v), float().SetInt64(n+1)))
	}
	estimate := func(order int64) float64 {
		top, bottom := float(), float()
		for j := int64(0); j <= order; j++ {
			w := new(big.Rat).SetInt(new(big.Int).Binomial(order, j))
			base := big.NewRat(skip+j+1, skip+order+1)
			for i := int64(1); i < order; i++ {
				w.Mul(w, base)
			}
			if j%2 == 1 {
				w.Neg(w)
			}
			weight := float().Quo(float().SetRat(w), sizes[j])
			top.Add(top, float().Mul(weight, sums[j]))
			bottom.Add(bottom, weight)
		}
		if bottom.Sign() == 0 {
			return 0
		}
		out, _ := float().Quo(top, bottom).Float64()
		return out
	}
	a, b := estimate(sumLevinOrder), estimate(sumLevinOrder+1)
	return b, cmplx.Abs(complex(a-b, 0)) <= sumLevinWanted/10*(1+cmplx.Abs(complex(b, 0)))
}

// sumEuler writes exp(1) as e.
func sumEuler(e ast.Expr) string {
	return sumTidyParens(ast.Format(mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee.Name == "exp" && len(call.Args) == 1 {
			if q, ok := evalNumericRationalConstant(call.Args[0]); ok && q.Cmp(big.NewRat(1, 1)) == 0 {
				return ast.NewVariable("e")
			}
		}
		return n
	})))
}
