package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"
)

// hyperProductForm is coeff * base^n * product of factorials * product of gamma functions, a hypergeometric term in names[0]. The
// factorials have forms without a constant, so that similar terms have the same factorials and the same base.
type hyperProductForm struct {
	coeff, base *RationalFunc
	fact        map[hyperAffine]int
	gamma       map[string]hyperGamma // by the text of beta
}

// hyperGamma is gamma(n + beta)^e.
type hyperGamma struct {
	beta *RationalFunc
	e    int
}

const hyperMaxOffset = 400

func newHyperProductForm() *hyperProductForm {
	return &hyperProductForm{coeff: rationalOne, base: rationalOne, fact: map[hyperAffine]int{}, gamma: map[string]hyperGamma{}}
}

// key is equal for similar terms.
func (f *hyperProductForm) key() string {
	parts := []string{f.base.Simplify().String()}
	for a, e := range f.fact {
		parts = append(parts, fmt.Sprint(a.S, e))
	}
	for text, g := range f.gamma {
		parts = append(parts, fmt.Sprint(text, "^", g.e))
	}
	slices.Sort(parts[1:])
	return strings.Join(parts, ";")
}

func (f *hyperProductForm) scaled(by *RationalFunc) *hyperProductForm {
	out := *f
	out.coeff = f.coeff.Mul(by).Simplify()
	return &out
}

func (f *hyperProductForm) times(g *hyperProductForm) *hyperProductForm {
	out := &hyperProductForm{coeff: f.coeff.Mul(g.coeff).Simplify(), base: f.base.Mul(g.base).Simplify(), fact: map[hyperAffine]int{}, gamma: map[string]hyperGamma{}}
	for _, h := range []*hyperProductForm{f, g} {
		for a, e := range h.fact {
			if out.fact[a] += e; out.fact[a] == 0 {
				delete(out.fact, a)
			}
		}
		for text, gm := range h.gamma {
			gm.e += out.gamma[text].e
			if out.gamma[text] = gm; gm.e == 0 {
				delete(out.gamma, text)
			}
		}
	}
	return out
}

// addFactorial multiplies by (a)!^e. A number is multiplied out, and a form with symbols loses its constant to the coefficient.
func (f *hyperProductForm) addFactorial(a hyperAffine, e int, names []string) error {
	c := a.C
	if a.S == ([hyperSymbols]int64{}) {
		if c < 0 || c > sumEvalMaxIndex {
			return fmt.Errorf("the factorial of %d", c)
		}
		f.coeff = f.coeff.Mul(NewRationalConst(dfRatPowInt(new(big.Rat).SetInt(factorialBigInt(int(c))), int64(e)))).Simplify()
		return nil
	}
	if c > hyperMaxOffset || c < -hyperMaxOffset {
		return errors.New("a factorial is too far from its symbol")
	}
	a.C = 0
	step := rationalOne
	for i := int64(1); i <= c; i++ {
		step = step.Mul(hyperAffine{S: a.S, C: i}.constant().rational(names))
	}
	for i := int64(0); i < -c; i++ {
		step = step.Div(hyperAffine{S: a.S, C: -i}.constant().rational(names))
	}
	f.coeff = f.coeff.Mul(rationalFuncPow(step, e)).Simplify()
	if f.fact[a] += e; f.fact[a] == 0 {
		delete(f.fact, a)
	}
	return nil
}

// product reads a term without the index as a product form.
func (t *hyperTerm) product(names []string) (*hyperProductForm, error) {
	f := newHyperProductForm()
	if len(t.num) > 1 {
		return nil, errors.New("internal error: a boundary term holds the index")
	}
	if len(t.num) == 0 {
		f.coeff = rationalZero
		return f, nil
	}
	f.coeff = NewRationalConst(t.scale).Mul(t.num[0].rational(names)).Div(t.den.rational(names))
	for a, e := range t.lin {
		f.coeff = f.coeff.Mul(rationalFuncPow(a.constant().rational(names), e))
	}
	f.coeff = f.coeff.Simplify()
	for a, e := range t.fact {
		if err := f.addFactorial(a, e, names); err != nil {
			return nil, err
		}
	}
	for _, p := range t.pow {
		if p.N < -hyperMaxOffset || p.N > hyperMaxOffset {
			return nil, errors.New("a power is too large")
		}
		f.base = f.base.Mul(rationalFuncPow(p.num.rational(names).Div(p.den.rational(names)), int(p.N)))
	}
	f.base = f.base.Simplify()
	return f, nil
}

// hyperProductFrom is H(n) = product_{i=from}^{n-1} ratio(i), so H(from) = 1. No integer at or after `from` may be a zero or a pole
// of the ratio. It fails when the ratio has a factor that is not linear in n.
//
// A factor i + c telescopes into a quotient of factorials, or of gamma functions for a c that is not an integer. For s >= 2 the
// factors s*i + r with r prime to s, all of them together, are completed to s*i + 1, ..., s*i + s, whose product is
// (s*i + s)!/(s*i)!; the factors that this adds are multiples of (s/g)*i + r/g for a proper divisor.
func hyperProductFrom(ratio *RationalFunc, from int64, names []string) (*hyperProductForm, error) {
	f := newHyperProductForm()
	n := names[0]
	powers := map[int64]map[int64]int{} // s -> r -> multiplicity
	count := func(s, r int64, e int) {
		if powers[s] == nil {
			powers[s] = map[int64]int{}
		}
		powers[s][r] += e
	}
	telescope := func(a hyperAffine, e int) error { // the factor a at n = i, which grows by 1
		a.C--
		first := a
		first.C += a.S[0] * from
		first.S[0] = 0
		return errors.Join(f.addFactorial(a, e, names), f.addFactorial(first, -e, names))
	}
	ratio = ratio.Simplify()
	for _, side := range []struct {
		p *PolyMV
		e int
	}{{ratio.Num, 1}, {ratio.Den, -1}} {
		g := newSpGens()
		sp, err := spFromPolyMV(side.p, g)
		if err != nil {
			return nil, err
		}
		unit, factors, err := spFactorize(sp, g)
		if err != nil {
			return nil, err
		}
		f.base = f.base.Mul(NewRationalConst(dfRatPowInt(unit, int64(side.e))))
		for _, factor := range factors {
			e := side.e * factor.mult
			q, den, ok := readHyperPoly(spToPolyMV(factor.poly, g), "", names)
			if !ok || len(q) != 1 {
				return nil, errors.New("a factor of the ratio cannot be read")
			}
			f.base = f.base.Mul(NewRationalConst(dfRatPowInt(new(big.Rat).SetFrac(big.NewInt(1), den), int64(e))))
			p := q[0]
			if p.degree(0) == 0 {
				f.base = f.base.Mul(rationalFuncPow(p.rational(names), e))
				continue
			}
			if p.degree(0) > 1 {
				return nil, fmt.Errorf("the ratio has a factor that is not linear in %s", n)
			}
			a, affine := affineOfPoly(q)
			switch {
			case affine && !a.hasParameter() && a.S[0] != 0:
				s, c := a.S[0], a.C
				if s < 0 {
					s, c = -s, -c
					f.base = f.base.Mul(rationalFuncPow(NewRationalFuncFromInt(-1), e))
				}
				r := (c%s+s-1)%s + 1 // 1..s
				shift := (c - r) / s
				if shift > hyperMaxOffset || shift < -hyperMaxOffset {
					return nil, errors.New("a factor of the ratio is too far from 0")
				}
				// product of s*(i+shift)+r = product of s*i+r, times what the shift moves over the ends.
				move := func(j, sign int64) {
					top := packedSymbol(0).scale(big.NewInt(s)).add(packedInt(s*j + r))
					f.coeff = f.coeff.Mul(rationalFuncPow(top.rational(names).Div(NewRationalFuncFromInt(int(s*(from+j)+r))), int(sign)*e))
				}
				valid := true
				for j := min(int(shift), 0); j < max(int(shift), 0); j++ {
					valid = valid && s*(from+int64(j))+r != 0
				}
				if !valid || s*from+r <= 0 {
					return nil, errors.New("a factor of the ratio vanishes in the range")
				}
				for j := int64(0); j < shift; j++ {
					move(j, 1)
				}
				for j := shift; j < 0; j++ {
					move(j, -1)
				}
				count(s, r, e)
			case affine && (a.S[0] == 1 || a.S[0] == -1):
				// Of i + c and -(i + c) the one with a parameter that is added: (m - n)! rather than (n - m - 1)!.
				for i := 1; i < hyperSymbols; i++ {
					if a.S[i] != 0 {
						if a.S[i] < 0 {
							a = hyperAffine{}.plus(a, -1)
							f.base = f.base.Mul(rationalFuncPow(NewRationalFuncFromInt(-1), e))
						}
						break
					}
				}
				if a.S[0] == 1 {
					if err := telescope(a, e); err != nil {
						return nil, err
					}
					break
				}
				first := a // product of (L - i) = (L - from)!/(L - n)!
				first.C -= from
				first.S[0] = 0
				if err := errors.Join(f.addFactorial(first, e, names), f.addFactorial(a, -e, names)); err != nil {
					return nil, err
				}
			default:
				lead := p.coefficientOf(0, 1).rational(names)
				beta := p.coefficientOf(0, 0).rational(names).Div(lead).Simplify()
				f.base = f.base.Mul(rationalFuncPow(lead, e))
				f.addGamma(beta, e, from)
			}
		}
	}
	var steps []int64
	for s := range powers {
		for g := int64(1); g <= s; g++ {
			if s%g == 0 && !slices.Contains(steps, g) {
				steps = append(steps, g)
			}
		}
	}
	slices.Sort(steps)
	slices.Reverse(steps)
	for _, s := range steps {
		if s > 60 {
			return nil, errors.New("a factor of the ratio has a large coefficient")
		}
		common, first := 0, true
		for r := int64(1); r <= s; r++ {
			if gcdInt64(r, s) != 1 {
				continue
			}
			e := powers[s][r]
			switch {
			case first:
				common, first = e, false
			case common > 0:
				common = max(0, min(common, e))
			case common < 0:
				common = -max(0, min(-common, -e))
			}
		}
		if common != 0 {
			for r := int64(1); r <= s; r++ {
				g := gcdInt64(r, s)
				count(s/g, r/g, -common)
				if g > 1 {
					f.base = f.base.Mul(rationalFuncPow(NewRationalFuncFromInt(int(g)), -common))
				}
			}
			whole := hyperAffine{S: [hyperSymbols]int64{s}}
			if err := errors.Join(f.addFactorial(whole, common, names), f.addFactorial(hyperAffine{C: s * from}, -common, names)); err != nil {
				return nil, err
			}
		}
		for r, e := range powers[s] {
			if e != 0 {
				f.base = f.base.Mul(rationalFuncPow(NewRationalFuncFromInt(int(s)), e))
				f.addGamma(NewRationalConst(big.NewRat(r, s)), e, from)
			}
		}
	}
	f.base = f.base.Simplify()
	if from < -hyperMaxOffset || from > hyperMaxOffset {
		return nil, errors.New("the range begins too far from 0")
	}
	f.coeff = f.coeff.Mul(rationalFuncPow(f.base, int(-from))).Simplify()
	return f, nil
}

// addGamma multiplies by (gamma(n + beta)/gamma(from + beta))^e.
func (f *hyperProductForm) addGamma(beta *RationalFunc, e int, from int64) {
	for _, g := range []struct {
		text string
		beta *RationalFunc
		e    int
	}{{"#" + beta.String(), beta, e}, {beta.Add(NewRationalFuncFromInt(int(from))).Simplify().String(), beta, -e}} {
		old := f.gamma[g.text]
		if g.e += old.e; g.e == 0 {
			delete(f.gamma, g.text)
		} else {
			f.gamma[g.text] = hyperGamma{g.beta, g.e}
		}
	}
}

// coefficientOf is the coefficient of a power of one symbol.
func (p packedPoly) coefficientOf(symbol, power int) packedPoly {
	var out packedPoly
	for _, t := range p {
		if int(t.e>>packedShift(symbol)&0xffff) == power {
			out = append(out, packedTerm{t.e &^ (0xffff << packedShift(symbol)), t.c})
		}
	}
	return out
}

// text writes the form, as the shortest of several equal ones.
func (f *hyperProductForm) text(names []string) string {
	if f.coeff.IsZero() {
		return "0"
	}
	best := ""
	for _, absorb := range []bool{false, true} {
		for shift := 0; shift <= 12; shift++ {
			by := (shift + 1) / 2
			if shift%2 == 1 {
				by = -by
			}
			if shift > 0 && (f.base.IsOne() || f.base.Neg().Simplify().IsOne()) {
				break
			}
			text := f.written(names, by, absorb)
			if best == "" || len(text) < len(best) {
				best = text
			}
		}
	}
	return best
}

// isCallText reports a text name(...) with nothing after the call.
func isCallText(text string) bool {
	open := strings.IndexByte(text, '(')
	if open <= 0 || strings.ContainsAny(text[:open], "+-*/^ ") {
		return false
	}
	depth := 0
	for i := open; i < len(text); i++ {
		switch text[i] {
		case '(':
			depth++
		case ')':
			if depth--; depth == 0 {
				return i == len(text)-1
			}
		}
	}
	return false
}

func hyperPowerText(base string, exponent string) string {
	if exponent == "0" {
		return ""
	}
	if strings.ContainsAny(base, "+-*/^ ") && !isCallText(base) {
		base = "(" + base + ")"
	}
	if exponent == "1" {
		return base
	}
	if strings.ContainsAny(exponent, "+-*/") {
		exponent = "(" + exponent + ")"
	}
	return base + "^" + exponent
}

// written is the text with base^(n+by), and with the linear factors of the coefficient taken into the factorials if absorb is set.
func (f *hyperProductForm) written(names []string, by int, absorb bool) string {
	n := hyperAffine{S: [hyperSymbols]int64{1}, C: int64(by)}
	coeff := f.coeff.Mul(rationalFuncPow(f.base, -by)).Simplify()
	above, below := []string{}, []string{}
	put := func(text string, e int) {
		if e > 0 {
			above = append(above, hyperPowerText(text, fmt.Sprint(e)))
		} else if e < 0 {
			below = append(below, hyperPowerText(text, fmt.Sprint(-e)))
		}
	}
	upper, lower := map[hyperAffine]int{}, map[hyperAffine]int{}
	for a, e := range f.fact {
		if e > 0 {
			upper[a] = e
		} else {
			lower[a] = -e
		}
	}
	if absorb {
		coeff = hyperAbsorb(coeff, upper, lower, names)
	}
	// Binomials: a!/(b!*(a-b)!).
	type choice struct {
		top, bottom hyperAffine
	}
	binomials := map[choice]int{}
	var order []choice
	for _, a := range sortedAffine(upper, names) {
		for upper[a] > 0 {
			found := false
			var pick choice
			for _, b := range sortedAffine(lower, names) {
				c := a.plus(b, -1)
				if lower[b] == 0 || lower[c] == 0 || b == c && lower[b] < 2 {
					continue
				}
				pick, found = choice{a, b}, true
				break
			}
			if !found {
				break
			}
			upper[a]--
			lower[pick.bottom]--
			lower[a.plus(pick.bottom, -1)]--
			if binomials[pick] == 0 {
				order = append(order, pick)
			}
			binomials[pick]++
		}
	}
	for _, c := range order {
		put("binomial("+c.top.text(names)+","+c.bottom.text(names)+")", binomials[c])
	}
	for _, a := range sortedAffine(upper, names) {
		put("factorial("+a.text(names)+")", upper[a])
	}
	for _, a := range sortedAffine(lower, names) {
		put("factorial("+a.text(names)+")", -lower[a])
	}
	var gammas []string
	for text := range f.gamma {
		gammas = append(gammas, text)
	}
	slices.Sort(gammas)
	for _, text := range gammas {
		argument := text
		if strings.HasPrefix(text, "#") {
			argument = NewRationalFunc(NewPolyVar(names[0]), polyOne).Add(f.gamma[text].beta).Simplify().String()
		}
		put("gamma("+argument+")", f.gamma[text].e)
	}
	// The coefficient, factored, with its number in front.
	number := big.NewRat(1, 1)
	var plainAbove, plainBelow []string
	for i, p := range []*PolyMV{coeff.Num, coeff.Den} {
		if c, ok := polyConstantValue(p); ok {
			if i == 1 {
				c = new(big.Rat).Inv(c)
			}
			number.Mul(number, c)
			continue
		}
		g := newSpGens()
		sp, err := spFromPolyMV(p, g)
		if err != nil {
			return coeff.String()
		}
		unit, factors, err := spFactorize(sp, g)
		if err != nil {
			unit, factors = big.NewRat(1, 1), []spPolyFactor{{poly: sp, mult: 1}}
		}
		if i == 1 {
			unit = new(big.Rat).Inv(unit)
		}
		number.Mul(number, unit)
		for _, factor := range factors {
			text, _ := factor.poly.format(g)
			text = hyperPowerText(strings.ReplaceAll(text, " ", ""), fmt.Sprint(factor.mult))
			if i == 0 {
				plainAbove = append(plainAbove, text)
			} else {
				plainBelow = append(plainBelow, text)
			}
		}
	}
	if !f.base.IsOne() {
		c, isNumber := rationalFuncAsRat(f.base)
		switch {
		case isNumber && c.Sign() > 0 && c.Num().IsInt64() && c.Num().Int64() == 1:
			plainBelow = append(plainBelow, hyperPowerText(c.Denom().String(), n.text(names)))
		case isNumber && c.IsInt():
			plainAbove = append(plainAbove, hyperPowerText(c.RatString(), n.text(names)))
		default:
			base := strings.ReplaceAll(f.base.String(), " ", "")
			plainAbove = append(plainAbove, hyperPowerText(base, n.text(names)))
		}
	}
	above, below = append(plainAbove, above...), append(plainBelow, below...)
	sign := ""
	if number.Sign() < 0 {
		sign = "-"
		number.Neg(number)
	}
	if number.Num().Cmp(big.NewInt(1)) != 0 || len(above) == 0 {
		above = append([]string{number.Num().String()}, above...)
	}
	if number.Denom().Cmp(big.NewInt(1)) != 0 {
		below = append([]string{number.Denom().String()}, below...)
	}
	out := sign + strings.Join(above, "*")
	switch len(below) {
	case 0:
		return out
	case 1:
		return out + "/" + below[0]
	}
	return out + "/(" + strings.Join(below, "*") + ")"
}

// sortedAffine lists the forms with a positive count, the one with the shortest text first, and of two equally long ones the one with the
// first symbol.
func sortedAffine(m map[hyperAffine]int, names []string) []hyperAffine {
	var out []hyperAffine
	for a, e := range m {
		if e > 0 {
			out = append(out, a)
		}
	}
	slices.SortFunc(out, func(a, b hyperAffine) int {
		s, t := a.text(names), b.text(names)
		if len(s) != len(t) {
			return len(s) - len(t)
		}
		if (a.S[0] != 0) != (b.S[0] != 0) {
			if a.S[0] != 0 {
				return -1
			}
			return 1
		}
		return strings.Compare(s, t)
	})
	return out
}

// hyperAbsorb uses (a+1)*a! = (a+1)!.
func hyperAbsorb(coeff *RationalFunc, upper, lower map[hyperAffine]int, names []string) *RationalFunc {
	for changed, rounds := true, 0; changed && rounds < 20; rounds++ {
		changed = false
		for i, m := range []map[hyperAffine]int{upper, lower} {
			for _, a := range sortedAffine(m, names) {
				next := a.plus(hyperAffine{C: 1}, 1)
				side := coeff.Num
				if i == 1 {
					side = coeff.Den
				}
				if m[a] == 0 || !NewRationalFunc(side, next.constant().polyMV(names)).Simplify().Den.IsConstant() {
					continue
				}
				if i == 0 {
					coeff = coeff.Div(next.constant().rational(names)).Simplify()
				} else {
					coeff = coeff.Mul(next.constant().rational(names)).Simplify()
				}
				m[a]--
				m[next]++
				changed = true
			}
		}
	}
	return coeff
}

func polyConstantValue(p *PolyMV) (*big.Rat, bool) {
	return rationalFuncAsRat(NewRationalFunc(p, polyOne))
}
