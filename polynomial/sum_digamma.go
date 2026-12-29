package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"
)

// Sums of a rational summand R(k) that has no rational antidifference, by partial fractions over the irreducible factors of the
// denominator and the digamma function psi and its derivatives.
//
// From psi(z) = -gamma - sum_{j>=0} (1/(j+z) - 1/(j+1)) (NIST Handbook 5.7.6), residues c_i with sum 0 give
//
//	sum_{j>=0} sum_i c_i/(j+z_i) = -sum_i c_i*psi(z_i),    sum_{j>=0} 1/(j+z)^m = zeta(m, z).
//
// psi at a fraction is Gauss's theorem (5.4.19), without gamma, which cancels. The two roots of a quadratic factor give z = h + u and h - u
// with h = p/2 and u^2 = p^2/4 - q rational. When h is an integer or a half, the reflection formula (5.5.4) and the recurrence
// (5.5.2) give psi(h+u) - psi(h-u), which is pi*tan(pi*u) for h = 1/2 and 1/u - pi*cot(pi*u) for h = 1; for u = i*y these are the tanh and
// coth of 5.4.17 and 5.4.18. The sum psi(h+u) + psi(h-u) has no such value, so its coefficient must vanish. A finite sum is
// psi(hi+1+z) - psi(lo+z), with harmonic(n) = psi(n+1) + gamma.
//
// An alternating series is split by the parity of k into one series of the differences of two neighbours. Its terms tend to 0, so this
// changes neither the convergence nor the value.

const digammaMaxShift = 400

// rationalPart is a/(f^m) for an irreducible monic f of degree 1 or 2 and deg a < deg f.
type rationalPart struct {
	f, a []*big.Rat
	m    int
}

// rationalParts splits num/den into a polynomial and parts.
func rationalParts(num, den []*big.Rat) (whole []*big.Rat, parts []rationalPart, err error) {
	whole, num = dsRPDivMod(num, den)
	if len(dsRPTrim(num)) == 0 {
		return whole, nil, nil
	}
	lead := den[len(den)-1]
	den = dsRPMonic(den)
	num = dsRPMul(num, dsRPMonomial(new(big.Rat).Inv(lead), 0))
	factors, err := cvFactorQ(den)
	if err != nil {
		return nil, nil, err
	}
	seen := map[string]bool{}
	for _, f := range factors {
		f = dsRPMonic(f)
		if len(f) < 2 || seen[dsRPKey(f)] {
			continue
		}
		seen[dsRPKey(f)] = true
		if len(f) > 3 {
			return nil, nil, errors.New("the denominator has an irreducible factor of degree 3 or more")
		}
		rest, m, power := den, 0, dsRPInt(1)
		for {
			q, r := dsRPDivMod(rest, f)
			if len(dsRPTrim(r)) > 0 {
				break
			}
			rest, m, power = q, m+1, dsRPMul(power, f)
		}
		inverse, ok := dsRPInverse(rest, power)
		if !ok {
			return nil, nil, errors.New("internal error: factors of a denominator are not coprime")
		}
		a := dsRPRem(dsRPMul(num, inverse), power)
		for i := m; i > 0; i-- { // a = a_0 + a_1*f + ..., and a_i/f^(m-i)
			q, r := dsRPDivMod(a, f)
			if r = dsRPTrim(r); len(r) > 0 {
				parts = append(parts, rationalPart{f: f, a: r, m: i})
			}
			a = q
		}
	}
	return dsRPTrim(whole), parts, nil
}

func ratCoefficient(p []*big.Rat, i int) *big.Rat {
	if i < len(p) && p[i] != nil {
		return p[i]
	}
	return new(big.Rat)
}

// digammaSum collects the value of a sum.
type digammaSum struct {
	fixed *big.Rat
	texts []string
}

func (s *digammaSum) add(c *big.Rat, text string) {
	if c.Sign() != 0 {
		s.texts = append(s.texts, "("+c.RatString()+")*("+text+")")
	}
}

func (s *digammaSum) text() string {
	return strings.Join(append(slices.Clone(s.texts), "("+s.fixed.RatString()+")"), " + ")
}

// reduced is z - s in (0, 1], and s.
func reducedArgument(z *big.Rat) (b *big.Rat, s int64, ok bool) {
	whole := new(big.Int).Div(new(big.Int).Sub(z.Num(), big.NewInt(1)), z.Denom()) // ceil(z) - 1
	if !whole.IsInt64() || whole.Int64() > digammaMaxShift || whole.Int64() < -digammaMaxShift {
		return nil, 0, false
	}
	return new(big.Rat).Sub(z, new(big.Rat).SetInt(whole)), whole.Int64(), true
}

// powersBetween is the sum of 1/(b+i)^m for i from 0 to s-1, or minus that for i from s to -1.
func powersBetween(b *big.Rat, s int64, m int) *big.Rat {
	sum := new(big.Rat)
	for i := int64(0); i < s; i++ {
		sum.Add(sum, dfRatPowInt(new(big.Rat).Add(b, big.NewRat(i, 1)), int64(-m)))
	}
	for i := s; i < 0; i++ {
		sum.Sub(sum, dfRatPowInt(new(big.Rat).Add(b, big.NewRat(i, 1)), int64(-m)))
	}
	return sum
}

// gaussDigamma is psi(b) + gamma for a fraction b in (0, 1].
func gaussDigamma(b *big.Rat) (string, bool) {
	if !b.Denom().IsInt64() || b.Denom().Int64() > 24 {
		return "", false
	}
	p, q := b.Num().Int64(), b.Denom().Int64()
	switch q {
	case 1:
		return "0", true
	case 2:
		return "-2*log(2)", true
	case 3:
		if p == 1 {
			return "-pi*sqrt(3)/6-3*log(3)/2", true
		}
		return "pi*sqrt(3)/6-3*log(3)/2", true
	case 4:
		if p == 1 {
			return "-pi/2-3*log(2)", true
		}
		return "pi/2-3*log(2)", true
	case 6:
		if p == 1 {
			return "-pi*sqrt(3)/2-2*log(2)-3*log(3)/2", true
		}
		return "pi*sqrt(3)/2-2*log(2)-3*log(3)/2", true
	}
	text := fmt.Sprintf("-log(%d)-pi/2*cot(pi*%d/%d)", 2*q, p, q)
	for k := int64(1); 2*k < q; k++ {
		text += fmt.Sprintf("+2*cos(2*pi*%d/%d)*log(sin(pi*%d/%d))", p*k%q, q, k, q)
	}
	return text, true
}

// zetaText is zeta(m) for an integer m >= 2.
func zetaText(m int) string {
	if m%2 == 0 {
		if text, err := ZetaEvenValueString(fmt.Sprint(m)); err == nil {
			return text
		}
	}
	return fmt.Sprintf("zeta(%d)", m)
}

// hurwitzText is zeta(m, b) for b = 1 and 1/2.
func hurwitzText(m int, b *big.Rat) (string, bool) {
	switch {
	case b.IsInt():
		return zetaText(m), true
	case b.Denom().Int64() == 2 && b.Denom().IsInt64():
		power := new(big.Int).Lsh(big.NewInt(1), uint(m))
		return power.Sub(power, big.NewInt(1)).String() + "*" + zetaText(m), true
	}
	return "", false
}

var errDigammaSum = errors.New("the series converges, but no closed form was found for its value")

// infiniteDigamma is the sum over j >= 0 of num(j)/den(j), whose terms are O(1/j^2).
func infiniteDigamma(num, den []*big.Rat) (string, error) {
	whole, parts, err := rationalParts(num, den)
	if err != nil {
		return "", err
	}
	if len(whole) > 0 {
		return "", errors.New("the terms do not tend to 0")
	}
	s := &digammaSum{fixed: new(big.Rat)}
	type class struct {
		b *big.Rat
		m int
		c *big.Rat
	}
	linear := map[string]*class{}
	symmetric := map[string]*big.Rat{} // the coefficients of psi(h+u) + psi(h-u) by the class of h, and u^2
	total := new(big.Rat)              // of the residues
	for _, part := range parts {
		if len(part.f) == 2 {
			z, c := part.f[0], part.a[0]
			if z.IsInt() && z.Sign() <= 0 {
				return "", errors.New("the summand has a pole in the range")
			}
			b, shift, ok := reducedArgument(z)
			if !ok {
				return "", errDigammaSum
			}
			key := fmt.Sprint(b.RatString(), " ", part.m)
			if linear[key] == nil {
				linear[key] = &class{b: b, m: part.m, c: new(big.Rat)}
			}
			linear[key].c.Add(linear[key].c, c)
			// -psi(b+s) = -psi(b) - sum 1/(b+i), and zeta(m, b+s) = zeta(m, b) - sum 1/(b+i)^m
			s.fixed.Sub(s.fixed, new(big.Rat).Mul(c, powersBetween(b, shift, part.m)))
			if part.m == 1 {
				total.Add(total, c)
			}
			continue
		}
		if err := s.quadratic(part, symmetric); err != nil {
			return "", err
		}
		if part.m == 1 {
			total.Add(total, ratCoefficient(part.a, 1))
		}
	}
	for _, c := range symmetric {
		if c.Sign() != 0 {
			return "", errDigammaSum
		}
	}
	if total.Sign() != 0 {
		return "", errors.New("the series diverges")
	}
	var keys []string
	for key := range linear {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	for _, key := range keys {
		l := linear[key]
		if l.c.Sign() == 0 {
			continue
		}
		if l.m == 1 {
			text, ok := gaussDigamma(l.b)
			if !ok {
				return "", errDigammaSum
			}
			s.add(new(big.Rat).Neg(l.c), text)
			continue
		}
		if text, ok := hurwitzText(l.m, l.b); ok {
			s.add(l.c, text)
			continue
		}
		// zeta(2, b) + zeta(2, 1-b) = pi^2/sin(pi*b)^2, the derivative of the reflection formula
		other := new(big.Rat).Sub(big.NewRat(1, 1), l.b)
		mirror := linear[fmt.Sprint(other.RatString(), " ", l.m)]
		if l.m != 2 || mirror == nil || mirror.c.Cmp(l.c) != 0 {
			return "", errDigammaSum
		}
		if l.b.Cmp(other) < 0 {
			s.add(l.c, "pi^2/sin(pi*"+l.b.RatString()+")^2")
		}
	}
	return s.text(), nil
}

// quadratic adds the part (A*k + B)/f^m.
func (s *digammaSum) quadratic(part rationalPart, symmetric map[string]*big.Rat) error {
	half := big.NewRat(1, 2)
	h := new(big.Rat).Mul(part.f[1], half)
	d := new(big.Rat).Sub(new(big.Rat).Mul(h, h), part.f[0]) // u^2
	a, e := ratCoefficient(part.a, 1), new(big.Rat)
	e.Sub(ratCoefficient(part.a, 0), new(big.Rat).Mul(a, h)) // A*k + B = A*(k+h) + E
	start, shift, ok := reducedArgument(h)
	if !ok || part.m > 2 {
		return errDigammaSum
	}
	if part.m == 1 && a.Sign() != 0 {
		// The coefficient of the sum of both is -A/2; psi(h+u) + psi(h-u) moves by 2*x/(x^2-u^2) with x = b + i.
		key := start.RatString() + " " + d.RatString()
		if symmetric[key] == nil {
			symmetric[key] = new(big.Rat)
		}
		symmetric[key].Sub(symmetric[key], a)
		s.fixed.Sub(s.fixed, new(big.Rat).Mul(a, betweenSum(start, shift, func(x *big.Rat) *big.Rat {
			return new(big.Rat).Quo(x, new(big.Rat).Sub(new(big.Rat).Mul(x, x), d))
		})))
	}
	if part.m == 2 && a.Sign() != 0 {
		return errDigammaSum
	}
	if e.Sign() == 0 {
		return nil
	}
	if !start.IsInt() && start.Cmp(half) != 0 {
		return errDigammaSum
	}
	// D(u)/u for D(u) = psi(h+u) - psi(h-u) = D_b(u) - sum 2*u/(x^2-u^2)
	root := new(big.Rat).Abs(d)
	y := "sqrt(" + root.RatString() + ")"
	if q, square := exactSqrtRat(root); square {
		y = q.RatString()
	}
	if d.Sign() > 0 {
		if _, square := exactSqrtRat(root); square {
			return errors.New("internal error: a reducible quadratic factor")
		}
	}
	quotient, quotientFixed := "", new(big.Rat)
	derivative, derivativeFixed := "", new(big.Rat)
	inverse := new(big.Rat).Inv(d)
	switch {
	case !start.IsInt() && d.Sign() < 0:
		quotient, derivative = "pi*tanh(pi*("+y+"))/("+y+")", "pi^2/cosh(pi*("+y+"))^2"
	case !start.IsInt():
		quotient, derivative = "pi*tan(pi*("+y+"))/("+y+")", "pi^2/cos(pi*("+y+"))^2"
	case d.Sign() < 0:
		quotient, derivative = "pi*coth(pi*("+y+"))/("+y+")", "-pi^2/sinh(pi*("+y+"))^2"
		quotientFixed.Set(inverse)
		derivativeFixed.Neg(inverse)
	default:
		quotient, derivative = "-pi*cot(pi*("+y+"))/("+y+")", "pi^2/sin(pi*("+y+"))^2"
		quotientFixed.Set(inverse)
		derivativeFixed.Neg(inverse)
	}
	quotientFixed.Sub(quotientFixed, betweenSum(start, shift, func(x *big.Rat) *big.Rat {
		return new(big.Rat).Quo(big.NewRat(2, 1), new(big.Rat).Sub(new(big.Rat).Mul(x, x), d))
	}))
	derivativeFixed.Sub(derivativeFixed, betweenSum(start, shift, func(x *big.Rat) *big.Rat {
		square := new(big.Rat).Mul(x, x)
		below := new(big.Rat).Sub(square, d)
		above := new(big.Rat).Add(square, d)
		return above.Mul(above, big.NewRat(2, 1)).Quo(above, below.Mul(below, below))
	}))
	put := func(c *big.Rat, text string, fixed *big.Rat) {
		s.add(c, text)
		s.fixed.Add(s.fixed, new(big.Rat).Mul(c, fixed))
	}
	if part.m == 1 { // E/f = E/(2*u) * (1/(k+h-u) - 1/(k+h+u))
		put(new(big.Rat).Mul(e, half), quotient, quotientFixed)
		return nil
	}
	// 1/f^2 = (1/(k+h-u)^2 + 1/(k+h+u)^2)/(4*u^2) - (1/(k+h-u) - 1/(k+h+u))/(4*u^3)
	c := new(big.Rat).Mul(e, new(big.Rat).Mul(inverse, big.NewRat(1, 4)))
	put(c, derivative, derivativeFixed)
	put(new(big.Rat).Neg(c), quotient, quotientFixed)
	return nil
}

// betweenSum is the sum of f(b+i) for i from 0 to s-1, or minus that from s to -1.
func betweenSum(b *big.Rat, s int64, f func(*big.Rat) *big.Rat) *big.Rat {
	sum := new(big.Rat)
	for i := int64(0); i < s; i++ {
		sum.Add(sum, f(new(big.Rat).Add(b, big.NewRat(i, 1))))
	}
	for i := s; i < 0; i++ {
		sum.Sub(sum, f(new(big.Rat).Add(b, big.NewRat(i, 1))))
	}
	return sum
}

// ratPolynomials reads a rational function of k alone.
func ratPolynomials(r *RationalFunc, k string) (num, den []*big.Rat, ok bool) {
	e, err := parseStandaloneExpr(r.Simplify().String())
	if err != nil {
		return nil, nil, false
	}
	num, den, err = dsRPQuotientFromAST(e, k)
	return dsRPTrim(num), dsRPTrim(den), err == nil && len(den) > 0
}

// ratCompose is p(a + b*x).
func ratCompose(p []*big.Rat, a, b *big.Rat) []*big.Rat {
	var out []*big.Rat
	for i := len(p) - 1; i >= 0; i-- {
		out = dsRPAdd(dsRPMul(out, []*big.Rat{a, b}), dsRPMonomial(ratCoefficient(p, i), 0))
	}
	return dsRPTrim(out)
}

// digammaSeries is the value of a convergent series of a rational function of k, or of one times (-1)^k.
func (p *sumProblem) digammaSeries() (*SumReport, error) {
	if p.loInt == nil || len(p.groups) != 1 || p.groups[0].kernel.hasAtoms() {
		return nil, errSumNotKnown
	}
	g := p.groups[0]
	base, ok := rationalFuncAsRat(g.kernel.base)
	if !ok || !base.IsInt() || base.Num().CmpAbs(big.NewInt(1)) != 0 {
		return nil, errSumNotKnown
	}
	num, den, ok := ratPolynomials(g.r, p.k)
	if !ok || len(num) >= len(den) {
		return nil, errSumNotKnown
	}
	lo, one := big.NewRat(*p.loInt, 1), big.NewRat(1, 1)
	if base.Sign() < 0 {
		two := big.NewRat(2, 1)
		n0, d0 := ratCompose(num, lo, two), ratCompose(den, lo, two)
		next := new(big.Rat).Add(lo, one)
		n1, d1 := ratCompose(num, next, two), ratCompose(den, next, two)
		num, den = dsRPAdd(dsRPMul(n0, d1), dsRPNeg(dsRPMul(n1, d0))), dsRPMul(d0, d1)
		if *p.loInt%2 != 0 {
			num = dsRPNeg(num)
		}
		if common := dsRPGCD(num, den); len(common) > 1 {
			num, _ = dsRPDivMod(num, common)
			den, _ = dsRPDivMod(den, common)
		}
	} else {
		num, den = ratCompose(num, lo, one), ratCompose(den, lo, one)
	}
	num, den = dsRPTrim(num), dsRPTrim(den)
	if len(num)+1 >= len(den) {
		return nil, errSumNotKnown
	}
	text, err := infiniteDigamma(num, den)
	if err != nil {
		return nil, err
	}
	v := newDfEnv()
	if form, ok := v.readForm(text); ok {
		text = v.format(form)
	} else {
		text = sumTidied(text)
	}
	if err := p.verifyKnown(text); err != nil {
		return nil, err
	}
	return &SumReport{Result: text, Convergence: SumConvergent}, nil
}

// finiteDigamma is the sum of a rational function of k up to a symbolic limit. All poles must be rational.
func (p *sumProblem) finiteDigamma(rf *RationalFunc) (*SumReport, error) {
	if p.loInt == nil || p.hi == nil || p.hiInt != nil {
		return nil, errSumNoClosedForm
	}
	num, den, ok := ratPolynomials(rf, p.k)
	if !ok {
		return nil, errSumNoClosedForm
	}
	whole, parts, err := rationalParts(num, den)
	if err != nil {
		return nil, errSumNoClosedForm
	}
	upper := "(" + p.hiText + ")"
	s := &digammaSum{fixed: new(big.Rat)}
	if len(whole) > 0 {
		report, err := sumClosedForm(formatRatPolynomial(whole, p.k), p.k, p.loText, p.hiText)
		if err != nil {
			return nil, err
		}
		s.texts = append(s.texts, report.Result)
	}
	var rational []string // terms such as 1/(n+2)
	euler := new(big.Rat)
	// The poles whose arguments differ by integers share one argument hi + offset + shift, the smallest of them. It is positive for all hi >= lo-1,
	// and so are the denominators of the rational terms that make up for the differences.
	type place struct {
		b, offset   *big.Rat
		first, last int64
	}
	places := make([]place, len(parts))
	smallest := map[string]int64{}
	for i, part := range parts {
		if len(part.f) != 2 {
			return nil, errSumNoClosedForm
		}
		z := new(big.Rat).Add(part.f[0], big.NewRat(*p.loInt, 1))
		if z.IsInt() && z.Sign() <= 0 {
			return nil, &sumSingularError{k: p.k, at: *p.loInt - z.Num().Int64(), cause: errors.New("division by zero")}
		}
		// The first argument lo + beta = b + first, and the last one hi + 1 + beta = hi + offset + last.
		b, first, ok := reducedArgument(z)
		if !ok {
			return nil, errSumNoClosedForm
		}
		at := place{b: b, offset: new(big.Rat).Add(b, big.NewRat(1, 1)), first: first, last: first - *p.loInt}
		if b.IsInt() { // beta is an integer: offset 1
			at.b, at.offset = big.NewRat(1, 1), big.NewRat(1, 1)
			at.last++
		}
		places[i] = at
		if least, ok := smallest[at.offset.RatString()]; !ok || at.last < least {
			smallest[at.offset.RatString()] = at.last
		}
	}
	for i, part := range parts {
		b, c, at := places[i].b, part.a[0], places[i]
		shift := smallest[at.offset.RatString()]
		if at.last-shift > 60 {
			return nil, errSumNoClosedForm
		}
		argument := upper + "+(" + new(big.Rat).Add(at.offset, big.NewRat(shift, 1)).RatString() + ")"
		minus := new(big.Rat).Neg(c)
		s.fixed.Add(s.fixed, new(big.Rat).Mul(minus, powersBetween(b, at.first, part.m)))
		for j := shift; j < at.last; j++ {
			rational = append(rational, fmt.Sprintf("(%s)/(%s+(%s))^%d", c.RatString(), upper, new(big.Rat).Add(at.offset, big.NewRat(j, 1)).RatString(), part.m))
		}
		if part.m == 1 {
			gauss, ok := gaussDigamma(b)
			if !ok {
				return nil, errSumNoClosedForm
			}
			s.add(c, "digamma("+argument+")")
			s.add(minus, gauss)
			euler.Add(euler, c)
			continue
		}
		// zeta(m, z) = (-1)^m*psi^(m-1)(z)/(m-1)!
		scale := new(big.Rat).SetInt(factorialBigInt(part.m - 1))
		scale.Inv(scale)
		if part.m%2 != 0 {
			scale.Neg(scale)
		}
		if text, ok := hurwitzText(part.m, b); ok {
			s.add(c, text)
		} else {
			s.add(new(big.Rat).Mul(c, scale), fmt.Sprintf("polygamma(%d, %s)", part.m-1, b.RatString()))
		}
		s.add(new(big.Rat).Mul(minus, scale), fmt.Sprintf("polygamma(%d, %s)", part.m-1, argument))
	}
	s.add(euler, "EulerGamma")
	s.texts = append(s.texts, rational...)
	text := s.text()
	if flat, _, err := ExpandFlatString(text); err == nil {
		text = flat
	}
	if err := p.checkFinite(text, 6); err != nil {
		return nil, err
	}
	return &SumReport{Result: text, Conditions: []string{fmt.Sprintf("%s >= %d", sumConditionOperand(p.hi), *p.loInt-1)}}, nil
}

// checkFinite compares a closed form with the terms added one by one, for the first values of the only symbol of the upper limit.
func (p *sumProblem) checkFinite(text string, count int64) error {
	names := sumSortedSymbols(p.k, p.hi)
	if len(names) != 1 {
		return errors.New("the closed form could not be checked against the terms added one by one")
	}
	checked := int64(0)
	for n := int64(-20); n <= 60 && checked < count; n++ {
		at, err := sumEvalExact(p.hi, map[string]*big.Rat{names[0]: big.NewRat(n, 1)})
		if err != nil {
			continue
		}
		top, ok := sumRatInt64(at)
		if !ok || top < *p.loInt-1 {
			continue
		}
		direct, err := sumDirect(p.term, p.k, *p.loInt, top, nil)
		if err != nil {
			return err
		}
		equal, known := textEquals(text, names, n, NewRationalConst(direct))
		if !known {
			continue
		}
		if !equal {
			return errors.New("internal check failed: the closed form disagrees with the terms added one by one")
		}
		checked++
	}
	if checked < count {
		return errors.New("the closed form could not be checked against the terms added one by one")
	}
	return nil
}
