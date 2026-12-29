package polynomial

import (
	"errors"
	"fmt"
	"maps"
	"math/big"
	"slices"
)

// Values of hypergeometric terms at integers, as limits in the index, and their shifts in the recurrence variable.

// hyperDomain collects what the integer n must satisfy for the statements made about a term.
type hyperDomain struct {
	from int64 // they hold for n >= from
}

func (d *hyperDomain) raise(n int64) { d.from = max64(d.from, n) }

func max64(a, b int64) int64 {
	if a > b {
		return a
	}
	return b
}

func ceilDiv(a, b int64) int64 { // b > 0
	q := a / b
	if a%b > 0 {
		q++
	}
	return q
}

// atLeast requires a >= m for a form a in n alone. false says that it fails for large n.
func (d *hyperDomain) atLeast(a hyperAffine, m int64) bool {
	switch s := a.S[0]; {
	case s > 0:
		d.raise(ceilDiv(m-a.C, s))
		return true
	default:
		return s == 0 && a.C >= m
	}
}

func (d *hyperDomain) atMost(a hyperAffine, m int64) bool {
	return d.atLeast(hyperAffine{}.plus(a, -1), -m)
}

// nonzero requires that a polynomial does not vanish: n passes its last integer root. A factor with a parameter is no restriction, as the
// results are rational functions of the parameters.
func (d *hyperDomain) nonzero(p packedPoly, names []string) error {
	last, some, err := p.lastRoot(names)
	if err == nil && some {
		d.raise(last + 1)
	}
	return err
}

// lastRoot is the greatest integer root in names[0] of the factors that hold no other symbol.
func (p packedPoly) lastRoot(names []string) (last int64, some bool, err error) {
	if p.isZero() {
		return 0, false, errors.New("a coefficient is zero")
	}
	if p.degree(0) <= 0 {
		return 0, false, nil
	}
	g := newSpGens()
	sp, err := spFromPolyMV(p.polyMV(names), g)
	if err != nil {
		return 0, false, err
	}
	_, factors, err := spFactorize(sp, g)
	if err != nil {
		return 0, false, err
	}
	for _, f := range factors {
		q, _, ok := readHyperPoly(spToPolyMV(f.poly, g), "", names)
		if !ok {
			return 0, false, errors.New("a coefficient cannot be read")
		}
		if a, ok := affineOfPoly(q); ok && !a.hasParameter() && a.S[0] != 0 && a.C%a.S[0] == 0 {
			if root := -a.C / a.S[0]; !some || root > last {
				last, some = root, true
			}
		}
	}
	return last, some, nil
}

// substituted is a with the index replaced by a form.
func (a hyperAffine) substituted(kappa hyperAffine) hyperAffine {
	k := a.K
	a.K = 0
	return a.plus(kappa, k)
}

// at is the limit of the term for the index tending to kappa, a form in n, with n an integer in the domain and the parameters generic.
// nil without an error is 0. A factorial of a negative integer -M, M >= 1, contributes (-M + b*eps)! ~ (-1)^(M-1)/((M-1)!*b*eps).
func (t *hyperTerm) at(kappa hyperAffine, d *hyperDomain, names []string) (*hyperTerm, error) {
	out := newHyperTerm()
	out.scale.Set(t.scale)
	out.den = t.den
	if err := d.nonzero(t.den, names); err != nil {
		return nil, err
	}
	order := 0
	flip := func(a hyperAffine, e int) { // (-1)^(a*e)
		out.addPower(hyperPower{num: packedInt(-1), den: packedInt(1), N: a.S[0] * int64(e)})
		if a.C*int64(e)%2 != 0 {
			out.scale.Neg(out.scale)
		}
	}
	for a, e := range t.fact {
		v := a.substituted(kappa)
		if v.hasParameter() || d.atLeast(v, 0) {
			if err := out.addFactorial(v, e); err != nil {
				return nil, err
			}
			continue
		}
		if a.K == 0 || !d.atMost(v, -1) {
			return nil, errors.New("a factorial of a negative integer")
		}
		order -= e
		rest := hyperAffine{C: -1}.plus(v, -1) // M - 1
		if err := out.addFactorial(rest, -e); err != nil {
			return nil, err
		}
		out.scale.Mul(out.scale, dfRatPowInt(big.NewRat(a.K, 1), int64(-e)))
		flip(rest, e)
	}
	for a, e := range t.lin {
		v := a.substituted(kappa)
		if v.isZero() {
			order += e
			out.scale.Mul(out.scale, dfRatPowInt(big.NewRat(a.K, 1), int64(e)))
			continue
		}
		if !v.hasParameter() {
			if err := d.nonzero(v.constant(), names); err != nil {
				return nil, err
			}
		}
		if err := out.addLinear(v, e); err != nil {
			return nil, err
		}
	}
	for _, p := range t.pow {
		if kappa.hasParameter() {
			return nil, errors.New("a power at a parameter")
		}
		out.addPower(hyperPower{num: p.num, den: p.den, N: p.N + p.K*kappa.S[0]})
		if err := out.multiplyPower(p.num, p.den, p.K*kappa.C); err != nil {
			return nil, err
		}
	}
	if order > 0 {
		return nil, nil
	}
	expanded := t.num.compose(hyperPoly{kappa.constant(), packedInt(1)})
	for i, c := range expanded {
		if i < -order && !c.isZero() {
			return nil, errors.New("the summand has a pole at an end of the range")
		}
	}
	if len(expanded) <= -order || expanded[-order].isZero() {
		return nil, nil
	}
	out.num = out.num.mul(hyperPoly{expanded[-order]})
	return out, nil
}

// multiplyPower multiplies by (num/den)^e.
func (t *hyperTerm) multiplyPower(num, den packedPoly, e int64) error {
	if e < 0 {
		num, den, e = den, num, -e
	}
	if e > hyperMaxOffset {
		return errors.New("a power is too large")
	}
	t.num = t.num.scale(num.pow(int(e)))
	t.den = t.den.mul(den.pow(int(e)))
	return nil
}

// shifted is the term at n + by.
func (t *hyperTerm) shifted(by int64) (*hyperTerm, error) {
	if by == 0 {
		return t, nil
	}
	out := newHyperTerm()
	out.scale.Set(t.scale)
	move := func(p packedPoly) packedPoly { return p.shifted(0, by) }
	out.num, out.den = t.num.mapCoefficients(move), move(t.den)
	for a, e := range t.lin {
		a.C += by * a.S[0]
		if err := out.addLinear(a, e); err != nil {
			return nil, err
		}
	}
	for a, e := range t.fact {
		a.C += by * a.S[0]
		if err := out.addFactorial(a, e); err != nil {
			return nil, err
		}
	}
	for _, p := range t.pow {
		out.addPower(p)
		if err := out.multiplyPower(p.num, p.den, by*p.N); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// fixed is the term with the integer n for the recurrence variable. nil without an error is 0.
func (t *hyperTerm) fixed(n int64) (*hyperTerm, error) {
	out := newHyperTerm()
	out.scale.Set(t.scale)
	set := func(p packedPoly) packedPoly { return p.shifted(0, n).coefficientOf(0, 0) }
	out.num, out.den = t.num.mapCoefficients(set), set(t.den)
	if out.den.isZero() {
		return nil, errors.New("a denominator vanishes")
	}
	if len(out.num) == 0 {
		return nil, nil
	}
	zero := false
	put := func(a hyperAffine) hyperAffine {
		a.C += n * a.S[0]
		a.S[0] = 0
		return a
	}
	for a, e := range t.lin {
		if a = put(a); a.isZero() {
			if e < 0 {
				return nil, errors.New("a denominator vanishes")
			}
			zero = true
			continue
		}
		if err := out.addLinear(a, e); err != nil {
			return nil, err
		}
	}
	for a, e := range t.fact {
		if a = put(a); a.K == 0 && a.C < 0 && a.S == ([hyperSymbols]int64{}) && e < 0 {
			zero = true
			continue
		}
		if err := out.addFactorial(a, e); err != nil {
			return nil, err
		}
	}
	for _, p := range t.pow {
		out.addPower(hyperPower{num: p.num, den: p.den, K: p.K})
		if err := out.multiplyPower(p.num, p.den, p.N*n); err != nil {
			return nil, err
		}
	}
	if zero {
		return nil, nil
	}
	return out, nil
}

// regular requires that the term has no pole at an integer index from lo to hi.
func (t *hyperTerm) regular(lo, hi hyperAffine, d *hyperDomain, names []string) error {
	if err := d.nonzero(t.den, names); err != nil {
		return err
	}
	for a, e := range t.fact {
		first, last := a.substituted(lo), a.substituted(hi)
		if e > 0 && !first.hasParameter() && !(d.atLeast(first, 0) && d.atLeast(last, 0)) {
			return errors.New("the summand has a factorial of a negative integer in the range")
		}
	}
	for a, e := range t.lin {
		first, last := a.substituted(lo), a.substituted(hi)
		if e > 0 || first.hasParameter() {
			continue
		}
		if a.K == 0 {
			if err := d.nonzero(first.constant(), names); err != nil {
				return err
			}
			continue
		}
		before := *d
		if d.atLeast(first, 1) && d.atLeast(last, 1) {
			continue
		}
		*d = before
		if !d.atMost(first, -1) || !d.atMost(last, -1) {
			return errors.New("the summand has a pole in the range")
		}
	}
	return nil
}

// withParameters lists the denominators with a parameter, which must not vanish in the range.
func (t *hyperTerm) withParameters() []hyperAffine {
	var out []hyperAffine
	for a, e := range t.lin {
		if e < 0 && a.hasParameter() {
			out = append(out, a)
		}
	}
	return out
}

// ---- product forms ----

// shifted is the form at n + by.
func (f *hyperProductForm) shifted(by int64, names []string) (*hyperProductForm, error) {
	coeff, err := algorithmHyperShiftRationalFunc(f.coeff, names[0], int(by))
	if err != nil {
		return nil, err
	}
	out := &hyperProductForm{coeff: coeff.Mul(rationalFuncPow(f.base, int(by))).Simplify(), base: f.base, fact: map[hyperAffine]int{}, gamma: maps.Clone(f.gamma)}
	for a, e := range f.fact {
		a.C += by * a.S[0]
		if err := out.addFactorial(a, e, names); err != nil {
			return nil, err
		}
	}
	n := NewRationalFunc(NewPolyVar(names[0]), polyOne)
	for text, g := range f.gamma {
		if text[0] != '#' {
			continue
		}
		for i := int64(0); i < by; i++ {
			out.coeff = out.coeff.Mul(rationalFuncPow(n.Add(g.beta).Add(NewRationalFuncFromInt(int(i))), g.e)).Simplify()
		}
		for i := by; i < 0; i++ {
			out.coeff = out.coeff.Div(rationalFuncPow(n.Add(g.beta).Add(NewRationalFuncFromInt(int(i))), g.e)).Simplify()
		}
	}
	return out, nil
}

// value is the form at an integer n, when it is a rational function of the parameters.
func (f *hyperProductForm) value(n int64, names []string) (*RationalFunc, error) {
	if len(f.gamma) > 0 {
		return nil, errors.New("a gamma function has no rational value")
	}
	if n > hyperMaxOffset || n < -hyperMaxOffset {
		return nil, errors.New("the index is too large")
	}
	num, den := substitutedInteger(f.coeff.Num, names[0], n), substitutedInteger(f.coeff.Den, names[0], n)
	if den.IsZero() {
		return nil, errors.New("a denominator vanishes")
	}
	if num.IsZero() {
		return rationalZero, nil
	}
	out := newHyperProductForm()
	out.coeff = NewRationalFunc(num, den).Mul(rationalFuncPow(f.base, int(n))).Simplify()
	for a, e := range f.fact {
		a.C += n * a.S[0]
		a.S[0] = 0
		if a.S == ([hyperSymbols]int64{}) && a.C < 0 && e < 0 {
			return rationalZero, nil
		}
		if err := out.addFactorial(a, e, names); err != nil {
			return nil, err
		}
	}
	if len(out.fact) > 0 {
		return nil, errors.New("the value is not a rational function of the parameters")
	}
	return out.coeff, nil
}

func substitutedInteger(p *PolyMV, name string, n int64) *PolyMV {
	out := make(densePoly)
	for key, c := range polyMVToDense(p) {
		m := map[string]int{}
		value := new(big.Rat).Set(c)
		for symbol, e := range decodeMonomial(key) {
			if symbol == name {
				value.Mul(value, dfRatPowInt(big.NewRat(n, 1), int64(e)))
			} else {
				m[symbol] = e
			}
		}
		k := encodeMonomial(m)
		if out[k] == nil {
			out[k] = new(big.Rat)
		}
		if out[k].Add(out[k], value); out[k].Sign() == 0 {
			delete(out, k)
		}
	}
	if len(out) == 0 {
		return NewPolyConst(new(big.Rat))
	}
	return densePolyToPolyMV(out)
}

// hyperCombined adds the similar forms of a list. An empty list is 0.
func hyperCombined(forms []*hyperProductForm) []*hyperProductForm {
	at := map[string]*hyperProductForm{}
	var keys []string
	for _, f := range forms {
		k := f.key()
		if at[k] == nil {
			at[k] = f
			keys = append(keys, k)
			continue
		}
		sum := *at[k]
		sum.coeff = sum.coeff.Add(f.coeff).Simplify()
		at[k] = &sum
	}
	var out []*hyperProductForm
	for _, k := range keys {
		if !at[k].coeff.IsZero() {
			out = append(out, at[k])
		}
	}
	return out
}

// hyperSumText writes a sum of forms, a positive one first.
func hyperSumText(forms []*hyperProductForm, names []string) string {
	var texts []string
	for _, f := range forms {
		texts = append(texts, f.text(names))
	}
	return hyperSignedSum(texts)
}

// hyperSignedSum joins terms that may begin with a minus.
func hyperSignedSum(texts []string) string {
	slices.SortStableFunc(texts, func(a, b string) int {
		x, y := a[0] == '-', b[0] == '-'
		switch {
		case x == y:
			return 0
		case y:
			return -1
		}
		return 1
	})
	out := ""
	for _, t := range texts {
		switch {
		case t == "0":
		case out == "" || t[0] == '-':
			out += t
		default:
			out += "+" + t
		}
	}
	if out == "" {
		return "0"
	}
	return out
}

func (f *hyperProductForm) String() string { return fmt.Sprint(f.key(), " * ", f.coeff) }
