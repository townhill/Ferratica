package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Printing and parameter factoring for the Hilbert transform (hilbert_transform.go).

// hilbertMono is coeff times a product of variables to powers.
type hilbertMono struct {
	coeff *big.Rat
	exps  map[string]int
}

// hilbertMonomials lists the monomials of a multivariate polynomial.
func hilbertMonomials(p *PolyMV) []hilbertMono {
	var out []hilbertMono
	var walk func(q *PolyMV, exps map[string]int)
	walk = func(q *PolyMV, exps map[string]int) {
		if q == nil || q.IsZero() {
			return
		}
		if q.Var == "" {
			if q.Const != nil && q.Const.Sign() != 0 {
				cp := make(map[string]int, len(exps))
				for k, v := range exps {
					cp[k] = v
				}
				out = append(out, hilbertMono{new(big.Rat).Set(q.Const), cp})
			}
			return
		}
		for tm := q.Head; tm != nil; tm = tm.Next {
			next := make(map[string]int, len(exps)+1)
			for k, v := range exps {
				next[k] = v
			}
			if tm.Exp > 0 {
				next[q.Var] += tm.Exp
			}
			walk(tm.Coeff, next)
		}
	}
	walk(p, map[string]int{})
	return out
}

// hilbertTerm is (re + im*i) * v^vdeg * (a monomial in the parameters).
type hilbertTerm struct {
	re, im *big.Rat
	vdeg   int
	exps   map[string]int
	key    string // the parameter monomial as printed
	pdeg   int    // its total degree
}

func hilbertMonoKey(exps map[string]int) (string, int) {
	names := make([]string, 0, len(exps))
	total := 0
	for v, e := range exps {
		if e > 0 {
			names = append(names, v)
			total += e
		}
	}
	sort.Strings(names)
	parts := make([]string, len(names))
	for k, v := range names {
		parts[k] = v
		if e := exps[v]; e > 1 {
			parts[k] = fmt.Sprintf("%s^%d", v, e)
		}
	}
	return strings.Join(parts, "*"), total
}

// hilbertTerms expands a polynomial over K in v whose coefficients are polynomials in the
// parameters (constant denominators) into sorted terms. It fails on a parameter denominator.
func hilbertTerms(p hpoly) ([]hilbertTerm, error) {
	byKey := map[string]*hilbertTerm{}
	var order []*hilbertTerm
	addPart := func(vdeg int, r *RationalFunc, imag bool) error {
		if r == nil || r.IsZero() {
			return nil
		}
		den, ok := hilbertRFRat(NewRationalFunc(r.Den, NewPolyConst(big.NewRat(1, 1))))
		if !ok || den.Sign() == 0 {
			return errors.New("internal error: a coefficient still has a parameter denominator")
		}
		for _, m := range hilbertMonomials(r.Num) {
			key, total := hilbertMonoKey(m.exps)
			full := fmt.Sprintf("%d|%s", vdeg, key)
			t := byKey[full]
			if t == nil {
				t = &hilbertTerm{re: new(big.Rat), im: new(big.Rat), vdeg: vdeg, exps: m.exps, key: key, pdeg: total}
				byKey[full] = t
				order = append(order, t)
			}
			c := new(big.Rat).Quo(m.coeff, den)
			if imag {
				t.im.Add(t.im, c)
			} else {
				t.re.Add(t.re, c)
			}
		}
		return nil
	}
	for k, c := range p {
		if err := addPart(k, c.re, false); err != nil {
			return nil, err
		}
		if err := addPart(k, c.im, true); err != nil {
			return nil, err
		}
	}
	out := make([]hilbertTerm, 0, len(order))
	for _, t := range order {
		if t.re.Sign() != 0 || t.im.Sign() != 0 {
			out = append(out, *t)
		}
	}
	sort.SliceStable(out, func(a, b int) bool {
		if out[a].vdeg != out[b].vdeg {
			return out[a].vdeg > out[b].vdeg
		}
		if out[a].pdeg != out[b].pdeg {
			return out[a].pdeg > out[b].pdeg
		}
		return out[a].key < out[b].key
	})
	return out, nil
}

// hilbertContent returns the positive rational c and the sign s with terms = s*c*(terms with
// coprime integer coefficients whose first nonzero coordinate is positive).
func hilbertContent(terms []hilbertTerm) (sign int, c *big.Rat) {
	if len(terms) == 0 {
		return 1, big.NewRat(1, 1)
	}
	num, den := new(big.Int), big.NewInt(1)
	for _, t := range terms {
		for _, r := range []*big.Rat{t.re, t.im} {
			if r.Sign() == 0 {
				continue
			}
			num.GCD(nil, nil, num, new(big.Int).Abs(r.Num()))
			g := new(big.Int).GCD(nil, nil, den, r.Denom())
			den.Mul(den, new(big.Int).Quo(r.Denom(), g))
		}
	}
	sign = terms[0].re.Sign()
	if sign == 0 {
		sign = terms[0].im.Sign()
	}
	return sign, new(big.Rat).SetFrac(num, den)
}

// hilbertScaleTerms divides every coefficient by s*c.
func hilbertScaleTerms(terms []hilbertTerm, sign int, c *big.Rat) []hilbertTerm {
	f := new(big.Rat).Inv(c)
	if sign < 0 {
		f.Neg(f)
	}
	out := make([]hilbertTerm, len(terms))
	for k, t := range terms {
		t.re = new(big.Rat).Mul(t.re, f)
		t.im = new(big.Rat).Mul(t.im, f)
		out[k] = t
	}
	return out
}

// hilbertTermsString prints a sum of terms in the variable v. The parameters come before v in a
// monomial, as in a*x.
func hilbertTermsString(terms []hilbertTerm, v string) string {
	if len(terms) == 0 {
		return "0"
	}
	// A Gaussian constant term prints as two terms, x - 1 - i rather than x + (-1 - i).
	var split []hilbertTerm
	for _, t := range terms {
		if t.vdeg == 0 && t.key == "" && t.re.Sign() != 0 && t.im.Sign() != 0 {
			split = append(split, hilbertTerm{re: t.re, im: new(big.Rat), exps: t.exps},
				hilbertTerm{re: new(big.Rat), im: t.im, exps: t.exps})
			continue
		}
		split = append(split, t)
	}
	var sb strings.Builder
	for k, t := range split {
		mono := t.key
		if t.vdeg > 0 {
			xs := v
			if t.vdeg > 1 {
				xs = fmt.Sprintf("%s^%d", v, t.vdeg)
			}
			if mono == "" {
				mono = xs
			} else {
				mono += "*" + xs
			}
		}
		coeff, negative := hilbertGaussianCoeff(t.re, t.im)
		switch {
		case k == 0 && negative:
			sb.WriteString("-")
		case k > 0 && negative:
			sb.WriteString(" - ")
		case k > 0:
			sb.WriteString(" + ")
		}
		switch {
		case mono == "":
			if coeff == "" {
				coeff = "1"
			}
			sb.WriteString(coeff)
		case coeff == "":
			sb.WriteString(mono)
		default:
			sb.WriteString(coeff + "*" + mono)
		}
	}
	return sb.String()
}

// hilbertGaussianCoeff prints re + im*i as a factor: "" for 1, and whether it is written with a
// leading minus (taken out of the factor).
func hilbertGaussianCoeff(re, im *big.Rat) (string, bool) {
	switch {
	case im.Sign() == 0:
		a := new(big.Rat).Abs(re)
		if a.Cmp(big.NewRat(1, 1)) == 0 {
			return "", re.Sign() < 0
		}
		return a.RatString(), re.Sign() < 0
	case re.Sign() == 0:
		a := new(big.Rat).Abs(im)
		if a.Cmp(big.NewRat(1, 1)) == 0 {
			return "i", im.Sign() < 0
		}
		return a.RatString() + "*i", im.Sign() < 0
	}
	imAbs := new(big.Rat).Abs(im)
	op := " + "
	if im.Sign() < 0 {
		op = " - "
	}
	imText := imAbs.RatString() + "*i"
	if imAbs.Cmp(big.NewRat(1, 1)) == 0 {
		imText = "i"
	}
	return "(" + re.RatString() + op + imText + ")", false
}

// hilbertClearDenominators multiplies p by the lcm of the parameter denominators of its
// coefficients and returns the product and that lcm.
func hilbertClearDenominators(p hpoly) (hpoly, *PolyMV) {
	lcm := NewPolyConst(big.NewRat(1, 1))
	for _, c := range p {
		for _, r := range []*RationalFunc{c.re, c.im} {
			if r != nil && !r.IsZero() && !r.Den.IsOne() {
				lcm = polyMVLCM(lcm, r.Den)
			}
		}
	}
	scale := hqReal(NewRationalFunc(lcm, NewPolyConst(big.NewRat(1, 1))))
	return hpScale(p, scale), lcm
}

// hilbertPolyText prints a polynomial over K in v.
func hilbertPolyText(p hpoly, v string) (string, error) {
	cleared, lcm := hilbertClearDenominators(p)
	terms, err := hilbertTerms(cleared)
	if err != nil {
		return "", err
	}
	text := hilbertTermsString(terms, v)
	if lcm.IsOne() {
		return text, nil
	}
	lt, err := hilbertTerms(hpConst(hqReal(NewRationalFunc(lcm, NewPolyConst(big.NewRat(1, 1))))))
	if err != nil {
		return "", err
	}
	return "(" + text + ")/(" + hilbertTermsString(lt, v) + ")", nil
}

// hilbertPolyString is hilbertPolyText for messages and sign keys; a polynomial it cannot
// print shows as "?" (an answer containing it fails the read-back check in format).
func hilbertPolyString(p hpoly, v string) string {
	text, err := hilbertPolyText(p, v)
	if err != nil {
		return "?"
	}
	return text
}

// hilbertCoeffString prints an element of K.
func hilbertCoeffString(c hq) string { return hilbertPolyString(hpConst(c), "_") }

// hilbertDisplayFactor is a factor of the input denominator as printed (primitive, integer
// coefficients where possible) together with its monic form for division.
type hilbertDisplayFactor struct {
	poly  hpoly
	monic hpoly
}

func newHilbertDisplayFactor(p hpoly) (hilbertDisplayFactor, error) {
	m, err := hpMonic(p)
	if err != nil {
		return hilbertDisplayFactor{}, err
	}
	// Print x - a, not -x + a: the first printed coefficient is positive.
	terms, err := hilbertTerms(p)
	if err != nil {
		return hilbertDisplayFactor{}, err
	}
	if sign, _ := hilbertContent(terms); sign < 0 {
		p = hpNeg(p)
	}
	return hilbertDisplayFactor{poly: p, monic: m}, nil
}

// hilbertConstantDisplay returns the factors used to print denominators: over Q when the
// denominator is rational, otherwise its irreducible factors over Q(i) with denominators
// cleared.
func hilbertConstantDisplay(d hpoly, t string) ([]hilbertDisplayFactor, error) {
	rational := true
	for _, c := range d {
		if !c.im.IsZero() {
			rational = false
		}
	}
	var out []hilbertDisplayFactor
	if rational {
		// Printing over Q is a preference: if it fails, the factors over Q(i) below serve.
		if factors, err := hilbertFactorOverQParams(d, nil, t); err == nil {
			for _, f := range factors {
				df, err := newHilbertDisplayFactor(f.poly)
				if err != nil {
					return nil, err
				}
				out = append(out, df)
			}
			return out, nil
		}
	}
	factors, err := hilbertFactorGaussian(d)
	if err != nil {
		return nil, err
	}
	for _, f := range factors {
		l := big.NewInt(1)
		for _, c := range f.poly {
			re, im, ok := c.rats()
			if !ok {
				return nil, errors.New("internal error: a factor over Q(i) has parameters")
			}
			for _, r := range []*big.Rat{re, im} {
				g := new(big.Int).GCD(nil, nil, l, r.Denom())
				l.Mul(l, new(big.Int).Quo(r.Denom(), g))
			}
		}
		df, err := newHilbertDisplayFactor(hpScale(f.poly, hqRat(new(big.Rat).SetInt(l))))
		if err != nil {
			return nil, err
		}
		out = append(out, df)
	}
	return out, nil
}

// hilbertFactorOverQParams factors a monic polynomial over Q(parameters) in t into irreducible
// factors over Q(parameters) (primitive, integer coefficients), with multiplicities, by the
// multivariate factorizer. The product is checked against d.
func hilbertFactorOverQParams(d hpoly, params []string, t string) ([]hilbertFactor, error) {
	cleared, _ := hilbertClearDenominators(d)
	terms, err := hilbertTerms(cleared)
	if err != nil {
		return nil, err
	}
	fr, err := FactorExprString(hilbertTermsString(terms, t))
	if err != nil {
		return nil, fmt.Errorf("factoring the denominator over Q(parameters): %w", err)
	}
	reader := &hilbertReader{t: t, params: map[string]bool{}}
	var out []hilbertFactor
	prod := hpOne()
	for _, ft := range fr.Factors {
		if ft.Multiplicity <= 0 {
			return nil, errors.New("internal error: the denominator factored with a negative multiplicity")
		}
		parsed, err := parseStandaloneExpr(ft.Factor)
		if err != nil {
			return nil, err
		}
		v, err := reader.read(parsed)
		if err != nil {
			return nil, err
		}
		if v.den.deg() != 0 {
			return nil, errors.New("internal error: a factor of the denominator is not a polynomial")
		}
		if v.num.deg() < 1 {
			continue // content in the parameters
		}
		m, err := hpMonic(v.num)
		if err != nil {
			return nil, err
		}
		prod = hpMul(prod, hpPow(m, ft.Multiplicity))
		out = append(out, hilbertFactor{v.num, ft.Multiplicity})
	}
	if !hpEqual(prod, d) {
		return nil, errors.New("internal error: the factors over Q(parameters) do not multiply back to the denominator")
	}
	return out, nil
}

// format prints the transform as a sum of its groups, then reads the text back
// (hilbertCheckPrinted): the printed answer must equal the computed one exactly.
func (r *hilbertResult) format(x string) (string, error) {
	groups := r.sortedGroups()
	var sb strings.Builder
	for _, g := range groups {
		text, err := hilbertFormatGroup(g, r.display, x)
		if err != nil {
			return "", err
		}
		switch {
		case sb.Len() == 0:
			sb.WriteString(text)
		case strings.HasPrefix(text, "-"):
			sb.WriteString(" - " + text[1:])
		default:
			sb.WriteString(" + " + text)
		}
	}
	if sb.Len() == 0 {
		return "0", nil
	}
	out := sb.String()
	if err := hilbertCheckPrinted(out, groups, x); err != nil {
		return "", err
	}
	return out, nil
}

// hilbertCheckPrinted reads the printed transform back with each group's key (a radical or a
// sign) replaced by a fresh symbol, and compares it exactly with the sum of key times group.
func hilbertCheckPrinted(out string, groups []*hilbertGroup, x string) error {
	symbols := map[string]string{}
	var keys []string
	expected := hfrac{nil, hpOne()}
	for k, g := range groups {
		term := g.sum
		if g.key != "" {
			sym := fmt.Sprintf("hilbertkey%d", k)
			for strings.Contains(out, sym) {
				sym += "z"
			}
			symbols[g.key] = sym
			keys = append(keys, g.key)
			term = hfrac{hpScale(g.sum.num, hqParam(sym)), g.sum.den}
		}
		expected = hfAdd(expected, term)
	}
	sort.SliceStable(keys, func(a, b int) bool { return len(keys[a]) > len(keys[b]) })
	text := out
	for _, key := range keys {
		text = strings.ReplaceAll(text, key, symbols[key])
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return fmt.Errorf("internal error: cannot read the transform %q: %v", out, err)
	}
	got, err := (&hilbertReader{t: x, params: map[string]bool{}}).read(parsed)
	if err != nil {
		return fmt.Errorf("internal error: cannot read back the transform %q: %v", out, err)
	}
	diff, err := hfReduce(hfAdd(got, hfNeg(expected)))
	if err != nil {
		return err
	}
	if len(diff.num) != 0 {
		return fmt.Errorf("internal error: the printed transform %q is not the computed one", out)
	}
	return nil
}

// hilbertFormatGroup prints one group as [-] [p] [i] [radical] N [sign] / (q * lcm * prod F^e).
func hilbertFormatGroup(g *hilbertGroup, display []hilbertDisplayFactor, x string) (string, error) {
	denParts, kappa, err := hilbertGroupDenominator(g.sum.den, display, x)
	if err != nil {
		return "", err
	}
	num, err := hilbertGroupNumerator(hpScale(g.sum.num, kappa), x)
	if err != nil {
		return "", err
	}
	var dParts []string
	if num.q.Denom().Cmp(big.NewInt(1)) != 0 {
		dParts = append(dParts, num.q.Denom().String())
	}
	if num.lcm != "1" {
		dParts = append(dParts, hilbertPowerString(num.lcm, 1))
	}
	dParts = append(dParts, denParts...)
	text := hilbertNumeratorText(num, g, x)
	switch len(dParts) {
	case 0:
	case 1:
		text += "/" + dParts[0]
	default:
		text += "/(" + strings.Join(dParts, "*") + ")"
	}
	if num.sign < 0 {
		text = "-" + text
	}
	return text, nil
}

// hilbertGroupDenominator writes den as a product of the display factors: den = printed/kappa,
// so N/den = kappa*N/printed. A denominator that is not such a product is printed as it is.
func hilbertGroupDenominator(den hpoly, display []hilbertDisplayFactor, x string) ([]string, hq, error) {
	var parts []string
	rest, kappa := den, hqOne()
	for _, f := range display {
		e := 0
		for f.monic.deg() >= 1 && rest.deg() >= f.monic.deg() {
			q, rem, err := hpDivMod(rest, f.monic)
			if err != nil || len(rem) != 0 {
				break
			}
			rest = q
			e++
		}
		if e == 0 {
			continue
		}
		text, err := hilbertPolyText(f.poly, x)
		if err != nil {
			return nil, hq{}, err
		}
		for range e {
			kappa = kappa.mul(f.poly.lc())
		}
		parts = append(parts, hilbertPowerString(text, e))
	}
	if rest.deg() == 0 {
		// den = rest * prod monic^e and the printed product is kappa * prod monic^e.
		kappa, err := kappa.div(rest[0])
		return parts, kappa, err
	}
	cleared, lcm := hilbertClearDenominators(den)
	terms, err := hilbertTerms(cleared)
	if err != nil {
		return nil, hq{}, err
	}
	sign, c := hilbertContent(terms)
	terms = hilbertScaleTerms(terms, sign, c)
	// den = sign*c*printed/lcm, so kappa = lcm/(sign*c).
	sc := new(big.Rat).Mul(c, big.NewRat(int64(sign), 1))
	return []string{hilbertPowerString(hilbertTermsString(terms, x), 1)}, hqReal(NewRationalFunc(lcm, NewPolyConst(sc))), nil
}

// hilbertNumerator is N = sign * q * [i] * (sum of terms) / lcm: the terms have coprime integer
// coefficients, the first one positive, and lcm is the printed polynomial in the parameters
// that cleared their denominators ("1" for none).
type hilbertNumerator struct {
	sign      int
	q         *big.Rat
	imaginary bool
	terms     []hilbertTerm
	lcm       string
}

func hilbertGroupNumerator(num hpoly, x string) (hilbertNumerator, error) {
	cleared, lcm := hilbertClearDenominators(num)
	terms, err := hilbertTerms(cleared)
	if err != nil {
		return hilbertNumerator{}, err
	}
	sign, cN := hilbertContent(terms)
	terms = hilbertScaleTerms(terms, sign, cN)
	// Only imaginary coefficients: print i*(...).
	imaginary := true
	for _, tm := range terms {
		if tm.re.Sign() != 0 {
			imaginary = false
		}
	}
	if imaginary {
		for k := range terms {
			terms[k].re, terms[k].im = terms[k].im, new(big.Rat)
		}
	}
	lcmTerms, err := hilbertTerms(hpConst(hqReal(NewRationalFunc(lcm, NewPolyConst(big.NewRat(1, 1))))))
	if err != nil {
		return hilbertNumerator{}, err
	}
	lsign, cL := hilbertContent(lcmTerms)
	lcmTerms = hilbertScaleTerms(lcmTerms, lsign, cL)
	return hilbertNumerator{sign: sign * lsign, q: new(big.Rat).Quo(cN, cL), imaginary: imaginary,
		terms: terms, lcm: hilbertTermsString(lcmTerms, x)}, nil
}

// hilbertNumeratorText prints the factors of the numerator in the order [p] [i] [radical] N
// [sign], with N bracketed (and the sign before it) when it prints as a sum.
func hilbertNumeratorText(n hilbertNumerator, g *hilbertGroup, x string) string {
	var parts []string
	if n.q.Num().Cmp(big.NewInt(1)) != 0 {
		parts = append(parts, n.q.Num().String())
	}
	if n.imaginary {
		parts = append(parts, "i")
	}
	if g.kind == hgRadical {
		parts = append(parts, g.key)
	}
	body := hilbertTermsString(n.terms, x)
	switch {
	case hilbertPrintsAsSum(n.terms):
		if g.kind == hgSign {
			parts = append(parts, g.key)
		}
		parts = append(parts, "("+body+")")
	case body == "1":
		if g.kind == hgSign {
			parts = append(parts, g.key)
		}
	default:
		parts = append(parts, body)
		if g.kind == hgSign {
			parts = append(parts, g.key)
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, "*")
}

// hilbertPrintsAsSum reports whether hilbertTermsString prints the terms as a sum: more than one
// term, or one constant term with both a real and an imaginary part (printed 1 - i).
func hilbertPrintsAsSum(terms []hilbertTerm) bool {
	if len(terms) != 1 {
		return len(terms) > 1
	}
	t := terms[0]
	return t.vdeg == 0 && t.key == "" && t.re.Sign() != 0 && t.im.Sign() != 0
}

// hilbertPowerString prints base^e as a factor of a product that may follow a "/": a base with
// a sum or product in it is parenthesized, and a power only when raised again.
func hilbertPowerString(base string, e int) string {
	if e == 1 {
		if strings.ContainsAny(base, " *+-/") {
			return "(" + base + ")"
		}
		return base
	}
	if strings.ContainsAny(base, " *+-/^") {
		base = "(" + base + ")"
	}
	return fmt.Sprintf("%s^%d", base, e)
}
