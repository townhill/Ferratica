package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Linear recurrences with polynomial coefficients,
//
//	a[J](n)*y(n+J) + ... + a[0](n)*y(n) = b(n),
//
// for definite sums (sum_definite.go) and the rsolve command (rsolve.go). The methods:
//   - order 1: the product of the ratio -a[0]/a[1], and for b != 0 the sum of b(i)/(a[1](i)*H(i+1)) by the sum command's engine;
//   - constant coefficients: the characteristic polynomial, with undetermined coefficients for a b that is polynomial times c^n
//     (The Concrete Tetrahedron, Theorem 4.1);
//   - otherwise Petkovšek's algorithm Hyper for b = 0 (A=B, Chapter 8), whose solutions are combined to fit the initial values.
//
// Every solution is put into the recurrence symbolically. It is given for n >= from, beyond the integer zeros of a[0] and a[J].

type linearRecurrence struct {
	names []string // the variable, then the parameters
	a     []packedPoly
	b     []*hyperProductForm
}

// recurrenceSolution is y(n) = text for n >= from. constants are the free ones, C1 and so on.
type recurrenceSolution struct {
	text      string
	from      int64
	constants []string
	// noClosedForm is set, without a text, when it is proved that no hypergeometric term solves the recurrence.
	noClosedForm bool
}

var errNoRecurrenceSolution = errors.New("no closed form was found for the solution of the recurrence")

const recurrenceMaxOrder = 12

// normalize removes zero coefficients at both ends, the lower ones by moving n. It returns how far the solution moved.
func (r *linearRecurrence) normalize() (moved int64, err error) {
	for len(r.a) > 0 && r.a[len(r.a)-1].isZero() {
		r.a = r.a[:len(r.a)-1]
	}
	if len(r.a) == 0 {
		return 0, errors.New("the equation does not hold the unknown sequence")
	}
	for r.a[0].isZero() {
		r.a = r.a[1:]
		moved++
	}
	if moved > 0 {
		for j := range r.a {
			r.a[j] = r.a[j].shifted(0, -moved)
		}
		for i := range r.b {
			if r.b[i], err = r.b[i].shifted(-moved, r.names); err != nil {
				return 0, err
			}
		}
	}
	return moved, nil
}

func (r *linearRecurrence) order() int { return len(r.a) - 1 }

func (r *linearRecurrence) constantCoefficients() bool {
	return !slices.ContainsFunc(r.a, func(p packedPoly) bool { return p.degree(0) > 0 })
}

// regularFrom is the least n >= start after the integer zeros of the outer coefficients.
func (r *linearRecurrence) regularFrom(start int64) (int64, error) {
	d := hyperDomain{from: start}
	if err := errors.Join(d.nonzero(r.a[0], r.names), d.nonzero(r.a[len(r.a)-1], r.names)); err != nil {
		return 0, err
	}
	for _, b := range r.b {
		p, _, ok := readHyperPoly(b.coeff.Den, "", r.names)
		if !ok || len(p) != 1 {
			return 0, errors.New("the right side cannot be read")
		}
		if err := d.nonzero(p[0], r.names); err != nil {
			return 0, err
		}
	}
	return d.from, nil
}

// solve finds y with the given values, or the general solution for values == nil.
func (r *linearRecurrence) solve(start int64, values func(int64) (*RationalFunc, error)) (*recurrenceSolution, error) {
	if r.order() > recurrenceMaxOrder {
		return nil, errors.New("the order of the recurrence is too large")
	}
	from, err := r.regularFrom(start)
	if err != nil {
		return nil, err
	}
	switch {
	case r.order() == 0:
		return r.solveOrderZero(from)
	case r.order() == 1 && len(r.b) == 0:
		return r.solveOrderOne(from, values)
	}
	if r.constantCoefficients() {
		out, err := r.solveConstant(from, values)
		if err == nil || r.order() > 1 {
			return out, err
		}
	}
	if r.order() == 1 {
		return r.solveOrderOne(from, values)
	}
	if len(r.b) > 0 {
		return nil, fmt.Errorf("%w: it is inhomogeneous of order %d with coefficients that depend on %s", errNoRecurrenceSolution, r.order(), r.names[0])
	}
	if values != nil {
		// The zero sequence, which no algorithm for hypergeometric terms reports.
		zero := true
		for j := 0; j < r.order() && zero; j++ {
			v, err := values(from + int64(j))
			zero = err == nil && v.IsZero()
		}
		if zero {
			return &recurrenceSolution{text: "0", from: from}, nil
		}
	}
	return r.solveHyper(from, values)
}

func (r *linearRecurrence) solveOrderZero(from int64) (*recurrenceSolution, error) {
	inverse := r.a[0].rational(r.names).Inv()
	var forms []*hyperProductForm
	for _, b := range r.b {
		forms = append(forms, b.scaled(inverse))
	}
	return &recurrenceSolution{text: hyperSumText(forms, r.names), from: from}, nil
}

// residual is sum_j a[j]*f(n+j) for a sum of forms, combined.
func (r *linearRecurrence) residual(forms []*hyperProductForm) ([]*hyperProductForm, error) {
	var all []*hyperProductForm
	for j, a := range r.a {
		for _, f := range forms {
			g, err := f.shifted(int64(j), r.names)
			if err != nil {
				return nil, err
			}
			all = append(all, g.scaled(a.rational(r.names)))
		}
	}
	return hyperCombined(all), nil
}

func (r *linearRecurrence) solveOrderOne(from int64, values func(int64) (*RationalFunc, error)) (*recurrenceSolution, error) {
	ratio := r.a[0].rational(r.names).Div(r.a[1].rational(r.names)).Neg().Simplify()
	h, err := hyperProductFrom(ratio, from, r.names)
	if err != nil {
		return nil, fmt.Errorf("%w: %s", errNoRecurrenceSolution, err)
	}
	if rest, err := r.residual([]*hyperProductForm{h}); err != nil || len(rest) > 0 {
		return nil, errors.Join(errors.New("internal check failed: the product does not solve the recurrence"), err)
	}
	var first *RationalFunc
	if values != nil {
		if first, err = values(from); err != nil {
			return nil, err
		}
	}
	if len(r.b) == 0 {
		if values == nil {
			return &recurrenceSolution{text: constantTimesText("C1", h.withoutConstant(r.names).text(r.names)), from: from, constants: []string{"C1"}}, nil
		}
		return &recurrenceSolution{text: h.scaled(first).text(r.names), from: from}, nil
	}
	// y = H*(y(from) + sum_{i=from}^{n-1} b(i)/(a[1](i)*H(i+1))).
	next, err := h.shifted(1, r.names)
	if err != nil {
		return nil, err
	}
	index := "summationindex"
	inner := append([]string{index}, r.names[1:]...)
	var parts []string
	for _, b := range r.b {
		term := b.times(next.inverse()).scaled(r.a[1].rational(r.names).Inv())
		text := term.renamed(r.names[0], index).text(inner)
		if strings.Contains(text, "gamma(") {
			return nil, errNoRecurrenceSolution
		}
		parts = append(parts, text)
	}
	report, err := sumClosedForm(hyperSignedSum(parts), index, fmt.Sprint(from), r.names[0]+"-1")
	if err != nil {
		return nil, fmt.Errorf("%w: %s", errNoRecurrenceSolution, err)
	}
	if len(report.Conditions) > 0 && (len(report.Conditions) > 1 || !strings.HasSuffix(report.Conditions[0], fmt.Sprintf(" >= %d", from-1))) {
		return nil, fmt.Errorf("%w: it holds only for %s", errNoRecurrenceSolution, strings.Join(report.Conditions, " and "))
	}
	out := &recurrenceSolution{from: from}
	constant := "C1"
	if values != nil {
		constant = first.String()
	} else {
		out.constants = []string{"C1"}
	}
	// Multiply out, when the sum is again one of hypergeometric terms.
	if parsed, err := parseStandaloneExpr(report.Result); err == nil {
		z := newHyperReader(index, r.names[0])
		z.names = slices.Clone(r.names)
		if terms, err := z.read(parsed); err == nil && len(z.opaque) == 0 && len(z.names) == len(r.names) {
			forms := []*hyperProductForm{}
			if values != nil {
				forms = append(forms, h.scaled(first))
			}
			for _, t := range terms {
				f, ferr := t.product(r.names)
				if ferr != nil {
					err = ferr
					break
				}
				forms = append(forms, f.times(h))
			}
			if err == nil {
				forms = hyperCombined(forms)
				// The multiple of H joins the free constant.
				if values == nil {
					forms = slices.DeleteFunc(forms, func(f *hyperProductForm) bool {
						return f.key() == h.key() && f.coeff.Div(h.coeff).Simplify().IsConstant()
					})
				}
				rest, rerr := r.residual(forms)
				if rerr == nil {
					for _, b := range r.b {
						rest = append(rest, b.scaled(rationalOne.Neg()))
					}
					if len(hyperCombined(rest)) > 0 {
						return nil, errors.New("internal check failed: the solution does not satisfy the recurrence")
					}
					out.text = hyperSumText(forms, r.names)
					if values == nil {
						out.text = hyperSignedSum([]string{constantTimesText("C1", h.withoutConstant(r.names).text(r.names)), out.text})
					}
					return out, nil
				}
			}
		}
	}
	sum := hyperSignedSum([]string{constant, report.Result})
	if text := h.text(r.names); text != "1" {
		sum = text + "*(" + sum + ")"
	}
	out.text = sumTidied(sum)
	return out, nil
}

// sumTidied multiplies numbers out of a text without changing its functions.
func sumTidied(text string) string {
	if flat, _, err := ExpandFlatString(text); err == nil && len(flat) <= len(text) {
		return flat
	}
	return text
}

func constantTimesText(c, text string) string {
	switch {
	case text == "1":
		return c
	case strings.HasPrefix(text, "1/"):
		return c + text[1:]
	case strings.HasPrefix(text, "-"):
		return "-" + c + "*" + text[1:]
	}
	return c + "*" + text
}

// withoutConstant drops the numbers and the parameters that multiply the whole form.
func (f *hyperProductForm) withoutConstant(names []string) *hyperProductForm {
	out := newHyperProductForm()
	out.base = f.base
	for a, e := range f.fact {
		if a.S[0] != 0 {
			out.fact[a] = e
		}
	}
	for text, g := range f.gamma {
		if text[0] == '#' {
			out.gamma[text] = g
		}
	}
	number := func(p *PolyMV) *PolyMV {
		if c, ok := polyConstantValue(p); ok && c.Sign() != 0 {
			return polyOne
		}
		if q, _, ok := readHyperPoly(p, "", names); ok && len(q) == 1 {
			content := new(big.Int)
			for _, t := range q[0] {
				content.GCD(nil, nil, content, new(big.Int).Abs(t.c))
			}
			if primitive, ok := q[0].quotient(packedBig(content)); ok {
				return primitive.polyMV(names)
			}
		}
		return p
	}
	out.coeff = NewRationalFunc(number(f.coeff.Num), number(f.coeff.Den)).Simplify()
	return out
}

func (f *hyperProductForm) inverse() *hyperProductForm {
	out := newHyperProductForm()
	out.coeff, out.base = f.coeff.Inv(), f.base.Inv()
	for a, e := range f.fact {
		out.fact[a] = -e
	}
	for text, g := range f.gamma {
		out.gamma[text] = hyperGamma{g.beta, -g.e}
	}
	return out
}

// renamed writes the coefficient in another variable; the other parts take the name when they are printed.
func (f *hyperProductForm) renamed(from, to string) *hyperProductForm {
	rename := func(p *PolyMV) *PolyMV {
		out := make(densePoly)
		for key, c := range polyMVToDense(p) {
			m := map[string]int{}
			for name, e := range decodeMonomial(key) {
				if name == from {
					name = to
				}
				m[name] = e
			}
			out[encodeMonomial(m)] = c
		}
		if len(out) == 0 {
			return NewPolyConst(new(big.Rat))
		}
		return densePolyToPolyMV(out)
	}
	out := *f
	out.coeff = NewRationalFunc(rename(f.coeff.Num), rename(f.coeff.Den))
	return &out
}

// ---- Petkovšek ----

func (r *linearRecurrence) solveHyper(from int64, values func(int64) (*RationalFunc, error)) (*recurrenceSolution, error) {
	if len(r.names) > 1 {
		return nil, fmt.Errorf("%w: algorithm Hyper is implemented over the rational numbers, and the recurrence has parameters", errNoRecurrenceSolution)
	}
	rec := &PRecursiveOperator{IndexVariable: r.names[0], Source: "A=B Algorithm Hyper"}
	for _, a := range r.a {
		p, err := polyMVToPolyOverFieldByVar(a.polyMV(r.names), r.names[0])
		if err != nil {
			return nil, err
		}
		rec.Coefficients = append(rec.Coefficients, normalizePolyOverFieldInput(p))
	}
	solutions, stats, err := algorithmHyperSolve(rec, true)
	if err != nil {
		return nil, err
	}
	if len(solutions) == 0 {
		if stats.ExtensionGap || stats.BoundIndeterminate {
			return nil, fmt.Errorf("%w: algorithm Hyper finds no hypergeometric solution over the rational numbers, which leaves algebraic extensions open", errNoRecurrenceSolution)
		}
		return &recurrenceSolution{noClosedForm: true}, nil
	}
	d := hyperDomain{from: from}
	for _, s := range solutions {
		for _, side := range []*PolyMV{s.Ratio.Num, s.Ratio.Den} {
			p, _, ok := readHyperPoly(side, "", r.names)
			if !ok || len(p) != 1 {
				return nil, errNoRecurrenceSolution
			}
			if err := d.nonzero(p[0], r.names); err != nil {
				return nil, err
			}
		}
	}
	var forms []*hyperProductForm
	for _, s := range solutions {
		f, err := hyperProductFrom(s.Ratio, d.from, r.names)
		if err != nil {
			return nil, fmt.Errorf("%w: %s", errNoRecurrenceSolution, err)
		}
		if rest, err := r.residual([]*hyperProductForm{f}); err != nil || len(rest) > 0 {
			return nil, errors.New("internal check failed: a solution does not satisfy the recurrence")
		}
		forms = append(forms, f)
	}
	if values == nil {
		if len(forms) != r.order() {
			return nil, fmt.Errorf("%w: only %d of %d independent solutions are hypergeometric", errNoRecurrenceSolution, len(forms), r.order())
		}
		// Terms that are not similar are independent. Similar ones need their determinant.
		out := &recurrenceSolution{from: d.from}
		if independent, err := r.independent(forms, d.from); err != nil || !independent {
			return nil, errNoRecurrenceSolution
		}
		var parts []string
		for i, f := range forms {
			c := fmt.Sprintf("C%d", i+1)
			out.constants = append(out.constants, c)
			parts = append(parts, constantTimesText(c, f.withoutConstant(r.names).text(r.names)))
		}
		out.text = hyperSignedSum(parts)
		return out, nil
	}
	// The first J values from d.from on fix a solution, as a[J] has no zero there.
	var rows [][]*RationalFunc
	for j := 0; j < r.order(); j++ {
		var row []*RationalFunc
		for _, f := range forms {
			v, err := f.value(d.from+int64(j), r.names)
			if err != nil {
				return nil, err
			}
			row = append(row, v)
		}
		v, err := values(d.from + int64(j))
		if err != nil {
			return nil, err
		}
		rows = append(rows, append(row, v))
	}
	c, ok := solveRationalSystem(rows, len(forms))
	if !ok {
		return nil, fmt.Errorf("%w: the hypergeometric solutions do not fit the initial values", errNoRecurrenceSolution)
	}
	for i := range forms {
		forms[i] = forms[i].scaled(c[i])
	}
	return &recurrenceSolution{text: hyperSumText(hyperCombined(forms), r.names), from: d.from}, nil
}

func (r *linearRecurrence) independent(forms []*hyperProductForm, from int64) (bool, error) {
	var rows [][]*RationalFunc
	for j := range forms {
		var row []*RationalFunc
		for _, f := range forms {
			v, err := f.value(from+int64(j), r.names)
			if err != nil {
				return false, err
			}
			row = append(row, v)
		}
		rows = append(rows, append(row, rationalOne))
	}
	_, ok := solveRationalSystem(rows, len(forms))
	return ok, nil
}

// solveRationalSystem solves the augmented rows for n unknowns. ok is false when there is not exactly one solution.
func solveRationalSystem(rows [][]*RationalFunc, n int) ([]*RationalFunc, bool) {
	rank := 0
	for column := 0; column < n; column++ {
		at := -1
		for i := rank; i < len(rows); i++ {
			if !rows[i][column].IsZero() {
				at = i
				break
			}
		}
		if at < 0 {
			return nil, false
		}
		rows[rank], rows[at] = rows[at], rows[rank]
		inverse := rows[rank][column].Inv()
		for j := column; j <= n; j++ {
			rows[rank][j] = rows[rank][j].Mul(inverse).Simplify()
		}
		for i := range rows {
			if i == rank || rows[i][column].IsZero() {
				continue
			}
			by := rows[i][column]
			for j := column; j <= n; j++ {
				rows[i][j] = rows[i][j].Sub(by.Mul(rows[rank][j])).Simplify()
			}
		}
		rank++
	}
	out := make([]*RationalFunc, n)
	for i := range out {
		out[i] = rows[i][n]
	}
	for _, row := range rows[rank:] {
		if !row[n].IsZero() {
			return nil, false
		}
	}
	return out, true
}

// ---- constant coefficients ----

// characteristicFactor is a monic irreducible factor of the characteristic polynomial, lowest coefficient first.
type characteristicFactor struct {
	c    []*RationalFunc
	mult int
	sums map[int64]*RationalFunc // the power sums of the roots
}

func (f *characteristicFactor) degree() int { return len(f.c) - 1 }

// powerSum is the sum of r^s over the roots r: Newton's identities, and the recurrence of the powers in both directions.
func (f *characteristicFactor) powerSum(s int64) *RationalFunc {
	if v := f.sums[s]; v != nil {
		return v
	}
	d := int64(f.degree())
	sum := rationalZero
	switch {
	case s == 0:
		sum = NewRationalFuncFromInt(int(d))
	case s > 0:
		for i := int64(1); i <= min64(d, s); i++ {
			if i == s {
				sum = sum.Sub(f.c[d-i].Mul(NewRationalFuncFromInt(int(s))))
			} else {
				sum = sum.Sub(f.c[d-i].Mul(f.powerSum(s - i)))
			}
		}
	default: // c[0]*T(s) = -(c[1]*T(s+1) + ... + T(s+d))
		for i := int64(1); i <= d; i++ {
			sum = sum.Sub(f.c[i].Mul(f.powerSum(s + i)))
		}
		sum = sum.Div(f.c[0])
	}
	sum = sum.Simplify()
	f.sums[s] = sum
	return sum
}

func min64(a, b int64) int64 {
	if a < b {
		return a
	}
	return b
}

func (r *linearRecurrence) characteristicFactors() ([]*characteristicFactor, error) {
	const unknown = "characteristicroot"
	p := NewPolyConst(new(big.Rat))
	for j, a := range r.a {
		term := a.polyMV(r.names)
		if j > 0 {
			term = term.Mul(NewPolyMVTerm(unknown, j))
		}
		p = p.Add(term)
	}
	g := newSpGens()
	sp, err := spFromPolyMV(p, g)
	if err != nil {
		return nil, err
	}
	_, factors, err := spFactorize(sp, g)
	if err != nil {
		return nil, err
	}
	var out []*characteristicFactor
	for _, factor := range factors {
		q, den, ok := readHyperPoly(spToPolyMV(factor.poly, g), unknown, r.names)
		if !ok || den.Cmp(big.NewInt(1)) != 0 {
			return nil, errors.New("the characteristic polynomial cannot be read")
		}
		if q.degree() == 0 {
			continue
		}
		f := &characteristicFactor{mult: factor.mult, sums: map[int64]*RationalFunc{}}
		lead := q[q.degree()].rational(r.names)
		for _, c := range q {
			f.c = append(f.c, c.rational(r.names).Div(lead).Simplify())
		}
		out = append(out, f)
	}
	slices.SortStableFunc(out, func(a, b *characteristicFactor) int { return a.degree() - b.degree() })
	return out, nil
}

// polynomialInVariable lists the coefficients of the powers of n, when the form is polynomial * base^n.
func (r *linearRecurrence) polynomialInVariable(f *hyperProductForm) ([]*RationalFunc, bool) {
	if len(f.fact) > 0 || len(f.gamma) > 0 {
		return nil, false
	}
	num, a, ok := readHyperPoly(f.coeff.Num, r.names[0], r.names)
	den, b, okDen := readHyperPoly(f.coeff.Den, r.names[0], r.names)
	if !ok || !okDen || len(den) != 1 {
		return nil, false
	}
	by := den[0].rational(r.names).Inv().Mul(NewRationalConst(new(big.Rat).SetFrac(b, a)))
	out := make([]*RationalFunc, len(num))
	for i, c := range num {
		out[i] = c.rational(r.names).Mul(by).Simplify()
	}
	return out, true
}

// particular is a solution for one term p(n)*beta^n of the right side, of the form n^m*q(n)*beta^n with m the multiplicity of beta as
// a characteristic root. The operator lowers the degree of a polynomial factor by exactly m, so q is found from its leading coefficient
// down.
func (r *linearRecurrence) particular(p []*RationalFunc, beta *RationalFunc, m int) (*hyperProductForm, error) {
	n := NewRationalFunc(NewPolyVar(r.names[0]), polyOne)
	// image is the coefficient list of sum_j a[j]*beta^j*(n+j)^e.
	image := func(e int) []*RationalFunc {
		out := make([]*RationalFunc, e+1)
		for i := range out {
			out[i] = rationalZero
			for j, a := range r.a {
				power := new(big.Int).Exp(big.NewInt(int64(j)), big.NewInt(int64(e-i)), nil)
				power.Mul(power, new(big.Int).Binomial(int64(e), int64(i)))
				out[i] = out[i].Add(a.rational(r.names).Mul(rationalFuncPow(beta, j)).Mul(NewRationalConst(new(big.Rat).SetInt(power))))
			}
			out[i] = out[i].Simplify()
		}
		return out
	}
	rest := slices.Clone(p)
	q := rationalZero
	for i := len(rest) - 1; i >= 0; i-- {
		if rest[i].IsZero() {
			continue
		}
		column := image(i + m)
		if column[i].IsZero() {
			return nil, errors.New("internal error: a characteristic root has another multiplicity")
		}
		c := rest[i].Div(column[i]).Simplify()
		for l := 0; l <= i; l++ {
			rest[l] = rest[l].Sub(c.Mul(column[l])).Simplify()
		}
		q = q.Add(c.Mul(rationalFuncPow(n, i+m)))
	}
	out := newHyperProductForm()
	out.coeff, out.base = q.Simplify(), beta
	return out, nil
}

func (r *linearRecurrence) solveConstant(from int64, values func(int64) (*RationalFunc, error)) (*recurrenceSolution, error) {
	factors, err := r.characteristicFactors()
	if err != nil {
		return nil, err
	}
	var special []*hyperProductForm
	for _, b := range r.b {
		p, ok := r.polynomialInVariable(b)
		if !ok {
			return nil, fmt.Errorf("%w: the right side is not a polynomial times a power", errNoRecurrenceSolution)
		}
		m := 0
		for _, f := range factors {
			if f.degree() == 1 && f.c[0].Add(b.base).Simplify().IsZero() {
				m = f.mult
			}
		}
		s, err := r.particular(p, b.base, m)
		if err != nil {
			return nil, err
		}
		special = append(special, s)
	}
	special = hyperCombined(special)
	rest, err := r.residual(special)
	if err != nil {
		return nil, err
	}
	for _, b := range r.b {
		rest = append(rest, b.scaled(rationalOne.Neg()))
	}
	if len(hyperCombined(rest)) > 0 {
		return nil, errors.New("internal check failed: the particular solution does not satisfy the recurrence")
	}
	out := &recurrenceSolution{from: from}
	if values == nil {
		parts, err := r.generalSolution(factors, out)
		if err != nil {
			return nil, err
		}
		out.text = hyperSignedSum(append(parts, hyperSumText(special, r.names)))
		return out, nil
	}
	// y - special = sum over the factors f, the powers i < mult and e < deg f of c*n^i*sum_{f(r)=0} r^(n+e).
	type unknown struct {
		f    *characteristicFactor
		i, e int
	}
	var unknowns []unknown
	for _, f := range factors {
		for i := 0; i < f.mult; i++ {
			for e := 0; e < f.degree(); e++ {
				unknowns = append(unknowns, unknown{f, i, e})
			}
		}
	}
	var rows [][]*RationalFunc
	for j := 0; j < r.order(); j++ {
		at := from + int64(j)
		v, err := values(at)
		if err != nil {
			return nil, err
		}
		for _, s := range special {
			sv, err := s.value(at, r.names)
			if err != nil {
				return nil, err
			}
			v = v.Sub(sv)
		}
		var row []*RationalFunc
		for _, u := range unknowns {
			power := NewRationalConst(dfRatPowInt(big.NewRat(at, 1), int64(u.i)))
			row = append(row, u.f.powerSum(at+int64(u.e)).Mul(power).Simplify())
		}
		rows = append(rows, append(row, v.Simplify()))
	}
	c, ok := solveRationalSystem(rows, len(unknowns))
	if !ok {
		return nil, errors.New("internal error: the initial values do not determine the solution")
	}
	n := NewRationalFunc(NewPolyVar(r.names[0]), polyOne)
	linear := special
	var parts []string
	next := 0
	for _, f := range factors {
		d := f.degree()
		// coefficient[e] is the polynomial in n that multiplies r^(n+e).
		coefficient := make([]*RationalFunc, d)
		for e := range coefficient {
			coefficient[e] = rationalZero
		}
		for i := 0; i < f.mult; i++ {
			for e := 0; e < d; e++ {
				coefficient[e] = coefficient[e].Add(c[next].Mul(rationalFuncPow(n, i))).Simplify()
				next++
			}
		}
		if d == 1 {
			form := newHyperProductForm()
			form.coeff, form.base = coefficient[0], f.c[0].Neg().Simplify()
			linear = append(linear, form)
			continue
		}
		if !slices.ContainsFunc(coefficient, func(c *RationalFunc) bool { return !c.IsZero() }) {
			continue
		}
		texts, err := f.terms(coefficient, r.names)
		if err != nil {
			return nil, err
		}
		parts = append(parts, texts...)
	}
	if linear = hyperCombined(linear); len(linear) > 0 || len(parts) == 0 {
		parts = append(parts, hyperSumText(linear, r.names))
	}
	out.text = hyperSignedSum(parts)
	return out, nil
}

// quadratic writes the roots of a factor of degree 2 as u + v*sqrt(D) and u - v*sqrt(D), with v > 0 a number and D without square factors
// when it is a number.
func (f *characteristicFactor) quadratic() (u, v, radicand *RationalFunc) {
	half := NewRationalConst(big.NewRat(1, 2))
	u = f.c[1].Mul(half).Neg().Simplify()
	d := u.Mul(u).Sub(f.c[0]).Simplify() // the roots are u ± sqrt(d)
	v = rationalOne
	if q, ok := rationalFuncAsRat(d); ok {
		// sqrt(a/b) = sqrt(a*b)/b, and a*b = s^2*t with t square-free.
		ab := new(big.Int).Mul(q.Num(), q.Denom())
		s := big.NewInt(1)
		for p := int64(2); p < 2000; p++ {
			square := big.NewInt(p * p)
			if square.CmpAbs(ab) > 0 {
				break
			}
			for new(big.Int).Rem(ab, square).Sign() == 0 {
				ab.Quo(ab, square)
				s.Mul(s, big.NewInt(p))
			}
		}
		return u, NewRationalConst(new(big.Rat).SetFrac(s, q.Denom())), NewRationalConst(new(big.Rat).SetInt(ab))
	}
	if whole := d.Mul(NewRationalFuncFromInt(4)).Simplify(); !rationalHasIntegerCoefficients(d) && rationalHasIntegerCoefficients(whole) {
		return u, half, whole
	}
	return u, v, d
}

func rationalHasIntegerCoefficients(r *RationalFunc) bool {
	c, ok := polyConstantValue(r.Den)
	if !ok {
		return false
	}
	for _, q := range polyMVToDense(r.Num) {
		if !new(big.Rat).Quo(q, c).IsInt() {
			return false
		}
	}
	return true
}

func rootOfText(d *RationalFunc) string {
	if d.Neg().Simplify().IsOne() {
		return "i"
	}
	if q, ok := rationalFuncAsRat(d); ok && q.Sign() < 0 {
		return "i*sqrt(" + new(big.Rat).Neg(q).RatString() + ")"
	}
	return "sqrt(" + strings.ReplaceAll(d.String(), " ", "") + ")"
}

// surdText writes u + v*w for the text w of a square root: (1+sqrt(5))/2.
func surdText(u, v *RationalFunc, w string) string {
	den := big.NewInt(1)
	a, okA := rationalFuncAsRat(u)
	b, okB := rationalFuncAsRat(v)
	if okA && okB {
		den = lcmBig(a.Denom(), b.Denom())
		by := NewRationalConst(new(big.Rat).SetInt(den))
		u, v = u.Mul(by).Simplify(), v.Mul(by).Simplify()
	}
	compact := func(r *RationalFunc) string { return strings.ReplaceAll(r.String(), " ", "") }
	second := compact(v)
	negative := false
	if q, ok := rationalFuncAsRat(v); ok && q.Sign() < 0 {
		negative = true
		second = new(big.Rat).Neg(q).RatString()
	} else if !ok {
		second = "(" + second + ")"
	}
	if second == "1" {
		second = w
	} else {
		second += "*" + w
	}
	text := second
	switch {
	case v.IsZero():
		text = compact(u)
	case u.IsZero() && negative:
		text = "-" + second
	case u.IsZero():
	case negative:
		text = compact(u) + "-" + second
	default:
		text = compact(u) + "+" + second
	}
	if den.Cmp(big.NewInt(1)) != 0 {
		if strings.ContainsAny(text, "+-") {
			text = "(" + text + ")"
		}
		text += "/" + den.String()
	}
	return text
}

func groupedText(text string) string {
	if strings.ContainsAny(text[1:], "+-*/ ") || text[0] == '-' {
		return "(" + text + ")"
	}
	return text
}

// rootTexts lists the roots of a factor of degree 2 or more.
func (f *characteristicFactor) rootTexts() ([]string, error) {
	if f.degree() == 2 {
		u, v, d := f.quadratic()
		return []string{surdText(u, v, rootOfText(d)), surdText(u, v.Neg(), rootOfText(d))}, nil
	}
	p := make([]*big.Rat, len(f.c))
	for i, c := range f.c {
		q, ok := rationalFuncAsRat(c)
		if !ok {
			return nil, fmt.Errorf("%w: the characteristic polynomial has a factor of degree %d with parameters", errNoRecurrenceSolution, f.degree())
		}
		p[i] = q
	}
	if f.degree() > recurrenceMaxOrder {
		return nil, errNoRecurrenceSolution
	}
	var out []string
	for k := 0; k < f.degree(); k++ {
		out = append(out, rootNumberText(p, k))
	}
	return out, nil
}

// terms writes the sum over the roots r of sum_e coefficient[e]*r^(n+e).
func (f *characteristicFactor) terms(coefficient []*RationalFunc, names []string) ([]string, error) {
	roots, err := f.rootTexts()
	if err != nil {
		return nil, err
	}
	n := names[0]
	compact := func(r *RationalFunc) string { return strings.ReplaceAll(r.String(), " ", "") }
	if f.degree() == 2 {
		// coefficient[0] + coefficient[1]*(u ± v*sqrt(D)) = A ± B*sqrt(D)
		u, v, d := f.quadratic()
		a := coefficient[0].Add(coefficient[1].Mul(u)).Simplify()
		b := coefficient[1].Mul(v).Simplify()
		w := rootOfText(d)
		first, second := groupedText(roots[0])+"^"+n, groupedText(roots[1])+"^"+n
		switch {
		case b.IsZero():
			return []string{constantTimesText(groupedText(compact(a)), "("+first+"+"+second+")")}, nil
		case a.IsZero():
			difference := "(" + first + "-" + second + ")"
			over := b.Mul(d).Simplify() // B*sqrt(D) = B*D/sqrt(D)
			if q, ok := rationalFuncAsRat(over); ok && !strings.HasPrefix(w, "i") {
				text := difference + "/" + w
				if by := q.Num().String(); by != "1" {
					if by == "-1" {
						text = "-" + text
					} else {
						text = by + "*" + text
					}
				}
				if !q.IsInt() {
					text = difference + "/(" + q.Denom().String() + "*" + w + ")"
					if q.Num().Cmp(big.NewInt(1)) != 0 {
						text = constantTimesText(q.Num().String(), text)
					}
				}
				return []string{text}, nil
			}
			return []string{groupedText(surdText(rationalZero, b, w)) + "*" + difference}, nil
		}
		return []string{
			groupedText(surdText(a, b, w)) + "*" + first,
			groupedText(surdText(a, b.Neg().Simplify(), w)) + "*" + second,
		}, nil
	}
	var out []string
	for _, root := range roots {
		var c []string
		for e, q := range coefficient {
			if q.IsZero() {
				continue
			}
			text := compact(q)
			if e > 0 {
				power := root
				if e > 1 {
					power += "^" + fmt.Sprint(e)
				}
				if text == "1" {
					text = power
				} else {
					text = groupedText(text) + "*" + power
				}
			}
			c = append(c, text)
		}
		text := strings.Join(c, "+")
		if len(c) == 1 && !strings.ContainsAny(text, "+-") && text != "1" {
			out = append(out, text+"*"+root+"^"+n)
		} else if text == "1" {
			out = append(out, root+"^"+n)
		} else {
			out = append(out, "("+text+")*"+root+"^"+n)
		}
	}
	return out, nil
}

// generalSolution writes the homogeneous solution with free constants.
func (r *linearRecurrence) generalSolution(factors []*characteristicFactor, out *recurrenceSolution) ([]string, error) {
	n := r.names[0]
	var parts []string
	for _, f := range factors {
		var powers []string
		if f.degree() == 1 {
			form := newHyperProductForm()
			form.base = f.c[0].Neg().Simplify()
			powers = []string{form.text(r.names)}
		} else {
			roots, err := f.rootTexts()
			if err != nil {
				return nil, err
			}
			for _, root := range roots {
				powers = append(powers, groupedText(root)+"^"+n)
			}
		}
		for _, power := range powers {
			var c []string
			for i := 0; i < f.mult; i++ {
				name := fmt.Sprintf("C%d", len(out.constants)+1)
				out.constants = append(out.constants, name)
				switch i {
				case 0:
					c = append(c, name)
				case 1:
					c = append(c, name+"*"+n)
				default:
					c = append(c, name+"*"+n+"^"+fmt.Sprint(i))
				}
			}
			text := strings.Join(c, "+")
			switch {
			case power == "1":
			case len(c) == 1:
				text = constantTimesText(text, power)
			default:
				text = power + "*(" + text + ")"
			}
			parts = append(parts, text)
		}
	}
	return parts, nil
}

// ---- checks at integers ----

var recurrenceSamples = [][]*big.Rat{
	{big.NewRat(5, 2), big.NewRat(4, 3), big.NewRat(7, 5)},
	{big.NewRat(3, 1), big.NewRat(5, 1), big.NewRat(4, 1)},
	{big.NewRat(-3, 2), big.NewRat(2, 7), big.NewRat(-5, 4)},
}

// textEquals compares a text at the integer n with a rational function of the parameters, at sample values of these: exactly when both are
// rational numbers, and otherwise to 20 digits. known is false when the text could not be evaluated anywhere.
func textEquals(text string, names []string, n int64, want *RationalFunc) (equal, known bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false, true
	}
	for _, sample := range recurrenceSamples {
		env := map[string]*big.Rat{names[0]: big.NewRat(n, 1)}
		for i, name := range names[1:] {
			env[name] = sample[i%len(sample)]
		}
		wantAST, err := parseStandaloneExpr(want.String())
		if err != nil {
			return false, false
		}
		w, err := sumEvalExact(wantAST, env)
		if err != nil {
			continue
		}
		if v, err := sumEvalExact(parsed, env); err == nil {
			if v.Cmp(w) != 0 {
				return false, true
			}
			known = true
			if len(names) == 1 {
				return true, true
			}
			continue
		}
		at := parsed
		for name, v := range env {
			at = substituteSymbolAST(at, name, ast.NewNumberLiteral(v))
		}
		re, im, ok := constantDigits(at)
		if !ok {
			// A value that is exactly 0 has no certain digits. 1 more has.
			if re, im, ok = constantDigits(&ast.BinaryExpr{Op: ast.BinaryAdd, Left: at, Right: ast.NewNumberLiteral(big.NewRat(1, 1))}); ok {
				re.Sub(re, big.NewRat(1, 1))
			}
		}
		if ok {
			v := re.Sub(re, w)
			v.Abs(v).Add(v, im.Abs(im))
			size := new(big.Rat).Abs(w)
			if size.Cmp(big.NewRat(1, 1)) < 0 {
				size.SetInt64(1)
			}
			if v.Quo(v, size).Cmp(big.NewRat(1, 1e18)) > 0 {
				return false, true
			}
			known = true
			if len(names) == 1 {
				return true, true
			}
		}
	}
	return known, known
}

// constantDigits is the value of a constant, to about 30 digits.
func constantDigits(e ast.Expr) (re, im *big.Rat, ok bool) {
	ev, err := NewDigitsEvaluator(ast.Format(e), "x")
	if err != nil {
		return nil, nil, false
	}
	v := ev.Eval(nil, 30)
	if v.Kind != ValueFound {
		return nil, nil, false
	}
	re, im = new(big.Rat), new(big.Rat)
	for i, part := range []string{v.Re, v.Im} {
		if part == "" {
			continue
		}
		if _, ok := [2]*big.Rat{re, im}[i].SetString(part); !ok {
			return nil, nil, false
		}
	}
	return re, im, true
}
