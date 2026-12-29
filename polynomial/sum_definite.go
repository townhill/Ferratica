package polynomial

import (
	"errors"
	"fmt"
	"slices"
	"strings"
	"time"

	"ferratica/ast"
)

// Definite sums S(n) = sum_{k=lo(n)}^{hi(n)} F(n, k) of a proper hypergeometric term that has no hypergeometric antidifference in k, or one
// whose value at an end vanishes.
//
// Zeilberger's algorithm (hyper_telescope.go) gives sum_j a_j(n)*F(n+j, k) = G(n, k+1) - G(n, k). Added over the range at n, it says
//
//	sum_j a_j(n)*S(n+j) = G(n, hi(n)+1) - G(n, lo(n)) + the terms of F(n+j, k) between the range at n and the one at n+j.
//
// The relation is an identity of meromorphic functions of k for each integer n of the domain, so it is used at k + eps and eps then goes
// to 0. The left side has a limit when no F(n+j, k) has a pole at an integer of the range, which hyperTerm.regular proves. The right side is
// then a limit too, even where the certificate G/F has a pole, and hyperTerm.at computes it at the ends: a factorial of a negative integer
// is a pole or a zero of known order. "Vanishing at the boundary" is never assumed.
//
// The recurrence is solved (recurrence_solve.go) from the first n where neither outer coefficient vanishes, with exact values of the sum,
// and the smaller n are compared one by one with the closed form.

// SumDeclinedError is a definite sum without a closed form for which a recurrence is proved.
type SumDeclinedError struct {
	Cause error
	// Recurrence is an equation for F(n), the sum, such as "(n+2)^2*F(n+2) = (7*n^2+21*n+16)*F(n+1)+8*(n+1)^2*F(n)".
	Recurrence string
	// From is the least n for which the recurrence is proved.
	From int64
	// Variable is the variable of the recurrence.
	Variable string
	// NoClosedForm says that no linear combination of hypergeometric terms equals the sum. It is proved.
	NoClosedForm bool
}

func (e *SumDeclinedError) Error() string { return e.Cause.Error() }
func (e *SumDeclinedError) Unwrap() error { return e.Cause }

const (
	sumDefiniteMaxOrder  = 4
	sumDefiniteTimeLimit = 12 * time.Second
	sumDefiniteChecks    = 12
)

// definiteSum is one hypergeometric summand with its range.
type definiteSum struct {
	names  []string
	f      *hyperTerm
	lo, hi hyperAffine
	least  int64 // the least n with lo <= hi
}

// definite sums p over its range. maxOrder 0 finds only sums whose summand telescopes in k.
func (p *sumProblem) definite(maxOrder int) (*SumReport, error) {
	if p.hiInf || p.hi == nil {
		return nil, errSumNoClosedForm
	}
	limits := sumSortedSymbols(p.k, p.lo, p.hi)
	if len(limits) != 1 {
		return nil, errSumNoClosedForm
	}
	z := newHyperReader(p.k, limits[0])
	terms, err := z.read(p.term)
	if err != nil {
		return nil, err
	}
	lo, err := z.affine(p.lo)
	if err != nil {
		return nil, err
	}
	hi, err := z.affine(p.hi)
	if err != nil {
		return nil, err
	}
	length := hi.plus(lo, -1)
	if length.S[0] <= 0 || len(terms) == 0 {
		return nil, errSumNoClosedForm
	}
	least := ceilDiv(-length.C, length.S[0])
	until := time.Now().Add(sumDefiniteTimeLimit)
	from := least
	var parts, conditions []string
	seen := map[hyperAffine]bool{}
	for _, t := range terms {
		s := &definiteSum{names: z.names, f: t, lo: lo, hi: hi, least: least}
		out, err := s.closedForm(maxOrder, until)
		if err != nil {
			var declined *SumDeclinedError
			if errors.As(err, &declined) {
				if len(terms) > 1 {
					return nil, declined.Cause
				}
				declined.Recurrence = z.restoredText(declined.Recurrence)
			}
			return nil, err
		}
		parts = append(parts, out.text)
		from = max64(from, out.from)
		for _, a := range t.withParameters() {
			if !seen[a] {
				seen[a] = true
				rest := hyperAffine{}.plus(a, -1)
				rest.K = 0
				text := rest.text(z.names)
				if a.K != 1 && a.K != 0 {
					text = "(" + text + ")/" + fmt.Sprint(a.K)
				}
				if a.K == 0 {
					conditions = append(conditions, a.text(z.names)+" != 0")
				} else {
					conditions = append(conditions, text+" is not one of the values of "+p.k)
				}
			}
		}
	}
	result := hyperSignedSum(parts)
	if len(parts) > 1 {
		result = sumTidied(result)
	}
	report := &SumReport{Result: z.restoredText(result)}
	// Smaller n, one by one.
	whole := func(n int64) (*RationalFunc, error) {
		total := rationalZero
		for _, t := range terms {
			s := &definiteSum{names: z.names, f: t, lo: lo, hi: hi}
			v, err := s.value(n)
			if err != nil {
				return nil, err
			}
			total = total.Add(v)
		}
		return total.Simplify(), nil
	}
	checked := 0
	for n := from; n <= from+sumDefiniteChecks; n++ {
		v, err := whole(n)
		if err != nil {
			continue
		}
		equal, known := textEquals(result, z.names, n, v)
		if known && !equal {
			return nil, errors.New("internal check failed: the closed form disagrees with the terms added one by one")
		}
		if known {
			checked++
		}
	}
	if checked < 4 {
		return nil, errors.New("the closed form could not be checked against the terms added one by one")
	}
	for n := from - 1; n >= least; n-- {
		v, err := whole(n)
		if err != nil {
			break
		}
		if equal, known := textEquals(result, z.names, n, v); !equal || !known {
			for ; n >= least; n-- {
				if v, err := whole(n); err == nil {
					report.Exceptions = append(report.Exceptions, fmt.Sprintf("%s = %d: %s", z.names[0], n, z.restoredText(v.String())))
				}
			}
			break
		}
		from = n
	}
	report.Conditions = append(conditions, fmt.Sprintf("%s >= %d", z.names[0], from))
	return report, nil
}

// restoredText puts the constants back that were read as symbols.
func (z *hyperReader) restoredText(text string) string {
	if len(z.opaque) == 0 {
		return text
	}
	left, right, isEquation := strings.Cut(text, "=")
	if isEquation {
		return z.restoredText(strings.TrimSpace(left)) + " = " + z.restoredText(strings.TrimSpace(right))
	}
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	return sumTidyParens(ast.Format(z.restore(e)))
}

// value is S(n) for one integer n, exactly.
func (s *definiteSum) value(n int64) (*RationalFunc, error) {
	put := func(a hyperAffine) int64 { return a.S[0]*n + a.C }
	from, to := put(s.lo), put(s.hi)
	if to-from > sumDirectMaxTerms {
		return nil, errors.New("too many terms")
	}
	f, err := s.f.fixed(n)
	if err != nil {
		return nil, err
	}
	if f == nil {
		return rationalZero, nil
	}
	var forms []*hyperProductForm
	d := &hyperDomain{}
	for k := from; k <= to; k++ {
		t, err := f.at(hyperAffine{C: k}, d, s.names)
		if err != nil {
			return nil, err
		}
		if t == nil {
			continue
		}
		form, err := t.product(s.names)
		if err != nil {
			return nil, err
		}
		forms = append(forms, form)
	}
	switch forms = hyperCombined(forms); {
	case len(forms) == 0:
		return rationalZero, nil
	case len(forms) > 1 || len(forms[0].fact) > 0 || len(forms[0].gamma) > 0 || !forms[0].base.IsOne():
		return nil, errors.New("the value is not a rational function of the parameters")
	}
	return forms[0].coeff, nil
}

// recurrence is the proved recurrence of the sum, for n >= d.from.
func (s *definiteSum) recurrence(maxOrder int, until time.Time) (*linearRecurrence, *hyperDomain, error) {
	found, err := s.f.telescope(0, maxOrder, until)
	if err != nil {
		return nil, nil, err
	}
	if found == nil {
		return nil, nil, errSumNoClosedForm
	}
	d := &hyperDomain{from: s.least}
	r := &linearRecurrence{names: s.names, a: found.a}
	order := len(found.a) - 1
	shifted := make([]*hyperTerm, order+1)
	for j := range shifted {
		if shifted[j], err = s.f.shifted(int64(j)); err != nil {
			return nil, nil, err
		}
		if err := shifted[j].regular(s.lo, s.hi, d, s.names); err != nil {
			return nil, nil, err
		}
	}
	add := func(t *hyperTerm, k hyperAffine, by packedPoly) error {
		at, err := t.at(k, d, s.names)
		if err != nil || at == nil {
			return err
		}
		form, err := at.product(s.names)
		if err != nil {
			return err
		}
		r.b = append(r.b, form.scaled(by.rational(s.names)))
		return nil
	}
	one, minus := packedInt(1), packedInt(-1)
	offset := func(a hyperAffine, by int64) hyperAffine { a.C += by; return a }
	if err := errors.Join(add(found.g, offset(s.hi, 1), one), add(found.g, s.lo, minus)); err != nil {
		return nil, nil, err
	}
	for j, a := range found.a {
		if a.isZero() {
			continue
		}
		up, down := s.hi.S[0]*int64(j), s.lo.S[0]*int64(j)
		if up > hyperMaxShift || up < -hyperMaxShift || down > hyperMaxShift || down < -hyperMaxShift {
			return nil, nil, errors.New("the range moves too far with the variable")
		}
		for i := int64(1); i <= up; i++ {
			err = errors.Join(err, add(shifted[j], offset(s.hi, i), a))
		}
		for i := up; i < 0; i++ {
			err = errors.Join(err, add(shifted[j], offset(s.hi, i+1), a.neg()))
		}
		for i := int64(0); i < down; i++ {
			err = errors.Join(err, add(shifted[j], offset(s.lo, i), a.neg()))
		}
		for i := down; i < 0; i++ {
			err = errors.Join(err, add(shifted[j], offset(s.lo, i), a))
		}
		if err != nil {
			return nil, nil, err
		}
	}
	r.b = hyperCombined(r.b)
	return r, d, nil
}

func (s *definiteSum) closedForm(maxOrder int, until time.Time) (*recurrenceSolution, error) {
	r, d, err := s.recurrence(maxOrder, until)
	if err != nil {
		return nil, err
	}
	declined := &SumDeclinedError{Recurrence: r.text("F"), From: d.from, Variable: s.names[0]}
	moved, err := r.normalize()
	if err != nil {
		return nil, err
	}
	solution, err := r.solve(d.from+moved, s.value)
	switch {
	case err != nil:
		declined.Cause = fmt.Errorf("%w; the sum satisfies a recurrence", err)
		return nil, declined
	case solution.noClosedForm:
		declined.NoClosedForm = true
		declined.Cause = fmt.Errorf("the sum has no closed form: no hypergeometric term satisfies its recurrence")
		return nil, declined
	}
	return solution, nil
}

// text writes the recurrence for a function, the value furthest on alone on the left.
func (r *linearRecurrence) text(function string) string {
	at := func(j int) string {
		return function + "(" + hyperAffine{S: [hyperSymbols]int64{1}, C: int64(j)}.text(r.names) + ")"
	}
	last := r.order()
	sign := rationalOne
	if len(r.a[last]) > 0 && r.a[last][0].c.Sign() < 0 {
		sign = sign.Neg()
	}
	form := newHyperProductForm()
	times := func(c *RationalFunc, text string) string {
		form.coeff = c
		factor := form.text(r.names)
		switch factor {
		case "1":
			return text
		case "-1":
			return "-" + text
		}
		return factor + "*" + text
	}
	left := times(r.a[last].rational(r.names).Mul(sign), at(last))
	var right []string
	for j := last - 1; j >= 0; j-- {
		if !r.a[j].isZero() {
			right = append(right, times(r.a[j].rational(r.names).Mul(sign).Neg(), at(j)))
		}
	}
	for _, b := range r.b {
		right = append(right, b.scaled(sign).text(r.names))
	}
	return left + " = " + hyperSignedSum(slices.Clone(right))
}
