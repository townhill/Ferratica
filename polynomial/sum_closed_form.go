package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
)

// This file is the engine of the sum command: the closed form of sum_{k=lo}^{hi} t(k), with hi
// possibly oo.
//
// A rational summand with a finite upper limit takes the path the command has always taken
// (GosperSummationString), so its output is unchanged. Every other summand is read as a sum of
// hypergeometric terms (sum_hyper_term.go), and each class r(k)*H(k) of similar terms is summed
// by Gosper's algorithm (Modern Computer Algebra, Algorithm 23.25, gosper.go), run on the term
// ratio of the class. That gives a rational tau with tau(k+1)*sigma(k) - tau(k) = 1, hence the
// antidifference rho(k)*H(k) with rho = tau*r, and
//
//	sum_{k=lo}^{hi} r(k)*H(k) = rho(hi+1)*H(hi+1) - rho(lo)*H(lo).
//
// The telescoping step at an integer k needs rho(k), rho(k+1) and r(k) finite and the kernel's
// shift relation H(k+1) = ratio(k)*H(k) (sumKernel.checkDomain). So an integer pole of rho at or
// after lo limits the upper limit or declines the sum, and a factor free of k in the denominator
// of rho that the summand does not have becomes a condition on the parameters ("r != 1").
//
// An infinite sum is the limit of its partial sums, class by class (sum_convergence.go). Nothing
// is returned before it is checked against the terms added one by one (sum_verify.go).

// The values of SumReport.Convergence.
const (
	SumConvergent  = "convergent"
	SumDivergent   = "divergent"
	SumOscillating = "oscillating"
)

// SumReport is the outcome of SumClosedFormString.
type SumReport struct {
	// Result is the closed form or the value. For an infinite sum that diverges it is "oo" or
	// "-oo" when the partial sums tend to that, and "undefined" when they have no limit at all.
	Result string
	// Conditions lists what the parameters must satisfy for Result to hold, such as "r != 1" or
	// "abs(r) < 1". It is empty when Result holds as it stands.
	Conditions []string
	// Convergence is set for an infinite upper limit only: SumConvergent, SumDivergent (to oo or
	// -oo) or SumOscillating.
	Convergence string
	// Exceptions lists the values of the sum at integers that the conditions leave out, "n = 0: 1".
	Exceptions []string
}

// sumDirectMaxTerms bounds the number of terms added one by one for numeric limits when there
// is no closed form to evaluate.
const sumDirectMaxTerms = 5000

// errSumNoClosedForm is the decline of a sum Gosper's algorithm proves to have no hypergeometric
// antidifference. The text is the one the command has always printed.
var errSumNoClosedForm = fmt.Errorf("no closed form found by Gosper's algorithm")

type sumGroup struct {
	r      *RationalFunc
	kernel *sumKernel
	rho    *RationalFunc // nil when Gosper's algorithm finds no antidifference
}

type sumProblem struct {
	k                string
	term, lo, hi     ast.Expr
	termText         string
	loText, hiText   string
	hiInf            bool
	loInt, hiInt     *int64
	z                *sumNormalizer
	norm             ast.Expr
	groups           []*sumGroup
	nonzero          []sumFactor     // factors of the parameters that must not vanish
	absBelowOne      []*RationalFunc // bases whose absolute value must be below 1
	onEdge           []*RationalFunc // bases for which the absolute value 1 is allowed too
	upperBound       *int64          // the upper limit must stay below this
	upperBoundReason string
}

func sumIsInfinity(text string) (sign int) {
	s := strings.ToLower(strings.ReplaceAll(strings.TrimSpace(text), " ", ""))
	neg := strings.HasPrefix(s, "-")
	s = strings.TrimLeft(s, "+-")
	switch s {
	case "oo", "inf", "infinity", "∞":
		if neg {
			return -1
		}
		return 1
	}
	return 0
}

func sumIntegerLiteral(e ast.Expr) *int64 {
	v, ok := evalNumericRationalConstant(e)
	if !ok || !v.IsInt() || !v.Num().IsInt64() {
		return nil
	}
	out := v.Num().Int64()
	return &out
}

// SumClosedFormString returns the closed form of the sum of term for k from lo to hi, both
// inclusive; hi may be oo. An error means the sum is declined, never that it has no value.
//
// A summand by cases is added by sumByCases, and so is one with a step function that has no closed form.
func SumClosedFormString(term, k, lo, hi string) (*SumReport, error) {
	k = strings.TrimSpace(k)
	if e, ok := readCases(term); ok {
		return sumByCases(e, k, lo, hi)
	}
	report, err := sumClosedForm(term, k, lo, hi)
	if err != nil {
		if e, ok := stepSummand(term); ok {
			if byCases, casesErr := sumByCases(e, k, lo, hi); casesErr == nil {
				return byCases, nil
			}
		}
		if sumIsInfinity(lo) == 0 && sumIsInfinity(hi) == 0 {
			return sumListed(term, k, lo, hi, err)
		}
	}
	return report, err
}

func sumClosedForm(term, k, lo, hi string) (*SumReport, error) {
	p := &sumProblem{k: k, termText: term, loText: strings.TrimSpace(lo), hiText: strings.TrimSpace(hi)}
	if sumIsInfinity(lo) != 0 {
		return nil, fmt.Errorf("an infinite lower limit is not supported")
	}
	switch sumIsInfinity(hi) {
	case -1:
		return nil, fmt.Errorf("an upper limit of -oo is not supported")
	case 1:
		p.hiInf = true
	}
	var err error
	if p.term, err = parseStandaloneExpr(term); err != nil {
		return nil, err
	}
	if p.lo, err = parseStandaloneExpr(lo); err != nil {
		return nil, err
	}
	if containsVariable(p.lo, k) {
		return nil, fmt.Errorf("the lower limit depends on the summation index %s", k)
	}
	p.loInt = sumIntegerLiteral(p.lo)
	if !p.hiInf {
		if p.hi, err = parseStandaloneExpr(hi); err != nil {
			return nil, err
		}
		if containsVariable(p.hi, k) {
			return nil, fmt.Errorf("the upper limit depends on the summation index %s", k)
		}
		p.hiInt = sumIntegerLiteral(p.hi)
	}

	if !p.hiInf {
		if rf, builder, err := parseStandaloneRational(term, k); err == nil && (builder == nil || builder.Field == nil || len(builder.Field.Extensions) == 0) {
			return p.rationalFinite(rf)
		}
	}
	report, err := p.hypergeometric()
	if err != nil {
		q := &sumProblem{k: k, term: p.term, lo: p.lo, hi: p.hi, loInt: p.loInt, hiInt: p.hiInt, hiInf: p.hiInf, loText: p.loText, hiText: p.hiText}
		if p.hiInt == nil {
			if waves, wavesErr := q.trigonometric(); wavesErr == nil {
				return waves, nil
			}
			if harmonic, harmonicErr := q.harmonicNumbers(); harmonicErr == nil {
				return harmonic, nil
			}
		}
	}
	if p.hiInf || p.hiInt != nil || !p.limitInTerm() {
		return report, err
	}
	var singular *sumSingularError
	if err != nil && !errors.As(err, &singular) {
		definite, definiteErr := (&sumProblem{k: k, term: p.term, lo: p.lo, hi: p.hi}).definite(sumDefiniteMaxOrder)
		var declined *SumDeclinedError
		if definiteErr == nil || errors.As(definiteErr, &declined) {
			return definite, definiteErr
		}
		return report, err
	}
	if err == nil && (strings.Contains(report.Result, "binomial(") || strings.Contains(report.Result, "factorial(")) {
		// The value at an end can vanish for every integer: binomial(n, n+1).
		definite, definiteErr := (&sumProblem{k: k, term: p.term, lo: p.lo, hi: p.hi}).definite(0)
		if definiteErr == nil && len(definite.Result) < len(report.Result) {
			return definite, nil
		}
	}
	return report, err
}

// limitInTerm reports whether the summand holds a symbol of the limits. If not, the recurrence of the sum is S(n+1) = S(n) + f(n+1), which says
// no more than Gosper's algorithm does.
func (p *sumProblem) limitInTerm() bool {
	return slices.ContainsFunc(sumSortedSymbols(p.k, p.lo, p.hi), func(name string) bool { return containsSymbolName(p.term, name) })
}

// rationalFinite is the sum of a rational summand with a finite upper limit: the path and the
// output the command had before hypergeometric summands. What is new is that a summand or an
// antidifference with a pole inside the range no longer yields a value.
func (p *sumProblem) rationalFinite(rf *RationalFunc) (*SumReport, error) {
	anti, ok, err := GosperSummationString(p.termText, p.k)
	if err != nil {
		return nil, err
	}
	if !ok {
		value, err := p.directNumeric(p.term)
		if err == nil {
			return &SumReport{Result: value}, nil
		}
		if report, digammaErr := p.finiteDigamma(rf); digammaErr == nil {
			return report, nil
		} else if errors.As(digammaErr, new(*sumSingularError)) {
			return nil, digammaErr
		}
		return nil, sumSingularOr(err, errSumNoClosedForm)
	}
	if p.loInt != nil && (p.hiInt == nil || *p.hiInt >= *p.loInt) {
		f, found, err := GosperSummationForRationalTerm(rf, p.k)
		if err == nil && found {
			if err := p.limitByPoles(f); err != nil {
				value, derr := p.directNumeric(p.term)
				if derr == nil {
					return &SumReport{Result: value}, nil
				}
				return nil, sumSingularOr(derr, err)
			}
		}
	}
	// S with S(k+1) - S(k) = term, so the sum is S(hi + 1) - S(lo).
	upper, err := SubsExprString(anti, map[string]string{p.k: "(" + p.hiText + ") + 1"})
	if err != nil {
		return nil, err
	}
	lower, err := SubsExprString(anti, map[string]string{p.k: p.loText})
	if err != nil {
		return nil, err
	}
	return &SumReport{Result: sumExpandedOr("(" + upper + ") - (" + lower + ")"), Conditions: p.finalConditions(p.hi)}, nil
}

func sumExpandedOr(s string) string {
	if text, _, err := ExpandFlatString(s); err == nil {
		return text
	}
	return s
}

// directNumeric adds the terms one by one when both limits are integers and the summand has no
// parameter. It is the value of the sum whenever it succeeds.
func (p *sumProblem) directNumeric(term ast.Expr) (string, error) {
	if p.loInt == nil || p.hiInt == nil || *p.hiInt < *p.loInt || *p.hiInt-*p.loInt >= sumDirectMaxTerms {
		return "", fmt.Errorf("not a short numeric range")
	}
	if p.z != nil && len(p.z.opaqueText) > 0 {
		return "", fmt.Errorf("the summand has a constant with no exact value")
	}
	total, err := sumDirect(term, p.k, *p.loInt, *p.hiInt, nil)
	if err != nil {
		return "", err
	}
	return total.RatString(), nil
}

// sumSingularOr returns direct when it reports a term without a value, which names the point,
// and otherwise the fallback.
func sumSingularOr(direct, fallback error) error {
	var singular *sumSingularError
	if errors.As(direct, &singular) {
		return direct
	}
	return fallback
}

// finalConditions lists the conditions the result holds under: the factors that must not
// vanish, the bases that must be below 1 in absolute value, and the bound on the upper limit.
// With c = N/D below 1 in absolute value, N - D and N + D cannot vanish, so those are dropped.
func (p *sumProblem) finalConditions(hi ast.Expr) []string {
	var out []string
	seen := map[string]bool{}
	add := func(text string) {
		if text = sumTidyParens(sumRestoreCondition(p.z, text)); !seen[text] {
			seen[text] = true
			out = append(out, text)
		}
	}
	for _, f := range p.nonzero {
		implied := false
		for _, c := range p.absBelowOne {
			c = c.Simplify()
			for _, edge := range []*PolyMV{c.Num.Sub(c.Den), c.Num.Add(c.Den)} {
				if edge.IsZero() {
					continue
				}
				if _, ok := rationalFuncAsRat(f.rf.Div(NewRationalFunc(edge, polyOne)).Simplify()); ok {
					implied = true
				}
			}
		}
		if !implied {
			add(sumNonzeroText(f))
		}
	}
	for _, c := range p.absBelowOne {
		relation := " < 1"
		for _, e := range p.onEdge {
			if e.Sub(c).Simplify().IsZero() && len(p.groups) == 1 {
				relation = " <= 1"
			}
		}
		add("abs(" + sumConditionText(c) + ")" + relation)
	}
	if p.upperBound != nil && hi != nil {
		add(fmt.Sprintf("%s < %d", sumConditionOperand(hi), *p.upperBound))
	}
	return out
}

// sumTidyParens removes a pair of parentheses that directly encloses another pair, as ast.Format
// writes around a sum in an exponent: r^((n+1)) becomes r^(n+1).
func sumTidyParens(s string) string {
	for {
		match := make(map[int]int)
		var stack []int
		for i, r := range s {
			switch r {
			case '(':
				stack = append(stack, i)
			case ')':
				if len(stack) > 0 {
					match[stack[len(stack)-1]] = i
					stack = stack[:len(stack)-1]
				}
			}
		}
		drop := map[int]bool{}
		for open, closing := range match {
			if inner, ok := match[open+1]; ok && inner == closing-1 && !drop[open+1] {
				// f((x)) keeps one pair; so does a lone ((x)).
				drop[open], drop[closing] = true, true
				break
			}
		}
		if len(drop) == 0 {
			return s
		}
		var sb strings.Builder
		for i, r := range s {
			if !drop[i] {
				sb.WriteRune(r)
			}
		}
		s = sb.String()
	}
}

// sumDenominatorInK splits the denominator of rf, as a polynomial in k, into its content (the
// greatest common divisor of its coefficients, free of k) and its primitive part. numeric
// reports that the primitive part has rational number coefficients.
func sumDenominatorInK(rf *RationalFunc, k string) (content *PolyMV, primitive *PolyOverField, numeric bool, err error) {
	rf = rf.Simplify()
	den, err := polyMVToPolyOverFieldByVar(rf.Den, k)
	if err != nil {
		return nil, nil, false, err
	}
	den = normalizePolyOverFieldInput(den)
	deg := den.Degree()
	if deg <= 0 {
		return rf.Den, NewPolyOverFieldConst(rationalOne), true, nil
	}
	var g *PolyMV
	coeffs := make([]*RationalFunc, deg+1)
	for i := 0; i <= deg; i++ {
		c := getCoefficientForNonlinear(den, i).Simplify()
		coeffs[i] = c
		if c.IsZero() {
			continue
		}
		if !c.Den.IsConstant() {
			return nil, nil, false, fmt.Errorf("unexpected denominator coefficient %s", c.String())
		}
		if g == nil {
			g = c.Num
		} else {
			g = PolyMVGCD(g, c.Num)
		}
	}
	gRF := NewRationalFunc(g, polyOne)
	primitive = NewPolyOverFieldZero()
	numeric = true
	for i, c := range coeffs {
		if c.IsZero() {
			continue
		}
		q := c.Div(gRF).Simplify()
		if _, ok := rationalFuncAsRat(q); !ok {
			numeric = false
		}
		if i == 0 {
			primitive = primitive.Add(NewPolyOverFieldConst(q))
		} else {
			primitive = primitive.Add(NewPolyOverFieldMonomial(k, q, i))
		}
	}
	return g, normalizePolyOverFieldInput(primitive), numeric, nil
}

// sumIntegerRootsFrom returns the integer roots >= lo of a polynomial in k with rational
// number coefficients, in increasing order.
func sumIntegerRootsFrom(q *PolyOverField, lo int64) ([]int64, error) {
	if q == nil || q.Degree() <= 0 {
		return nil, nil
	}
	if lo < -1<<30 || lo > 1<<30 {
		return nil, fmt.Errorf("the lower limit is too large")
	}
	shifted, err := gosperShiftPolyByInt(q, int(lo)-1)
	if err != nil {
		return nil, err
	}
	roots, err := azPositiveIntegerRoots(shifted)
	if err != nil {
		return nil, err
	}
	out := make([]int64, 0, len(roots))
	for _, r := range roots {
		out = append(out, int64(r)+lo-1)
	}
	sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
	return out, nil
}

// limitByPoles applies the pole rule to an antidifference coefficient rho, for an integer lower
// limit. Let m be the least integer pole of rho that is >= lo. The closed form is then valid
// exactly for an upper limit hi with hi + 1 < m: rho(hi+1) is finite, and a pole of the summand
// at q >= lo forces a pole of rho at q or q + 1, so q >= m - 1 > hi. With no such pole the
// summand has no pole from lo on either. It records the bound for a symbolic upper limit and
// returns an error when a numeric or infinite one violates it.
func (p *sumProblem) limitByPoles(rho *RationalFunc) error {
	_, primitive, numeric, err := sumDenominatorInK(rho, p.k)
	if err != nil {
		return err
	}
	if !numeric {
		// A pole whose position depends on a parameter cannot be placed.
		return nil
	}
	roots, err := sumIntegerRootsFrom(primitive, *p.loInt)
	if err != nil {
		return err
	}
	if len(roots) == 0 {
		return nil
	}
	m := roots[0]
	reason := fmt.Sprintf("the closed form is singular at %s = %d", p.k, m)
	if m == *p.loInt {
		return fmt.Errorf("%s, the lower limit", reason)
	}
	switch {
	case p.hiInf:
		return fmt.Errorf("%s, inside the range of summation", reason)
	case p.hiInt != nil:
		if *p.hiInt+1 >= m {
			return fmt.Errorf("%s, inside the range of summation", reason)
		}
	default:
		bound := m - 1
		if p.upperBound == nil || bound < *p.upperBound {
			p.upperBound, p.upperBoundReason = &bound, reason
		}
	}
	return nil
}

// hypergeometric sums a summand that is not rational, or any summand to infinity.
func (p *sumProblem) hypergeometric() (*SumReport, error) {
	exprs := []ast.Expr{p.term, p.lo}
	if p.hi != nil {
		exprs = append(exprs, p.hi)
	}
	p.z = newSumNormalizer(p.k, exprs...)
	var err error
	if p.norm, err = p.z.normalize(p.term); err != nil {
		return nil, err
	}
	terms, err := sumDecompose(p.norm, p.k)
	if err != nil {
		return nil, err
	}
	for _, t := range sumCollect(terms) {
		p.groups = append(p.groups, &sumGroup{r: t.coeff, kernel: t.kernel})
	}
	if len(p.groups) == 0 {
		rep := &SumReport{Result: "0"}
		if p.hiInf {
			rep.Convergence = SumConvergent
		}
		return rep, nil
	}
	if p.loInt == nil {
		if _, ok := sumPlainRational(p.lo, p.k); !ok {
			return nil, fmt.Errorf("the lower limit must be an integer or a rational expression in symbols")
		}
		if _, isNumber := evalNumericRationalConstant(p.lo); isNumber {
			return nil, fmt.Errorf("the lower limit must be an integer")
		}
	}
	for _, g := range p.groups {
		if g.kernel.hasAtoms() {
			if p.loInt == nil {
				return nil, fmt.Errorf("a factorial or binomial summand needs an integer lower limit")
			}
			if err := g.kernel.checkDomain(*p.loInt); err != nil {
				return nil, err
			}
		}
	}

	allSummed := true
	for _, g := range p.groups {
		if err := p.gosper(g); err != nil {
			return nil, err
		}
		if g.rho == nil {
			allSummed = false
		}
	}
	if p.hiInf {
		return p.infinite(allSummed)
	}
	if !allSummed {
		value, err := p.directNumeric(p.norm)
		if err == nil {
			return &SumReport{Result: value}, nil
		}
		return nil, sumSingularOr(err, errSumNoClosedForm)
	}
	if p.hiInt != nil && p.loInt != nil && *p.hiInt < *p.loInt-1 {
		return nil, fmt.Errorf("an upper limit below the lower limit minus one is supported for rational summands only")
	}
	if err := p.admit(); err != nil {
		value, derr := p.directNumeric(p.norm)
		if derr == nil {
			return &SumReport{Result: value}, nil
		}
		return nil, sumSingularOr(derr, err)
	}
	// The closed form with a symbol for the upper limit is checked first, then the one printed.
	if p.hiInt != nil {
		upper := ast.NewVariable(p.z.freshSymbol("sumupper"))
		general, err := p.partialSum(upper, nil)
		if err != nil {
			return nil, err
		}
		if err := p.verifyFinite(general, upper); err != nil {
			return nil, err
		}
	}
	result, err := p.partialSum(p.hi, p.hiInt)
	if err != nil {
		return nil, err
	}
	if err := p.verifyFinite(result, p.hi); err != nil {
		return nil, err
	}
	p.dropConditionsOfFiniteSum(result)
	return &SumReport{Result: p.printed(result), Conditions: p.finalConditions(p.hi)}, nil
}

// dropConditionsOfFiniteSum removes the conditions a sum between two integers does not need.
// Such a sum is a rational function of the parameters, and so is a result without kernels; the
// two agree wherever the conditions hold, so they are the same rational function. A factor that
// does not divide the result's denominator is then no restriction.
func (p *sumProblem) dropConditionsOfFiniteSum(result string) {
	if p.loInt == nil || p.hiInt == nil || len(p.nonzero) == 0 {
		return
	}
	parsed, err := parseStandaloneExpr(result)
	if err != nil {
		return
	}
	rf, ok := sumPlainRational(parsed, p.k)
	if !ok {
		return
	}
	den := rf.Simplify().Den
	kept := p.nonzero[:0]
	for _, f := range p.nonzero {
		if NewRationalFunc(den, f.rf.Simplify().Num).Simplify().Den.IsConstant() {
			kept = append(kept, f)
		}
	}
	p.nonzero = kept
}

// printed puts the constants back into a result.
func (p *sumProblem) printed(result string) string {
	if len(p.z.opaqueText) == 0 {
		return result
	}
	return sumTidyParens(p.z.restore(result))
}

func sumConditionOperand(e ast.Expr) string {
	if _, ok := e.(*ast.Symbol); ok {
		return ast.Format(e)
	}
	return "(" + ast.Format(e) + ")"
}

// sumRestoreCondition puts the constants back into a condition "left op right".
func sumRestoreCondition(z *sumNormalizer, cond string) string {
	if z == nil || len(z.opaqueText) == 0 {
		return cond
	}
	for _, op := range []string{" != ", " < "} {
		if i := strings.Index(cond, op); i >= 0 {
			return z.restore(cond[:i]) + op + z.restore(cond[i+len(op):])
		}
	}
	return cond
}

// gosper finds the antidifference coefficient rho of a class, with
// rho(k+1)*ratio(k) - rho(k) = r(k) for the kernel's ratio, and leaves it nil when Gosper's
// algorithm proves there is none.
func (p *sumProblem) gosper(g *sumGroup) error {
	k := p.k
	kRF := NewRationalFunc(NewPolyVar(k), polyOne)
	shift := kRF.Add(rationalOne)
	hRatio := g.kernel.ratio(k)
	rShift := substituteVarInRationalFunc(g.r, k, shift).Simplify()
	sigma := hRatio.Mul(rShift).Div(g.r).Simplify()
	if sigma.IsZero() {
		return fmt.Errorf("the term ratio of the summand is zero")
	}
	var tau *RationalFunc
	if !rationalFuncDependsOnVar(sigma, k) {
		// A constant ratio q: tau = 1/(q - 1), or tau = k for q = 1.
		if q := sigma.Sub(rationalOne).Simplify(); q.IsZero() {
			tau = kRF
		} else {
			tau = q.Inv()
		}
	} else {
		a := RationalFuncToPolyOverField(NewRationalFunc(sigma.Num, polyOne), k)
		b := RationalFuncToPolyOverField(NewRationalFunc(sigma.Den, polyOne), k)
		res, err := GosperSummationFromRatio(a, b)
		if err != nil {
			return err
		}
		if !res.HasSolution {
			return nil
		}
		u, err := polyOverFieldToRationalFuncMultivariate(res.U)
		if err != nil {
			return err
		}
		v, err := polyOverFieldToRationalFuncMultivariate(res.V)
		if err != nil {
			return err
		}
		tau = u.Div(v).Simplify()
	}
	rho := tau.Mul(g.r).Simplify()
	// The defining identity, checked exactly in Q(parameters)(k).
	rhoShift := substituteVarInRationalFunc(rho, k, shift).Simplify()
	if !rhoShift.Mul(hRatio).Sub(rho).Sub(g.r).Simplify().IsZero() {
		return fmt.Errorf("internal check failed: the antidifference found by Gosper's algorithm does not satisfy its equation")
	}
	g.rho = rho
	return nil
}

// admit checks that the telescoping steps are valid on the range, and collects the conditions
// on the parameters. Every class has its rho.
func (p *sumProblem) admit() error {
	for _, g := range p.groups {
		content, _, numeric, err := sumDenominatorInK(g.rho, p.k)
		if err != nil {
			return err
		}
		if !numeric {
			return fmt.Errorf("the closed form has a pole in %s whose position depends on a parameter", p.k)
		}
		if p.loInt == nil {
			if _, primitive, _, _ := sumDenominatorInK(g.rho, p.k); primitive.Degree() > 0 {
				return fmt.Errorf("a closed form with poles in %s needs an integer lower limit", p.k)
			}
			if _, primitive, numericR, err := sumDenominatorInK(g.r, p.k); err != nil || !numericR || primitive.Degree() > 0 {
				return fmt.Errorf("a summand with poles in %s needs an integer lower limit", p.k)
			}
		} else if err := p.limitByPoles(g.rho); err != nil {
			return err
		}
		own, _, _, err := sumDenominatorInK(g.r, p.k)
		if err != nil {
			return err
		}
		if err := p.nonzeroConditions(content, own); err != nil {
			return err
		}
	}
	return nil
}

type sumFactor struct {
	text string
	rf   *RationalFunc
}

// sumFactorsOf lists the irreducible factors of a polynomial in the parameters, when the
// polynomial has one symbol; otherwise the polynomial itself is the only entry.
func sumFactorsOf(poly *PolyMV) []sumFactor {
	if poly == nil || poly.IsConstant() {
		return nil
	}
	whole := []sumFactor{{text: poly.String(), rf: NewRationalFunc(poly, polyOne)}}
	parsed, err := parseStandaloneExpr(poly.String())
	if err != nil {
		return whole
	}
	syms := map[string]bool{}
	sumCollectSymbols(parsed, syms)
	if len(syms) != 1 {
		return whole
	}
	var sym string
	for s := range syms {
		sym = s
	}
	factored, err := FactorString(poly.String(), sym)
	if err != nil {
		return whole
	}
	tree, err := parseStandaloneExpr(factored)
	if err != nil {
		return whole
	}
	var out []sumFactor
	var walk func(e ast.Expr) bool
	walk = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			return true
		case *ast.UnaryExpr:
			return walk(n.Expr)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return walk(n.Left) && walk(n.Right)
			case ast.BinaryDiv:
				if _, ok := evalNumericRationalConstant(n.Right); ok {
					return walk(n.Left)
				}
			case ast.BinaryPow:
				if _, ok := evalNumericRationalConstant(n.Right); ok {
					return walk(n.Left)
				}
			}
		}
		rf, ok := sumPlainRational(e, sym)
		if !ok {
			return false
		}
		if _, isNumber := rationalFuncAsRat(rf); !isNumber {
			out = append(out, sumFactor{text: ast.Format(e), rf: rf})
		}
		return true
	}
	if !walk(tree) || len(out) == 0 {
		return whole
	}
	return out
}

// sumNonzeroText writes "factor is not zero" as a condition: "s != c" for a factor a*s + b in one
// symbol, "factor != 0" otherwise.
func sumNonzeroText(f sumFactor) string {
	parsed, err := parseStandaloneExpr(f.rf.String())
	if err != nil {
		return f.text + " != 0"
	}
	syms := map[string]bool{}
	sumCollectSymbols(parsed, syms)
	if len(syms) == 1 {
		var sym string
		for s := range syms {
			sym = s
		}
		if slope, rest, err := sumAffine(parsed, sym); err == nil && slope.Sign() != 0 {
			if b, ok := algorithmHyperConstantRat(rest); ok {
				root := new(big.Rat).Quo(new(big.Rat).Neg(b), slope)
				return sym + " != " + root.RatString()
			}
		}
	}
	return ast.Format(parsed) + " != 0"
}

// nonzeroConditions records that the factors of content must not vanish, except those the
// summand's own denominator has (where the summand is itself undefined). A factor in constants
// alone is decided numerically.
func (p *sumProblem) nonzeroConditions(content, own *PolyMV) error {
	ownTexts := map[string]bool{}
	for _, f := range sumFactorsOf(own) {
		ownTexts[f.rf.CanonicalKey()] = true
	}
	for _, f := range p.nonzero {
		ownTexts[f.rf.CanonicalKey()] = true
	}
	for _, f := range sumFactorsOf(content) {
		if ownTexts[f.rf.CanonicalKey()] {
			continue
		}
		if p.onlyConstants(f.rf) {
			v, ok := p.numeric(f.rf)
			if !ok || !sumClearlyNonzero(v) {
				return fmt.Errorf("cannot decide whether %s is zero", p.z.restore(f.text))
			}
			continue
		}
		ownTexts[f.rf.CanonicalKey()] = true
		p.nonzero = append(p.nonzero, f)
	}
	return nil
}

// symbolsOf returns the symbols of rf.
func sumSymbolsOf(rf *RationalFunc) map[string]bool {
	syms := map[string]bool{}
	if rf == nil {
		return syms
	}
	if parsed, err := parseStandaloneExpr(rf.String()); err == nil {
		sumCollectSymbols(parsed, syms)
	}
	return syms
}

// hasParameters reports whether rf mentions a symbol of the input (a real parameter).
func (p *sumProblem) hasParameters(rf *RationalFunc) bool {
	for s := range sumSymbolsOf(rf) {
		if _, opaque := p.z.opaqueText[s]; !opaque && s != p.k {
			return true
		}
	}
	return false
}

// onlyConstants reports whether rf mentions fresh symbols for constants and nothing else.
func (p *sumProblem) onlyConstants(rf *RationalFunc) bool {
	syms := sumSymbolsOf(rf)
	delete(syms, p.k)
	return len(syms) > 0 && !p.hasParameters(rf)
}

// numeric is the value of an rf without parameters: exact for a rational number, and to 40
// decimal places when it holds constants.
func (p *sumProblem) numeric(rf *RationalFunc) (*big.Float, bool) {
	if v, ok := rationalFuncAsRat(rf.Simplify()); ok {
		return new(big.Float).SetPrec(256).SetRat(v), true
	}
	if p.hasParameters(rf) {
		return nil, false
	}
	text, ok, err := TryEvaluateNumericString(p.z.restore(rf.String()), 40)
	if err != nil || !ok {
		return nil, false
	}
	v, _, err := big.ParseFloat(strings.TrimSpace(text), 10, 256, big.ToNearestEven)
	if err != nil {
		return nil, false
	}
	return v, true
}

// sumClearlyNonzero is the margin of a numeric decision: 40 places are computed, 25 are asked.
func sumClearlyNonzero(v *big.Float) bool {
	return new(big.Float).Abs(v).Cmp(big.NewFloat(1e-25)) > 0
}

// kernelAt is the value of a kernel at the integer K, as a rational function of the parameters.
func sumKernelAt(h *sumKernel, k string, K int64) (*RationalFunc, error) {
	if K > 5000 || K < -5000 {
		return nil, fmt.Errorf("the limit %d is too large to evaluate the closed form at", K)
	}
	out := rationalFuncPow(h.base, int(K))
	for a, m := range h.facts {
		arg := int64(a) * K
		if arg < 0 || arg > sumEvalMaxIndex {
			return nil, fmt.Errorf("factorial(%d) is not defined", arg)
		}
		f := NewRationalConst(new(big.Rat).SetInt(factorialBigInt(int(arg))))
		out = out.Mul(rationalFuncPow(f, m))
	}
	for _, b := range h.binoms {
		j := int64(b.gamma)*K + int64(b.delta)
		if j < 0 || j > sumEvalMaxIndex {
			return nil, fmt.Errorf("binomial with the lower index %d is not defined", j)
		}
		top := b.beta.Add(NewRationalConst(big.NewRat(int64(b.alpha)*K, 1)))
		c := rationalOne
		for i := int64(0); i < j; i++ {
			c = c.Mul(top.Sub(NewRationalConst(big.NewRat(i, 1)))).Mul(NewRationalConst(big.NewRat(1, i+1)))
		}
		c = c.Simplify()
		if b.mult < 0 && c.IsZero() {
			return nil, fmt.Errorf("division by a binomial coefficient that is zero")
		}
		out = out.Mul(rationalFuncPow(c, b.mult))
	}
	return out.Simplify(), nil
}

// sumPiece is coeff * kernel, with the kernel written at some value of k.
type sumPiece struct {
	coeff  *RationalFunc
	kernel ast.Expr
}

// boundary returns rho(at)*H(at) for every class: a rational function when at is an integer,
// and coefficient times printed kernel otherwise.
func (p *sumProblem) boundary(at ast.Expr, atInt *int64, shift int64) (constant *RationalFunc, pieces []sumPiece, err error) {
	constant = rationalZero
	var atRF *RationalFunc
	if atInt == nil {
		rf, ok := sumPlainRational(at, p.k)
		if !ok {
			return nil, nil, fmt.Errorf("the limit %s must be an integer, a symbol or a rational expression in symbols", ast.Format(at))
		}
		atRF = rf.Add(NewRationalConst(big.NewRat(shift, 1)))
	}
	for _, g := range p.groups {
		if atInt != nil {
			K := *atInt + shift
			rhoK := substituteVarInRationalFunc(g.rho, p.k, NewRationalConst(big.NewRat(K, 1))).Simplify()
			hK, err := sumKernelAt(g.kernel, p.k, K)
			if err != nil {
				return nil, nil, err
			}
			constant = constant.Add(rhoK.Mul(hK))
			continue
		}
		rhoK := substituteVarInRationalFunc(g.rho, p.k, atRF).Simplify()
		if g.kernel.isUnit() {
			constant = constant.Add(rhoK)
			continue
		}
		var point ast.Expr = at
		if shift != 0 {
			point = ast.NewAdd(at, sumIntLiteral(shift))
		}
		kernel := mapExprAST(g.kernel.display(p.k), func(e ast.Expr) ast.Expr {
			if s, ok := e.(*ast.Symbol); ok && s.Name == p.k {
				return point
			}
			return e
		})
		pieces = append(pieces, sumPiece{coeff: rhoK, kernel: kernel})
	}
	return constant.Simplify(), pieces, nil
}

// partialSum writes sum_{k=lo}^{hi} = S(hi+1) - S(lo) for S = sum of rho*H over the classes.
func (p *sumProblem) partialSum(hi ast.Expr, hiInt *int64) (string, error) {
	upConst, upPieces, err := p.boundary(hi, hiInt, 1)
	if err != nil {
		return "", err
	}
	loConst, loPieces, err := p.boundary(p.lo, p.loInt, 0)
	if err != nil {
		return "", err
	}
	for i := range loPieces {
		loPieces[i].coeff = loPieces[i].coeff.Neg()
	}
	return sumFormat(upConst.Sub(loConst).Simplify(), append(upPieces, loPieces...)), nil
}

// sumFormat prints pieces + constant. When every coefficient and the constant have the same
// denominator, free of the upper limit's kernels, it is written once: (a*r^(n+1) - a)/(r - 1).
func sumFormat(constant *RationalFunc, pieces []sumPiece) string {
	constant = constant.Simplify()
	common := constant.Den
	if constant.IsZero() && len(pieces) > 0 {
		common = pieces[0].coeff.Simplify().Den
	}
	if len(pieces) > 0 && !common.IsConstant() {
		den := NewRationalFunc(common, polyOne)
		shared := true
		scaled := make([]sumPiece, len(pieces))
		for i, piece := range pieces {
			c := piece.coeff.Mul(den).Simplify()
			if !c.Den.IsConstant() || !piece.coeff.Simplify().Den.Sub(common).IsZero() {
				shared = false
				break
			}
			scaled[i] = sumPiece{coeff: c, kernel: piece.kernel}
		}
		if shared {
			inner := sumFormat(constant.Mul(den).Simplify(), scaled)
			denText := common.String()
			if sumTextIsSum(denText) || strings.ContainsAny(denText, "*/") {
				denText = "(" + denText + ")"
			}
			return "(" + inner + ")/" + denText
		}
	}
	var sb strings.Builder
	add := func(text string, negative bool) {
		switch {
		case sb.Len() == 0 && negative:
			sb.WriteString("-")
		case sb.Len() > 0 && negative:
			sb.WriteString(" - ")
		case sb.Len() > 0:
			sb.WriteString(" + ")
		}
		sb.WriteString(text)
	}
	for _, piece := range pieces {
		coeff := piece.coeff.Simplify()
		if coeff.IsZero() {
			continue
		}
		negative := false
		if sumLeadingSignNegative(coeff) {
			coeff, negative = coeff.Neg(), true
		}
		kernel := sumTidyParens(ast.Format(piece.kernel))
		if sumNeedsParens(piece.kernel) {
			kernel = "(" + kernel + ")"
		}
		text := kernel
		if !coeff.IsOne() {
			text = sumFactorText(coeff) + "*" + kernel
		}
		add(text, negative)
	}
	constant = constant.Simplify()
	if sb.Len() == 0 && constant.Den.IsConstant() {
		// A polynomial alone is printed as the rational path prints one.
		return sumExpandedOr(sumRFText(constant))
	}
	if !constant.IsZero() || sb.Len() == 0 {
		negative := false
		if sb.Len() > 0 && sumLeadingSignNegative(constant) {
			constant, negative = constant.Neg(), true
		}
		text := sumRFText(constant)
		if negative && sumTextIsSum(text) {
			text = "(" + text + ")"
		}
		add(text, negative)
	}
	return sb.String()
}

func sumNeedsParens(e ast.Expr) bool {
	b, ok := e.(*ast.BinaryExpr)
	return ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub)
}

// sumLeadingSignNegative reports whether rf prints with a leading minus sign.
func sumLeadingSignNegative(rf *RationalFunc) bool {
	return strings.HasPrefix(strings.TrimSpace(sumRFText(rf)), "-")
}

// sumRFText prints a rational function as "num/den".
func sumRFText(rf *RationalFunc) string {
	rf = rf.Simplify()
	if rf.Den.IsOne() {
		return rf.Num.String()
	}
	num, den := rf.Num.String(), rf.Den.String()
	if sumTextIsSum(num) {
		num = "(" + num + ")"
	}
	if sumTextIsSum(den) || strings.ContainsAny(den, "*/") {
		den = "(" + den + ")"
	}
	return num + "/" + den
}

// sumFactorText prints a rational function as a factor of a product.
func sumFactorText(rf *RationalFunc) string {
	rf = rf.Simplify()
	text := sumRFText(rf)
	if rf.Den.IsOne() && !sumTextIsSum(text) {
		return text
	}
	return "(" + text + ")"
}

// sumTextIsSum reports whether a printed polynomial has more than one term.
func sumTextIsSum(text string) bool {
	return strings.Contains(strings.TrimLeft(strings.TrimSpace(text), "-"), " + ") ||
		strings.Contains(strings.TrimLeft(strings.TrimSpace(text), "-"), " - ")
}
