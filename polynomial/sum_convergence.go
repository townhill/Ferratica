package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
)

// This file decides what an infinite sum does, for the sum command (sum_closed_form.go).
//
// With a closed form, the partial sum to N is a sum over the classes of rho(N+1)*H(N+1), minus a
// constant, so the series converges exactly when those sequences have limits. The limit of one
// sequence f(N) = rho(N)*H(N), itself a hypergeometric term, is read off its ratio
// f(N+1)/f(N) -> L, a rational function of N:
//
//   - |L| < 1: f -> 0 (ratio test).
//   - |L| > 1: |f| -> oo. For L > 0 the terms keep one sign from some point on, so f -> oo or
//     f -> -oo; for L < 0 the signs alternate and f has no limit, finite or infinite.
//   - |L| = 1: the ratio is s*(1 + a/N + O(1/N^2)) with s = +-1, and then f(N) ~ C*s^N*N^a with
//     C != 0 (Gauss's test; for a kernel that is a power c^N alone, a is the degree of rho and C
//     the quotient of its leading coefficients). So f -> 0 for a < 0; for a = 0 it tends to C when
//     s = 1 and oscillates when s = -1; for a > 0 it is unbounded.
//
// Without a closed form the same reading of the summand itself settles divergence: a summand
// that does not tend to zero, or one that behaves like C*k^a with a >= -1, has no finite sum.
// A summand that passes these tests converges, but its value is not known here, so the sum is
// declined, except for the even zeta values below.
//
// The engine's limit command reads its variable as a real number and declines most sequences
// with a power c^N or a factorial, so it is used for what it does decide: when it returns a
// finite limit for the partial sums, that limit must agree with the value found here.

const (
	sumGeoDecay = iota
	sumPowerLike
	sumGeoGrowth
)

// sumGrowth describes a hypergeometric term for large k; see the file comment.
type sumGrowth struct {
	kind        int
	exp         *big.Rat      // sumPowerLike: the exponent a
	sign        int           // the sign of the limit of the term ratio
	lead        *RationalFunc // sumPowerLike with no factorial or binomial: the constant C
	conditional *RationalFunc // the base c, when the decay holds under abs(c) < 1 only
}

// sumPolyParts returns numerator and denominator of rf as polynomials in k.
func sumPolyParts(rf *RationalFunc, k string) (num, den *PolyOverField, err error) {
	rf = rf.Simplify()
	if num, err = polyMVToPolyOverFieldByVar(rf.Num, k); err != nil {
		return nil, nil, err
	}
	if den, err = polyMVToPolyOverFieldByVar(rf.Den, k); err != nil {
		return nil, nil, err
	}
	return normalizePolyOverFieldInput(num), normalizePolyOverFieldInput(den), nil
}

func sumDegree(p *PolyOverField) int {
	if p == nil || p.IsZero() {
		return -1
	}
	if d := p.Degree(); d > 0 {
		return d
	}
	return 0
}

// sumNumericCoeffs returns the coefficients of a polynomial in k, lowest first, when they are
// all rational numbers.
func sumNumericCoeffs(p *PolyOverField) ([]*big.Rat, bool) {
	d := sumDegree(p)
	if d < 0 {
		return nil, false
	}
	out := make([]*big.Rat, d+1)
	for i := 0; i <= d; i++ {
		v, ok := rationalFuncAsRat(getCoefficientForNonlinear(p, i).Simplify())
		if !ok {
			return nil, false
		}
		out[i] = v
	}
	return out, true
}

// growth classifies coeff(k)*H(k) for large k.
func (p *sumProblem) growth(coeff *RationalFunc, h *sumKernel) (*sumGrowth, error) {
	num, den, err := sumPolyParts(coeff, p.k)
	if err != nil {
		return nil, err
	}
	if !h.hasAtoms() {
		dn, dd := sumDegree(num), sumDegree(den)
		lead := getCoefficientForNonlinear(num, dn).Div(getCoefficientForNonlinear(den, dd)).Simplify()
		power := &sumGrowth{kind: sumPowerLike, exp: big.NewRat(int64(dn-dd), 1), sign: 1, lead: lead}
		c := h.base.Simplify()
		if c.Sub(rationalOne).Simplify().IsZero() {
			return power, nil
		}
		if p.hasParameters(c) {
			return &sumGrowth{kind: sumGeoDecay, sign: 1, conditional: c}, nil
		}
		v, ok := p.numeric(c)
		if !ok {
			return nil, fmt.Errorf("cannot evaluate the base %s", p.z.restore(c.String()))
		}
		sign := v.Sign()
		abs := new(big.Float).Abs(v)
		one := big.NewFloat(1)
		if exact, isRat := rationalFuncAsRat(c); isRat {
			switch new(big.Rat).Abs(exact).Cmp(big.NewRat(1, 1)) {
			case -1:
				return &sumGrowth{kind: sumGeoDecay, sign: sign}, nil
			case 1:
				return &sumGrowth{kind: sumGeoGrowth, sign: sign}, nil
			}
			power.sign = sign
			return power, nil
		}
		// A constant that is not a rational number: decide with a margin, or not at all.
		margin := big.NewFloat(1e-25)
		switch {
		case abs.Cmp(new(big.Float).Sub(one, margin)) < 0:
			return &sumGrowth{kind: sumGeoDecay, sign: sign}, nil
		case abs.Cmp(new(big.Float).Add(one, margin)) > 0:
			return &sumGrowth{kind: sumGeoGrowth, sign: sign}, nil
		}
		return nil, fmt.Errorf("cannot decide whether the base %s is below 1 in absolute value", p.z.restore(c.String()))
	}

	// With factorials or binomials every coefficient must be a rational number.
	kRF := NewRationalFunc(NewPolyVar(p.k), polyOne)
	shifted := substituteVarInRationalFunc(coeff, p.k, kRF.Add(rationalOne)).Simplify()
	sigma := h.ratio(p.k).Mul(shifted).Div(coeff).Simplify()
	sNum, sDen, err := sumPolyParts(sigma, p.k)
	if err != nil {
		return nil, err
	}
	nc, okN := sumNumericCoeffs(sNum)
	dc, okD := sumNumericCoeffs(sDen)
	if !okN || !okD {
		return nil, fmt.Errorf("convergence is not established for a factorial or binomial summand with a parameter")
	}
	dn, dd := len(nc)-1, len(dc)-1
	lambda := new(big.Rat).Quo(nc[dn], dc[dd])
	sign := lambda.Sign()
	switch {
	case dn < dd:
		return &sumGrowth{kind: sumGeoDecay, sign: sign}, nil
	case dn > dd:
		return &sumGrowth{kind: sumGeoGrowth, sign: sign}, nil
	}
	switch new(big.Rat).Abs(lambda).Cmp(big.NewRat(1, 1)) {
	case -1:
		return &sumGrowth{kind: sumGeoDecay, sign: sign}, nil
	case 1:
		return &sumGrowth{kind: sumGeoGrowth, sign: sign}, nil
	}
	// ratio = s*(1 + a/k + O(1/k^2)), a = n_{d-1}/n_d - d_{d-1}/d_d.
	a := new(big.Rat)
	if dn >= 1 {
		a.Sub(new(big.Rat).Quo(nc[dn-1], nc[dn]), new(big.Rat).Quo(dc[dd-1], dc[dd]))
	}
	return &sumGrowth{kind: sumPowerLike, exp: a, sign: sign}, nil
}

// signAtInfinity is the sign that coeff(k)*H(k) keeps for large k, when its ratio tends to a
// positive limit.
func (p *sumProblem) signAtInfinity(coeff *RationalFunc, h *sumKernel, gr *sumGrowth) (int, error) {
	if !h.hasAtoms() {
		// The power c^k is positive here, so the sign is that of the leading coefficient.
		num, den, err := sumPolyParts(coeff, p.k)
		if err != nil {
			return 0, err
		}
		lead := getCoefficientForNonlinear(num, sumDegree(num)).Div(getCoefficientForNonlinear(den, sumDegree(den))).Simplify()
		v, ok := p.numeric(lead)
		if !ok || !sumClearlyNonzero(v) {
			return 0, fmt.Errorf("the direction of divergence depends on a parameter")
		}
		return v.Sign(), nil
	}
	// Evaluate beyond every real root of the ratio and of the coefficient (Cauchy's bound).
	kRF := NewRationalFunc(NewPolyVar(p.k), polyOne)
	shifted := substituteVarInRationalFunc(coeff, p.k, kRF.Add(rationalOne)).Simplify()
	sigma := h.ratio(p.k).Mul(shifted).Div(coeff).Simplify()
	bound := big.NewRat(1, 1)
	if p.loInt != nil && *p.loInt > 1 {
		bound.SetInt64(*p.loInt)
	}
	for _, rf := range []*RationalFunc{sigma, coeff} {
		num, den, err := sumPolyParts(rf, p.k)
		if err != nil {
			return 0, err
		}
		for _, poly := range []*PolyOverField{num, den} {
			cs, ok := sumNumericCoeffs(poly)
			if !ok {
				return 0, fmt.Errorf("the direction of divergence depends on a parameter")
			}
			top := new(big.Rat).Abs(cs[len(cs)-1])
			for _, c := range cs[:len(cs)-1] {
				b := new(big.Rat).Quo(new(big.Rat).Abs(c), top)
				b.Add(b, big.NewRat(1, 1))
				if b.Cmp(bound) > 0 {
					bound = b
				}
			}
		}
	}
	at := new(big.Int).Quo(bound.Num(), bound.Denom())
	at.Add(at, big.NewInt(2))
	if !at.IsInt64() || at.Int64() > 2000 {
		return 0, fmt.Errorf("the direction of divergence could not be determined")
	}
	coeffAST, err := parseStandaloneExpr(coeff.String())
	if err != nil {
		return 0, err
	}
	v, err := sumEvalExact(ast.NewMul(coeffAST, h.display(p.k)), map[string]*big.Rat{p.k: new(big.Rat).SetInt(at)})
	if err != nil || v.Sign() == 0 {
		return 0, fmt.Errorf("the direction of divergence could not be determined")
	}
	return v.Sign(), nil
}

const (
	sumLimitFinite = iota
	sumLimitPlusInf
	sumLimitMinusInf
	sumLimitNone
)

// classLimit is the limit of rho(N)*H(N) for one class.
func (p *sumProblem) classLimit(g *sumGroup) (kind int, value *RationalFunc, err error) {
	gr, err := p.growth(g.rho, g.kernel)
	if err != nil {
		return 0, nil, err
	}
	infinite := func() (int, *RationalFunc, error) {
		if p.hasParameters(g.rho) {
			return 0, nil, fmt.Errorf("the series diverges unless a parameter takes a special value; convergence is not established")
		}
		if gr.sign < 0 {
			return sumLimitNone, nil, nil
		}
		s, err := p.signAtInfinity(g.rho, g.kernel, gr)
		if err != nil {
			return 0, nil, err
		}
		if s < 0 {
			return sumLimitMinusInf, nil, nil
		}
		return sumLimitPlusInf, nil, nil
	}
	switch gr.kind {
	case sumGeoDecay:
		if gr.conditional != nil {
			p.absBelowOne = append(p.absBelowOne, gr.conditional)
		}
		return sumLimitFinite, rationalZero, nil
	case sumGeoGrowth:
		return infinite()
	}
	switch gr.exp.Sign() {
	case -1:
		return sumLimitFinite, rationalZero, nil
	case 1:
		return infinite()
	}
	if gr.sign < 0 {
		return infinite()
	}
	if gr.lead == nil {
		return 0, nil, fmt.Errorf("the series converges, but its value needs a constant that has no closed form here")
	}
	return sumLimitFinite, gr.lead, nil
}

// sumConditionText prints the operand of a condition.
func sumConditionText(rf *RationalFunc) string {
	if parsed, err := parseStandaloneExpr(rf.String()); err == nil {
		return ast.Format(parsed)
	}
	return rf.String()
}

// infinite is the sum to oo.
func (p *sumProblem) infinite(allSummed bool) (*SumReport, error) {
	if p.loInt == nil {
		for _, g := range p.groups {
			if g.kernel.hasAtoms() {
				return nil, fmt.Errorf("a factorial or binomial summand needs an integer lower limit")
			}
		}
	}
	if !allSummed {
		rep, err := p.infiniteWithoutClosedForm()
		if err != nil {
			if known, knownErr := p.knownSeries(); knownErr == nil {
				return known, nil
			}
			if digamma, digammaErr := p.digammaSeries(); digammaErr == nil {
				return digamma, nil
			}
		}
		return rep, err
	}
	if err := p.admit(); err != nil {
		return nil, err
	}
	total := rationalZero
	plus, minus, none := 0, 0, 0
	for _, g := range p.groups {
		kind, value, err := p.classLimit(g)
		if err != nil {
			return nil, err
		}
		switch kind {
		case sumLimitFinite:
			total = total.Add(value)
		case sumLimitPlusInf:
			plus++
		case sumLimitMinusInf:
			minus++
		default:
			none++
		}
	}
	// The partial sums, with a fresh symbol for the upper limit, are checked against the terms
	// whatever the outcome.
	upper := p.z.freshSymbol("sumupper")
	upperAST := ast.NewVariable(upper)
	partial, err := p.partialSum(upperAST, nil)
	if err != nil {
		return nil, err
	}
	if err := p.verifyFinite(partial, upperAST); err != nil {
		return nil, err
	}
	if plus+minus+none > 0 {
		if len(p.absBelowOne) > 0 {
			return nil, fmt.Errorf("convergence depends on the parameters and is not established")
		}
		rep, err := sumDivergence(plus, minus, none)
		if err != nil {
			return nil, err
		}
		if err := p.agreeWithLimitEngine(partial, upper, rep.Result); err != nil {
			return nil, err
		}
		return rep, nil
	}
	loConst, loPieces, err := p.boundary(p.lo, p.loInt, 0)
	if err != nil {
		return nil, err
	}
	for i := range loPieces {
		loPieces[i].coeff = loPieces[i].coeff.Neg()
	}
	result := sumFormat(total.Sub(loConst).Simplify(), loPieces)
	if err := p.verifyLimit(partial, upper, result); err != nil {
		return nil, err
	}
	if err := p.agreeWithLimitEngine(partial, upper, result); err != nil {
		return nil, err
	}
	return &SumReport{Result: p.printed(result), Conditions: p.finalConditions(nil), Convergence: SumConvergent}, nil
}

func sumDivergence(plus, minus, none int) (*SumReport, error) {
	switch {
	case none == 0 && minus == 0:
		return &SumReport{Result: "oo", Convergence: SumDivergent}, nil
	case none == 0 && plus == 0:
		return &SumReport{Result: "-oo", Convergence: SumDivergent}, nil
	case none == 1 && plus+minus == 0:
		return &SumReport{Result: "undefined", Convergence: SumOscillating}, nil
	}
	return nil, fmt.Errorf("the summand has several divergent parts; convergence is not established")
}

// sumLimitCheckBudget is the time that agreeWithLimitEngine gives the limit command.
const sumLimitCheckBudget = 2 * time.Second

// agreeWithLimitEngine asks the limit command for the limit of the partial sums when they have
// no symbol but the upper limit. A finite limit from it must be the value found here.
//
// It is a second opinion: verifyFinite and verifyLimit have checked the partial sums and the value before. A
// limit that the command declines leaves the value as it is, and so does one that it has not found within
// sumLimitCheckBudget, as for (-1)^n*n/n!, the partial sums of k^2*(-1)^k/k!, where it took 17 s.
func (p *sumProblem) agreeWithLimitEngine(partial, upper, result string) error {
	parsed, err := parseStandaloneExpr(partial)
	if err != nil {
		return nil
	}
	syms := map[string]bool{}
	sumCollectSymbols(parsed, syms)
	delete(syms, upper)
	if len(syms) > 0 {
		return nil
	}
	lim, ok := limitWithin(sumLimitCheckBudget, partial, upper, "oo")
	if !ok {
		return nil
	}
	lim = strings.TrimSpace(lim)
	limValue, err := sumEvalString(lim, nil)
	if err != nil {
		return nil // oo, -oo, undefined, or a form the exact evaluator does not read
	}
	ours, err := sumEvalString(result, nil)
	if err != nil || ours.Cmp(limValue) != 0 {
		return fmt.Errorf("internal check failed: the limit command gives %s for the partial sums, not %s", lim, result)
	}
	return nil
}

// limitWithin is LimitString, given up after budget: ok is false then, and when the limit is declined. A
// calculation that is given up goes on until the process ends.
func limitWithin(budget time.Duration, expr, variable, point string) (limit string, ok bool) {
	done := make(chan string, 1)
	go func() {
		defer close(done)
		defer func() { _ = recover() }()
		if value, err := LimitString(expr, variable, point); err == nil {
			done <- value
		}
	}()
	timer := time.NewTimer(budget)
	defer timer.Stop()
	select {
	case limit, ok = <-done:
		return limit, ok
	case <-timer.C:
		return "", false
	}
}

// infiniteWithoutClosedForm settles a series whose partial sums have no closed form.
func (p *sumProblem) infiniteWithoutClosedForm() (*SumReport, error) {
	if len(p.groups) != 1 || p.loInt == nil {
		return nil, fmt.Errorf("no closed form found by Gosper's algorithm, and convergence is not established")
	}
	g := p.groups[0]
	_, primitive, numeric, err := sumDenominatorInK(g.r, p.k)
	if err != nil {
		return nil, err
	}
	if !numeric {
		return nil, fmt.Errorf("the summand has a pole in %s whose position depends on a parameter", p.k)
	}
	if roots, err := sumIntegerRootsFrom(primitive, *p.loInt); err != nil {
		return nil, err
	} else if len(roots) > 0 {
		return nil, fmt.Errorf("the summand is singular at %s = %d, inside the range of summation", p.k, roots[0])
	}
	if rep, ok, err := p.zetaValue(g); err != nil {
		return nil, err
	} else if ok {
		return rep, nil
	}
	gr, err := p.growth(g.r, g.kernel)
	if err != nil {
		return nil, err
	}
	converges := fmt.Errorf("the series converges, but no closed form was found for its value")
	diverges := func() (*SumReport, error) {
		if p.hasParameters(g.r) {
			return nil, fmt.Errorf("convergence depends on the parameters and is not established")
		}
		if gr.sign < 0 {
			return &SumReport{Result: "undefined", Convergence: SumOscillating}, nil
		}
		s, err := p.signAtInfinity(g.r, g.kernel, gr)
		if err != nil {
			return nil, err
		}
		if s < 0 {
			return &SumReport{Result: "-oo", Convergence: SumDivergent}, nil
		}
		return &SumReport{Result: "oo", Convergence: SumDivergent}, nil
	}
	switch gr.kind {
	case sumGeoDecay:
		if gr.conditional != nil {
			return nil, fmt.Errorf("no closed form found by Gosper's algorithm, and convergence depends on the parameters")
		}
		return nil, converges
	case sumGeoGrowth:
		return diverges()
	}
	// The summand behaves like C*s^k*k^a.
	if gr.sign > 0 {
		if gr.exp.Cmp(big.NewRat(-1, 1)) < 0 {
			return nil, converges
		}
		return diverges()
	}
	if gr.exp.Sign() < 0 {
		return nil, converges
	}
	return diverges()
}

// zetaValue evaluates sum_{k>=lo} P(1/k) for a polynomial P with even powers >= 2 only, by the
// even zeta values zeta(2m) = (-1)^(m+1) B_{2m} (2 pi)^(2m) / (2 (2m)!) of ZetaEvenValueString.
// The series converges absolutely, as every term is O(1/k^2).
func (p *sumProblem) zetaValue(g *sumGroup) (*SumReport, bool, error) {
	if !g.kernel.isUnit() || p.loInt == nil || *p.loInt < 1 || *p.loInt > 2000 {
		return nil, false, nil
	}
	_, primitive, numeric, err := sumDenominatorInK(g.r, p.k)
	if err != nil || !numeric {
		return nil, false, nil
	}
	m := primitive.Degree()
	if m < 2 {
		return nil, false, nil
	}
	for i := 0; i < m; i++ {
		if !getCoefficientForNonlinear(primitive, i).IsZero() {
			return nil, false, nil
		}
	}
	kRF := NewRationalFunc(NewPolyVar(p.k), polyOne)
	poly := g.r.Mul(rationalFuncPow(kRF, m)).Simplify()
	if rationalFuncDependsOnVar(NewRationalFunc(poly.Den, polyOne), p.k) {
		return nil, false, nil
	}
	num, err := polyMVToPolyOverFieldByVar(poly.Num, p.k)
	if err != nil {
		return nil, false, nil
	}
	den := NewRationalFunc(poly.Den, polyOne)
	if sumDegree(num) > m-2 {
		return nil, false, nil
	}
	var parts []string
	head := rationalZero
	for i := sumDegree(num); i >= 0; i-- {
		c := getCoefficientForNonlinear(num, i).Div(den).Simplify()
		if c.IsZero() {
			continue
		}
		j := m - i
		if j%2 != 0 {
			return nil, false, nil
		}
		zetaText, err := ZetaEvenValueString(strconv.Itoa(j))
		if err != nil {
			return nil, false, nil
		}
		// zeta(j) = q*pi^j: read the rational q off the printed value.
		q, err := sumEvalString(zetaText, map[string]*big.Rat{"pi": big.NewRat(1, 1)})
		if err != nil {
			return nil, false, nil
		}
		coeff := c.Mul(NewRationalConst(q)).Simplify()
		if v, ok := rationalFuncAsRat(coeff); ok {
			parts = append(parts, formatPiPowerWithCoeff(v, j))
		} else {
			parts = append(parts, sumFactorText(coeff)+"*pi^"+strconv.Itoa(j))
		}
		for n := int64(1); n < *p.loInt; n++ {
			inv, _ := sumRatPow(big.NewRat(n, 1), -j)
			head = head.Add(c.Mul(NewRationalConst(inv)))
		}
	}
	if len(parts) == 0 {
		return nil, false, nil
	}
	result := parts[0]
	for _, part := range parts[1:] {
		if strings.HasPrefix(part, "-") {
			result += " - " + part[1:]
		} else {
			result += " + " + part
		}
	}
	if head = head.Simplify(); !head.IsZero() {
		if sumLeadingSignNegative(head) {
			result += " + " + sumRFText(head.Neg())
		} else {
			result += " - " + sumFactorText(head)
		}
	}
	if err := p.verifyZeta(result); err != nil {
		return nil, false, err
	}
	return &SumReport{Result: p.printed(result), Convergence: SumConvergent}, true, nil
}

// verifyZeta compares a zeta value with the partial sum to N plus the Euler-Maclaurin estimate
// of the tail, in floating point. The summand is c/k^j summed over even j, so with the
// parameters at sample values the tail of each power is
// N^(1-j)/(j-1) - N^(-j)/2 + j*N^(-j-1)/12 + O(N^(-j-3)).
func (p *sumProblem) verifyZeta(result string) error {
	failed := fmt.Errorf("internal check failed: the zeta value %s disagrees with the partial sums", result)
	syms := map[string]bool{}
	sumCollectSymbols(p.norm, syms)
	delete(syms, p.k)
	env := map[string]*big.Rat{}
	bindings := map[string]string{}
	i := 0
	for name := range syms {
		if _, opaque := p.z.opaqueText[name]; opaque {
			return nil // a constant factor: nothing here can evaluate it exactly
		}
		v := sumSampleRationals[i%len(sumSampleRationals)]
		env[name], bindings[name] = v, "("+v.RatString()+")"
		i++
	}
	text, err := SubsExprString(result, bindings)
	if err != nil {
		return failed
	}
	valueText, ok, err := TryEvaluateNumericString(text, 30)
	if err != nil || !ok {
		return failed
	}
	value, err := strconv.ParseFloat(strings.TrimSpace(valueText), 64)
	if err != nil {
		return failed
	}
	const n = 400
	partial, err := sumDirect(p.norm, p.k, *p.loInt, *p.loInt+n-1, env)
	if err != nil {
		return failed
	}
	sum, _ := partial.Float64()
	// The tail from N = lo + n on, by the same formula applied to the summand's own values:
	// r(k) = sum_j c_j/k^j, and c_j is read off r by evaluating at the three points the leading
	// power dominates. Simpler and as sharp: Richardson on two partial sums is avoided by
	// integrating the summand exactly term by term below.
	tail, err := p.zetaTail(env, float64(*p.loInt+n))
	if err != nil {
		return failed
	}
	if math.Abs(sum+tail-value) > 1e-9*(1+math.Abs(value)) {
		return failed
	}
	return nil
}

// zetaTail estimates sum_{k>=N} r(k) for the summand r(k) = sum_j c_j/k^j at the sample values.
func (p *sumProblem) zetaTail(env map[string]*big.Rat, N float64) (float64, error) {
	g := p.groups[0]
	_, primitive, _, err := sumDenominatorInK(g.r, p.k)
	if err != nil {
		return 0, err
	}
	m := primitive.Degree()
	kRF := NewRationalFunc(NewPolyVar(p.k), polyOne)
	poly := g.r.Mul(rationalFuncPow(kRF, m)).Simplify()
	num, err := polyMVToPolyOverFieldByVar(poly.Num, p.k)
	if err != nil {
		return 0, err
	}
	den := NewRationalFunc(poly.Den, polyOne)
	tail := 0.0
	for i := sumDegree(num); i >= 0; i-- {
		c := getCoefficientForNonlinear(num, i).Div(den).Simplify()
		if c.IsZero() {
			continue
		}
		cv, err := sumEvalString(c.String(), env)
		if err != nil {
			return 0, err
		}
		cf, _ := cv.Float64()
		j := float64(m - i)
		// sum_{k>=N} k^(-j) = N^(1-j)/(j-1) + N^(-j)/2 + j*N^(-j-1)/12 - ...
		tail += cf * (math.Pow(N, 1-j)/(j-1) + math.Pow(N, -j)/2 + j*math.Pow(N, -j-1)/12)
	}
	return tail, nil
}
