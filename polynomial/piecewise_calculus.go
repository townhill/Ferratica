package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Limits and integrals of functions by cases, on the cells of piecewise_line.go. The engine gets the
// value of one case at a time.

// ---- limits ----

// limitByCases is the limit of an expression with cases. From one side it is the limit of the value on
// the interval next to the point on that side; the two-sided limit exists when both sides agree. A
// side on which the function is undefined has no limit.
func limitByCases(e ast.Expr, variable, pointExpr, dir string, opts limitEvalOptions) (result string, err error) {
	kind, point, err := parseLimitPoint(pointExpr, variable)
	if err != nil {
		return "", err
	}
	if kind != limitPointFinite && dir != "" {
		return "", fmt.Errorf("one-sided direction is only supported for finite limits")
	}
	of := func(value ast.Expr, dir string) (string, error) {
		if value == nil {
			return limitDoesNotExist, nil
		}
		return limitStringInternalWithOptions(ast.Format(value), variable, pointExpr, nil, nil, opts, dir)
	}
	withoutAssumptions([]string{variable}, func() {
		v := newPwEnv()
		var line *pwLine
		var why string
		var p *dfForm
		switch kind {
		case limitPointPosInf:
			line, why = cutLine(v, e, variable, dfRange{lo: dfRatForm(new(big.Rat))})
		case limitPointNegInf:
			line, why = cutLine(v, e, variable, dfRange{hi: dfRatForm(new(big.Rat))})
		default:
			one := dfRatForm(big.NewRat(1, 1))
			var r dfRange
			reason, ok := dfTry(func() {
				p = v.fromAST(point)
				if p.isConstant() && !v.isReal(p) {
					v.fail("the point is not real")
				}
				r = dfRange{v.sub(p, one), v.add(p, one)}
			})
			if !ok {
				err = fmt.Errorf("the limit by cases is not known: %s", reason)
				return
			}
			line, why = cutLine(v, e, variable, r, p)
		}
		if line == nil {
			err = fmt.Errorf("the limit by cases is not known: %s", why)
			return
		}
		switch kind {
		case limitPointPosInf:
			result, err = of(line.cells[len(line.cells)-1].value, "")
			return
		case limitPointNegInf:
			result, err = of(line.cells[0].value, "")
			return
		}
		i := slices.IndexFunc(line.cells, func(c pwCell) bool { return c.isPoint() && v.sub(c.at, p).isZero() })
		left, right := line.cells[i-1].value, line.cells[i+1].value
		switch {
		case dir == "-":
			result, err = of(left, "-")
		case dir == "+":
			result, err = of(right, "+")
		case left == nil || right == nil:
			result = limitDoesNotExist
		case ast.Format(left) == ast.Format(right):
			result, err = of(left, "")
		default:
			var below, above string
			if below, err = of(left, "-"); err != nil {
				return
			}
			if above, err = of(right, "+"); err != nil {
				return
			}
			result, err = agreeingLimits(below, above)
		}
	})
	return result, err
}

// agreeingLimits is the two-sided limit from the one-sided ones.
func agreeingLimits(below, above string) (string, error) {
	infinite := func(s string) bool { return s == limitPositiveInfinity || s == limitNegativeInfinity }
	switch {
	case below == limitDoesNotExist || above == limitDoesNotExist:
		return limitDoesNotExist, nil
	case below == above:
		return below, nil
	case infinite(below) || infinite(above):
		return limitDoesNotExist, nil
	}
	l, errBelow := parseStandaloneExpr(below)
	r, errAbove := parseStandaloneExpr(above)
	if errBelow != nil || errAbove != nil {
		return "", errLimitUndetermined
	}
	switch decideConstants(ast.NewCall(ast.EqualHead, l, r)) {
	case pwTrue:
		return below, nil
	case pwFalse:
		return limitDoesNotExist, nil
	}
	return "", fmt.Errorf("the limits from the left, %s, and from the right, %s, could not be compared", below, above)
}

// ---- definite integrals ----

// DefiniteMethodCases: the sum of the integrals over the parts of the interval on each of which one
// case of the integrand holds, each part by one of the other methods.
const DefiniteMethodCases DefiniteIntegralMethod = "cases"

// openOrderError declines an integral because the points where the cases change were not found. gap is
// set when the reason is that its sign is not known.
type openOrderError struct {
	why string
	gap *dfForm
}

func (e *openOrderError) Error() string { return "definite integration declined: " + e.why }

func definiteByCases(e ast.Expr, variable, lower, upper string, given []dfFact, tracer Tracer) (*DefiniteIntegralReport, error) {
	v := newDfEnv()
	v.facts.set(slices.Clone(given))
	var r dfRange
	sign, zero := 1, false
	why, ok := dfTry(func() {
		ends, infinite := [2]*dfForm{}, [2]int{}
		for i, text := range []string{lower, upper} {
			if isInfiniteBound(text) {
				infinite[i] = 1
				if strings.HasPrefix(strings.TrimSpace(text), "-") {
					infinite[i] = -1
				}
				continue
			}
			bound, ok := v.readForm(text)
			if !ok || bound.hasSymbol(variable) || bound.isConstant() && !v.isReal(bound) {
				v.fail("a bound could not be used")
			}
			ends[i] = bound
		}
		order := infinite[1] - infinite[0]
		if infinite[0] == 0 && infinite[1] == 0 {
			gap := v.sub(ends[1], ends[0])
			if zero = gap.isZero(); zero {
				return
			}
			order = v.sign(gap)
			if order == 0 {
				v.fail("the order of the bounds is not known")
			}
		} else if order == 0 {
			v.fail("both bounds are the same infinity")
		}
		r = dfRange{ends[0], ends[1]}
		if order < 0 {
			r, sign = dfRange{ends[1], ends[0]}, -1
		}
	})
	if !ok {
		return nil, fmt.Errorf("definite integration declined: %s", why)
	}
	if zero {
		return &DefiniteIntegralReport{Value: "0", Method: DefiniteMethodCases}, nil
	}
	line, why := cutLine(v, e, variable, r)
	if line == nil {
		return nil, &openOrderError{why: why, gap: v.facts.openOrder}
	}
	var parts []*DefiniteIntegralReport
	tracer.PushSection("Cases")
	defer tracer.PopSection()
	for _, c := range line.merged(true) {
		if c.isPoint() {
			continue
		}
		lo, hi := "-oo", "oo"
		facts := slices.Clone(given)
		if c.r.lo != nil {
			lo = v.format(c.r.lo)
		}
		if c.r.hi != nil {
			hi = v.format(c.r.hi)
		}
		if c.value == nil {
			return nil, fmt.Errorf("definite integration declined: the integrand is undefined between %s and %s", lo, hi)
		}
		if c.r.lo != nil && c.r.hi != nil {
			if gap := v.sub(c.r.hi, c.r.lo); !gap.isConstant() {
				facts = append(facts, dfFact{gap, dfPos})
			}
		}
		text := ast.Format(c.value)
		part, err := definiteIntegrateGiven(text, variable, lo, hi, facts, tracer)
		if err != nil {
			return nil, fmt.Errorf("on the part from %s to %s: %w", lo, hi, err)
		}
		tracer.AddStep(fmt.Sprintf("From %s to %s", lo, hi), "The integrand is "+text+".", part.Value)
		parts = append(parts, part)
	}
	return joinDefiniteParts(parts, sign), nil
}

// joinDefiniteParts adds the integrals over neighbouring parts; sign is -1 for reversed bounds.
func joinDefiniteParts(parts []*DefiniteIntegralReport, sign int) *DefiniteIntegralReport {
	out := &DefiniteIntegralReport{Method: DefiniteMethodCases}
	if len(parts) == 1 {
		*out = *parts[0]
		if sign > 0 {
			return out
		}
		out.Antiderivative = ""
		out.Method = DefiniteMethodCases
	}
	var values []string
	infinite := map[string]bool{}
	out.Conditions, out.needs, out.Convergence = nil, nil, ""
	for _, p := range parts {
		for _, c := range p.Conditions {
			if !slices.Contains(out.Conditions, c) {
				out.Conditions = append(out.Conditions, c)
			}
		}
		out.needs = append(out.needs, p.needs...)
		if p.Convergence == DefiniteDivergent {
			out.Convergence = DefiniteDivergent
			infinite[p.Value] = true
			continue
		}
		if p.Convergence != "" && out.Convergence == "" {
			out.Convergence = p.Convergence
		}
		values = append(values, "("+p.Value+")")
	}
	if out.Convergence == DefiniteDivergent {
		out.Value = UndefinedText
		if len(infinite) == 1 && !infinite[UndefinedText] {
			out.Value = "oo"
			if infinite["oo"] != (sign > 0) {
				out.Value = "-oo"
			}
		}
		return out
	}
	sum := strings.Join(values, "+")
	if sign < 0 {
		sum = "-(" + sum + ")"
	}
	out.Value = sum
	if simple, err := SimplifyExactString(sum); err == nil {
		out.Value = simple
	}
	return out
}

// ---- indefinite integrals ----

// ErrCasesDeclined marks an integral of a function by cases for which no antiderivative by cases was
// found. It is no statement about the integral.
var ErrCasesDeclined = errors.New("no antiderivative by cases was found")

func casesDeclined(format string, a ...any) error {
	return fmt.Errorf("%w: %s", ErrCasesDeclined, fmt.Sprintf(format, a...))
}

// integrateByCases is an antiderivative of a function by cases: one of the value on each interval, with
// constants that make it continuous where two intervals meet and both have finite limits there. The
// first constant is 0. It has no value where the integrand has none on an interval, nor at a point
// where the integrand has none.
//
// The antiderivative of a value may itself jump inside the interval, as one with tan(x/2) does. Every
// point where it may do so and the value is continuous is checked, and the integral is declined when
// it does.
//
// abs and sign stay in the values, where the engine integrates abs(x) and sign(x) as they are. When it
// does not find the antiderivative of a case that way, they are written by cases too.
func integrateByCases(e ast.Expr, variable string, params []string, mode AlgebraicLogDisplayMode) (*IntegrationOutcome, error) {
	out, err := integrateCasesOnce(e, variable, params, mode)
	if err != nil {
		if whole, ok := stepsAsCases(e, "abs", "sign"); ok {
			if out, wholeErr := integrateCasesOnce(whole, variable, params, mode); wholeErr == nil {
				out.Expr = ast.Format(e)
				return out, nil
			}
		}
	}
	return out, err
}

func integrateCasesOnce(e ast.Expr, variable string, params []string, mode AlgebraicLogDisplayMode) (out *IntegrationOutcome, err error) {
	withoutAssumptions([]string{variable}, func() {
		v := newPwEnv()
		line, why := cutLine(v, e, variable, dfRange{})
		if line == nil {
			err = casesDeclined("%s", why)
			return
		}
		cells := line.merged(true)
		primitives := make([]*IntegrationOutcome, len(cells))
		for i := 0; i < len(cells); i += 2 {
			if cells[i].value == nil {
				continue
			}
			text := ast.Format(cells[i].value)
			if v.isZeroValue(cells[i].value) {
				text = "0" // 0*sin(x)
			}
			var piece *IntegrationOutcome
			if piece, err = integrateStringOutcome(text, variable, params, mode); err != nil {
				err = casesDeclined("the case %s: %v", text, err)
				return
			}
			if piece.Status != IntegrationStatusSuccess || classifyAnswerCheck(piece) == answerCheckNoAnswer {
				err = casesDeclined("the case %s has no antiderivative that was found", text)
				return
			}
			primitives[i] = piece
			out = worseOutcome(out, piece)
		}
		if out == nil {
			err = casesDeclined("the function is undefined everywhere")
			return
		}
		var joined ast.Expr
		reason, ok := dfTry(func() { joined = line.joinPrimitives(cells, primitives) })
		switch {
		case !ok:
			err = casesDeclined("%s", reason)
		case len(v.facts.assumed) > 0:
			err = casesDeclined("it depends on conditions on the parameters")
		default:
			whole := *out
			whole.Expr, whole.Variable, whole.Formatted = ast.Format(e), variable, complexLiteralPublicNotation(ast.Format(joined))
			whole.ExactResult, whole.Trace, whole.Derivation = nil, nil, nil
			out = &whole
		}
	})
	if err != nil {
		return nil, err
	}
	return out, nil
}

// worseOutcome is the outcome whose answer is established less firmly.
func worseOutcome(a, b *IntegrationOutcome) *IntegrationOutcome {
	rank := func(o *IntegrationOutcome) int {
		switch {
		case classifyAnswerCheck(o) != answerCheckVerified:
			return 2
		case o.Semantics == IntegrationSemanticCertifiedSpecialFunction:
			return 1
		}
		return 0
	}
	if a == nil || rank(b) > rank(a) {
		return b
	}
	return a
}

// joinPrimitives puts the antiderivatives together. It aborts when one of them may jump where the
// integrand is continuous, or when a limit at a point where the cases change is not found.
func (l *pwLine) joinPrimitives(cells []pwCell, primitives []*IntegrationOutcome) ast.Expr {
	v := l.v
	constant := dfRatForm(new(big.Rat))
	var segments []pwSegment
	withLow := false
	for i := 0; i < len(cells); i += 2 {
		c := cells[i]
		if c.value == nil {
			constant, withLow = dfRatForm(new(big.Rat)), false
			continue
		}
		F, err := parseStandaloneExpr(primitives[i].Formatted)
		if err != nil {
			v.fail("an antiderivative could not be read")
		}
		G := l.form(F)
		l.checkNoJump(l.form(c.value), G, c.r)
		one := pwSegment{lo: c.r.lo, hi: c.r.hi, withLow: withLow, value: F}
		withLow = false
		if !constant.isZero() {
			one.value = ast.NewAdd(F, v.constantAST(constant))
			if tidy, err := parseStandaloneExpr(TidyDisplayString(ast.Format(one.value))); err == nil {
				one.value = tidy
			}
		}
		if i+2 >= len(cells) || primitives[i+2] == nil {
			segments = append(segments, one)
			continue
		}
		next, err := parseStandaloneExpr(primitives[i+2].Formatted)
		if err != nil {
			v.fail("an antiderivative could not be read")
		}
		H, p := l.form(next), cells[i+1]
		below, above := v.endValue(G, p.at, -1), v.endValue(H, p.at, 1)
		for _, end := range []dsLimit{below, above} {
			if end.value == nil && end.sign == 0 {
				v.fail("an antiderivative has no limit at " + l.pointText(p.at))
			}
		}
		if below.value == nil || above.value == nil {
			constant = dfRatForm(new(big.Rat))
			segments = append(segments, one)
			continue
		}
		level := v.add(below.value, constant)
		constant = v.sub(level, above.value)
		var alone *pwSegment
		if p.value != nil || p.open {
			switch {
			case v.continuousAt(G, p.at):
				one.withHigh = true
			case v.continuousAt(H, p.at):
				withLow = true
			default:
				alone = &pwSegment{lo: p.at, hi: p.at, withLow: true, withHigh: true, value: v.constantAST(level)}
			}
		}
		segments = append(segments, one)
		if alone != nil {
			segments = append(segments, *alone)
		}
	}
	return l.write(segments)
}

// checkNoJump aborts unless F is continuous wherever f is on the range.
func (l *pwLine) checkNoJump(f, F *dfForm, r dfRange) {
	v := l.v
	ofIntegrand, _ := v.criticalFunctions(f)
	singular := map[string]bool{}
	for _, c := range ofIntegrand {
		if s, _ := v.primitive(c.g); c.singular {
			singular[s.key()] = true
		}
	}
	list, blocked := v.criticalFunctions(F)
	if blocked != "" {
		v.fail("the continuity of an antiderivative is not decided: " + blocked)
	}
	for _, c := range list {
		if s, _ := v.primitive(c.g); !c.singular || singular[s.key()] {
			continue
		}
		if v.hasParameters(c.g) {
			v.fail("the continuity of an antiderivative depends on the parameters")
		}
		for _, z := range v.zerosOn(c.g, r) {
			if !v.continuousAt(f, z) {
				continue
			}
			below, above := v.limit(F, dfVariableName, z, -1), v.limit(F, dfVariableName, z, 1)
			if below.value == nil || above.value == nil || !v.sub(below.value, above.value).isZero() {
				v.fail("an antiderivative jumps at " + l.pointText(z) + ", where the function is continuous")
			}
		}
	}
}

// isZeroValue reports a value that is 0 wherever it is defined.
func (v *dfEnv) isZeroValue(e ast.Expr) bool {
	zero := false
	dfTry(func() { zero = v.fromAST(e).isZero() })
	return zero
}
