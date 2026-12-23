package polynomial

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Numeric values of functions by cases, for evalf and nintegrate. max, min and heaviside are written
// by cases first (stepsAsCases). compile has its own (internal/f64eval).

// caseTieBits: two sides of a comparison that agree to this many bits, relative to the larger, are
// compared exactly.
const caseTieBits = 50

// EvaluateSteps gives abs, sign, max, min and heaviside their values in the evaluator. Without it they
// have none there, except inside a function by cases: other parts of the program read their absence
// as a limit of the evaluator. sign, max, min and heaviside need real arguments, and heaviside(0) has no value.
func (ev *AnswerEvaluator) EvaluateSteps() { ev.steps = true }

// resolvesAt reports an expression that casesAt must rewrite at each point.
func (ev *AnswerEvaluator) resolvesAt() bool {
	return holdsCases(ev.expr) || ev.steps && holdsCall(ev.expr, isResolvedStep)
}

// needsStepValues reports an expression whose value takes EvaluateSteps, and which the float64
// evaluator of abs, sign and floor (evalNumericExprFloat64) does not know.
func needsStepValues(e ast.Expr) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool {
		name := stepFunctionName(c)
		switch name {
		case "max", "min", "heaviside", "round", "trunc", "frac", "mod":
			return true
		}
		return ast.IsPiecewiseCall(c)
	})
}

func isResolvedStep(c *ast.CallExpr) bool {
	switch stepFunctionName(c) {
	case "abs", "sign", "max", "min", "heaviside":
		return true
	}
	return false
}

// casesAt is the expression without its cases at a point: the condition of each is decided there. The
// error says why there is no value.
//
// The sides are evaluated like any expression, at 256 bits. When they agree so closely that the
// rounding of a coordinate may decide, they are compared exactly instead, each coordinate being the
// number its shortest decimal form writes: x = 1/10 holds for the coordinate 0.1.
func (ev *AnswerEvaluator) casesAt(point map[string]complex128, exact map[string]*big.Float) (ast.Expr, error) {
	var failed error
	partAt := func(e ast.Expr) AnswerValue {
		part := &AnswerEvaluator{variable: ev.variable, answer: ast.Format(e), expr: e, roots: map[string][]rsBlockRoots{}, steps: true}
		return part.evalWith(point, exact)
	}
	whole := ev.expr
	if steps, ok := stepsAsCases(whole, "max", "min", "heaviside"); ok {
		whole = steps
	}
	reduced := pwReduce(whole, func(comparison ast.Expr) pwTruth {
		if failed != nil {
			return pwNone
		}
		sign, left, right, _ := ast.ComparisonParts(comparison)
		var sides [2]AnswerValue
		for i, side := range []ast.Expr{left, right} {
			if sides[i] = partAt(side); sides[i].Err != "" {
				failed = fmt.Errorf("the condition %s has no truth value: %s", ast.Format(comparison), sides[i].Err)
				return pwNone
			}
		}
		l, r := sides[0], sides[1]
		if l.Im.Sign() != 0 || r.Im.Sign() != 0 {
			equal := closeFloats(l.Re, r.Re) && closeFloats(l.Im, r.Im)
			if (sign == ast.EqualHead || sign == ast.NotEqualHead) && !equal {
				return pwTruthOf(sign == ast.NotEqualHead)
			}
			if !equal && (!closeFloats(l.Im, new(big.Float)) || !closeFloats(r.Im, new(big.Float))) {
				failed = fmt.Errorf("the condition %s has no truth value: a side is not real", ast.Format(comparison))
				return pwNone
			}
		} else if !closeFloats(l.Re, r.Re) {
			return compareSign(sign, l.Re.Cmp(r.Re))
		}
		truth := decideConstants(atExactPoint(comparison, point, exact))
		if truth == pwOpen {
			failed = fmt.Errorf("whether the condition %s holds is not decided", ast.Format(comparison))
			return pwNone
		}
		return truth
	})
	switch {
	case failed != nil:
		return nil, failed
	case isPwUndefined(reduced):
		return nil, errors.New(noCaseApplies)
	}
	out := mapExprAST(reduced, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || failed != nil {
			return n
		}
		name := stepFunctionName(c)
		if name != "abs" && name != "sign" {
			return n
		}
		u := partAt(c.Args[0])
		switch {
		case u.Err != "":
			failed = fmt.Errorf("%s", u.Err)
			return n
		case name == "sign" && u.Im.Sign() != 0:
			failed = fmt.Errorf("sign of a number that is not real")
			return n
		case name == "sign" && u.Re.Sign() != 0 && closeFloats(u.Re, new(big.Float)):
			value, ok := newDfEnv().stepValue(atExactPoint(c, point, exact).(*ast.CallExpr))
			if !ok {
				failed = fmt.Errorf("the sign of %s is not decided", ast.Format(c.Args[0]))
				return n
			}
			return value
		case name == "sign":
			return ast.NewNumberLiteral(big.NewRat(int64(u.Re.Sign()), 1))
		}
		size := rsBFloat().Abs(u.Re)
		if u.Im.Sign() != 0 {
			square := rsBFloat().Add(rsBFloat().Mul(u.Re, u.Re), rsBFloat().Mul(u.Im, u.Im))
			size = rsBFloat().Sqrt(square)
		}
		q, _ := size.Rat(nil)
		return ast.NewNumberLiteral(q)
	})
	return out, failed
}

// caseNoiseBits: a difference below 2^-caseNoiseBits may be the rounding of a 256-bit evaluation, as in
// sin(pi) > 0, and is left to the exact comparison too.
const caseNoiseBits = 150

// closeFloats reports numbers that agree to caseTieBits bits, or up to rounding.
func closeFloats(a, b *big.Float) bool {
	gap := new(big.Float).SetPrec(rsBigPrec).Sub(a, b)
	if gap.Sign() == 0 {
		return true
	}
	size := max(a.MantExp(nil), b.MantExp(nil))
	return gap.MantExp(nil) < size-caseTieBits || gap.MantExp(nil) < -caseNoiseBits
}

// atExactPoint puts the coordinates of the point into e as rational numbers.
func atExactPoint(e ast.Expr, point map[string]complex128, exact map[string]*big.Float) ast.Expr {
	rational := func(x float64) *big.Rat {
		q, _ := new(big.Rat).SetString(strconv.FormatFloat(x, 'g', -1, 64))
		return q
	}
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		s, ok := n.(*ast.Symbol)
		if !ok {
			return n
		}
		if x := exact[s.Name]; x != nil {
			q, _ := x.Rat(nil)
			return ast.NewNumberLiteral(q)
		}
		z, ok := point[s.Name]
		if !ok {
			return n
		}
		re := ast.Expr(ast.NewNumberLiteral(rational(real(z))))
		if imag(z) == 0 {
			return re
		}
		return ast.NewAdd(re, ast.NewMul(ast.NewNumberLiteral(rational(imag(z))), &ast.Symbol{Name: "i"}))
	})
}

// nintegrateByCases integrates over each part of the range on which one case holds, and adds. handled
// is false when the expression has no cases, or when the points where they change were not found:
// the quadrature then takes the whole range, and closes in on the changes as on any jump.
func nintegrateByCases(ctx context.Context, expr string, r IntegrationRange) (res *NIntegrateResult, handled bool, err error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, false, nil // the caller reports it
	}
	if _, err := numericOnlySymbol(parsed, strings.TrimSpace(r.Variable)); err != nil {
		return nil, false, nil
	}
	e, ok := readCases(expr)
	if !ok {
		e, ok = stepsRoute(expr)
	} else if steps, hasSteps := stepsAsCases(e, "max", "min", "heaviside"); hasSteps {
		e = steps
	}
	if !ok {
		return nil, false, nil
	}
	variable := strings.TrimSpace(r.Variable)
	v := newDfEnv()
	var ends [2]*dfForm
	var infinite [2]int
	reversed, empty := false, false
	if _, ok := dfTry(func() {
		for i, text := range []string{r.Lower, r.Upper} {
			if infinite[i] = nintegrateInfiniteBound(text); infinite[i] != 0 {
				continue
			}
			if value, err := boundWithoutCases(text); err == nil {
				text = value
			}
			bound, ok := v.readForm(text)
			if !ok || !bound.isConstant() || !v.isReal(bound) {
				v.fail("a bound could not be used")
			}
			ends[i] = bound
		}
		order := infinite[1] - infinite[0]
		if infinite == [2]int{} {
			gap := v.sub(ends[1], ends[0])
			empty = gap.isZero()
			if order = v.sign(gap); order == 0 && !empty {
				v.fail("the order of the bounds is not known")
			}
		}
		if order == 0 && !empty {
			v.fail("both bounds are the same infinity")
		}
		reversed = order < 0
	}); !ok || empty {
		return nil, false, nil
	}
	if reversed {
		ends[0], ends[1] = ends[1], ends[0]
	}
	var line *pwLine
	withoutAssumptions([]string{variable}, func() {
		line, _ = cutLine(v, e, variable, dfRange{ends[0], ends[1]})
	})
	if line == nil {
		return nil, false, nil
	}
	total := &NIntegrateResult{}
	var methods []string
	for _, c := range line.merged(true) {
		if c.isPoint() {
			continue
		}
		part := IntegrationRange{Variable: variable, Lower: "-oo", Upper: "oo"}
		if c.r.lo != nil {
			part.Lower = v.format(c.r.lo)
		}
		if c.r.hi != nil {
			part.Upper = v.format(c.r.hi)
		}
		if c.value == nil {
			return nil, true, fmt.Errorf("the integrand is undefined between %s and %s: no case applies", part.Lower, part.Upper)
		}
		one, err := NIntegrateRanges(ctx, ast.Format(c.value), []IntegrationRange{part})
		if err != nil {
			return nil, true, err
		}
		total.Value += one.Value
		total.ErrorEstimate += one.ErrorEstimate
		total.Evaluations += one.Evaluations
		if !slices.Contains(methods, one.Method) {
			methods = append(methods, one.Method)
		}
	}
	if reversed {
		total.Value = -total.Value
	}
	total.Method = strings.Join(methods, " + ")
	return total, true, nil
}
