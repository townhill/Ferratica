package polynomial

import (
	"errors"
	"fmt"
	"slices"

	"ferratica/ast"
)

// The derivative of a function by cases.
//
// Inside an interval on which one case holds, the derivative is that of the value. At a point p
// where two cases meet it is not found that way, and three things can be said:
//
//   - The function is continuous at p and the derivatives of the two values have the same finite
//     limit there. Then it is differentiable at p with that derivative (a consequence of the mean
//     value theorem), and p joins a neighbouring case.
//   - The function has a value at p but the above does not hold, or was not established. Then p is in
//     no case of the derivative, and it is named in DiffResult.Excluded.
//   - The function has no value at p. Then there is nothing to say.
//
// Where the line cannot be cut (a condition with a parameter, or with infinitely many points of
// change such as sin(x) > 0), every condition in the variable is made strict instead, and every
// point where the two sides of one are equal is named. The conditions are then true of open sets
// only, on each of which one value holds.

// diffByCases differentiates e, which holds a function by cases, in each of the variables in turn.
func diffByCases(e ast.Expr, variables []string) (text string, excluded []string, err error) {
	for _, variable := range variables {
		var points []string
		withoutAssumptions([]string{variable}, func() {
			e, points, err = diffCasesOnce(e, variable)
		})
		if err != nil {
			return "", nil, err
		}
		for _, p := range points {
			if !slices.Contains(excluded, p) {
				excluded = append(excluded, p)
			}
		}
	}
	text, err = pwText(e, decideConstants)
	return text, excluded, err
}

func diffCasesOnce(e ast.Expr, variable string) (ast.Expr, []string, error) {
	if !holdsCases(e) {
		d, err := diffValueAST(e, variable)
		return d, nil, err
	}
	if !conditionsHold(e, variable) {
		cases, err := pwLift(e, decideConstants)
		if err != nil {
			return nil, nil, err
		}
		for i, c := range cases {
			if c.value == nil {
				continue
			}
			if cases[i].value, err = diffValueAST(c.value, variable); err != nil {
				return nil, nil, err
			}
		}
		return casesExpression(cases), nil, nil
	}
	v := newPwEnv()
	line, why := cutLine(v, e, variable, dfRange{})
	if line != nil && len(v.facts.assumed) == 0 {
		d, points, err := line.derivative()
		if err != nil || len(v.facts.assumed) == 0 {
			return d, points, err
		}
	}
	d, points, err := diffOpenCases(e, variable)
	if errors.Is(err, errDiffOpenCases) && why != "" {
		err = fmt.Errorf("%w: %s", err, why)
	}
	return d, points, err
}

// conditionsHold reports a condition of e with the variable in it.
func conditionsHold(e ast.Expr, variable string) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool {
		return ast.IsPiecewiseCall(c) && slices.ContainsFunc(ast.PiecewiseCases(c), func(one ast.Case) bool {
			return one.Condition != nil && containsVariable(one.Condition, variable)
		})
	})
}

func diffValueAST(e ast.Expr, variable string) (ast.Expr, error) {
	text, _, err := diffEntry(e, []string{variable})
	if err != nil {
		return nil, err
	}
	return parseStandaloneExpr(text)
}

// form reads a value as a function of the variable of the line.
func (l *pwLine) form(e ast.Expr) *dfForm {
	return l.v.substitute(l.v.fromAST(e), l.variable, dfSymbolForm(dfVariableName))
}

func (l *pwLine) derivative() (ast.Expr, []string, error) {
	cells := l.merged(false)
	var segments []pwSegment
	var excluded []string
	derivatives := make([]ast.Expr, len(cells))
	for i := 0; i < len(cells); i += 2 {
		if cells[i].value == nil {
			continue
		}
		d, err := diffValueAST(cells[i].value, l.variable)
		if err != nil {
			return nil, nil, err
		}
		derivatives[i] = d
	}
	withLow := false
	for i := 0; i < len(cells); i += 2 {
		one := pwSegment{lo: cells[i].r.lo, hi: cells[i].r.hi, withLow: withLow, value: derivatives[i]}
		withLow = false
		var alone *pwSegment
		if i+1 < len(cells) {
			p := cells[i+1]
			switch joined, value := l.differentiableAt(cells[i], p, cells[i+2], derivatives[i], derivatives[i+2]); joined {
			case pwJoinLow:
				one.withHigh = true
			case pwJoinHigh:
				withLow = true
			case pwJoinAlone:
				alone = &pwSegment{lo: p.at, hi: p.at, withLow: true, withHigh: true, value: value}
			default:
				if p.value != nil || p.open {
					excluded = append(excluded, l.pointText(p.at))
				}
			}
		}
		if one.value != nil {
			segments = append(segments, one)
		}
		if alone != nil {
			segments = append(segments, *alone)
		}
	}
	return l.write(segments), excluded, nil
}

func (l *pwLine) pointText(p *dfForm) string {
	return ast.Format(ast.NewCall(ast.EqualHead, ast.NewVariable(l.variable), l.v.constantAST(p)))
}

// pwJoin says which formula gives the derivative at a point between two intervals.
type pwJoin int

const (
	pwJoinNone  pwJoin = iota // no derivative was established
	pwJoinLow                 // the formula below the point
	pwJoinHigh                // the formula above it
	pwJoinAlone               // neither has a value there; the derivative is a constant
)

func (l *pwLine) differentiableAt(low, p, high pwCell, dLow, dHigh ast.Expr) (join pwJoin, value ast.Expr) {
	if p.value == nil || dLow == nil || dHigh == nil {
		return pwJoinNone, nil
	}
	v := l.v
	assumed := len(v.facts.assumed)
	_, ok := dfTry(func() {
		at := v.endValue(l.form(p.value), p.at, 1)
		if !v.continuousAt(l.form(p.value), p.at) || at.value == nil {
			return
		}
		same := func(u *dfForm, dir int64, w *dfForm) (*dfForm, bool) {
			end := v.endValue(u, p.at, dir)
			return end.value, end.value != nil && (w == nil || v.sub(end.value, w).isZero())
		}
		if _, ok := same(l.form(low.value), -1, at.value); !ok {
			return
		}
		if _, ok := same(l.form(high.value), 1, at.value); !ok {
			return
		}
		below, above := l.form(dLow), l.form(dHigh)
		slope, ok := same(below, -1, nil)
		if !ok {
			return
		}
		if _, ok := same(above, 1, slope); !ok {
			return
		}
		switch {
		case v.continuousAt(below, p.at):
			join = pwJoinLow
		case v.continuousAt(above, p.at):
			join = pwJoinHigh
		default:
			join, value = pwJoinAlone, v.constantAST(slope)
		}
	})
	if !ok || len(v.facts.assumed) != assumed {
		return pwJoinNone, nil
	}
	return join, value
}

// ---- strict conditions ----

var errDiffOpenCases = errors.New("the points where the cases change could not be found, so the derivative by cases is not known")

func diffOpenCases(e ast.Expr, variable string) (ast.Expr, []string, error) {
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return nil, nil, err
	}
	var excluded []string
	never := ast.NewCall(ast.NotEqualHead, zeroExprAST(), zeroExprAST())
	strict := func(c ast.Expr) ast.Expr {
		return mapComparisons(c, func(sign string, left, right ast.Expr) ast.Expr {
			comparison := ast.NewCall(sign, left, right)
			if !containsVariable(comparison, variable) {
				return comparison
			}
			if !definiteExprEntireByStructure(left) || !definiteExprEntireByStructure(right) {
				err = errDiffOpenCases
				return comparison
			}
			if meet := meetingText(left, right, variable); !slices.Contains(excluded, meet) {
				excluded = append(excluded, meet)
			}
			switch sign {
			case ast.LessEqualHead:
				return ast.NewCall(ast.LessHead, left, right)
			case ast.GreaterEqualHead:
				return ast.NewCall(ast.GreaterHead, left, right)
			case ast.EqualHead:
				return never // the points of a set without an interior
			}
			return comparison
		})
	}
	var out []pwCase
	var before []ast.Expr // the conditions of the cases before, negated and strict
	for _, c := range cases {
		parts := slices.Clone(before)
		if c.condition != nil {
			parts = append(parts, strict(c.condition))
			before = append(before, strict(ast.NegateCondition(c.condition)))
		}
		if err != nil {
			return nil, nil, err
		}
		if c.value == nil {
			continue
		}
		d, err := diffValueAST(c.value, variable)
		if err != nil {
			return nil, nil, err
		}
		one := pwCase{value: d}
		if len(parts) > 0 {
			one.condition = ast.NewConnective(ast.AndHead, parts...)
		}
		out = append(out, one)
	}
	return pwReduce(casesExpression(out), decideConstants), excluded, nil
}

// meetingText is the equation of the points where the two sides of a comparison are equal, solved
// for the variable when it is linear in it with a number as its coefficient.
func meetingText(left, right ast.Expr, variable string) string {
	text := ast.Format(ast.NewCall(ast.EqualHead, left, right))
	v := newDfEnv()
	dfTry(func() {
		c1, c0, ok := v.linearIn(v.sub(v.fromAST(left), v.fromAST(right)), variable)
		if !ok {
			return
		}
		if q, ok := c1.rat(); ok && q.Sign() != 0 {
			text = ast.Format(ast.NewCall(ast.EqualHead, ast.NewVariable(variable), v.constantAST(v.neg(v.mul(c0, v.inv(c1))))))
		}
	})
	return text
}
