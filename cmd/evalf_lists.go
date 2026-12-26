package cmd

import (
	"errors"
	"fmt"
	"strings"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// The value of an expression with operations on lists at a point. They are calculated once, for all points,
// and that value holds where every part of the input has one and the conditions of the calculation hold. At
// another point the operations are calculated again with its numbers, or there is no value.

// listNeeds is what the calculated value of expr needs at a point.
type listNeeds struct {
	expr, variable string
	parts          []*polynomial.DigitsEvaluator
	conditions     []listCondition
}

// listCondition is a condition "x != 0" and its left side.
type listCondition struct {
	text string
	side *polynomial.DigitsEvaluator
	err  error
}

// listNeedDigits is enough to tell a value from 0: the evaluator raises its precision until it has them.
const listNeedDigits = 5

// newListEvalEntry is the entry of expr, whose operations on lists gave calculated.
func newListEvalEntry(expr, variable string, calculated *polynomial.ListCalculation) evalEntry {
	entry := newEvalEntry(calculated.Text, variable)
	if len(calculated.Needs)+len(calculated.Conditions) == 0 {
		return entry
	}
	needs := &listNeeds{expr: expr, variable: variable}
	for _, part := range calculated.Needs {
		// A part that the evaluator does not read is in the value as well, and declined there.
		if side, err := polynomial.NewDigitsEvaluator(part, variable); err == nil {
			needs.parts = append(needs.parts, side)
		}
	}
	for _, condition := range calculated.Conditions {
		side, err := polynomial.NewDigitsEvaluator(conditionSide(condition), variable)
		needs.conditions = append(needs.conditions, listCondition{text: condition, side: side, err: err})
	}
	entry.lists = needs
	return entry
}

// conditionSide is the expression that a condition of a calculation, "x - 1 != 0", keeps from being 0.
func conditionSide(condition string) string { return strings.TrimSuffix(condition, " != 0") }

// check reports whether it has settled the point, with its value. Otherwise the calculated value holds there.
func (n *listNeeds) check(point evalPoint, digits int, tally *evalTally, unreadable, declined func(string) evalAnswerJSON) (evalAnswerJSON, bool) {
	undefined := func(reason string) (evalAnswerJSON, bool) {
		tally.undefined++
		return evalAnswerJSON{Error: reason}, true
	}
	for _, part := range n.parts {
		switch v := part.Eval(point.at, listNeedDigits); v.Kind {
		case polynomial.ValueUnbound:
			return unreadable(v.Err), true
		case polynomial.ValueUndefined:
			return undefined(v.Err)
		case polynomial.ValueUnsupported:
			return declined(v.Err), true
		}
	}
	fails := false
	for _, condition := range n.conditions {
		if condition.err != nil {
			return declined(fmt.Sprintf("the lists need %s: %v", condition.text, condition.err)), true
		}
		switch v := condition.side.Eval(point.at, listNeedDigits); {
		case v.Kind == polynomial.ValueUnbound:
			return unreadable(v.Err), true
		case v.Kind == polynomial.ValueUnsupported:
			return declined(fmt.Sprintf("the lists need %s: %s", condition.text, v.Err)), true
		case v.Kind == polynomial.ValueUndefined || v.Re == "0.0" && v.Im == "0.0":
			fails = true
		case v.Digits == 0:
			return declined(fmt.Sprintf("the lists need %s, which is not decided at this point", condition.text)), true
		}
	}
	if !fails {
		return evalAnswerJSON{}, false
	}
	calculated, err := polynomial.CalculateListsAt(n.expr, point.at)
	switch {
	case errors.Is(err, polynomial.ErrExactSingular) || errors.Is(err, polynomial.ErrUndefinedInput):
		return undefined("undefined: " + oneLine(err.Error()))
	case err != nil:
		return declined(oneLine(err.Error())), true
	case len(calculated.Conditions) > 0:
		return declined("the lists need " + strings.Join(calculated.Conditions, " and ")), true
	}
	return newEvalEntry(calculated.Text, n.variable).evaluate(point, digits, tally), true
}

// compiledNeeds are the needs of calculated lists for compile: programs whose value must be finite, and
// those whose value must also differ from 0.
type compiledNeeds struct{ finite, nonzero []*f64eval.Program }

func compileListNeeds(calculated []*polynomial.ListCalculation, vars []string) (needs compiledNeeds, err error) {
	for _, value := range calculated {
		for _, part := range value.Needs {
			program, err := f64eval.CompileStringWith(part, vars, compileElsewhere)
			if err != nil {
				return needs, err
			}
			needs.finite = append(needs.finite, program)
		}
		for _, condition := range value.Conditions {
			program, err := f64eval.CompileStringWith(conditionSide(condition), vars, compileElsewhere)
			if err != nil {
				return needs, fmt.Errorf("the lists need %s: %w", condition, err)
			}
			needs.nonzero = append(needs.nonzero, program)
		}
	}
	return needs, nil
}

func (n compiledNeeds) hold(point []float64) bool {
	for _, program := range n.finite {
		if v := program.Eval(point); v-v != 0 {
			return false
		}
	}
	for _, program := range n.nonzero {
		if v := program.Eval(point); v-v != 0 || v == 0 {
			return false
		}
	}
	return true
}
