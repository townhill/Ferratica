package polynomial

import (
	"errors"
	"fmt"
	"slices"
	"strings"

	"ferratica/ast"
)

// Iterated integrals: one definite integral after another, the innermost first, by the code of the
// `defint` command (DefiniteIntegrateReport).
//
// The value of an inner integral is an expression in the outer variables. Where it holds only under
// a condition on one of them, that condition has to hold between the bounds of that variable, or the
// next integral would use the value outside its range. So the ranges of the outer variables are
// given to the inner integral as facts, and a condition that they do not settle declines the
// integral. A condition u != 0 is no obstacle where the zeros of u are a null set of the outer
// variables, which do not change an integral (definite_null_set.go).

// IntegrationRange is one integral of an iterated integral.
type IntegrationRange struct{ Variable, Lower, Upper string }

// IteratedIntegralStep is one integral of an iterated integral and its value.
type IteratedIntegralStep struct {
	Variable string
	Report   *DefiniteIntegralReport
}

// IteratedIntegralReport is the value of an iterated integral. Conditions and Convergence are those
// of DefiniteIntegralReport; Steps has one entry per variable, the innermost first, and ends with the
// first divergent one.
type IteratedIntegralReport struct {
	Value       string
	Conditions  []string
	Convergence string
	Steps       []IteratedIntegralStep
}

// IteratedIntegralError is a decline: the integral over Variable has no established value.
type IteratedIntegralError struct {
	Variable string
	Err      error
}

func (e *IteratedIntegralError) Error() string {
	return fmt.Sprintf("integrating over %s: %v", e.Variable, e.Err)
}

func (e *IteratedIntegralError) Unwrap() error { return e.Err }

// IntegrationRangeError is a list of ranges that is not an iterated integral.
type IntegrationRangeError struct{ message string }

func (e *IntegrationRangeError) Error() string { return e.message }

// IteratedIntegrateReport integrates expr over the ranges in order, the innermost first. A bound may
// use the variables of the later ranges. What the user has assumed about the other symbols is taken as
// given, as in DefiniteIntegrateReportWithTrace.
func IteratedIntegrateReport(expr string, ranges []IntegrationRange) (report *IteratedIntegralReport, err error) {
	var bound []string
	for _, r := range ranges {
		bound = append(bound, normalizeStandaloneVariable(r.Variable, "x"))
	}
	withoutAssumptions(bound, func() { report, err = iteratedIntegrate(expr, ranges) })
	return report, err
}

func iteratedIntegrate(expr string, ranges []IntegrationRange) (*IteratedIntegralReport, error) {
	facts, turned, err := iteratedRangeFacts(ranges)
	if err != nil {
		return nil, err
	}
	report := &IteratedIntegralReport{}
	v := newDfEnv()
	stated := newDfEnv() // the conditions of the steps so far, which every later step may use
	value := expr
	for i, r := range ranges {
		decline := func(format string, args ...any) error {
			return &IteratedIntegralError{r.Variable, fmt.Errorf(format, args...)}
		}
		text, variable, err := renameProblematicIntegrationParameter(value, r.Variable)
		if err != nil {
			return nil, &IteratedIntegralError{r.Variable, err}
		}
		given := append(append([]dfFact(nil), facts[i]...), stated.facts.assumed...)
		step, err := integrateBranching(text, variable, r.Lower, r.Upper, given, ranges[i+1:], 0)
		if err != nil {
			return nil, &IteratedIntegralError{r.Variable, err}
		}
		if variable != r.Variable && step.Antiderivative != "" {
			step.Antiderivative = definiteRenameVariable(step.Antiderivative, variable, r.Variable)
		}
		report.Steps = append(report.Steps, IteratedIntegralStep{r.Variable, step})
		value = step.Value
		// Conditions on a later variable.
		for _, f := range step.needs {
			outer := ""
			for _, later := range ranges[i+1:] {
				if f.u.hasSymbol(later.Variable) {
					outer = later.Variable
				}
			}
			if outer == "" {
				if why, ok := dfTry(func() { stated.assume(f.u, f.signs) }); !ok {
					return nil, decline("%s", why)
				}
				continue
			}
			if f.signs != dfNeg|dfPos {
				return nil, decline("the value holds only for %s, and that is not established for every %s between its bounds", v.relation(f.u, f.signs), outer)
			}
			region := newDfEnv()
			region.facts.set(append(append([]dfFact(nil), facts[i]...), stated.facts.assumed...))
			nonzero, ok := region.nullZeros(f.u, ranges[i+1:])
			if !ok {
				return nil, decline("the value holds only for %s, and that is not established for almost every %s between its bounds", v.relation(f.u, f.signs), outer)
			}
			for _, u := range nonzero {
				if why, ok := dfTry(func() { stated.requireNonzero(u) }); !ok {
					return nil, decline("%s", why)
				}
			}
		}
		if step.Convergence != "" {
			report.Convergence = step.Convergence
		}
		if step.Convergence != DefiniteDivergent {
			continue
		}
		// The outer integrals of an infinite value: its sign is turned by bounds in decreasing order.
		for j := i + 1; j < len(ranges); j++ {
			switch {
			case value == "undefined":
			case turned[j] == 0:
				return nil, decline("the integral diverges to %s, and the order of the bounds of %s is not known", value, ranges[j].Variable)
			case turned[j] < 0:
				value = map[string]string{"oo": "-oo", "-oo": "oo"}[value]
			}
		}
		break
	}
	_, report.Conditions = stated.conditions()
	report.Value = definiteEvaluableForm(value)
	return report, nil
}

// integrateBranching is one step of an iterated integral. When the integrand has cases that change at a
// point which lies between the bounds for some values of the later variables only, as in the integral of
// piecewise(1, x < y, 0) over 0 < x < 1 for 0 < y < 2, the value is one by cases itself.
func integrateBranching(expr, variable, lower, upper string, given []dfFact, later []IntegrationRange, depth int) (*DefiniteIntegralReport, error) {
	step, err := definiteIntegrateGiven(expr, variable, lower, upper, given, NoOpTracer{})
	var open *openOrderError
	if err == nil && slices.ContainsFunc(step.needs, func(f dfFact) bool {
		return f.signs != dfNeg|dfPos && slices.ContainsFunc(later, func(r IntegrationRange) bool { return f.u.hasSymbol(r.Variable) })
	}) {
		// The value holds on one side of a later variable only: abs(x - y) for x < y, say.
		if parsed, parseErr := parseStandaloneExpr(expr); parseErr == nil {
			if cases, ok := stepsAsCases(parsed, "abs", "sign"); ok {
				if byCases, casesErr := integrateBranching(ast.Format(cases), variable, lower, upper, given, later, depth); casesErr == nil {
					return byCases, nil
				}
			}
		}
	}
	if err != nil && !errors.As(err, &open) {
		if cases, ok := stepsRoute(expr); ok {
			if _, casesErr := definiteByCases(cases, variable, lower, upper, given, NoOpTracer{}); errors.As(casesErr, &open) {
				expr = ast.Format(cases)
			}
		}
	}
	if err == nil || depth >= iteratedMaxBranches || open == nil || open.gap == nil ||
		!slices.ContainsFunc(later, func(r IntegrationRange) bool { return open.gap.hasSymbol(r.Variable) }) {
		return step, err
	}
	var values [2]*DefiniteIntegralReport
	for i, sign := range []int{dfNeg, dfPos} {
		known := append(slices.Clone(given), dfFact{open.gap, sign})
		one, branchErr := integrateBranching(expr, variable, lower, upper, known, later, depth+1)
		if branchErr != nil || len(one.needs) > 0 || len(one.Conditions) > 0 || one.Convergence == DefiniteDivergent {
			return nil, err
		}
		values[i] = one
	}
	v := newDfEnv()
	out := &DefiniteIntegralReport{Method: DefiniteMethodCases, Convergence: values[0].Convergence}
	if out.Convergence == "" {
		out.Convergence = values[1].Convergence
	}
	out.Value = fmt.Sprintf("%s(%s, %s, %s)", ast.PiecewiseHead, values[0].Value, v.relation(open.gap, dfNeg), values[1].Value)
	if text, casesErr := MapCasesString(out.Value, func(value string) (string, error) { return value, nil }); casesErr == nil {
		out.Value = text
	}
	return out, nil
}

// iteratedMaxBranches bounds the cases of the value of one step.
const iteratedMaxBranches = 3

// definiteEvaluableForm folds the exact values in a constant that the float64 evaluator cannot
// compute as it is written: arcsin(1) is pi/2, and that evaluator has no value at a branch point.
func definiteEvaluableForm(value string) string {
	expr, err := parseStandaloneExpr(value)
	if err != nil {
		return value
	}
	if _, ok := dfNumeric(expr, nil); ok {
		return value
	}
	v := newDfEnv()
	u, ok := v.readForm(value)
	if !ok || !u.isConstant() {
		return value
	}
	if _, ok := dfNumeric(v.sumAST(u), nil); !ok {
		return value
	}
	return v.format(u)
}

func definiteRenameVariable(text, from, to string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return ""
	}
	renamed, _ := substituteSubexpressionAST(parsed, ast.NewVariable(from), ast.NewVariable(to))
	return ast.Format(renamed)
}

// iteratedRangeFacts checks the ranges. facts[i] is what is known while the integral of range i is
// taken: what the user has assumed about the symbols, and that each variable of the ranges after i lies
// strictly between its bounds, where the order of these is known. order[i] is 1 when the bounds of
// range i increase, -1 when they decrease, 0 when that is not known.
func iteratedRangeFacts(ranges []IntegrationRange) (facts [][]dfFact, order []int, err error) {
	bad := func(format string, args ...any) ([][]dfFact, []int, error) {
		return nil, nil, &IntegrationRangeError{fmt.Sprintf(format, args...)}
	}
	if len(ranges) == 0 {
		return bad("an iterated integral needs at least one variable with two bounds")
	}
	for i, r := range ranges {
		if !isStandaloneIdentifier(r.Variable) || r.Variable == "e" || r.Variable == "pi" || r.Variable == "i" {
			return bad("%q is not a variable name", r.Variable)
		}
		for _, bound := range []string{r.Lower, r.Upper} {
			if isInfiniteBound(bound) {
				continue
			}
			parsed, err := parseStandaloneExpr(bound)
			if err != nil {
				return bad("the bound %q of %s could not be read: %v", bound, r.Variable, err)
			}
			names := map[string]bool{}
			collectSymbolNames(parsed, names)
			for _, done := range ranges[:i+1] {
				if names[done.Variable] {
					return bad("a bound of %s uses %s, which is integrated by then", r.Variable, done.Variable)
				}
			}
		}
		for _, other := range ranges[:i] {
			if other.Variable == r.Variable {
				return bad("%s is integrated over twice", r.Variable)
			}
		}
	}
	facts = make([][]dfFact, len(ranges))
	order = make([]int, len(ranges))
	v := newDfEnv()
	dfTry(v.knowAssumptions)
	for i := len(ranges) - 1; i >= 0; i-- {
		facts[i] = append([]dfFact(nil), v.facts.list...)
		r := ranges[i]
		dfTry(func() {
			x := dfSymbolForm(r.Variable)
			var ends [2]*dfForm
			var infinite [2]int
			for k, bound := range []string{r.Lower, r.Upper} {
				if isInfiniteBound(bound) {
					infinite[k] = 1
					if strings.HasPrefix(strings.TrimSpace(bound), "-") {
						infinite[k] = -1
					}
					continue
				}
				end, ok := v.readForm(bound)
				if !ok {
					v.fail("a bound could not be used")
				}
				ends[k] = end
			}
			switch {
			case infinite[0] == 0 && infinite[1] == 0:
				order[i] = v.sign(v.sub(ends[1], ends[0]))
			case infinite[0] != infinite[1]:
				order[i] = 1
				if infinite[0] > 0 || infinite[1] < 0 {
					order[i] = -1
				}
			}
			if order[i] == 0 {
				return
			}
			if order[i] < 0 {
				ends[0], ends[1] = ends[1], ends[0]
			}
			if ends[0] != nil {
				v.know(v.sub(x, ends[0]), dfPos)
			}
			if ends[1] != nil {
				v.know(v.sub(ends[1], x), dfPos)
			}
		})
	}
	return facts, order, nil
}
