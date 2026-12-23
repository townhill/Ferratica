package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Equations with functions by cases.
//
// lhs - rhs is written as one list of cases (pwLift). The equation of each value is solved by the
// solver, and a solution counts when the condition of its case holds at it and those of the cases
// before fail. A condition that is not decided, because of a symbol or of the integer parameter of a
// family, stays beside the solution. Every case must be solved: a list with a case missing would not be
// the solutions of the equation.
//
// The conditions are inequalities, so the solutions are the real ones as soon as a case has one: |x| = 2
// has 2 and -2, and not the circle of complex numbers of that size.

// solveStepNames are the functions that solve writes by cases when it has no other method.
var solveStepNames = []string{"abs", "sign", "max", "min", "heaviside"}

// equationDifference is lhs - rhs, or lhs when rhs is 0.
func equationDifference(equation string) (ast.Expr, error) {
	text, err := nsolveEquationText(equation)
	if err != nil {
		return nil, err
	}
	return parseStandaloneExpr(text)
}

// solveByCases solves e = 0 for the variable, e holding functions by cases.
func solveByCases(e ast.Expr, variable string) (out *SolveResult, err error) {
	if steps, ok := stepsAsCases(e, "max", "min", "heaviside"); ok {
		e = steps
	}
	withoutAssumptions([]string{variable}, func() { out, err = solveCases(e, variable) })
	return out, err
}

func solveCases(e ast.Expr, variable string) (*SolveResult, error) {
	if !containsVariable(e, variable) {
		return nil, fmt.Errorf("%w: the equation does not contain %s", ErrSolveDeclined, variable)
	}
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
	}
	out := &SolveResult{Solutions: []string{}, Parameters: []string{}, Conditions: []string{}}
	add := func(solution, condition string, member int64) {
		if i := slices.Index(out.Solutions, solution); i >= 0 {
			if condition == "" || out.Conditions[i] == condition {
				out.Conditions[i] = condition
				return
			}
			if out.Conditions[i] == "" {
				return
			}
		}
		out.Solutions = append(out.Solutions, solution)
		out.Conditions = append(out.Conditions, condition)
		out.members = append(out.members, member)
	}
	zeroCase := false
	for i, c := range cases {
		if c.value == nil {
			continue
		}
		if zero, err := solveDecideZero(ast.Format(c.value)); err == nil && zero {
			zeroCase = true
			continue
		}
		if !containsVariable(c.value, variable) {
			if !newPwEnv().neverZero(c.value) {
				return nil, fmt.Errorf("%w: whether %s is 0 is not decided", ErrSolveDeclined, ast.Format(c.value))
			}
			continue
		}
		found, err := SolveEquationString(ast.Format(c.value), variable)
		if err != nil {
			return nil, fmt.Errorf("in the case %s: %w", ast.Format(c.value), err)
		}
		for j, s := range found.Solutions {
			at, err := parseStandaloneExpr(s)
			if err != nil {
				return nil, err
			}
			own := ""
			if j < len(found.Conditions) {
				own = found.Conditions[j]
			}
			condition, holds, err := conditionAt(cases[:i+1], variable, at)
			if err != nil {
				return nil, err
			}
			if !holds {
				continue
			}
			add(s, joinConditions(own, condition), found.members[j])
			for _, p := range found.Parameters {
				if exprMentionsSymbol(at, p) && !slices.Contains(out.Parameters, p) {
					out.Parameters = append(out.Parameters, p)
				}
			}
		}
	}
	if zeroCase {
		points, err := zeroCells(e, variable)
		if err != nil {
			return nil, err
		}
		for _, p := range points {
			add(p, "", 0)
		}
	}
	sortRealSolutions(out)
	return out, nil
}

func joinConditions(a, b string) string {
	switch {
	case a == "":
		return b
	case b == "":
		return a
	}
	return a + " and " + b
}

// neverZero reports a value without the variable that is not 0.
func (v *dfEnv) neverZero(e ast.Expr) bool {
	nonzero := false
	dfTry(func() {
		u := v.fromAST(e)
		if u.isConstant() {
			re, im, ok := v.parts(u)
			nonzero = v.isReal(u) && v.sign(u) != 0 || ok && (v.sign(re) != 0 || v.sign(im) != 0)
		}
	})
	return nonzero || decideComparison(v, ast.NewCall(ast.EqualHead, e, zeroExprAST())) == pwFalse
}

// conditionAt says whether the last of the cases is the one that applies at variable = at: its
// condition holds there and the others fail. What is not decided is returned as text.
func conditionAt(cases []pwCase, variable string, at ast.Expr) (open string, holds bool, err error) {
	var parts []ast.Expr
	for i, c := range cases {
		if c.condition == nil {
			break
		}
		there := substituteSymbolAST(c.condition, variable, at)
		last := i == len(cases)-1
		reduced, truth := reduceCondition(there, decideConstants)
		switch {
		case truth == pwNone, last && truth == pwFalse, !last && truth == pwTrue:
			return "", false, nil
		case truth == pwOpen && !last:
			parts = append(parts, ast.NegateCondition(reduced))
		case truth == pwOpen:
			parts = append(parts, reduced)
		}
	}
	if len(parts) == 0 {
		return "", true, nil
	}
	for i, p := range parts {
		parts[i] = plainRelation(p)
	}
	whole, truth := reduceCondition(ast.NewConnective(ast.AndHead, parts...), decideConstants)
	switch truth {
	case pwTrue:
		return "", true, nil
	case pwFalse, pwNone:
		return "", false, nil
	}
	return ast.Format(whole), true, nil
}

// plainRelation writes a comparison with one symbol for that symbol: -a < 0 as a > 0, and 2*n*pi > 0 as
// n > 0.
func plainRelation(c ast.Expr) ast.Expr {
	sign, left, right, ok := ast.ComparisonParts(c)
	signs, known := map[string]int{
		ast.LessHead: dfNeg, ast.GreaterHead: dfPos, ast.EqualHead: dfNil, ast.NotEqualHead: dfNeg | dfPos,
		ast.LessEqualHead: dfNeg | dfNil, ast.GreaterEqualHead: dfPos | dfNil,
	}[sign]
	if !ok || !known {
		return c
	}
	out := c
	dfTry(func() {
		v := newPwEnv()
		gap := v.sub(v.fromAST(left), v.fromAST(right))
		names := map[string]bool{}
		gap.symbols(names)
		if len(names) != 1 {
			return
		}
		if plain, err := parseCondition(v.relation(gap, signs)); err == nil {
			out = plain
		}
	})
	return out
}

// zeroCells are the points of the line at which a case with the value 0 applies. It declines when one
// applies on an interval, all of which solves the equation.
func zeroCells(e ast.Expr, variable string) ([]string, error) {
	v := newPwEnv()
	line, why := cutLine(v, e, variable, dfRange{})
	if line == nil {
		return nil, fmt.Errorf("%w: a case is 0 = 0, and where it applies was not found: %s", ErrSolveDeclined, why)
	}
	var points []string
	for _, c := range line.cells {
		if c.value == nil || !v.isZeroValue(c.value) {
			continue
		}
		if c.isPoint() {
			points = append(points, v.format(c.at))
			continue
		}
		where := "every " + variable
		switch {
		case c.r.lo != nil && c.r.hi != nil:
			where += " between " + v.format(c.r.lo) + " and " + v.format(c.r.hi)
		case c.r.lo != nil:
			where += " > " + v.format(c.r.lo)
		case c.r.hi != nil:
			where += " < " + v.format(c.r.hi)
		}
		return nil, &solveRegionError{where}
	}
	return points, nil
}

// solveRegionError declines an equation that every number of an interval solves.
type solveRegionError struct{ where string }

func (e *solveRegionError) Error() string {
	return fmt.Sprintf("%v: %s is a solution, and a solution set that is a region is not supported", ErrSolveDeclined, e.where)
}

func (e *solveRegionError) Unwrap() error { return ErrSolveDeclined }

// sortRealSolutions puts the solutions in increasing order when every one is a real constant.
func sortRealSolutions(r *SolveResult) {
	v := newDfEnv()
	forms := make([]*dfForm, len(r.Solutions))
	order := make([]int, len(r.Solutions))
	if _, ok := dfTry(func() {
		for i, s := range r.Solutions {
			u, ok := v.readForm(s)
			if !ok || !u.isConstant() || !v.isReal(u) {
				v.fail("not a real constant")
			}
			forms[i], order[i] = u, i
		}
		slices.SortStableFunc(order, func(i, j int) int {
			gap := v.sub(forms[i], forms[j])
			s := v.sign(gap)
			if s == 0 && !gap.isZero() {
				v.fail("no order")
			}
			return s
		})
	}); !ok {
		return
	}
	sorted := SolveResult{}
	for _, i := range order {
		sorted.Solutions = append(sorted.Solutions, r.Solutions[i])
		sorted.Conditions = append(sorted.Conditions, r.Conditions[i])
		sorted.members = append(sorted.members, r.members[i])
	}
	if len(order) > 0 {
		r.Solutions, r.Conditions, r.members = sorted.Solutions, sorted.Conditions, sorted.members
	}
}

// ---- nsolve ----

// nsolveCasesRoots finds the roots of a function by cases whose values are polynomials: the real roots
// of each value at which its case applies.
func nsolveCasesRoots(e ast.Expr, variable string) (*NSolveResult, error) {
	cases, err := pwLift(e, decideConstants)
	if err != nil {
		return nil, err
	}
	f, err := numericFunctionWithSteps(ast.Format(e), variable)
	if err != nil {
		return nil, err
	}
	out := &NSolveResult{Method: NSolveMethodPolynomial, Iterations: -1}
	for i, c := range cases {
		if c.value == nil {
			continue
		}
		if !containsVariable(c.value, variable) {
			if newPwEnv().neverZero(c.value) {
				continue
			}
			return nil, fmt.Errorf("the case %s has no single roots", ast.Format(c.value))
		}
		exact, _ := SolveEquationString(ast.Format(c.value), variable)
		one, err := nsolvePolynomialRoots(c.value, ast.Format(c.value), variable)
		if err != nil {
			// A repeated root, say: the exact solutions, when they are real numbers.
			if one = realSolutionNumbers(exact); one == nil {
				return nil, fmt.Errorf("in the case %s: %w", ast.Format(c.value), err)
			}
		}
		for _, root := range one.Roots {
			if root.Im != 0 {
				continue // the conditions order real numbers
			}
			at := rootAsExact(root.Re, exact)
			open, holds, err := conditionAt(cases[:i+1], variable, at)
			if err != nil || open != "" {
				return nil, fmt.Errorf("whether the case %s applies at its root %s is not decided", ast.Format(c.value), nsolveNumber(root.Re))
			}
			if !holds || slices.ContainsFunc(out.Roots, func(r NSolveRoot) bool { return r == root }) {
				continue
			}
			residual := 0.0
			if value, err := f(root.Re); err == nil { // it may have none beside a root at the edge of a case
				residual = math.Abs(value)
			}
			out.addRoot(root, residual)
		}
	}
	if len(out.Roots) == 0 {
		return nil, fmt.Errorf("no case has a real root where it applies")
	}
	slices.SortFunc(out.Roots, func(a, b NSolveRoot) int {
		if a.Re < b.Re {
			return -1
		}
		return 1
	})
	return out, nil
}

// realSolutionNumbers is the solutions as numbers, nil when one of them is not a real number.
func realSolutionNumbers(exact *SolveResult) *NSolveResult {
	if exact == nil || len(exact.Parameters) > 0 {
		return nil
	}
	out := &NSolveResult{}
	for i, s := range exact.Solutions {
		x, err := NumericRealConstantString(s)
		if err != nil || exact.Conditions[i] != "" {
			return nil
		}
		out.Roots = append(out.Roots, NSolveRoot{Re: x})
	}
	return out
}

// rootAsExact is the exact solution next to a numeric root, so that a condition such as x < 1 is not
// decided by the rounding of the root, or else the number itself.
func rootAsExact(root float64, exact *SolveResult) ast.Expr {
	if exact != nil {
		for _, s := range exact.Solutions {
			if x, err := NumericRealConstantString(s); err == nil && math.Abs(x-root) <= 1e-12*math.Max(1, math.Abs(root)) {
				if e, err := parseStandaloneExpr(s); err == nil {
					return e
				}
			}
		}
	}
	return ast.NewNumberLiteral(new(big.Rat).SetFloat64(root))
}

// ---- hooks ----

// solveWithSteps is the second attempt of SolveEquationString: abs, sign, max, min and heaviside by
// cases. ok is false when the equation has none of them.
func solveWithSteps(equation, variable string) (out *SolveResult, ok bool, err error) {
	e, err := equationDifference(equation)
	if err != nil {
		return nil, false, nil
	}
	cases, ok := stepsAsCases(e, solveStepNames...)
	if !ok || !containsVariable(cases, variable) {
		return nil, false, nil
	}
	out, err = solveByCases(cases, variable)
	return out, true, err
}

var errNoCasesText = errors.New("no function by cases")

// casesDifference is lhs - rhs when the equation holds a function by cases.
func casesDifference(equation string) (ast.Expr, error) {
	if !textMayHoldCases(equation) || !HoldsCasesString(equation) {
		return nil, errNoCasesText
	}
	return equationDifference(strings.TrimSpace(equation))
}
