package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Linear differential equations with a right-hand side by cases.
//
// L[y] = g(t), where g is g_0, g_1, ... on the intervals between p_1 < p_2 < .... The solution y and its
// derivatives below the order n are continuous where the cases meet. So y = Q + the sum of w_k(t) over
// the p_k < t, with Q the general solution of L[Q] = g_0 and w_k the solution of L[w_k] = g_k - g_(k-1)
// that vanishes at p_k with its derivatives below n: each w_k starts without a jump, and beyond p_k the
// sum telescopes to g_k. The constants of the answer are those of Q.

func dsolveByCases(residual ast.Expr, depName, variable string, conditions []ODECondition) (*DSolveSolution, error) {
	decline := func(format string, args ...any) (*DSolveSolution, error) {
		return nil, fmt.Errorf("no solution by cases: "+format, args...)
	}
	onlySteps := !holdsCases(residual)
	if e, ok := stepsAsCases(residual, "heaviside"); ok {
		residual = e
	}
	if e, ok := stepsAsCases(residual, "abs", "sign", "max", "min"); ok {
		residual, onlySteps = e, false
	}
	if holdsCall(residual, func(c *ast.CallExpr) bool {
		return ast.IsPiecewiseCall(c) && slices.ContainsFunc(ast.PiecewiseCases(c), func(one ast.Case) bool {
			return one.Condition != nil && (containsVariable(one.Condition, depName) || exprMentionsSymbol(one.Condition, depName) || holdsCallNamed(one.Condition, depName))
		})
	}) {
		return decline("a condition depends on %s", depName)
	}
	v := newPwEnv()
	line, why := cutLine(v, residual, variable, dfRange{})
	if line == nil {
		return decline("%s", why)
	}
	cells := line.merged(true)
	for i := 0; i < len(cells); i += 2 {
		if cells[i].value == nil {
			return decline("the equation is undefined on an interval of %s", variable)
		}
	}
	first, err := dsolveLinearCell(cells[0].value, depName, variable, nil)
	if err != nil {
		return nil, err
	}
	n := first.Order
	forcing := make([]ast.Expr, len(cells))
	var coefficients []ast.Expr // of the first interval
	for i := 0; i < len(cells); i += 2 {
		if forcing[i], err = dsolveWithDerivatives(cells[i].value, depName, variable, n, -1); err != nil {
			return nil, err
		}
		for k := 0; k <= n; k++ {
			with, err := dsolveWithDerivatives(cells[i].value, depName, variable, n, k)
			if err != nil {
				return nil, err
			}
			a := ast.NewSub(with, forcing[i])
			if i == 0 {
				coefficients = append(coefficients, a)
			} else if !v.isZeroValue(ast.NewSub(a, coefficients[k])) {
				return decline("only the terms without %s can have cases", depName)
			}
		}
	}

	// The steps w_k, and their sums.
	points := make([]string, len(cells))
	steps, sums := make([]string, len(cells)), make([]string, len(cells))
	sums[0] = "0"
	var valid []string
	zero := func(point string) []ODECondition {
		start := make([]ODECondition, n)
		for k := range start {
			start[k] = ODECondition{Order: k, Point: point, Value: "0"}
		}
		return start
	}
	for i := 2; i < len(cells); i += 2 {
		at := cells[i-1].at
		points[i] = v.format(at)
		if !continuousBeyond(forcing[i-2], variable, dfRange{lo: at}) {
			return decline("%s was not shown to be continuous for all %s > %s", ast.Format(forcing[i-2]), variable, points[i])
		}
		change := ast.NewSub(cells[i].value, forcing[i-2])
		// With constant coefficients the step is a function of the time since p_k.
		shift := !slices.ContainsFunc(coefficients, func(a ast.Expr) bool { return !dfFreeOf(v, a, variable) })
		start := points[i]
		if shift {
			moved := splitOffsets(v, substituteSymbolAST(ast.NewSub(forcing[i], forcing[i-2]), variable,
				ast.NewAdd(ast.NewVariable(variable), v.constantAST(at))), variable)
			own, err := parseStandaloneExpr("-(" + ast.Format(forcing[0]) + ")+(" + plainForm(ast.Format(moved)) + ")")
			if err != nil {
				return nil, err
			}
			change, start = ast.NewAdd(cells[0].value, own), "0"
		}
		w, err := dsolveLinearCell(change, depName, variable, zero(start))
		if err != nil {
			return nil, err
		}
		steps[i] = plainForm(w.Solutions[0])
		if shift {
			if steps[i], err = SubsExprString(steps[i], map[string]string{variable: "(" + variable + "-(" + points[i] + "))"}); err != nil {
				return nil, err
			}
		}
		sums[i] = "(" + sums[i-2] + ")+(" + steps[i] + ")"
		valid = append(valid, w.ValidWhere...)
	}

	if len(conditions) > 0 {
		// A condition on y at a point of interval i is one on Q: y = Q + sums[i] there.
		given := slices.Clone(conditions)
		for j, c := range conditions {
			p, ok := v.readForm(c.Point)
			if !ok {
				return decline("the point %s could not be used", c.Point)
			}
			at := 0
			for i := 2; i < len(cells); i += 2 {
				gap := v.sub(p, cells[i-1].at)
				sign := 0
				if !gap.isZero() {
					if _, decided := dfTry(func() { sign = v.sign(gap) }); !decided || sign == 0 {
						return decline("whether %s is beyond %s is not known", c.Point, points[i])
					}
				} else if c.Order >= n {
					return decline("the derivative of order %d jumps at %s", c.Order, points[i])
				}
				if sign > 0 {
					at = i
				}
			}
			if at == 0 {
				continue
			}
			d := sums[at]
			for k := 0; k < c.Order; k++ {
				if d, err = DiffExprString(d, variable); err != nil {
					return nil, err
				}
			}
			if d, err = SubsExprString(d, map[string]string{variable: "(" + c.Point + ")"}); err != nil {
				return nil, err
			}
			given[j].Value = "(" + c.Value + ")-(" + d + ")"
			if simple, err := SimplifyExactString(given[j].Value); err == nil {
				given[j].Value = simple
			}
		}
		if first, err = dsolveLinearCell(cells[0].value, depName, variable, given); err != nil {
			return nil, err
		}
	}
	for _, c := range valid {
		if !slices.Contains(first.ValidWhere, c) {
			first.ValidWhere = append(first.ValidWhere, c)
		}
	}

	base := first.Solutions[0]
	homogeneous, particular, err := splitConstants(base, first.Constants)
	if err != nil {
		return nil, err
	}
	values := make([]string, len(cells))
	values[0] = particular
	for i := 2; i < len(cells); i += 2 {
		values[i] = plainForm("(" + particular + ")+(" + sums[i] + ")")
		whole := homogeneous + "+(" + values[i] + ")"
		if err := dsolveCheckSolution(cells[i].value, depName, variable, whole, nil); err != nil {
			return nil, err
		}
	}
	if len(cells) == 1 {
		return first, nil
	}
	var text string
	if onlySteps {
		text = base
		for i := 2; i < len(cells); i += 2 {
			text += " + heaviside(" + plainForm(variable+"-("+points[i]+")") + ")*(" + simplerArguments(steps[i]) + ")"
		}
		text = TidyDisplayString(text)
	} else {
		var cases []pwCase
		for i := 0; i < len(cells); i += 2 {
			value, err := parseStandaloneExpr(values[i])
			if err != nil {
				return nil, err
			}
			one := pwCase{value: value}
			if i+1 < len(cells) {
				one.condition = ast.NewCall(ast.LessHead, ast.NewVariable(variable), v.constantAST(cells[i+1].at))
			}
			cases = append(cases, one)
		}
		if text, err = pwText(casesExpression(joinCases(cases)), decideConstants); err != nil {
			return nil, err
		}
		if homogeneous != "0" {
			text = homogeneous + " + " + text
		}
	}
	first.Solutions, first.Singular = []string{text}, nil
	return first, nil
}

// dsolveLinearCell solves the equation of one interval. It declines an equation that is not of a linear
// class.
func dsolveLinearCell(residual ast.Expr, depName, variable string, conditions []ODECondition) (*DSolveSolution, error) {
	out, err := dsolveExplicitString(ast.Format(residual), depName, variable, conditions)
	if err != nil {
		return nil, fmt.Errorf("in the case %s = 0: %w", ast.Format(residual), err)
	}
	if !dsolveLinearFamily(out.Type) || len(out.Solutions) != 1 || out.Order < 1 {
		return nil, errors.New("no solution by cases: only a linear equation can have cases")
	}
	return out, nil
}

// dsolveWithDerivatives is the residual with 1 for the derivative of the order one, and 0 for y and the
// other derivatives.
func dsolveWithDerivatives(residual ast.Expr, depName, variable string, n, one int) (ast.Expr, error) {
	values := make([]ast.Expr, n+1)
	for k := range values {
		values[k] = zeroExprAST()
		if k == one {
			values[k] = ast.NewNumberLiteral(big.NewRat(1, 1))
		}
	}
	out, err := dsolveSubstituteSolution(residual, depName, variable, &values)
	if err != nil {
		return nil, err
	}
	if len(values) != n+1 {
		return nil, errors.New("no solution by cases: the order of the equation changes")
	}
	return foldNumbersAndSteps(out), nil
}

// splitConstants splits a solution, affine in its constants, into the part with them and the rest.
func splitConstants(solution string, constants []string) (homogeneous, rest string, err error) {
	if len(constants) == 0 {
		return "0", solution, nil
	}
	none := map[string]string{}
	for _, c := range constants {
		none[c] = "0"
	}
	if rest, err = SubsExprString(solution, none); err != nil {
		return "", "", err
	}
	rest = plainForm(rest)
	var parts []string
	for _, c := range constants {
		one := map[string]string{}
		for _, other := range constants {
			one[other] = "0"
		}
		one[c] = "1"
		with, err := SubsExprString(solution, one)
		if err != nil {
			return "", "", err
		}
		basis := plainForm("(" + with + ")-(" + rest + ")")
		if basis == "1" {
			parts = append(parts, c)
		} else {
			parts = append(parts, c+"*("+basis+")")
		}
	}
	return TidyDisplayString(strings.Join(parts, " + ")), rest, nil
}

// simplerArguments simplifies the arguments of the calls, exp(-(t - 1)) to exp(1 - t), and leaves the
// rest as it is.
func simplerArguments(text string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	return TidyDisplayString(ast.Format(mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || len(c.Args) != 1 {
			return n
		}
		argument, err := parseStandaloneExpr(plainForm(ast.Format(c.Args[0])))
		if err != nil {
			return n
		}
		return &ast.CallExpr{Callee: c.Callee, Args: []ast.Expr{argument}}
	})))
}

// dfFreeOf reports an expression whose value does not depend on the variable.
func dfFreeOf(v *dfEnv, e ast.Expr, variable string) bool {
	free := false
	dfTry(func() { free = !v.fromAST(e).hasSymbol(variable) })
	return free
}

// holdsCallNamed reports a call of the function.
func holdsCallNamed(e ast.Expr, name string) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool { return c.Callee != nil && c.Callee.Name == name })
}
