package polynomial

import (
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strings"

	"ferratica/ast"
)

// Linear systems with derivatives of higher order: x'' = y, y'' = x. With new names for the derivatives
// below the highest one of each function, x_1 = x', the system is one of the first order
// (Kreyszig Sec. 4.1, Theorem 1). It is solved as such, and the answer has the functions that were
// asked for. The new names appear in no result and no message.

// dsolveSystemOrders is the highest order with which each function is differentiated in the equations.
func dsolveSystemOrders(residuals []ast.Expr, names []string, variable string) []int {
	orders := make([]int, len(names))
	for _, residual := range residuals {
		mapExprAST(residual, func(e ast.Expr) ast.Expr {
			if base, order, ok := matchDiffCall(e, variable); ok {
				for j, name := range names {
					if isDependentAtom(base, name, variable) {
						orders[j] = max(orders[j], order)
					}
				}
			}
			return e
		})
	}
	return orders
}

// dsolveSystemOfHigherOrder solves a system in which some function is differentiated more than once.
// ok is false for any other system, and for equations that dsolveSystemRead declines.
func dsolveSystemOfHigherOrder(equations, functions []string, variable string, conditions []string) (out *DSolveSystemSolution, ok bool, err error) {
	if len(equations) != len(functions) {
		return nil, false, nil
	}
	names := make([]string, len(functions))
	for j, f := range functions {
		if names[j], err = parseDependentFunctionName(f, variable); err != nil || names[j] == variable || containsString(names[:j], names[j]) {
			return nil, false, nil
		}
	}
	residuals := make([]ast.Expr, len(equations))
	all := variable + " " + strings.Join(names, " ") + " " + strings.Join(conditions, " ")
	for i, equation := range equations {
		if residuals[i], err = dsolveReadEquation(equation, names, variable); err != nil {
			return nil, false, nil
		}
		if holdsImpulse(residuals[i], variable) {
			return nil, false, nil // dsolveSystemRead says so
		}
		all += " " + ast.Format(residuals[i])
	}
	orders := dsolveSystemOrders(residuals, names, variable)
	highest := slices.Max(orders)
	if highest < 2 {
		return nil, false, nil
	}

	// states[j][k] stands for the derivative of order k of function j.
	states := make([][]string, len(names))
	wide := slices.Clone(names)
	var links []string
	var renamed []string // each new name and what it stands for
	for j, name := range names {
		states[j] = []string{name}
		for k := 1; k < orders[j]; k++ {
			state := dsolveFreshSymbol(all, fmt.Sprintf("dsn%dd%d", j, k))
			links = append(links, fmt.Sprintf("diff(%s(%s),%s) = %s(%s)", states[j][k-1], variable, variable, state, variable))
			states[j] = append(states[j], state)
			wide = append(wide, state)
			renamed = append(renamed, state, name+strings.Repeat("'", k))
		}
	}
	plainNames := func(err error) error { return errors.New(strings.NewReplacer(renamed...).Replace(err.Error())) }
	if len(wide) > dsolveSystemMaxSize {
		return nil, true, fmt.Errorf("the system has %d equations when it is written with first derivatives only; more than %d are not solved here", len(wide), dsolveSystemMaxSize)
	}
	system := make([]string, 0, len(wide))
	for _, residual := range residuals {
		first := mapExprAST(residual, func(e ast.Expr) ast.Expr {
			base, order, ok := matchDiffCall(e, variable)
			if !ok {
				return e
			}
			for j, name := range names {
				if !isDependentAtom(base, name, variable) {
					continue
				}
				if order < len(states[j]) {
					return ast.NewCall(states[j][order], ast.NewVariable(variable))
				}
				last := states[j][len(states[j])-1]
				return ast.NewCall("diff", ast.NewCall(last, ast.NewVariable(variable)), ast.NewVariable(variable))
			}
			return e
		})
		system = append(system, ast.Format(first)+" = 0")
	}
	system = append(system, links...)

	given := make([]string, len(conditions))
	for i, raw := range conditions {
		given[i] = raw
		for j, name := range names {
			c, err := ParseODEConditionString(raw, name)
			if err != nil {
				continue
			}
			if c.Order >= max(orders[j], 1) {
				return nil, true, fmt.Errorf("the condition %q is on a derivative of order %d of %s, which the equations determine", raw, c.Order, name)
			}
			given[i] = states[j][c.Order] + "(" + c.Point + ") = " + c.Value
		}
	}
	whole, err := DSolveLinearSystemString(system, wide, variable, given)
	if err != nil {
		return nil, true, plainNames(err)
	}

	out = &DSolveSystemSolution{Type: whole.Type, Order: highest, Functions: names,
		Solutions: whole.Solutions[:len(names)], Constants: whole.Constants, Conditions: whole.Conditions}
	tidy := func(solutions []string, ok bool) {
		if ok && dsolveSystemCheck(residuals, names, variable, solutions) == nil {
			out.Solutions = solutions
		}
	}
	if len(conditions) == 0 {
		tidy(dsolveSystemPlainBasis(out.Solutions, whole.Constants, variable))
	} else {
		tidy(dsolveSystemPlainTerms(out.Solutions, whole.Constants, variable))
	}
	if err := dsolveSystemCheck(residuals, names, variable, out.Solutions); err != nil {
		return nil, true, err
	}
	return out, true, nil
}

// dsBasisTerm is constant*function, with every factor without the variable in constant.
type dsBasisTerm struct{ constant, function string }

// dsBasisTerms splits a sum into its terms.
func dsBasisTerms(text, variable string) ([]dsBasisTerm, bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, false
	}
	var out []dsBasisTerm
	for _, term := range dsolveAdditiveTermsAST(parsed) {
		constant, function := "1", []string{}
		var split func(e ast.Expr, below bool) bool
		split = func(e ast.Expr, below bool) bool {
			switch n := e.(type) {
			case *ast.UnaryExpr:
				if n.Op == ast.UnaryMinus {
					constant = "-(" + constant + ")"
				}
				return split(n.Expr, below)
			case *ast.BinaryExpr:
				if n.Op == ast.BinaryMul {
					return split(n.Left, below) && split(n.Right, below)
				}
				if n.Op == ast.BinaryDiv {
					return split(n.Left, below) && split(n.Right, !below)
				}
			}
			switch {
			case !containsVariable(e, variable) && below:
				constant = "(" + constant + ")/(" + ast.Format(e) + ")"
			case !containsVariable(e, variable):
				constant = "(" + constant + ")*(" + ast.Format(e) + ")"
			case below:
				return false
			default:
				function = append(function, ast.Format(e))
			}
			return true
		}
		if !split(term, false) {
			return nil, false
		}
		slices.Sort(function)
		out = append(out, dsBasisTerm{constant, strings.Join(function, "*")})
	}
	return out, true
}

// dsBasisLeadingRat is a fraction in parentheses that starts a product: (1/8)*sqrt(3).
var dsBasisLeadingRat = regexp.MustCompile(`^\((\d+/\d+)\)\*`)

// dsBasisSum writes the terms, with the constants simplified and divided by scale.
func dsBasisSum(terms []dsBasisTerm, scale string) (string, bool) {
	var signed []dsSigned
	for _, term := range terms {
		constant, err := SimplifyExactString("(" + term.constant + ")/(" + scale + ")")
		if err != nil {
			return "", false
		}
		if constant == "0" {
			continue
		}
		one := dsSigned{body: constant}
		if rest, ok := strings.CutPrefix(constant, "-"); ok {
			if e, err := parseStandaloneExpr(constant); err == nil && len(dsolveAdditiveTermsAST(e)) == 1 {
				one = dsSigned{negative: true, body: rest}
			}
		}
		switch {
		case term.function != "" && one.body == "1":
			one.body = term.function
		case term.function != "":
			one.body = dsolveProductText(one.body, term.function)
			if e, err := parseStandaloneExpr(constant); err == nil {
				if r, ok := evalNumericRat(e); ok && !r.IsInt() { // 1/2*cos(t), without parentheses
					one.body = strings.TrimPrefix(constant, "-") + "*" + term.function
				}
			}
		}
		one.body = dsBasisLeadingRat.ReplaceAllString(one.body, "$1*")
		signed = append(signed, one)
	}
	if len(signed) == 0 {
		return "0", true
	}
	return dsSignedSum(signed), true
}

// dsolveSystemPlainTerms simplifies the constant factor of each term of solutions without
// arbitrary constants.
func dsolveSystemPlainTerms(solutions, constants []string, variable string) ([]string, bool) {
	if len(constants) > 0 {
		return nil, false
	}
	out := make([]string, len(solutions))
	for i, s := range solutions {
		terms, ok := dsBasisTerms(s, variable)
		if !ok {
			return nil, false
		}
		if out[i], ok = dsBasisSum(terms, "1"); !ok {
			return nil, false
		}
	}
	return out, true
}

// dsolveSystemPlainBasis chooses the constants of a general solution anew, so that each has the factor 1
// in the first function in which it occurs, and the one with the cosine comes before the one with the
// sine: x = C1*exp(t) + C2*exp(-t) + C3*cos(t) + C4*sin(t).
func dsolveSystemPlainBasis(solutions, constants []string, variable string) ([]string, bool) {
	none := map[string]string{}
	for _, c := range constants {
		none[c] = "0"
	}
	columns := make([][][]dsBasisTerm, len(constants)) // by constant, then function
	rest := make([]string, len(solutions))
	for i, s := range solutions {
		var err error
		if rest[i], err = SubsExprString(s, none); err != nil {
			return nil, false
		}
		parsed, err := parseStandaloneExpr(s)
		if err != nil {
			return nil, false
		}
		for j, c := range constants {
			coefficient, _, ok := affineInSymbol(parsed, c)
			if !ok {
				return nil, false
			}
			text := ast.Format(dsolveFoldConstants(rewriteNeutralElements(coefficient)))
			terms, ok := dsBasisTerms(text, variable)
			if !ok {
				return nil, false
			}
			if text == "0" {
				terms = nil
			}
			columns[j] = append(columns[j], terms)
		}
	}
	lead := make([]string, len(constants))
	texts := make([][]string, len(constants))
	for j, column := range columns {
		first := slices.IndexFunc(column, func(terms []dsBasisTerm) bool { return len(terms) > 0 })
		if first < 0 || len(column[first]) != 1 {
			return nil, false
		}
		lead[j] = column[first][0].function
		for _, terms := range column {
			text, ok := dsBasisSum(terms, column[first][0].constant)
			if !ok {
				return nil, false
			}
			texts[j] = append(texts[j], text)
		}
	}
	for j := 0; j+1 < len(lead); j++ {
		if strings.Contains(lead[j], "sin(") && strings.Replace(lead[j], "sin(", "cos(", 1) == lead[j+1] {
			lead[j], lead[j+1] = lead[j+1], lead[j]
			texts[j], texts[j+1] = texts[j+1], texts[j]
		}
	}
	out := make([]string, len(solutions))
	for i := range solutions {
		var signed []dsSigned
		for j, c := range constants {
			part := dsSystemTimesConstant(c, texts[j][i])
			if body, ok := strings.CutPrefix(part, "-"); ok {
				signed = append(signed, dsSigned{negative: true, body: body})
			} else if part != "" && texts[j][i] != "0" {
				signed = append(signed, dsSigned{body: part})
			}
		}
		out[i] = dsSignedSum(signed)
		if particular := dsolveTidySide(rest[i], variable); !symbolicIsZero(particular) {
			out[i] = dsolveJoinSum(out[i], particular)
		}
	}
	return out, true
}
