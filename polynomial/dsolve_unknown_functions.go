package polynomial

import (
	"errors"
	"fmt"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// Linear equations of the first order with functions that are only named: y' + p(t)*y = q(t)
// (Kreyszig Sec. 1.5, eq. (4)). With P an antiderivative of p,
//
//	y = exp(-P)*(C1 + int(q*exp(P), t)),
//
// and with a condition y(t0) = y0 both integrals run from t0. An integral that the engine cannot
// write without the unknown function stays int(p(t), t), or int(p(tau), tau, 0, t) between limits.

// holdsUnknownFunction reports a call, with the variable in it, of a function without a definition.
func holdsUnknownFunction(e ast.Expr, variable string) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && diffUndefinedFunction(call.Callee.Name) && containsVariable(call, variable) {
			found = true
		}
		return n
	})
	return found
}

// dsolveUnknownFunctions solves a linear equation of the first order whose coefficients or right
// side hold unknown functions. ok is false for any other equation.
func dsolveUnknownFunctions(residual ast.Expr, depName, variable string, conditions []ODECondition) (out *DSolveSolution, ok bool, err error) {
	used := identifiersIn(ast.Format(residual), depName, variable)
	y0, y1 := unusedSymbol("Y_0", used), unusedSymbol("Y_1", used)
	values := []ast.Expr{ast.NewVariable(y0), ast.NewVariable(y1)}
	plain, err := dsolveSubstituteSolution(residual, depName, variable, &values)
	if err != nil || len(values) != 2 || !holdsUnknownFunction(plain, variable) {
		return nil, false, nil
	}
	lead, rest, linear := affineInSymbol(plain, y1)
	if !linear || containsSymbolName(lead, y0) {
		return nil, false, nil
	}
	coefficient, free, linear := affineInSymbol(rest, y0)
	if !linear || containsSymbolName(free, y0) {
		return nil, false, nil
	}
	quotient := func(e ast.Expr) (string, error) {
		return dsolveSimplifyUnknown(ast.NewDiv(e, lead), variable)
	}
	p, errP := quotient(coefficient)
	q, errQ := quotient(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: free})
	if errP != nil || errQ != nil {
		return nil, false, nil
	}

	out = &DSolveSolution{Type: "first_order_linear", Order: 1, Constants: []string{dsolveConst}}
	constant, lower := dsolveConst, ""
	switch {
	case len(conditions) > 1:
		return nil, true, fmt.Errorf("the general solution has 1 arbitrary constant(s) and %d condition(s) were given", len(conditions))
	case len(conditions) == 1 && conditions[0].Order != 0:
		return nil, true, fmt.Errorf("with unknown functions in the equation only a condition on %s itself is supported", depName)
	case len(conditions) == 1:
		constant, lower, out.Constants = plainForm(conditions[0].Value), plainForm(conditions[0].Point), nil
	}

	taken := map[string]bool{variable: true, depName: true}
	for _, text := range []string{ast.Format(plain), constant, lower} {
		for _, name := range symbolNamesOfText(text) {
			taken[name] = true
		}
	}
	outer := dsolveFreeName(taken, "tau", "sigma", "xi")
	inner := dsolveFreeName(taken, "s", "r", "eta")
	integrals := dsolveLinearIntegrals{variable: variable, lower: lower}
	decay, err := integrals.exp(p, variable, inner, true)
	if err != nil {
		return nil, true, err
	}
	tail := constant
	if q != "0" {
		at, integrand := variable, q
		if lower != "" {
			at = outer
			if integrand, err = SubsExprString(q, map[string]string{variable: outer}); err != nil {
				return nil, true, err
			}
		}
		grow, err := integrals.exp(p, at, inner, false)
		if err != nil {
			return nil, true, err
		}
		product := dsolveProductText(integrand, grow)
		if parsed, err := parseStandaloneExpr(product); err == nil && !strings.Contains(grow, "exp(") && grow != "1" { // (q(t)/t)*t
			if simple, err := dsolveSimplifyUnknown(parsed, at); err == nil {
				product = simple
			}
		}
		integral := "int(" + product + ", " + at
		if lower != "" {
			integral += ", " + lower + ", " + variable
		}
		if integral += ")"; constant == "0" {
			tail = integral
		} else {
			tail = dsolveJoinSum(constant, integral)
		}
	}
	solution := dsolveProductText(decay, tail)
	if q == "0" {
		solution = dsolveProductText(tail, decay)
	}
	if err := dsolveCheckIntegralSolution(residual, depName, variable, solution, conditions); err != nil {
		return nil, true, err
	}
	out.Solutions = []string{solution}
	if _, constantLead := evalNumericRat(lead); !constantLead {
		out.ValidWhere = append(out.ValidWhere, plainForm(ast.Format(lead))+" != 0")
	}
	return out, true, nil
}

// dsolveSimplifyUnknown simplifies an expression with the calls of unknown functions as symbols.
func dsolveSimplifyUnknown(e ast.Expr, variable string) (string, error) {
	atoms := newDSolveOpaqueAtoms(variable, ast.Format(e))
	simple, err := SimplifyAutoString(ast.Format(atoms.hide(e)))
	if err != nil {
		return "", err
	}
	calls := map[string]string{}
	for call, name := range atoms.names {
		calls[name] = "(" + call + ")"
	}
	simple, err = SubsExprString(simple, calls)
	return dsolveTidySide(simple, variable), err
}

// dsolveFreeName is the first of the names that the equation does not use; it is then taken.
func dsolveFreeName(taken map[string]bool, names ...string) string {
	for _, name := range names {
		if !taken[name] {
			taken[name] = true
			return name
		}
	}
	for i := 1; ; i++ {
		if name := fmt.Sprintf("%s%d", names[0], i); !taken[name] {
			taken[name] = true
			return name
		}
	}
}

// dsolveProductText is a*b with parentheses around a factor that is a sum or a quotient.
func dsolveProductText(a, b string) string {
	factor := func(text string, last bool) string {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return "(" + text + ")"
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub || n.Op == ast.BinaryDiv {
				return "(" + text + ")"
			}
		case *ast.UnaryExpr:
			if last {
				return "(" + text + ")"
			}
		}
		return text
	}
	switch {
	case a == "1":
		return b
	case b == "1":
		return a
	}
	return factor(a, false) + "*" + factor(b, true)
}

// dsolveLinearIntegrals writes integrals from lower, or without limits when lower is "".
type dsolveLinearIntegrals struct{ variable, lower string }

// exp is exp(I), or exp(-I) for decay, with I the integral of f, a function of the variable, up to the
// name upper; bound is the variable of integration of an integral that stays unevaluated between limits.
func (d dsolveLinearIntegrals) exp(f, upper, bound string, decay bool) (string, error) {
	parsed, err := parseStandaloneExpr(f)
	if err != nil {
		return "", err
	}
	if f == "0" {
		return "1", nil
	}
	sign := ""
	if decay {
		sign = "-"
	}
	if holdsUnknownFunction(parsed, d.variable) {
		if d.lower == "" {
			return "exp(" + sign + "int(" + f + ", " + d.variable + "))", nil
		}
		inside, err := SubsExprString(f, map[string]string{d.variable: bound})
		if err != nil {
			return "", err
		}
		return "exp(" + sign + "int(" + inside + ", " + bound + ", " + d.lower + ", " + upper + "))", nil
	}
	result, err := integrateStringSentinel(f, d.variable)
	if err != nil || isNonElementaryOutputString(result) || strings.Contains(result, "int(") {
		return "", fmt.Errorf("the integral of %s could not be found", f)
	}
	at := func(text, point string) (string, error) {
		return SubsExprString(text, map[string]string{d.variable: "(" + point + ")"})
	}
	if d.lower != "" {
		start, err := at(result, d.lower)
		if err != nil {
			return "", err
		}
		if v, ok := dsolveNumericValue(start, d.variable, dsolveGenericBindings(d.variable, start)); !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
			return "", fmt.Errorf("the equation is singular at %s = %s", d.variable, d.lower)
		}
	}
	var text string
	if strings.Contains(result, "log(") { // exp(-log(t)) is 1/t
		if text, err = SimplifyAutoString("exp(" + sign + "(" + result + "))"); err != nil {
			return "", err
		}
		if d.lower != "" {
			start, errStart := at(text, d.lower)
			end, errEnd := at(text, upper)
			if err := errors.Join(errStart, errEnd); err != nil {
				return "", err
			}
			if text, err = SimplifyAutoString("(" + end + ")/(" + start + ")"); err != nil {
				return "", err
			}
		}
		return dsolveTidySide(text, upper), nil
	}
	if d.lower != "" {
		start, errStart := at(result, d.lower)
		end, errEnd := at(result, upper)
		if err := errors.Join(errStart, errEnd); err != nil {
			return "", err
		}
		result = "(" + end + ") - (" + start + ")"
	}
	if text, err = SimplifyAutoString(sign + "(" + result + ")"); err != nil {
		return "", fmt.Errorf("the integral of %s could not be found", f)
	}
	return "exp(" + dsolveTidySide(text, upper) + ")", nil
}

// dsolveCheckIntegralSolution puts a solution with unevaluated integrals into the equation and the
// conditions. The integrals and the unknown functions stand as symbols of their own; the derivative of an integral
// is its integrand at the upper limit.
func dsolveCheckIntegralSolution(residual ast.Expr, depName, variable, solution string, conditions []ODECondition) error {
	parsed, err := parseStandaloneExpr(solution)
	if err != nil {
		return err
	}
	atoms := newDSolveOpaqueAtoms(variable, solution, ast.Format(residual))
	value := atoms.hide(parsed)
	derivative, err := differentiateStandaloneRealAST(value, variable)
	if err != nil {
		return err
	}
	for i := 0; i < len(atoms.integrals); i++ { // hiding an integrand can add integrals; those do not occur in value
		integral := atoms.integrals[i]
		slope, err := differentiateStandaloneRealAST(value, integral.name)
		if err != nil {
			return err
		}
		if text := ast.Format(slope); text == "0" {
			continue
		}
		derivative = ast.NewAdd(derivative, ast.NewMul(slope, atoms.hide(integral.integrand)))
	}
	values := []ast.Expr{value, derivative}
	substituted, err := dsolveSubstituteSolution(residual, depName, variable, &values)
	if err != nil {
		return err
	}
	if zero, err := SimplifyAutoString(ast.Format(atoms.hide(substituted))); err != nil || zero != "0" {
		return fmt.Errorf("internal check failed: %s = %s does not satisfy the equation", depName, solution)
	}
	for _, c := range conditions {
		at, err := SubsExprString(solution, map[string]string{variable: "(" + c.Point + ")"})
		if err != nil {
			return err
		}
		start, err := parseStandaloneExpr(at)
		if err != nil {
			return err
		}
		start = mapExprAST(start, func(e ast.Expr) ast.Expr { // an integral over an interval of length 0
			if call, ok := e.(*ast.CallExpr); ok && call.Callee != nil && call.Callee.Name == "int" && len(call.Args) == 4 &&
				symbolicIsZero("("+ast.Format(call.Args[2])+") - ("+ast.Format(call.Args[3])+")") {
				return zeroExprAST()
			}
			return e
		})
		if zero, err := SimplifyAutoString("(" + ast.Format(start) + ") - (" + c.Value + ")"); err != nil || zero != "0" {
			return fmt.Errorf("internal check failed: %s = %s does not satisfy %s(%s) = %s", depName, solution, depName, c.Point, c.Value)
		}
	}
	return nil
}

// dsolveOpaqueAtoms gives a symbol to each integral and each call of an unknown function.
type dsolveOpaqueAtoms struct {
	variable  string
	names     map[string]string // the text of a call to its symbol
	used      map[string]bool   // the names that are taken
	integrals []dsolveOpaqueIntegral
}

// newDSolveOpaqueAtoms gives symbols that occur in none of the texts, which are all that will be hidden.
func newDSolveOpaqueAtoms(variable string, texts ...string) dsolveOpaqueAtoms {
	used := identifiersIn(texts...)
	used[variable] = true
	return dsolveOpaqueAtoms{variable: variable, names: map[string]string{}, used: used}
}

type dsolveOpaqueIntegral struct {
	name      string
	integrand ast.Expr // at the upper limit, the variable
}

func (a *dsolveOpaqueAtoms) hide(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: a.hide(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: a.hide(n.Left), Right: a.hide(n.Right)}
	case *ast.CallExpr:
		if n.Callee == nil {
			return e
		}
		integral := n.Callee.Name == "int"
		if !containsVariable(n, a.variable) {
			return e
		}
		if !integral && !diffUndefinedFunction(n.Callee.Name) {
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = a.hide(arg)
			}
			return ast.NewCall(n.Callee.Name, args...)
		}
		key := ast.Format(n)
		if name, ok := a.names[key]; ok {
			return ast.NewVariable(name)
		}
		name := unusedSymbol(fmt.Sprintf("Z_%d", len(a.names)+1), a.used)
		a.names[key] = name
		if integral {
			integrand := n.Args[0]
			if len(n.Args) == 4 {
				if bound, ok := n.Args[1].(*ast.Symbol); ok {
					integrand = mapExprAST(integrand, func(m ast.Expr) ast.Expr {
						if s, ok := m.(*ast.Symbol); ok && s.Name == bound.Name {
							return ast.NewVariable(a.variable)
						}
						return m
					})
				}
			}
			a.integrals = append(a.integrals, dsolveOpaqueIntegral{name, integrand})
		}
		return ast.NewVariable(name)
	}
	return e
}
