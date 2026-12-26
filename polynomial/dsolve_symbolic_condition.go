package polynomial

import (
	"fmt"
	"math/cmplx"
	"slices"

	"ferratica/ast"
)

// A condition with symbols, y(0) = y0, on a solution with one constant. solve declines the equation for
// the constant, because it checks its candidates with numbers. Here the constant is found by undoing the
// solution one operation at a time, and the result is accepted when it satisfies the equation and the
// condition identically in the symbols: the simplifier reduces both differences to 0, and they vanish at
// points where every symbol takes both signs (sqrt(y0^2) = y0 fails there).

// dsolveSymbolicCondition imposes one condition on y itself on the solution branch. needs lists what must
// not vanish: the divisors with symbols of the equation and of the solution.
func dsolveSymbolicCondition(residual ast.Expr, branch, constant string, c ODECondition, depName, variable string) (solution string, needs []string, err error) {
	at, err := SubsExprString(branch, map[string]string{variable: "(" + c.Point + ")"})
	if err != nil {
		return "", nil, err
	}
	label := fmt.Sprintf("%s(%s) = %s", depName, c.Point, c.Value)
	err = fmt.Errorf("the constant of %s could not be found from %s", branch, label)
	for _, value := range dsolveInvertedConstant("("+at+") - ("+c.Value+")", constant) {
		text, subsErr := SubsExprString(branch, map[string]string{constant: "(" + value + ")"})
		if subsErr != nil {
			continue
		}
		if simple, simpleErr := SimplifyAutoString(text); simpleErr == nil {
			text = dsolveQuotientText(simple, variable)
		}
		if !dsolveSatisfiesIdentically(residual, text, c, depName, variable) {
			err = fmt.Errorf("no solution of the form %s satisfies %s for every value of the symbols", branch, label)
			continue
		}
		return text, dsolveSymbolDivisors(residual, text, depName, variable), nil
	}
	return "", nil, err
}

// dsolveHasSymbols reports a condition with symbols in it.
func dsolveHasSymbols(c ODECondition) bool {
	return len(symbolNamesOfText(c.Point)) > 0 || len(symbolNamesOfText(c.Value)) > 0
}

// dsolveSatisfiesIdentically reports that the solution satisfies the equation and the condition for
// all values of the symbols.
func dsolveSatisfiesIdentically(residual ast.Expr, solution string, c ODECondition, depName, variable string) bool {
	parsed, err := parseStandaloneExpr(solution)
	if err != nil {
		return false
	}
	values := []ast.Expr{parsed}
	substituted, err := dsolveSubstituteSolution(residual, depName, variable, &values)
	if err != nil {
		return false
	}
	at, err := SubsExprString(solution, map[string]string{variable: "(" + c.Point + ")"})
	if err != nil {
		return false
	}
	for _, difference := range []string{ast.Format(substituted), "(" + at + ") - (" + c.Value + ")"} {
		if !dsolveVanishes(difference, variable) || !dsolveExprIsZero(difference, variable) {
			return false
		}
	}
	return true
}

// dsolveVanishes evaluates text at points where the symbols and the variable take both signs, and
// reports that it is 0 wherever it has a value, at three points or more.
func dsolveVanishes(text, variable string) bool {
	generic := dsolveGenericBindings("", text)
	names := make([]string, 0, len(generic))
	for name := range generic {
		names = append(names, name)
	}
	slices.Sort(names)
	found := 0
	for k := range 8 {
		point := map[string]complex128{}
		for i, name := range names {
			sign := 1.0
			if (k>>(i%3))&1 == 1 {
				sign = -1
			}
			point[name] = complex(sign*(cmplx.Abs(generic[name])+0.37*float64(k)), 0)
		}
		v, ok := dsolveNumericValue(text, variable, point)
		if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
			continue
		}
		if cmplx.Abs(v) > 1e-9 {
			return false
		}
		found++
	}
	return found >= 3
}

// dsolveQuotientText writes a quotient with its divisor as dsolveDivisorText:
// y0*exp(t)/(1 - y0 + y0*exp(t)).
func dsolveQuotientText(text, variable string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	quotient, ok := parsed.(*ast.BinaryExpr)
	if !ok || quotient.Op != ast.BinaryDiv {
		return text
	}
	numerator := dsolveTidySide(ast.Format(quotient.Left), variable)
	if top, err := parseStandaloneExpr(numerator); err == nil {
		if sum, ok := top.(*ast.BinaryExpr); ok && (sum.Op == ast.BinaryAdd || sum.Op == ast.BinarySub) {
			numerator = "(" + numerator + ")"
		}
	}
	return numerator + "/(" + dsolveDivisorText(quotient.Right, variable) + ")"
}

// dsolveDivisorText writes a sum with the terms in which the variable does not occur first, and the
// positive ones before the others.
func dsolveDivisorText(e ast.Expr, variable string) string {
	text := dsolveTidySide(ast.Format(e), variable)
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	var terms []dsSigned
	for _, term := range dsolveAdditiveTermsAST(parsed) {
		negative := false
		if minus, ok := term.(*ast.UnaryExpr); ok && minus.Op == ast.UnaryMinus {
			negative, term = true, minus.Expr
		}
		terms = append(terms, dsSigned{negative: negative, body: ast.Format(term)})
	}
	rank := func(s dsSigned) int {
		r := 0
		if e, err := parseStandaloneExpr(s.body); err != nil || containsVariable(e, variable) {
			r = 2
		}
		if s.negative {
			r++
		}
		return r
	}
	slices.SortStableFunc(terms, func(a, b dsSigned) int { return rank(a) - rank(b) })
	return dsSignedSum(terms)
}

// dsolveSymbolDivisors lists "d != 0" for the divisors d with symbols: those of the equation that hold
// neither y nor the variable, and those of the solution.
func dsolveSymbolDivisors(residual ast.Expr, solution, depName, variable string) []string {
	var needs []string
	collect := func(e ast.Expr, onlyConstants bool) {
		mapExprAST(e, func(n ast.Expr) ast.Expr {
			quotient, ok := n.(*ast.BinaryExpr)
			if !ok || quotient.Op != ast.BinaryDiv {
				return n
			}
			d := quotient.Right
			if onlyConstants && (containsVariable(d, variable) || containsSymbolName(d, depName)) {
				return n
			}
			text := dsolveDivisorText(d, variable)
			names := slices.DeleteFunc(symbolNamesOfText(text), func(s string) bool { return s == variable })
			if len(names) > 0 && !containsString(needs, text+" != 0") {
				needs = append(needs, text+" != 0")
			}
			return n
		})
	}
	collect(residual, true)
	if parsed, err := parseStandaloneExpr(solution); err == nil {
		collect(parsed, false)
	}
	return needs
}
