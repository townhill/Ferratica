package polynomial

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

// The printed derivative of a function with branch cuts, and its value at a point
// (Ferratica-xgoou). The simplifiers for real symbols read sqrt(1-sin(z)^2) as cos(z) and
// log(exp(5*i)) as 5*i, so they see the logarithms and roots of the variable as names, and a value they
// return is compared with the principal value.

// finalizeComplexDerivative prints a derivative with the legacy tidying of FinalizeOutput.
func finalizeComplexDerivative(deriv ast.Expr, variable string) string {
	options := OutputFinalizeOptions{
		Variable:                      variable,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	}
	visible, hidden := hideComplexBranchAtoms(deriv, variable)
	out := FinalizeOutput(ast.Format(visible), options)
	if len(hidden) == 0 {
		return out
	}
	parsed, err := parseStandaloneExpr(out)
	if err != nil {
		return ast.Format(deriv)
	}
	return ast.Format(revealSymbols(parsed, hidden))
}

// complexDerivativeValueText is the value of deriv at the point, as text. pointExpr is the point as
// typed; deriv is holomorphic there.
func complexDerivativeValueText(deriv, variable, pointExpr string, point ast.Expr) (string, error) {
	parsed, err := parseStandaloneExpr(deriv)
	if err != nil {
		return "", err
	}
	text, err := substituteSingleVarIntoString(deriv, variable, point)
	if !hasBranchCutCall(parsed, variable) {
		return text, err
	}
	typed, perr := parseStandaloneExpr(pointExpr)
	if perr != nil {
		return "", perr
	}
	at := substituteSymbolAST(cloneExprAST(parsed), variable, typed)
	parsed = logExpOnSheetOf(parsed, variable, point)
	text, err = substituteSingleVarIntoString(ast.Format(parsed), variable, point)
	if err == nil && samePrincipalValue(at, text) {
		return text, nil
	}
	if value, err := evaluateConditionExprAtPoint(parsed, variable, point); err == nil {
		if text := formatStandaloneComplexExpr(collapseStandaloneComplexConstExpr(value)); samePrincipalValue(at, text) {
			return text, nil
		}
	}
	return ast.Format(at), nil
}

// samePrincipalValue compares a constant with a simplified form of it at 256 bits. The two are equal
// up to a choice of branch, which changes a value by far more than the tolerance.
func samePrincipalValue(want ast.Expr, text string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	a, okA := principalValue256(want)
	b, okB := principalValue256(parsed)
	return okA && okB && closeAt256(a, b)
}

func closeAt256(a, b rsBigComplex) bool {
	const agreeingBits = 100
	size := magnitude256(a.re, a.im)
	if size.Cmp(big.NewFloat(1)) < 0 {
		size = rsBFloat().SetInt64(1)
	}
	difference := magnitude256(rsBFloat().Sub(a.re, b.re), rsBFloat().Sub(a.im, b.im))
	return difference.Cmp(rsBFloat().SetMantExp(size, -agreeingBits)) <= 0
}

// checkedComplexConstant returns an error when value is not the principal value of expr. Without a
// 256-bit value of both there is nothing to compare.
func checkedComplexConstant(expr ast.Expr, value *complexConstExpr) error {
	want, okWant := principalValue256(expr)
	got, okGot := principalValue256(complexExprToAST(value))
	if okWant && okGot && !closeAt256(want, got) {
		return fmt.Errorf("the principal value of %s was not determined", ast.Format(expr))
	}
	return nil
}
