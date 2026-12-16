package polynomial

import (
	"ferratica/ast"
	"fmt"
	"strings"
)

// ZeroOrderString returns the vanishing order of an analytic/removable germ at
// z0. It returns 0 for a nonzero analytic value, a positive integer for a zero
// of finite order, and "infinity" for the identically-zero local germ.
func ZeroOrderString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseLaurentPointInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	order, infinite, err := zeroOrderAtPoint(parsed, variable, pointAST)
	if err != nil {
		return "", err
	}
	if infinite {
		return "infinity", nil
	}
	return fmt.Sprintf("%d", order), nil
}

func zeroOrderAtPoint(parsed ast.Expr, variable string, pointAST ast.Expr) (int, bool, error) {
	data, err := laurentSeriesDataForExpr(ast.Format(parsed), parsed, variable, pointAST, 1, 0)
	if err != nil {
		return 0, false, err
	}
	if data.poleOrder > 0 {
		return 0, false, fmt.Errorf("zero_order requires an analytic/removable point; use pole_order or singularity_type for poles")
	}

	current := simplifyStandaloneFormattedExpr(parsed, variable)
	if current == "0" {
		return 0, true, nil
	}
	pointText := ast.Format(pointAST)
	for order := 0; ; order++ {
		lim, err := LimitString(current, variable, pointText)
		if err != nil {
			return 0, false, err
		}
		if !isFiniteLaurentLimit(lim, variable) {
			return 0, false, fmt.Errorf("zero_order requires an analytic/removable point; limit obstruction at derivative order %d", order)
		}
		if simplifyLaurentCoefficientText(lim, variable) != "0" {
			return order, false, nil
		}
		if strings.TrimSpace(current) == "0" {
			return 0, true, nil
		}
		next, err := DifferentiateString(current, variable)
		if err != nil {
			return 0, false, err
		}
		current = next
		if current == "0" {
			return 0, true, nil
		}
	}
}
