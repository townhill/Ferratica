package polynomial

import (
	"errors"
	"fmt"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// Implicit solutions: an equation L(x, y) = R(x) + C1 that the solutions of a first-order equation
// satisfy, given when it cannot be solved for y (Kreyszig Sec. 1.3 and 1.4).
//
// Differentiating L(x, y(x)) - R(x) = C1 gives y' = -G_x/G_y with G = L - R. The equation is given
// only when this y' satisfies the differential equation at points (x, y) chosen independently.

// dsolveImplicitSolution is the implicit solution of the report, tidied and checked, with the
// constant that a condition y(x0) = y0 determines.
func dsolveImplicitSolution(residual ast.Expr, depName, variable, implicit string, conditions []ODECondition) (string, error) {
	leftText, rightText, ok := splitTopLevelEquality(implicit)
	if !ok || !dsolveEvaluable(implicit) || strings.Contains(implicit, " with ") {
		return "", errors.New("no implicit solution was found")
	}
	left, errLeft := parseStandaloneExpr(leftText)
	right, errRight := parseStandaloneExpr(rightText)
	if errLeft != nil || errRight != nil {
		return "", fmt.Errorf("cannot read the implicit solution %s", implicit)
	}
	if containsVariable(left, dsolveConst) || countSymbol(right, dsolveConst) != 1 {
		return "", fmt.Errorf("the implicit solution %s has no single constant", implicit)
	}
	_, rest, ok := affineInSymbol(right, dsolveConst)
	if !ok {
		return "", fmt.Errorf("the implicit solution %s has no single constant", implicit)
	}
	leftText, restText := dsolveTidySide(ast.Format(left), variable), dsolveTidySide(ast.Format(rewriteNeutralElements(rest)), variable)
	g, err := parseStandaloneExpr("(" + leftText + ") - (" + restText + ")") // what is checked is what is printed
	if err != nil {
		return "", fmt.Errorf("cannot read the implicit solution %s", implicit)
	}
	if err := dsolveCheckImplicit(residual, depName, variable, g); err != nil {
		return "", err
	}

	constant := dsolveConst
	switch {
	case len(conditions) > 1:
		return "", fmt.Errorf("the general solution has 1 arbitrary constant and %d conditions were given", len(conditions))
	case len(conditions) == 1:
		c := conditions[0]
		if c.Order != 0 {
			return "", fmt.Errorf("the solution is implicit, %s = %s, and only a condition on %s itself determines its constant", leftText, dsolveImplicitRight(restText, dsolveConst), depName)
		}
		text, err := SubsExprString(ast.Format(g), map[string]string{variable: "(" + c.Point + ")", depName: "(" + c.Value + ")"})
		if err != nil {
			return "", err
		}
		v, ok := dsolveNumericValue(text, variable, dsolveGenericBindings(variable, text))
		if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) || cmplx.Abs(v) > 1e40 {
			return "", fmt.Errorf("the implicit solution is not defined at %s = %s, %s = %s", variable, c.Point, depName, c.Value)
		}
		if err := dsolveCheckImplicitPoint(residual, depName, variable, g, c); err != nil {
			return "", err
		}
		constant = dsolveTidySide(plainForm(text), variable)
	}
	return leftText + " = " + dsolveImplicitRight(restText, constant), nil
}

// dsolveImplicitRight is rest + constant.
func dsolveImplicitRight(rest, constant string) string {
	switch "0" {
	case rest:
		return constant
	case constant:
		return rest
	}
	return dsolveJoinSum(rest, constant)
}

// dsolveTidySide writes a sum with the rational coefficient first in each term, (1/5)*y^5 as 1/5*y^5.
func dsolveTidySide(text, variable string) string {
	if tidy, ok := dsolveTidySum(text, variable); ok {
		return tidy
	}
	return text
}

// dsolveImplicitSlope is G_x, G_y, the slope y' = -G_x/G_y, and the residual with this slope in it.
func dsolveImplicitSlope(residual ast.Expr, depName, variable string, g ast.Expr) (dx, dy, slope, substituted ast.Expr, err error) {
	if dx, err = differentiateStandaloneRealAST(g, variable); err == nil {
		dy, err = differentiateStandaloneRealAST(g, depName)
	}
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("the implicit solution could not be checked: %v", err)
	}
	slope = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(dx, dy)}
	values := []ast.Expr{ast.NewVariable(depName), slope}
	if substituted, err = dsolveSubstituteSolution(residual, depName, variable, &values); err != nil {
		return nil, nil, nil, nil, fmt.Errorf("the implicit solution could not be checked: %v", err)
	}
	if len(values) != 2 {
		return nil, nil, nil, nil, errors.New("an implicit solution is given for equations of the first order only")
	}
	return dx, dy, slope, substituted, nil
}

// dsolveCheckImplicitPoint reports that a solution of the equation passes through the point (x0, y0)
// of a condition. A value of G there is not enough. Where G_y(x0, y0) != 0 the implicit function
// theorem gives one differentiable y with G(x, y) = G(x0, y0), and its slope must satisfy the
// equation. Where G_y = 0 and G_x != 0 there is none, since G_x + G_y*y' = 0 has no solution y'.
// Where both are 0 nothing is decided. Symbols in the condition stand for general values.
func dsolveCheckImplicitPoint(residual ast.Expr, depName, variable string, g ast.Expr, c ODECondition) error {
	dx, dy, slope, substituted, err := dsolveImplicitSlope(residual, depName, variable, g)
	if err != nil {
		return err
	}
	where := fmt.Sprintf("%s = %s, %s = %s", variable, c.Point, depName, c.Value)
	var values [4]complex128
	var zero [4]bool
	for i, e := range []ast.Expr{dx, dy, slope, substituted} {
		if i == 2 && zero[1] {
			if zero[0] {
				return fmt.Errorf("whether a solution passes through %s was not decided: both partial derivatives of the implicit solution are 0 there", where)
			}
			return fmt.Errorf("no differentiable solution passes through %s: the slope of the implicit solution is infinite there", where)
		}
		text, err := SubsExprString("("+ast.Format(e)+")", map[string]string{variable: "(" + c.Point + ")", depName: "(" + c.Value + ")"})
		if err != nil {
			return fmt.Errorf("the equation is not defined at %s", where)
		}
		v, ok := dsolveNumericValue(text, variable, dsolveGenericBindings(variable, text))
		if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
			return fmt.Errorf("the equation is not defined at %s", where)
		}
		values[i], zero[i] = v, cmplx.Abs(v) < 1e-14 || symbolicIsZero(text)
	}
	if !zero[3] && cmplx.Abs(values[3]) > 1e-9*(1+cmplx.Abs(values[2])) {
		return fmt.Errorf("the implicit solution does not satisfy the equation at %s", where)
	}
	return nil
}

// dsolveCheckImplicit puts y' = -G_x/G_y into the residual and evaluates it at points (x, y).
func dsolveCheckImplicit(residual ast.Expr, depName, variable string, g ast.Expr) error {
	_, _, slope, substituted, err := dsolveImplicitSlope(residual, depName, variable, g)
	if err != nil {
		return err
	}
	text, slopeText := ast.Format(substituted), ast.Format(slope)
	point := dsolveGenericBindings(variable, text, slopeText)
	checked := 0
	for _, at := range [][2]complex128{{0.3719, 0.6113}, {1.1327, -0.4217}, {2.4113, 1.3071}, {-0.8341, 0.2719},
		{0.7729, -1.1093}, {complex(0.6113, 0.4507), complex(0.3301, -0.2113)}} {
		point[variable], point[depName] = at[0], at[1]
		r, ok := dsolveNumericValue(text, variable, point)
		s, okSlope := dsolveNumericValue(slopeText, variable, point)
		if !ok || !okSlope || cmplx.IsNaN(r) || cmplx.IsNaN(s) || cmplx.IsInf(s) {
			continue
		}
		if cmplx.Abs(r) > 1e-9*(1+cmplx.Abs(at[1])+cmplx.Abs(s)) {
			return fmt.Errorf("internal check failed: the implicit solution %s = %s does not satisfy the equation at %s = %v, %s = %v",
				ast.Format(g), dsolveConst, variable, at[0], depName, at[1])
		}
		checked++
	}
	if checked < 3 {
		return errors.New("the implicit solution could not be checked numerically")
	}
	return nil
}
