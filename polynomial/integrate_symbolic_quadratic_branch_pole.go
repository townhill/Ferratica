package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateSymbolicQuadraticBranchPole performs Trager Chapter 4,
// printed pp.266-267 (page_265.png, page_266.png), reduction modulo the
// branch factor Q for P/(Q^m*y), y²=Q=c+a*x². It handles every polynomial
// numerator, including mixed parity, over the rational parameter field.
func tryIntegrateSymbolicQuadraticBranchPole(expr ast.Expr, variable string) (string, bool) {
	numerator, q, m, ok := matchSymmetricQuadraticHighPole(expr, variable)
	if !ok || m < 1 {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	qr, err := builder.BuildNormalized(q)
	if err != nil || qr == nil || len(builder.Field.Extensions) != 0 || polyMVDependsOnVar(qr.Den, variable) {
		return "", false
	}
	qp := convertPolyMVToPolyOverField(qr.Num, variable)
	qd := NewRationalFunc(qr.Den, polyOne)
	if qp == nil || qp.Degree() != 2 {
		return "", false
	}
	a := coeffAtPolyOverField(qp, 2).Div(qd).Simplify()
	b := coeffAtPolyOverField(qp, 1).Div(qd).Simplify()
	c := coeffAtPolyOverField(qp, 0).Div(qd).Simplify()
	if !b.IsZero() || a.IsZero() || c.IsZero() {
		return "", false
	}
	// Leave numeric inputs on their established routes.
	if !coefficientStringHasSymbolicParameter(a.String(), variable) && !coefficientStringHasSymbolicParameter(c.String(), variable) {
		return "", false
	}
	pr, err := builder.BuildNormalized(numerator)
	if err != nil || pr == nil || len(builder.Field.Extensions) != 0 || polyMVDependsOnVar(pr.Den, variable) {
		return "", false
	}
	p := convertPolyMVToPolyOverField(pr.Num, variable)
	pden := NewRationalFunc(pr.Den, polyOne)
	p = p.Mul(NewPolyOverFieldMonomial(variable, NewRationalFuncFromInt(1).Div(pden), 0))
	qp = NewPolyOverFieldMonomial(variable, a, 2).Add(NewPolyOverFieldMonomial(variable, c, 0))
	qpDerivative := NewPolyOverFieldMonomial(variable, a.Mul(NewRationalFuncFromInt(2)), 1)
	subs := builderConstantDisplaySubs(builder)
	display := func(r *RationalFunc) string { return applyConstantDisplaySubs(r.Simplify().String(), subs) }
	y := fmt.Sprintf("sqrt(%s)", formatExpr(q))
	parts := []string{}
	for j := m; j >= 1; j-- {
		_, remainder := quadraticHermiteDivRem(p, qp)
		// Q*U'-(j-1/2)*Q'*U == P mod Q. Since x²=-c/a,
		// U=(r0*x-r1*c/a)/((2*j-1)*c) solves this congruence exactly.
		scale := NewRationalFuncFromInt(2*j - 1)
		u0 := coeffAtPolyOverField(remainder, 1).Neg().Div(a.Mul(scale)).Simplify()
		u1 := coeffAtPolyOverField(remainder, 0).Div(c.Mul(scale)).Simplify()
		u := NewPolyOverFieldMonomial(variable, u1, 1).Add(NewPolyOverFieldMonomial(variable, u0, 0))
		derivativeNumerator := qp.Mul(NewPolyOverFieldMonomial(variable, u1, 0)).Sub(qpDerivative.Mul(u).Mul(NewPolyOverFieldMonomial(variable, scale.Div(NewRationalFuncFromInt(2)), 0)))
		next, residual := quadraticHermiteDivRem(p.Sub(derivativeNumerator), qp)
		// The congruence is a checked certificate, not a heuristic fit.
		if !residual.IsZero() {
			return "", false
		}
		if !u.IsZero() {
			parts = append(parts, fmt.Sprintf("((%s)*%s+(%s))/(%s*%s)", display(u1), variable, display(u0), formatIntegerPower("("+formatExpr(q)+")", int64(j-1)), y))
		}
		p = next
	}
	algebraic, constant := reduceQuadraticPolynomialOverRoot(p, a, b, c, variable, y, display)
	parts = append(parts, algebraic...)
	if !constant.IsZero() {
		// D[atanh(x*sqrt(a)/y)/sqrt(a)]=1/y on the original sheet.
		coefficient, function := display(a), "atanh"
		coefficientAST, _ := parser.Parse(coefficient)
		if coeffManifestSign(coefficient) < 0 || manifestlyNegativeForPositiveParams(coefficientAST) {
			coefficient, function = display(a.Neg()), "arctan"
		}
		parts = append(parts, fmt.Sprintf("(%s)*%s(%s*sqrt(%s)/%s)/sqrt(%s)", display(constant), function, variable, coefficient, y, coefficient))
	}
	if len(parts) == 0 {
		return "0", true
	}
	return strings.Join(parts, "+"), true
}
