package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateSymbolicQuadraticLaurent handles Laurent polynomial coefficients
// over the original root y²=c+a*x². Trager Chapter 4's repeated-pole reduction
// applies at x=0 just as at any other affine pole. In particular positive
// half powers Q^(k+1/2)/x^m become Q^(k+1)/(x^m*y), without changing sheets.
func tryIntegrateSymbolicQuadraticLaurent(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	expr, _ = normalizeOddHalfIntegerPowers(expr, variable)
	if !exprContainsSqrtCall(expr) {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || len(builder.Field.Extensions) != 1 {
		return "", false
	}
	ext := builder.Field.Extensions[0]
	if ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 ||
		!coeffAtPolyOverField(ext.MinimalPoly, 2).IsOne() || !coeffAtPolyOverField(ext.MinimalPoly, 1).IsZero() {
		return "", false
	}
	q := coeffAtPolyOverField(ext.MinimalPoly, 0).Neg()
	if polyMVDependsOnVar(q.Den, variable) {
		return "", false
	}
	qp := convertPolyMVToPolyOverField(q.Num, variable)
	if qp.Degree() != 2 {
		return "", false
	}
	qd := NewRationalFunc(q.Den, polyOne)
	a := coeffAtPolyOverField(qp, 2).Div(qd).Simplify()
	b := coeffAtPolyOverField(qp, 1).Div(qd).Simplify()
	c := coeffAtPolyOverField(qp, 0).Div(qd).Simplify()
	if !b.IsZero() || a.IsZero() || c.IsZero() {
		return "", false
	}
	if !coefficientStringHasSymbolicParameter(a.String(), variable) && !coefficientStringHasSymbolicParameter(c.String(), variable) {
		return "", false
	}
	r, err := ReduceRationalFuncModuloField(rf.Mul(NewRationalFunc(NewPolyVar(ext.Var), polyOne)), builder.Field)
	if err != nil || r == nil || polyMVDependsOnVar(r.Num, ext.Var) || polyMVDependsOnVar(r.Den, ext.Var) {
		return "", false
	}
	p := convertPolyMVToPolyOverField(r.Num, variable)
	den := convertPolyMVToPolyOverField(r.Den, variable)
	if den.IsZero() || den.Degree() < 1 {
		return "", false
	}
	if !den.Sub(NewPolyOverFieldMonomial(variable, den.LeadingCoeff(), den.Degree())).IsZero() {
		return "", false
	}
	polynomial, remainder := quadraticHermiteDivRem(p, den)
	subs := builderConstantDisplaySubs(builder)
	display := func(r *RationalFunc) string { return applyConstantDisplaySubs(r.Simplify().String(), subs) }
	y := builder.FormatWithSubstitution(ext.Var)
	parts, constant := reduceQuadraticPolynomialOverRoot(polynomial, a, b, c, variable, y, display)
	poleParts, poleConstant, simplePole := reduceQuadraticAffinePole(remainder, den, NewRationalFuncFromInt(0), a, b, c, variable, y, display)
	parts = append(parts, poleParts...)
	constant = constant.Add(poleConstant).Simplify()
	if !constant.IsZero() {
		parts = append(parts, fmt.Sprintf("(%s)*(%s)", display(constant), quadraticRootInverseSqrtPrimitive(a, variable, y, display)))
	}
	if simplePole != nil && !simplePole.IsZero() {
		parts = append(parts, fmt.Sprintf("-(%s)*%s", display(simplePole), quadraticRootSimplePolePrimitive(a, c, y, display)))
	}
	if len(parts) == 0 {
		return "0", true
	}
	parsed, errs := parser.Parse(strings.Join(parts, "+"))
	if len(errs) != 0 || parsed == nil {
		return "", false
	}
	// Every other shortcut path presents its answer through the shared finalizer; bypassing
	// it left this route printing (-1)*u for -u and -(a^2) + x^2 for x^2 - a^2.
	return FinalizeOutput(formatExpr(rewriteNeutralElements(parsed)), OutputFinalizeOptions{Variable: variable}), true
}

// quadraticRootInverseSqrtPrimitive returns a primitive of 1/y on the root y^2 = A*x^2 + C,
// with A, C nonzero in the constant field K.
//
// Both forms are written in y itself and differentiate to 1/y using only sqrt(A)^2 = A, so they
// hold for EVERY value of the parameters, whatever the sign of A, C or any root of them. That
// is the point: arcsin(x/a) for sqrt(a^2-x^2)/x^2 looks more conventional, but it
// differentiates to sign(a)/sqrt(a^2-x^2) and is wrong for every a < 0
// (TestParametricQuadraticRadicalEndToEnd checks a = -3). The sign of A therefore only picks the
// presentation, the one that is real on the real branch when the parameters are positive:
//
//	A < 0, k = -A:  arctan(x*sqrt(k)/y)/sqrt(k).
//	A > 0:          log(x*sqrt(A) + y)/sqrt(A). The previous atanh(x*sqrt(A)/y)/sqrt(A) has the
//	                same derivative, but when C < 0 its argument exceeds 1 at every real point,
//	                which puts it off the real branch by exactly i*pi/2.
func quadraticRootInverseSqrtPrimitive(a *RationalFunc, variable, y string, display func(*RationalFunc) string) string {
	coefficient := display(a)
	negative := quadraticCoefficientNegativeForPositiveParams(coefficient)
	if negative {
		coefficient = display(a.Neg())
	}
	root, scaled := "sqrt("+coefficient+")", variable+"*sqrt("+coefficient+")"
	if coefficient == "1" {
		root, scaled = "", variable
	}
	term := fmt.Sprintf("log(%s + %s)", scaled, y)
	if negative {
		term = fmt.Sprintf("arctan(%s/%s)", scaled, y)
	}
	if root == "" {
		return term
	}
	return fmt.Sprintf("(%s)/%s", term, root)
}

// quadraticRootSimplePolePrimitive returns P with D[-P] = 1/(x*y) on the root y^2 = A*x^2 + C,
// the primitive of the simple origin pole left after Hermite reduction.
//
// atanh(y/sqrt(C)) and atanh(sqrt(C)/y) both differentiate to -sqrt(C)/(x*y) using only
// sqrt(C)^2 = C, so either holds for EVERY value of the parameters. As in
// quadraticRootInverseSqrtPrimitive, the sign of A only picks the presentation that is real on
// the real branch when the parameters are positive:
//
//	A < 0:  atanh(y/sqrt(C))/sqrt(C). On the real domain y^2 = C - |A|*x^2 < C.
//	A > 0:  atanh(sqrt(C)/y)/sqrt(C). Here y^2 = A*x^2 + C > C at every real x != 0, so the
//	        other form's argument exceeds 1 and sits off the real branch by exactly i*pi/2.
func quadraticRootSimplePolePrimitive(a, c *RationalFunc, y string, display func(*RationalFunc) string) string {
	root := "sqrt(" + display(c) + ")"
	if quadraticCoefficientNegativeForPositiveParams(display(a)) {
		return fmt.Sprintf("atanh(%s/%s)/%s", y, root, root)
	}
	return fmt.Sprintf("atanh(%s/%s)/%s", root, y, root)
}

// quadraticCoefficientNegativeForPositiveParams reports whether a displayed constant is negative
// whenever its parameters are positive.
func quadraticCoefficientNegativeForPositiveParams(coefficient string) bool {
	coefficientAST, _ := parser.Parse(coefficient)
	return coeffManifestSign(coefficient) < 0 || manifestlyNegativeForPositiveParams(coefficientAST)
}
