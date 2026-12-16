package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func tryIntegrateAffineProductPoleSymbolic(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || hasNonSqrtCallOfVar(expr, variable) || hasVariableRootQuotient(expr, variable) {
		return "", false
	}
	rest, powers, ok := decomposeTwoAffinePowerIntegrand(expr, variable)
	if !ok || !affinePowerTermsHaveSymbolicCoefficient(powers, variable) {
		return "", false
	}
	if len(rest) == 0 && len(powers) == 2 && isPureTwoAffineSqrtProduct(powers[0].exp, powers[1].exp) {
		return "", false // Preserve the dedicated product primitive's presentation.
	}
	return integrateAffineProductPole(rest, powers, variable)
}

// A principal root of a quotient need not equal the quotient of principal
// roots. The decomposition utility also recognizes that syntax for other
// routes; this certificate requires the two roots to be explicit in the input.
func hasVariableRootQuotient(expr ast.Expr, variable string) bool {
	switch n := expr.(type) {
	case *ast.CallExpr:
		if root, ok := isSqrtCall(expr); ok {
			if quotient, ok := root.Args[0].(*ast.BinaryExpr); ok && quotient.Op == ast.BinaryDiv && containsVariable(quotient.Right, variable) {
				return true
			}
		}
		for _, arg := range n.Args {
			if hasVariableRootQuotient(arg, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return hasVariableRootQuotient(n.Left, variable) || hasVariableRootQuotient(n.Right, variable)
	case *ast.UnaryExpr:
		return hasVariableRootQuotient(n.Expr, variable)
	}
	return false
}

// integrateAffineProductPole reduces P(x)/(L(x)^m*y), y=sqrt(l1)*sqrt(l2),
// over the original constant field. This is the quadratic specialization of
// Trager Chapter 4, printed pp.264-266 (page_263.png, page_265.png): separate
// the algebraic derivative before integrating the remaining simple poles.
// For Q=y²=a*x²+b*x+c the polynomial reduction follows exactly from
// D(x^(n-1)*y)=(n*a*x^n+(n-1/2)*b*x^(n-1)+(n-1)*c*x^(n-2))/y.
// No principal-root multiplication is assumed: y retains both source roots.
func integrateAffineProductPole(rest []ast.Expr, powers []affinePowerTerm, variable string) (string, bool) {
	if len(powers) != 2 {
		return "", false
	}
	// Move integer powers into the rational coefficient; the remaining
	// square class is always 1/(sqrt(l1)*sqrt(l2)).
	rest = append([]ast.Expr(nil), rest...)
	for _, power := range powers {
		shift := new(big.Rat).Add(power.exp, big.NewRat(1, 2))
		if !shift.IsInt() {
			return "", false
		}
		base, errs := parser.Parse(power.aff.expr)
		if len(errs) != 0 {
			return "", false
		}
		rest = append(rest, ast.NewPower(base, ast.NewNumberLiteral(shift)))
	}
	builder := NewFieldBuilder(variable)
	r, err := builder.BuildNormalized(productAST(rest))
	if err != nil || r == nil || len(builder.Field.Extensions) != 0 {
		return "", false
	}
	p := convertPolyMVToPolyOverField(r.Num, variable)
	den := convertPolyMVToPolyOverField(r.Den, variable)
	if p == nil || den == nil || den.IsZero() {
		return "", false
	}
	coeff := make([]*RationalFunc, 4)
	for i, s := range []string{powers[0].aff.a, powers[0].aff.b, powers[1].aff.a, powers[1].aff.b} {
		expr, errs := parser.Parse(s)
		if len(errs) != 0 {
			return "", false
		}
		coeff[i], err = builder.BuildNormalized(expr)
		if err != nil || coeff[i] == nil || len(builder.Field.Extensions) != 0 {
			return "", false
		}
	}
	a1, b1, a2, b2 := coeff[0], coeff[1], coeff[2], coeff[3]
	a := b1.Mul(b2).Simplify()
	b := a1.Mul(b2).Add(a2.Mul(b1)).Simplify()
	c := a1.Mul(a2).Simplify()
	if a.IsZero() || b1.Mul(a2).Sub(a1.Mul(b2)).Simplify().IsZero() {
		return "", false
	}
	// Recognize an arbitrary power of one affine pole by its coefficients,
	// then prove the entire denominator identity before reducing it.
	var root *RationalFunc
	if den.Degree() > 0 {
		root = coeffAtPolyOverField(den, den.Degree()-1).Neg().Div(den.LeadingCoeff().Mul(NewRationalFuncFromInt(den.Degree()))).Simplify()
		linear := NewPolyOverFieldMonomial(variable, NewRationalFuncFromInt(1), 1).Add(NewPolyOverFieldMonomial(variable, root.Neg(), 0))
		power := NewPolyOverFieldMonomial(variable, den.LeadingCoeff(), 0)
		for i := 0; i < den.Degree(); i++ {
			power = power.Mul(linear)
		}
		if !power.Sub(den).IsZero() {
			return "", false
		}
	}
	quotient, p := quadraticHermiteDivRem(p, den)
	subs := builderConstantDisplaySubs(builder)
	display := func(r *RationalFunc) string { return applyConstantDisplaySubs(r.Simplify().String(), subs) }
	y := fmt.Sprintf("(sqrt(%s)*sqrt(%s))", powers[0].aff.expr, powers[1].aff.expr)
	u := fmt.Sprintf("(sqrt(%s)/sqrt(%s))", powers[0].aff.expr, powers[1].aff.expr)
	parts, constant := reduceQuadraticPolynomialOverRoot(quotient, a, b, c, variable, y, display)
	poleParts, poleConstant, simplePole := reduceQuadraticAffinePole(p, den, root, a, b, c, variable, y, display)
	parts = append(parts, poleParts...)
	constant = constant.Add(poleConstant).Simplify()
	// In u=sqrt(l1)/sqrt(l2), dx/(L*y)=-2 du/(h*u²+k),
	// h=e*b2-f*a2, k=f*a1-e*b1. This includes poles at branch points:
	// k=0 gives 2/(h*u); h=0 gives -2*u/k.
	pole := func(e, f *RationalFunc) string {
		h := e.Mul(b2).Sub(f.Mul(a2)).Simplify()
		k := f.Mul(a1).Sub(e.Mul(b1)).Simplify()
		if h.IsZero() {
			return fmt.Sprintf("(-2*%s/(%s))", u, display(k))
		}
		if k.IsZero() {
			return fmt.Sprintf("(2/((%s)*%s))", display(h), u)
		}
		ratio := h.Div(k).Simplify()
		root := fmt.Sprintf("sqrt(%s)", display(ratio))
		if ratio.Sub(NewRationalFuncFromInt(1)).Simplify().IsZero() {
			root = "1"
		}
		return fmt.Sprintf("(-2*arctan(%s*%s)/((%s)*%s))", u, root, display(k), root)
	}
	if !constant.IsZero() {
		parts = append(parts, fmt.Sprintf("(%s)*%s", display(constant), pole(NewRationalFuncFromInt(1), NewRationalFuncFromInt(0))))
	}
	if simplePole != nil && !simplePole.IsZero() {
		parts = append(parts, fmt.Sprintf("(%s)*%s", display(simplePole), pole(root.Neg(), NewRationalFuncFromInt(1))))
	}
	if len(parts) == 0 {
		return "0", true
	}
	parsed, errs := parser.Parse(strings.Join(parts, "+"))
	if len(errs) != 0 || parsed == nil {
		return "", false
	}
	return formatExpr(rewriteNeutralElements(parsed)), true
}
