package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateLogAlgebraicPullback changes derivation from D_x to D_h:
// f dx = (f/D_x h) dh. Acceptance requires the quotient to be algebraic
// in h alone over the constant field. This is an exact differential-field
// pullback, not a claim that every algebraic extension of a primitive tower
// is elementary (Bronstein Chapter 5, p.137; Trager Appendix A, p.291).
func tryIntegrateLogAlgebraicPullback(expr ast.Expr, variable string) (string, bool) {
	var carriers []ast.Expr
	var visit func(ast.Expr)
	visit = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 &&
				(strings.EqualFold(n.Callee.Name, "log") || strings.EqualFold(n.Callee.Name, "ln")) &&
				exprDependsOnVariable(n.Args[0], variable) && isRationalFunctionOfVar(n.Args[0], variable) {
				carriers = append(carriers, n)
			}
			for _, a := range n.Args {
				visit(a)
			}
		case *ast.BinaryExpr:
			visit(n.Left)
			visit(n.Right)
		case *ast.UnaryExpr:
			visit(n.Expr)
		}
	}
	visit(expr)
	seen := map[string]bool{}
	for _, h := range carriers {
		key := formatExpr(h)
		if seen[key] {
			continue
		}
		seen[key] = true
		u := freshVariableName("__logu", expr)
		image, _ := substituteSubexpressionAST(expr, h, ast.NewVariable(u))
		dh, errs := parser.Parse(computeDerivative(h, variable))
		if len(errs) != 0 || dh == nil {
			continue
		}
		builder := NewFieldBuilder(variable)
		rf, err := builder.BuildNormalized(ast.NewDiv(image, dh))
		if err != nil || rf == nil {
			continue
		}
		image, errs = parser.Parse(builder.FormatWithSubstitution(rf.String()))
		if len(errs) != 0 || image == nil || exprDependsOnVariable(image, variable) || exprHasNonAlgebraicCall(image) {
			continue
		}
		// A variable-free exponent need not be rational: u^a is not an
		// algebraic radical. Check the transformed tower, where u is the
		// base variable, before claiming an algebraic descent.
		imageBuilder := NewFieldBuilder(u)
		if _, err := imageBuilder.BuildNormalized(image); err != nil {
			continue
		}
		algebraic := true
		for _, ext := range imageBuilder.Field.Extensions {
			if ext.Type != ExtensionAlgebraic && (ext.Deriv == nil || !ext.Deriv.IsZero()) {
				algebraic = false
				break
			}
		}
		if !algebraic {
			continue
		}
		primitive, solved := tryIntegrateSymmetricSymbolicQuadraticInverseSqrt(image, u)
		if !solved {
			primitive, err = integrateStringSentinel(formatExpr(image), u)
		}
		if err != nil || primitive == "" || isNonElementaryOutputString(primitive) {
			continue
		}
		if result, ok := substituteFreshPrimitiveVariable(primitive, u, key); ok {
			return result, true
		}
	}
	return "", false
}
