package polynomial

import (
	"strings"

	"ferratica/ast"
)

// constantCertifiedNonzero reports that a constant is nonzero. A numeric one needs a proof, because
// log(2)+log(3)-log(6) is 0 although no zero test here finds it. One with parameters counts as
// nonzero unless it is provably zero, the generic convention.
func constantCertifiedNonzero(expr ast.Expr) bool {
	if q, ok := evalNumericRationalConstant(expr); ok {
		return q.Sign() != 0
	}
	if isImaginaryUnitSymbolExpr(expr) {
		return true
	}
	if c, ok := expr.(*ast.ComplexLiteral); ok {
		return c.Real != nil && c.Real.Sign() != 0 || c.Imag != nil && c.Imag.Sign() != 0
	}
	if n, ok := expr.(*ast.BinaryExpr); ok && n.Op == ast.BinaryMul {
		return constantCertifiedNonzero(n.Left) && constantCertifiedNonzero(n.Right)
	}
	symbols := map[string]bool{}
	collectSymbolNames(expr, symbols)
	for name := range symbols {
		switch strings.ToLower(name) {
		case "pi", "e", "i":
		default:
			return !constantProvablyZero(expr)
		}
	}
	sign, err := signOfSmallConstant(expr)
	return err == nil && sign != 0
}

func isImaginaryUnitSymbolExpr(expr ast.Expr) bool {
	s, ok := expr.(*ast.Symbol)
	return ok && strings.EqualFold(strings.TrimSpace(s.Name), "i")
}

// certifiedRealValued reports that expr is real wherever it is defined, for real values of its
// symbols. sqrt(-1) and sqrt(a) are not certified.
func certifiedRealValued(expr ast.Expr, vars []string) bool {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return !isImaginaryUnitSymbolExpr(n)
	case *ast.UnaryExpr:
		return certifiedRealValued(n.Expr, vars)
	case *ast.BinaryExpr:
		if !certifiedRealValued(n.Left, vars) || !certifiedRealValued(n.Right, vars) {
			return false
		}
		if n.Op != ast.BinaryPow || isEulerSymbolExpr(n.Left) {
			return true
		}
		exponent, ok := evalNumericRationalConstant(n.Right)
		return ok && exponent.IsInt() || positiveDomain(n.Left, vars) != domainUnknown
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || !certifiedRealValued(n.Args[0], vars) {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "exp", "sin", "cos", "tan", "sinh", "cosh", "tanh", "sech", "atan", "arctan", "asinh", "arcsinh", "erf", "erfc", "abs":
			return true
		case "sqrt", "cbrt", "log", "ln":
			return positiveDomain(n.Args[0], vars) != domainUnknown
		}
	}
	return false
}
