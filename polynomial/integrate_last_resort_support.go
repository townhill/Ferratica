package polynomial

import (
	"strings"

	"ferratica/ast"
)

// exprHasSymbolsOtherThan reports whether the expression references any symbol besides the
// given variable and the universal constants (pi, e, i). The two last-resort rescue routes
// (primitive-cofactor IBP and the trig odd-cofactor substitution) are scoped to
// parameter-free integrands: with free symbolic parameters their recursive sub-integrals
// routinely walk into expensive parametric machinery (e.g. sqrt(A²+B²·sin²x), an elliptic
// integrand, previously blew the 15s no-hang envelope), while every case they rescue is
// parameter-free. Lifting this scope needs parametric budgets first (explicit override
// note, CLAUDE.md §7).
func exprHasSymbolsOtherThan(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case strings.ToLower(variable), "pi", "e", "i":
			return false
		}
		return true
	case *ast.UnaryExpr:
		return exprHasSymbolsOtherThan(n.Expr, variable)
	case *ast.BinaryExpr:
		return exprHasSymbolsOtherThan(n.Left, variable) || exprHasSymbolsOtherThan(n.Right, variable)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if exprHasSymbolsOtherThan(a, variable) {
				return true
			}
		}
	}
	return false
}
