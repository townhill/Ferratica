package polynomial

// Maple's three-argument zeta (casbench bench F 630, the 12000.org file 8.7 Zeta function, line 17:
// x^2*Zeta(0,s,a+b*x)). Maple writes the Hurwitz zeta function zeta(s, a) as Zeta(0, s, a), and Zeta(n, s, a)
// for its n-th derivative in s; Zeta(s) is the Riemann function, which this program already reads under either
// capitalization. Zeta(0, s, a) is read here as zeta(s, a), the two-argument Hurwitz function that the
// integrator and the evaluators know (and that the answers print as Zeta(s, a)). Zeta(n, s, a) with n != 0 is
// left as written: no route integrates or evaluates a derivative in s, so it stays unsupported (declined), never
// read as something else.

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// mapleZetaToHurwitz rewrites every Zeta(0, s, a) (any capitalization of zeta) in e to zeta(s, a).
func mapleZetaToHurwitz(e ast.Expr) (ast.Expr, bool) {
	changed := false
	out := mapExprAST(e, func(node ast.Expr) ast.Expr {
		call, ok := node.(*ast.CallExpr)
		if !ok || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "zeta") || len(call.Args) != 3 {
			return node
		}
		order, ok := call.Args[0].(*ast.NumberLiteral)
		if !ok || order.Value == nil || order.Value.Sign() != 0 {
			return node
		}
		changed = true
		return &ast.CallExpr{Callee: &ast.Symbol{Name: "zeta"}, Args: []ast.Expr{call.Args[1], call.Args[2]}}
	})
	return out, changed
}

// rewriteMapleZetaSpelling is mapleZetaToHurwitz on the text of a request; ok is false when nothing changes.
func rewriteMapleZetaSpelling(expr string) (string, bool) {
	if !strings.Contains(strings.ToLower(expr), "zeta(") {
		return "", false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	out, changed := mapleZetaToHurwitz(parsed)
	if !changed {
		return "", false
	}
	return strings.TrimSpace(formatExpr(out)), true
}
