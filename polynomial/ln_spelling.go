package polynomial

// ln(u) is log(u), the natural logarithm on its principal branch, under either name. The OpenSymbolicRules
// integrands of casbench bench H write ln, and the dilogarithm routes read only log: ln(d+e*x)/(f+g*x) was
// undecided while log(d+e*x)/(f+g*x) was answered with polylog(2, ...) at once. The rewrite renames the call and
// changes nothing else.

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lnCallsAsLog returns e with every one-argument call ln(u), in any case, renamed log(u), and whether there was one.
func lnCallsAsLog(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		changed := false
		for i, a := range n.Args {
			var c bool
			args[i], c = lnCallsAsLog(a)
			changed = changed || c
		}
		callee := n.Callee
		if callee != nil && len(n.Args) == 1 && strings.EqualFold(callee.Name, "ln") {
			callee = ast.NewVar("log")
			changed = true
		}
		if !changed {
			return e, false
		}
		return &ast.CallExpr{Callee: callee, Args: args}, true
	case *ast.BinaryExpr:
		left, cl := lnCallsAsLog(n.Left)
		right, cr := lnCallsAsLog(n.Right)
		if !cl && !cr {
			return e, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	case *ast.UnaryExpr:
		inner, c := lnCallsAsLog(n.Expr)
		if !c {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	}
	return e, false
}

// rewriteLnAsLog is lnCallsAsLog on the text of a request; ok is false when nothing changes.
func rewriteLnAsLog(expr string) (string, bool) {
	if !strings.Contains(strings.ToLower(expr), "ln(") {
		return "", false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	out, changed := lnCallsAsLog(parsed)
	if !changed {
		return "", false
	}
	return strings.TrimSpace(formatExpr(out)), true
}
