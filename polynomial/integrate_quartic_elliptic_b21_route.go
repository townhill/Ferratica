package polynomial

import (
	"fmt"
	"os"

	"ferratica/ast"
)

// qeAnswerTower answers a quartic term with the roots in the tower of algebraic constants
// (integrate_quartic_elliptic_b21_roots.go); ok is false when the quartic is outside its cases.
func qeAnswerTower(term ast.Expr, t *qeTerm, variable string, params []string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "quartic-elliptic tower panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	cx := newEkCtx()
	cx.e1 = false
	cx.limit = qeWorkLimit
	lc, roots, rename, okR := qeTowerRootsAny(cx, t)
	if !okR {
		return "", false
	}
	return qeTryAssignments(term, t, variable, params, opts, roots, lc, rename, cx.tower)
}
