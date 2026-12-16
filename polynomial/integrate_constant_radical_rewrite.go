package polynomial

import (
	"fmt"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// constRadicalGroup records everything needed to rewrite and later back-substitute one distinct
// variable-free parametric radicand c: the radicand AST itself, Q = LCM of the denominators of
// every fractional exponent under which c was found, and (once assigned) the fresh symbol name
// standing in for c^(1/Q).
type constRadicalGroup struct {
	base    ast.Expr
	q       int
	symName string
}

// exprHasParametricRadicalCoefficient reports whether expr contains at least one fractional
// power of an integration-variable-free symbolic expression. The field builder uses this only
// for the integrand's own coefficient field, where Trager's K must retain the defining relation.
func exprHasParametricRadicalCoefficient(expr ast.Expr, variable string) bool {
	groups := map[string]*constRadicalGroup{}
	collectConstantRadicalGroups(expr, variable, groups)
	return len(groups) > 0
}

// tryIntegrateConstantRadicalRewrite integrates expressions containing radicals of
// integration-variable-FREE parametric subexpressions (algebraic constants), e.g. sqrt(a) in
// 1/(a+x*sqrt(a)) or a^(3/2)*x. Each distinct variable-free parametric radicand c appearing under
// fractional powers is replaced by a fresh parameter s with s = c^(1/Q) (Q = least common
// denominator of all exponents of c), turning every c^(p/q) into the integer power s^(p*Q/q).
// The rewritten integrand is integrated recursively, the antiderivative identity is verified
// EXACTLY in s-space (rational in the parameters — no radicals, so the symbolic check is fast
// and back-substitution of the constant s = c^(1/Q) preserves d/dx identities), and s is then
// back-substituted. Purely numeric radicands (sqrt(2)) are left alone — the exact core handles
// numeric algebraic constants natively; this route fires only when a radicand contains a free
// parameter.
func tryIntegrateConstantRadicalRewrite(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	groups := map[string]*constRadicalGroup{}
	collectConstantRadicalGroups(expr, variable, groups)
	if len(groups) == 0 {
		return "", false
	}

	// Assign fresh, mutually-distinct symbol names to each group deterministically (sorted by
	// radicand key so re-runs are stable).
	keys := make([]string, 0, len(groups))
	for k := range groups {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	taken := map[string]bool{}
	for _, k := range keys {
		groups[k].symName = freshRadicalGroupSymbolName(expr, taken)
	}

	rewritten, ok := rewriteConstantRadicalsAST(expr, variable, groups)
	if !ok || rewritten == nil {
		return "", false
	}

	transformedStr := formatExpr(rewriteNeutralElements(rewritten))
	if strings.TrimSpace(transformedStr) == "" {
		return "", false
	}

	antiS, err := integrateStringSentinel(transformedStr, variable)
	if err != nil || antiS == "" || strings.Contains(antiS, "Non-elementary") {
		return "", false
	}

	ver := verifyByDifferentiationGuarded(transformedStr, antiS, variable)
	if !ver.AcceptsUnskipped() {
		return "", false
	}

	out := antiS
	for _, k := range keys {
		g := groups[k]
		replacement := constantRadicalBackSubstitution(g)
		subOut, subOK := substituteFreshPrimitiveVariable(out, g.symName, replacement)
		if !subOK || strings.TrimSpace(subOut) == "" {
			return "", false
		}
		out = subOut
	}

	if oAST, oErrs := parser.Parse(out); len(oErrs) == 0 && oAST != nil {
		if s := formatExpr(rewriteNeutralElements(oAST)); strings.TrimSpace(s) != "" {
			out = s
		}
	}

	// The identity above holds for a generic s. Back-substitution is a specialization, valid only where
	// the formula survives s^Q = c: 1/((a+b)*x^2+2*s*x+a-b) has a generic log part over
	// sqrt(4*s^2-4*a^2+4*b^2), which is zero at s^2 = a^2-b^2.
	if _, bad := radicalRelationDefect(out, variable, nil); bad {
		return "", false
	}

	return out, true
}

// constantRadicalBackSubstitution renders the substitution string for s_k = c^(1/Q).
func constantRadicalBackSubstitution(g *constRadicalGroup) string {
	key := formatExpr(g.base)
	switch g.q {
	case 2:
		return "sqrt(" + key + ")"
	case 3:
		return "(" + key + ")^(1/3)"
	default:
		return fmt.Sprintf("(%s)^(1/%d)", key, g.q)
	}
}

// freshRadicalGroupSymbolName returns a symbol name that collides with neither expr's own symbols
// nor any name already handed out in taken, building on freshVariableName's collision check
// against expr and then disambiguating further against sibling groups.
func freshRadicalGroupSymbolName(expr ast.Expr, taken map[string]bool) string {
	base := freshVariableName("__cRad", expr)
	if !taken[base] {
		taken[base] = true
		return base
	}
	for i := 1; ; i++ {
		cand := fmt.Sprintf("%s%d", base, i)
		if !taken[cand] {
			taken[cand] = true
			return cand
		}
	}
}

// isConstantParametricRadicand reports whether base is a valid variable-free parametric
// radicand: it must not contain the integration variable, and it must contain at least one free
// symbol other than the integration variable, "pi", or "e" (a purely numeric radicand like
// sqrt(2) is left to the exact core, which handles numeric algebraic constants natively).
func isConstantParametricRadicand(base ast.Expr, variable string) bool {
	if base == nil || containsVariable(base, variable) {
		return false
	}
	syms := map[string]bool{}
	collectFreeSymbols(base, syms)
	lowerVar := strings.ToLower(variable)
	for name := range syms {
		lname := strings.ToLower(name)
		if lname != lowerVar && lname != "pi" && lname != "e" {
			return true
		}
	}
	return false
}

// constantRadicalOccurrenceFraction returns the (p, q) exponent fraction (base^(p/q)) that node
// represents if it is a candidate constant-radical occurrence (sqrt/cbrt call, or a fractional
// integer-power BinaryExpr), along with the radicand base and whether it matched at all.
func constantRadicalOccurrenceFraction(n ast.Expr, variable string) (base ast.Expr, p, q int, ok bool) {
	return radicalOccurrenceFraction(n, func(radicand ast.Expr) bool { return isConstantParametricRadicand(radicand, variable) })
}

// radicalOccurrenceFraction is constantRadicalOccurrenceFraction for the radicands accept admits.
func radicalOccurrenceFraction(n ast.Expr, accept func(ast.Expr) bool) (base ast.Expr, p, q int, ok bool) {
	switch e := n.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return nil, 0, 0, false
		}
		switch e.Callee.Name {
		case "sqrt":
			if accept(e.Args[0]) {
				return e.Args[0], 1, 2, true
			}
		case "cbrt":
			if accept(e.Args[0]) {
				return e.Args[0], 1, 3, true
			}
		}
		return nil, 0, 0, false
	case *ast.BinaryExpr:
		if e == nil || e.Op != ast.BinaryPow {
			return nil, 0, 0, false
		}
		r, okLit := extractSimpleRationalLiteral(e.Right)
		if !okLit || r == nil || r.IsInt() {
			return nil, 0, 0, false
		}
		qBig := r.Denom()
		if !qBig.IsInt64() || qBig.Int64() <= 1 {
			return nil, 0, 0, false
		}
		pBig := r.Num()
		if !pBig.IsInt64() {
			return nil, 0, 0, false
		}
		if accept(e.Left) {
			return e.Left, int(pBig.Int64()), int(qBig.Int64()), true
		}
		return nil, 0, 0, false
	default:
		return nil, 0, 0, false
	}
}

// collectConstantRadicalGroups walks expr and records, per distinct variable-free parametric
// radicand (keyed by its canonical formatted string), the LCM Q of every fractional-exponent
// denominator under which that radicand was found.
func collectConstantRadicalGroups(expr ast.Expr, variable string, groups map[string]*constRadicalGroup) {
	collectRadicalGroups(expr, func(radicand ast.Expr) bool { return isConstantParametricRadicand(radicand, variable) }, groups)
}

// collectRadicalGroups is collectConstantRadicalGroups for the radicands accept admits.
func collectRadicalGroups(expr ast.Expr, accept func(ast.Expr) bool, groups map[string]*constRadicalGroup) {
	if expr == nil {
		return
	}
	if base, _, q, ok := radicalOccurrenceFraction(expr, accept); ok {
		key := formatExpr(base)
		g, exists := groups[key]
		if !exists {
			g = &constRadicalGroup{base: base, q: q}
			groups[key] = g
		} else {
			g.q = lcmInt(g.q, q)
		}
		// Keep walking into the radicand itself: a nested radical of a different variable-free
		// parametric constant (e.g. sqrt(a+sqrt(b))) must still be discovered and grouped.
		collectRadicalGroups(base, accept, groups)
		return
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		for _, a := range e.Args {
			collectRadicalGroups(a, accept, groups)
		}
	case *ast.BinaryExpr:
		collectRadicalGroups(e.Left, accept, groups)
		collectRadicalGroups(e.Right, accept, groups)
	case *ast.UnaryExpr:
		collectRadicalGroups(e.Expr, accept, groups)
	}
}

// rewriteConstantRadicalsAST rebuilds expr, replacing every matched constant-radical occurrence
// of a grouped radicand c (Q = groups[key].q) with s^(p*Q/q), an exact integer power of the
// group's fresh symbol by construction of Q. Returns ok=false if an exponent fails to divide
// evenly (should not happen given Q's construction, but is checked defensively).
func rewriteConstantRadicalsAST(expr ast.Expr, variable string, groups map[string]*constRadicalGroup) (ast.Expr, bool) {
	return rewriteRadicalsAST(expr, func(radicand ast.Expr) bool { return isConstantParametricRadicand(radicand, variable) }, groups)
}

// rewriteRadicalsAST is rewriteConstantRadicalsAST for the radicands accept admits.
func rewriteRadicalsAST(expr ast.Expr, accept func(ast.Expr) bool, groups map[string]*constRadicalGroup) (ast.Expr, bool) {
	if expr == nil {
		return nil, true
	}
	if base, p, q, ok := radicalOccurrenceFraction(expr, accept); ok {
		key := formatExpr(base)
		g := groups[key]
		if g == nil {
			return nil, false
		}
		if g.q%q != 0 {
			return nil, false
		}
		e := p * (g.q / q)
		return constantRadicalPowerNode(g.symName, e), true
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			rewritten, ok := rewriteRadicalsAST(a, accept, groups)
			if !ok {
				return nil, false
			}
			args[i] = rewritten
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	case *ast.BinaryExpr:
		left, okL := rewriteRadicalsAST(e.Left, accept, groups)
		if !okL {
			return nil, false
		}
		right, okR := rewriteRadicalsAST(e.Right, accept, groups)
		if !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	case *ast.UnaryExpr:
		inner, okI := rewriteRadicalsAST(e.Expr, accept, groups)
		if !okI {
			return nil, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	default:
		return expr, true
	}
}

// constantRadicalPowerNode builds the AST for symName^e, rendering the bare symbol when e == 1.
func constantRadicalPowerNode(symName string, e int) ast.Expr {
	sym := &ast.Symbol{Name: symName}
	if e == 1 {
		return sym
	}
	return &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  sym,
		Right: ast.NewNumberLiteral(bigRatFromInt(e)),
	}
}
