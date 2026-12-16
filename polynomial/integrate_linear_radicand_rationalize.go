package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// linearRadicandGroup records the single distinct variable-DEPENDENT linear radicand w = α+β·x
// found in an integrand, and Q = LCM of the denominators of every fractional exponent under which
// w was found.
type linearRadicandGroup struct {
	base ast.Expr
	q    int
}

// tryIntegrateLinearRadicandRationalize integrates rational functions of x and fractional powers
// of ONE common linear radicand w = α+β·x (α, β free of x, possibly parametric; β ≠ 0):
// the substitution u = w^(1/Q) (Q = LCD of all fractional exponents of w) gives
// x = (u^Q − α)/β, dx = Q·u^(Q−1)/β·du, and every w^(p/q) becomes the integer power u^(p·Q/q),
// so the transformed integrand is RATIONAL in u over the parameter field — the curve is genus 0
// and the integral is always elementary when the u-integral is (Chebyshev families with
// (p+1)/q ∈ ℤ land here). The antiderivative identity is verified EXACTLY in u-space
// (dF/du = g(u), rational — fast, parameter-instantiation-guarded); the chain rule then makes
// F(w^(1/Q)) an exact antiderivative, so back-substitution needs no further radical-tower
// verification.
func tryIntegrateLinearRadicandRationalize(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	groups := map[string]*linearRadicandGroup{}
	collectLinearRadicandGroups(expr, variable, groups)
	if len(groups) != 1 {
		return "", false
	}
	var key string
	var group *linearRadicandGroup
	for k, g := range groups {
		key, group = k, g
	}

	// Scope guard: the integrand must be algebraic in x apart from the matched radical
	// occurrences of this one radicand (no sin(x), log(x), a second distinct sqrt/cbrt base, ...).
	if hasNonMatchingRadicalCallOfVar(expr, variable, key) {
		return "", false
	}

	// The radicand must be linear in x with x-free coefficients α, β (β ≠ 0), and itself
	// radical-free (no nested extensions).
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(group.base)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return "", false
	}
	if rf.Den == nil || !rf.Den.IsConstant() || rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
		return "", false
	}
	denInv := new(big.Rat).Inv(new(big.Rat).Set(rf.Den.Const))
	gPoly := rf.Num.Mul(NewPolyConst(denInv))

	deg2Str, betaStr, alphaStr, ok := quadraticCoeffStrings(gPoly, variable)
	if !ok || deg2Str != "0" || betaStr == "0" {
		return "", false
	}

	q := group.q
	uVar := freshVariableName("uLinRad", expr)

	// x = (u^Q - α)/β ; dx = (Q*u^(Q-1)/β) du.
	xOfUStr := fmt.Sprintf("((%s^%d - (%s))/(%s))", uVar, q, alphaStr, betaStr)
	var dxduStr string
	if q-1 == 0 {
		dxduStr = fmt.Sprintf("(%d/(%s))", q, betaStr)
	} else {
		dxduStr = fmt.Sprintf("(%d*%s^%d/(%s))", q, uVar, q-1, betaStr)
	}

	rewritten, rok := rewriteLinearRadicandAST(expr, variable, key, q, uVar)
	if !rok || rewritten == nil {
		return "", false
	}

	xOfUAST, e1 := parser.Parse(xOfUStr)
	dxduAST, e2 := parser.Parse(dxduStr)
	if len(e1) > 0 || len(e2) > 0 || xOfUAST == nil || dxduAST == nil {
		return "", false
	}

	sub := substituteSymbolAST(rewritten, variable, xOfUAST)
	transformed := mulExpr(sub, dxduAST)
	transformedStr := formatExpr(rewriteNeutralElements(transformed))
	if strings.TrimSpace(transformedStr) == "" {
		return "", false
	}

	antiU, err := integrateStringSentinel(transformedStr, uVar)
	if err != nil || antiU == "" || strings.Contains(antiU, "Non-elementary") {
		return "", false
	}

	radicandStr := formatExpr(group.base)
	var uBack string
	if q == 2 {
		uBack = "sqrt(" + radicandStr + ")"
	} else {
		uBack = fmt.Sprintf("(%s)^(1/%d)", radicandStr, q)
	}

	out, subOK := substituteFreshPrimitiveVariable(antiU, uVar, uBack)
	if !subOK || strings.TrimSpace(out) == "" {
		return "", false
	}

	// Tidy *1/+0/^1 artifacts introduced by the string-built substitution.
	if oAST, oErrs := parser.Parse(out); len(oErrs) == 0 && oAST != nil {
		if s := formatExpr(rewriteNeutralElements(oAST)); strings.TrimSpace(s) != "" {
			out = s
		}
	}

	// Verification. Try the branch-safe numeric derivative check of the FINAL x-space
	// antiderivative FIRST: it is fast and decisive for the arctan+radical forms this handler
	// produces for the parametric even-quadratic family (∫1/((a+b*x)^m*(c+d*x)^{p/2})dx), whose
	// u-integral is certified by an exact partial-fraction identity and emits a FORMAL arctan whose
	// real branch depends on a parameter sign — the exact symbolic/instantiation check is
	// inconclusive by nature there (bead Ferratica-mmbr) AND swells with degree over the
	// parameter field. Only when the numeric check is inapplicable/inconclusive do we fall back to
	// the instantiation-first guarded symbolic verifier (needed for non-numerically-evaluable
	// results, e.g. special-function outputs). A candidate that fails both is declined; nothing
	// unverified is shipped.
	paramSet := map[string]bool{}
	collectFreeSymbols(expr, paramSet)
	delete(paramSet, variable)
	delete(paramSet, "pi")
	delete(paramSet, "e")
	params := make([]string, 0, len(paramSet))
	for p := range paramSet {
		params = append(params, p)
	}
	if verifyAntiderivativeNumeric(formatExpr(expr), out, variable, params) {
		return out, true
	}
	ver := verifySymbolicCandidateGuarded(transformedStr, antiU, uVar)
	if !ver.AcceptsUnskipped() {
		return "", false
	}

	return out, true
}

// linearRadicandOccurrenceFraction returns the (p, q) exponent fraction (base^(p/q)) that node n
// represents if it is a candidate linear-radicand occurrence (sqrt/cbrt call, or a fractional
// integer-power BinaryExpr) whose base DEPENDS on variable, along with the radicand base and
// whether it matched at all. Mirrors constantRadicalOccurrenceFraction, but requires the
// complementary condition (variable-DEPENDENT radicand, rather than variable-free).
func linearRadicandOccurrenceFraction(n ast.Expr, variable string) (base ast.Expr, p, q int, ok bool) {
	switch e := n.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return nil, 0, 0, false
		}
		switch e.Callee.Name {
		case "sqrt":
			if containsVariable(e.Args[0], variable) {
				return e.Args[0], 1, 2, true
			}
		case "cbrt":
			if containsVariable(e.Args[0], variable) {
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
		if containsVariable(e.Left, variable) {
			return e.Left, int(pBig.Int64()), int(qBig.Int64()), true
		}
		return nil, 0, 0, false
	default:
		return nil, 0, 0, false
	}
}

// collectLinearRadicandGroups walks expr and records, per distinct variable-dependent linear
// radicand candidate (keyed by its canonical formatted string), the LCM Q of every
// fractional-exponent denominator under which that radicand was found. The caller declines unless
// exactly one distinct key is found (a second distinct radicand base, or a radicand that turns out
// not to be linear-in-x-with-x-free-coefficients, is out of scope for this handler).
func collectLinearRadicandGroups(expr ast.Expr, variable string, groups map[string]*linearRadicandGroup) {
	if expr == nil {
		return
	}
	if base, _, q, ok := linearRadicandOccurrenceFraction(expr, variable); ok {
		key := formatExpr(base)
		g, exists := groups[key]
		if !exists {
			g = &linearRadicandGroup{base: base, q: q}
			groups[key] = g
		} else {
			g.q = lcmInt(g.q, q)
		}
		// Keep walking into the radicand itself: a nested distinct radical (e.g.
		// sqrt(x+sqrt(x))) must still be discovered so the "exactly one key" gate declines it.
		collectLinearRadicandGroups(base, variable, groups)
		return
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		for _, a := range e.Args {
			collectLinearRadicandGroups(a, variable, groups)
		}
	case *ast.BinaryExpr:
		collectLinearRadicandGroups(e.Left, variable, groups)
		collectLinearRadicandGroups(e.Right, variable, groups)
	case *ast.UnaryExpr:
		collectLinearRadicandGroups(e.Expr, variable, groups)
	}
}

// rewriteLinearRadicandAST rebuilds expr, replacing every matched occurrence of the (single)
// grouped radicand (formatted key radicandKey, LCD q) with u^(p*q/occQ), an exact integer power of
// the fresh symbol uVar by construction of q. Returns ok=false if an exponent fails to divide
// evenly (should not happen given q's construction, but is checked defensively).
func rewriteLinearRadicandAST(expr ast.Expr, variable, radicandKey string, q int, uVar string) (ast.Expr, bool) {
	if expr == nil {
		return nil, true
	}
	if base, p, occQ, ok := linearRadicandOccurrenceFraction(expr, variable); ok && formatExpr(base) == radicandKey {
		if occQ == 0 || q%occQ != 0 {
			return nil, false
		}
		e := p * (q / occQ)
		return constantRadicalPowerNode(uVar, e), true
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			rewritten, ok := rewriteLinearRadicandAST(a, variable, radicandKey, q, uVar)
			if !ok {
				return nil, false
			}
			args[i] = rewritten
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	case *ast.BinaryExpr:
		left, okL := rewriteLinearRadicandAST(e.Left, variable, radicandKey, q, uVar)
		if !okL {
			return nil, false
		}
		right, okR := rewriteLinearRadicandAST(e.Right, variable, radicandKey, q, uVar)
		if !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	case *ast.UnaryExpr:
		inner, okI := rewriteLinearRadicandAST(e.Expr, variable, radicandKey, q, uVar)
		if !okI {
			return nil, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	default:
		return expr, true
	}
}

// hasNonMatchingRadicalCallOfVar reports whether expr applies any function to a sub-expression
// depending on variable OTHER than the matched sqrt/cbrt occurrence of the one radicand this
// handler targets (formatted key radicandKey) — i.e. the integrand is not purely algebraic in x
// apart from that single radical tower. Mirrors hasNonSqrtCallOfVar, but whitelists cbrt as well
// as sqrt, and restricts the whitelist to calls whose argument formats to radicandKey (a second,
// distinct sqrt/cbrt base is treated as a non-matching call and declines this handler).
func hasNonMatchingRadicalCallOfVar(e ast.Expr, variable, radicandKey string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil {
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			if (name == "sqrt" || name == "cbrt") && len(n.Args) == 1 && formatExpr(n.Args[0]) == radicandKey {
				return false
			}
		}
		for _, a := range n.Args {
			if containsVariable(a, variable) {
				return true
			}
		}
		for _, a := range n.Args {
			if hasNonMatchingRadicalCallOfVar(a, variable, radicandKey) {
				return true
			}
		}
		return false
	case *ast.UnaryExpr:
		return hasNonMatchingRadicalCallOfVar(n.Expr, variable, radicandKey)
	case *ast.BinaryExpr:
		return hasNonMatchingRadicalCallOfVar(n.Left, variable, radicandKey) || hasNonMatchingRadicalCallOfVar(n.Right, variable, radicandKey)
	}
	return false
}
