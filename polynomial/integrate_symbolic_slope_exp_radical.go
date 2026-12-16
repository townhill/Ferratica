package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateSymbolicSlopeExpRadical integrates R(w, sqrt(quadratic in w)) where the
// carrier w = exp(s*x + c) has a SYMBOLIC exponent slope s (an x-free expression such as
// log(a) or a parameter k), rather than the rational slope the numeric exp-carrier route
// requires. The existing tryIntegrateExpQuadraticRadicalSubstitution stores the slope as a
// *big.Rat, so a base like a^(2x) = exp(2*log(a)*x) — or exp(2*k*x) — declines even though
// the substitution w = exp(s*x+c), dx = dw/(s*w) reduces the integrand to R(w,sqrt(quad))/(s*w),
// which the sqrt-quadratic integrator handles with s carried as a symbolic constant.
//
// The result is accepted only after the numeric derivative certificate confirms it, so a
// mis-identified carrier simply declines.
//
// Ferratica-m0bs case 1: 1/sqrt(a^(2*x)-1) -> arctan(sqrt(a^(2*x)-1))/log(a).
func tryIntegrateSymbolicSlopeExpRadical(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	params := collectFreeParams(expr, variable)
	if rewritten, changed := rewriteEulerPowerToExp(expr); changed && rewritten != nil {
		expr = rewritten
	}
	// rewriteEulerPowerToExp only handles the Euler base e; a general base^(k*x+c) with an
	// x-free base (a^(2*x), 2^(2*x)) must also become exp((k*x+c)*log(base)) so the carrier
	// substitution below can see it.
	expr = rewritePowerBaseToExp(expr, variable)
	if !exprContainsSqrtCall(expr) {
		return "", false
	}

	carrierArg, slope, ok := findSymbolicSlopeExpCarrier(expr, variable)
	if !ok || carrierArg == nil || slope == nil {
		return "", false
	}

	wVar := chooseFreshAuxVar(expr, "w")
	replaced, ok := replaceExpArgWithSymbol(expr, carrierArg, variable, wVar)
	if !ok || replaced == nil || exprContainsSymbol(replaced, variable) {
		return "", false
	}

	// dx = dw/(s*w): the transformed integrand is R(w,sqrt(quad))/(s*w).
	jac := ast.NewMul(cloneExprAST(slope), ast.NewVariable(wVar))
	transformed := rewriteNeutralElements(ast.NewDiv(replaced, jac))
	if !containsSquareRootLikeAST(transformed) {
		return "", false
	}

	primW, err := integrateStringWithParamsSentinel(formatExpr(transformed), wVar, params)
	if err != nil || strings.TrimSpace(primW) == "" ||
		strings.Contains(primW, "Non-elementary") || containsExposedInternalVar(primW, wVar) {
		return "", false
	}

	primAST, errs := parser.Parse(primW)
	if len(errs) > 0 || primAST == nil {
		return "", false
	}
	carrier := ast.Expr(&ast.CallExpr{Callee: &ast.Symbol{Name: "exp"}, Args: []ast.Expr{cloneExprAST(carrierArg)}})
	backAST := substituteSymbolAST(primAST, wVar, carrier)
	resStr := strings.TrimSpace(formatExpr(rewriteNeutralElements(backAST)))
	if resStr == "" {
		return "", false
	}
	if verifyAntiderivativeNumericVerdict(formatExpr(expr), resStr, variable, params) == numericDerivativeFail {
		return "", false
	}
	return normalizeKeptPatternResult(resStr), true
}

// findSymbolicSlopeExpCarrier returns the affine exponent (and its x-slope) of an exp(...)
// carrier whose slope is symbolic (not a rational literal). Only a single distinct carrier
// exponent is accepted, which is exactly the base^(k*x) family this route targets.
func findSymbolicSlopeExpCarrier(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	var found ast.Expr
	distinct := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(strings.TrimSpace(n.Callee.Name)) == "exp" && len(n.Args) == 1 {
				if containsVariable(n.Args[0], variable) {
					distinct[formatExpr(n.Args[0])] = true
					if found == nil {
						found = n.Args[0]
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(expr)
	if found == nil || len(distinct) != 1 {
		return nil, nil, false
	}
	coeffs, ok := astPolyCoeffsInVar(found, variable)
	if !ok || len(coeffs) != 2 || coeffs[1] == nil || isZeroExprAST(coeffs[1]) {
		return nil, nil, false
	}
	if _, isNumeric := extractNumericConstant(coeffs[1]); isNumeric {
		// Rational slope: the existing numeric exp-carrier route already handles this.
		return nil, nil, false
	}
	return found, coeffs[1], true
}

// replaceExpArgWithSymbol replaces every exp(carrierArg) with the symbol wVar. The single
// distinct carrier is guaranteed by findSymbolicSlopeExpCarrier, so exact (formatted) match
// of the argument is sufficient.
func replaceExpArgWithSymbol(expr ast.Expr, carrierArg ast.Expr, variable, wVar string) (ast.Expr, bool) {
	target := formatExpr(carrierArg)
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(strings.TrimSpace(n.Callee.Name)) == "exp" &&
				len(n.Args) == 1 && formatExpr(n.Args[0]) == target {
				return ast.NewVariable(wVar)
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		default:
			return e
		}
	}
	return rewrite(expr), true
}

// rewritePowerBaseToExp converts base^(expo) into exp(expo*log(base)) whenever the base is
// free of the integration variable and the exponent contains it (a^(2*x), 2^(2*x)). Powers
// with an x-dependent base (x^2, (1+x)^(1/2)) are left untouched, so ordinary polynomial and
// radical factors are unaffected.
func rewritePowerBaseToExp(expr ast.Expr, variable string) ast.Expr {
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		left := rewritePowerBaseToExp(n.Left, variable)
		right := rewritePowerBaseToExp(n.Right, variable)
		if n.Op == ast.BinaryPow && !containsVariable(left, variable) && containsVariable(right, variable) {
			return &ast.CallExpr{
				Callee: &ast.Symbol{Name: "exp"},
				Args:   []ast.Expr{ast.NewMul(right, &ast.CallExpr{Callee: &ast.Symbol{Name: "log"}, Args: []ast.Expr{left}})},
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rewritePowerBaseToExp(n.Expr, variable)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = rewritePowerBaseToExp(a, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return expr
	}
}
