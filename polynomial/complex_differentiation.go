package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"regexp"
	"strings"
)

type holomorphicAnalysis struct {
	region complexRegion
	reason string
}

func analyzeComplexHolomorphic(expr ast.Expr, variable string) (holomorphicAnalysis, error) {
	analysis := holomorphicAnalysis{region: newComplexRegion(variable)}
	if expr == nil {
		return analysis, fmt.Errorf("nil expression")
	}
	if !containsVariable(expr, variable) {
		return analysis, nil
	}

	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return analysis, nil
	case *ast.Symbol:
		return analysis, nil
	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return analysis, fmt.Errorf("invalid unary expression")
		}
		return analyzeComplexHolomorphic(n.Expr, variable)
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return analysis, fmt.Errorf("invalid binary expression")
		}
		left, err := analyzeComplexHolomorphic(n.Left, variable)
		if err != nil {
			return analysis, err
		}
		right, err := analyzeComplexHolomorphic(n.Right, variable)
		if err != nil {
			return analysis, err
		}
		analysis.region.merge(left.region)
		analysis.region.merge(right.region)
		if left.reason != "" {
			analysis.reason = left.reason
			return analysis, nil
		}
		if right.reason != "" {
			analysis.reason = right.reason
			return analysis, nil
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return analysis, nil
		case ast.BinaryDiv:
			analysis.region.add(restrictNonZero, n.Right)
			return analysis, nil
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return analysis, fmt.Errorf("holomorphic analysis currently requires a constant exponent")
			}
			if rat, ok := evalNumericRat(n.Right); ok && rat != nil {
				if rat.IsInt() {
					if rat.Sign() < 0 {
						analysis.region.add(restrictNonZero, n.Left)
					}
					return analysis, nil
				}
				analysis.region.add(restrictNotInNonPositiveRealAxis, n.Left)
				return analysis, nil
			}
			analysis.region.add(restrictNotInNonPositiveRealAxis, n.Left)
			return analysis, nil
		default:
			return analysis, fmt.Errorf("unsupported binary operator %s", n.Op)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return analysis, fmt.Errorf("unsupported function form")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if isConfluentHypergeometricLikeName(name) {
			if len(n.Args) != 3 {
				return analysis, fmt.Errorf("%s requires exactly 3 arguments", n.Callee.Name)
			}
			child, err := analyzeComplexHolomorphic(n.Args[2], variable)
			if err != nil {
				return analysis, err
			}
			analysis.region.merge(child.region)
			if child.reason != "" {
				analysis.reason = child.reason
				return analysis, nil
			}
			if isHypergeometricULikeName(name) {
				analysis.region.add(restrictNotInNonPositiveRealAxis, n.Args[2])
			}
			return analysis, nil
		}
		if isWhittakerLikeName(name) {
			if len(n.Args) != 3 {
				return analysis, fmt.Errorf("%s requires exactly 3 arguments", n.Callee.Name)
			}
			child, err := analyzeComplexHolomorphic(n.Args[2], variable)
			if err != nil {
				return analysis, err
			}
			analysis.region.merge(child.region)
			if child.reason != "" {
				analysis.reason = child.reason
				return analysis, nil
			}
			analysis.region.add(restrictNotInNonPositiveRealAxis, n.Args[2])
			return analysis, nil
		}
		if isBesselLikeName(name) {
			if len(n.Args) != 2 {
				return analysis, fmt.Errorf("%s requires exactly 2 arguments", n.Callee.Name)
			}
			child, err := analyzeComplexHolomorphic(n.Args[1], variable)
			if err != nil {
				return analysis, err
			}
			analysis.region.merge(child.region)
			if child.reason != "" {
				analysis.reason = child.reason
				return analysis, nil
			}
			if isBesselBranchCutLikeName(name) {
				analysis.region.add(restrictNotInNonPositiveRealAxis, n.Args[1])
			}
			return analysis, nil
		}
		if isLaguerreLikeName(name) {
			if len(n.Args) != 3 {
				return analysis, fmt.Errorf("%s requires exactly 3 arguments", n.Callee.Name)
			}
			child, err := analyzeComplexHolomorphic(n.Args[2], variable)
			if err != nil {
				return analysis, err
			}
			analysis.region.merge(child.region)
			if child.reason != "" {
				analysis.reason = child.reason
				return analysis, nil
			}
			return analysis, nil
		}
		if len(n.Args) != 1 {
			return analysis, fmt.Errorf("unsupported function form")
		}
		child, err := analyzeComplexHolomorphic(n.Args[0], variable)
		if err != nil {
			return analysis, err
		}
		analysis.region.merge(child.region)
		if child.reason != "" {
			analysis.reason = child.reason
			return analysis, nil
		}
		arg := n.Args[0]
		switch name {
		case "exp", "sin", "cos", "sinh", "cosh", "erf", "erfc", "erfi":
			return analysis, nil
		case "tan", "sec":
			analysis.region.add(restrictNonZero, ast.NewCall("cos", cloneExprAST(arg)))
			return analysis, nil
		case "cot", "csc":
			analysis.region.add(restrictNonZero, ast.NewCall("sin", cloneExprAST(arg)))
			return analysis, nil
		case "tanh", "sech":
			analysis.region.add(restrictNonZero, ast.NewCall("cosh", cloneExprAST(arg)))
			return analysis, nil
		case "coth", "csch":
			analysis.region.add(restrictNonZero, ast.NewCall("sinh", cloneExprAST(arg)))
			return analysis, nil
		case "log", "sqrt":
			analysis.region.add(restrictNotInNonPositiveRealAxis, arg)
			return analysis, nil
		case "abs", "modulus", "arg", "re", "im", "conj", "conjugate":
			analysis.reason = fmt.Sprintf("contains non-holomorphic operator %s", name)
			return analysis, nil
		default:
			return analysis, fmt.Errorf("unsupported complex elementary function %q", n.Callee.Name)
		}
	default:
		return analysis, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func simplifyStandaloneFormattedExpr(expr ast.Expr, variable string) string {
	return simplifyStandaloneFormattedExprMode(expr, variable, false)
}

// simplifyStandaloneFormattedExprMode is simplifyStandaloneFormattedExpr with the simplifier's
// radical mode chosen by the caller: branchSafe keeps a radical whose algebraic simplification is
// not its principal value (simplifyStringInternalMode).
func simplifyStandaloneFormattedExprMode(expr ast.Expr, variable string, branchSafe bool) string {
	if expr == nil {
		return "0"
	}
	cleaned := normalizeStandaloneExprMode(rewriteNeutralElements(cloneExprAST(expr)), variable, branchSafe)
	raw := ast.Format(cleaned)
	out, err := simplifyStringInternalMode(raw, variable, branchSafe)
	if err == nil && strings.TrimSpace(out) != "" {
		return out
	}
	return raw
}

func zeroExprAST() ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(0, 1))
}

func oneExprAST() ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(1, 1))
}

func rewriteSimpleComplexLiterals(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch n := expr.(type) {
	case *ast.ComplexLiteral:
		if n == nil {
			return nil
		}
		re, _ := n.Real.Rat(nil)
		im, _ := n.Imag.Rat(nil)
		if re != nil && im != nil {
			if im.Sign() == 0 {
				return ast.NewNumberLiteral(re)
			}
			if re.Sign() == 0 && im.Cmp(big.NewRat(1, 1)) == 0 {
				return &ast.Symbol{Name: "i"}
			}
			if re.Sign() == 0 && im.Cmp(big.NewRat(-1, 1)) == 0 {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: &ast.Symbol{Name: "i"}}
			}
		}
		return cloneExprAST(expr)
	case *ast.UnaryExpr:
		if n == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: rewriteSimpleComplexLiterals(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return nil
		}
		return &ast.BinaryExpr{
			Op:    n.Op,
			Left:  rewriteSimpleComplexLiterals(n.Left),
			Right: rewriteSimpleComplexLiterals(n.Right),
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return nil
		}
		args := make([]ast.Expr, 0, len(n.Args))
		for _, arg := range n.Args {
			args = append(args, rewriteSimpleComplexLiterals(arg))
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: n.Callee.Name}, Args: args}
	default:
		return cloneExprAST(expr)
	}
}

// derivativeIsNumber reports that the derivative expr is the number value: as a literal, or as a rational function
// over Q with every call and every radical an indeterminate (exactRationalReader). The string simplifier may not
// decide it: that reads sqrt(x^2) as x, so D exp(sqrt(x^2)-x) came out as 0 and D exp(sqrt(x^2)) as exp(sqrt(x^2)),
// each right on half the plane only (Corless-Jeffrey, The Unwinding Number, §5.2; Ferratica-ouwe9). A 0 or 1
// that is missed stays in the derivative as a factor.
func derivativeIsNumber(expr ast.Expr, value int64) bool {
	want := big.NewRat(value, 1)
	if q, ok := extractSimpleRationalLiteral(rewriteNeutralElements(expr)); ok && q != nil {
		return q.Cmp(want) == 0
	}
	return (&exactRationalReader{atoms: true}).isZero(ast.NewSub(cloneExprAST(expr), ast.NewNumberLiteral(want)))
}

func isZeroDerivativeExpr(expr ast.Expr) bool {
	return expr == nil || derivativeIsNumber(expr, 0)
}

func multiplyByDerivative(factor ast.Expr, deriv ast.Expr) ast.Expr {
	if isZeroDerivativeExpr(deriv) {
		return zeroExprAST()
	}
	if derivativeIsNumber(deriv, 1) {
		return factor
	}
	return ast.NewMul(factor, deriv)
}

func complexDerivativeAST(expr ast.Expr, variable string) (ast.Expr, error) {
	if expr == nil {
		return zeroExprAST(), nil
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return zeroExprAST(), nil
	case *ast.Symbol:
		if n == nil {
			return zeroExprAST(), nil
		}
		if n.Name == variable {
			return oneExprAST(), nil
		}
		return zeroExprAST(), nil
	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return nil, fmt.Errorf("invalid unary expression")
		}
		inner, err := complexDerivativeAST(n.Expr, variable)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, nil
		case ast.UnaryMinus:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: inner}, nil
		default:
			return nil, fmt.Errorf("unsupported unary operator %s", n.Op)
		}
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return nil, fmt.Errorf("invalid binary expression")
		}
		leftDeriv, err := complexDerivativeAST(n.Left, variable)
		if err != nil {
			return nil, err
		}
		rightDeriv, err := complexDerivativeAST(n.Right, variable)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return ast.NewAdd(leftDeriv, rightDeriv), nil
		case ast.BinarySub:
			return ast.NewSub(leftDeriv, rightDeriv), nil
		case ast.BinaryMul:
			return ast.NewAdd(
				ast.NewMul(leftDeriv, cloneExprAST(n.Right)),
				ast.NewMul(cloneExprAST(n.Left), rightDeriv),
			), nil
		case ast.BinaryDiv:
			num := ast.NewSub(
				ast.NewMul(leftDeriv, cloneExprAST(n.Right)),
				ast.NewMul(cloneExprAST(n.Left), rightDeriv),
			)
			den := ast.NewPower(cloneExprAST(n.Right), ast.NewNumberLiteral(big.NewRat(2, 1)))
			return ast.NewDiv(num, den), nil
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return nil, fmt.Errorf("complex_diff currently requires a constant exponent")
			}
			baseDeriv := leftDeriv
			if isZeroDerivativeExpr(baseDeriv) {
				return zeroExprAST(), nil
			}
			var newExp ast.Expr = ast.NewSub(cloneExprAST(n.Right), oneExprAST())
			if q, ok := extractSimpleRationalLiteral(n.Right); ok && q != nil {
				newExp = ast.NewNumberLiteral(q.Sub(q, big.NewRat(1, 1)))
			}
			factor := ast.NewMul(cloneExprAST(n.Right), ast.NewPower(cloneExprAST(n.Left), newExp))
			return multiplyByDerivative(factor, baseDeriv), nil
		default:
			return nil, fmt.Errorf("unsupported binary operator %s", n.Op)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return nil, fmt.Errorf("unsupported function form")
		}
		if !containsVariable(n, variable) {
			return zeroExprAST(), nil
		}
		if deriv, ok, err := slaterSpecialDerivativeAST(n, variable, complexDerivativeAST); ok {
			if err != nil {
				return nil, err
			}
			if deriv == nil {
				return nil, fmt.Errorf("unsupported Slater special-function form")
			}
			return deriv, nil
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if len(n.Args) != 1 {
			return nil, fmt.Errorf("unsupported function form")
		}
		arg := cloneExprAST(n.Args[0])
		argDeriv, err := complexDerivativeAST(n.Args[0], variable)
		if err != nil {
			return nil, err
		}
		switch name {
		case "exp":
			return multiplyByDerivative(ast.NewCall("exp", arg), argDeriv), nil
		case "log":
			if isExponentialCall(arg) {
				// (log(exp(u)))' = u': the unwinding number is locally constant.
				return complexDerivativeAST(arg.(*ast.CallExpr).Args[0], variable)
			}
			return multiplyByDerivative(ast.NewDiv(oneExprAST(), arg), argDeriv), nil
		case "sqrt":
			return multiplyByDerivative(ast.NewDiv(oneExprAST(), ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewCall("sqrt", arg))), argDeriv), nil
		case "sin":
			return multiplyByDerivative(ast.NewCall("cos", arg), argDeriv), nil
		case "cos":
			return multiplyByDerivative(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("sin", arg)}, argDeriv), nil
		case "tan":
			return multiplyByDerivative(ast.NewPower(ast.NewCall("sec", arg), ast.NewNumberLiteral(big.NewRat(2, 1))), argDeriv), nil
		case "sec":
			return multiplyByDerivative(ast.NewMul(ast.NewCall("sec", cloneExprAST(n.Args[0])), ast.NewCall("tan", arg)), argDeriv), nil
		case "csc":
			return multiplyByDerivative(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(ast.NewCall("csc", cloneExprAST(n.Args[0])), ast.NewCall("cot", arg))}, argDeriv), nil
		case "cot":
			return multiplyByDerivative(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewPower(ast.NewCall("csc", arg), ast.NewNumberLiteral(big.NewRat(2, 1)))}, argDeriv), nil
		case "sinh":
			return multiplyByDerivative(ast.NewCall("cosh", arg), argDeriv), nil
		case "cosh":
			return multiplyByDerivative(ast.NewCall("sinh", arg), argDeriv), nil
		case "erf", "erfc", "erfi":
			// NIST Handbook 7.2.1-7.2.2; erfi(z) = -i*erf(i*z).
			exponent := ast.Expr(ast.NewPower(arg, ast.NewNumberLiteral(big.NewRat(2, 1))))
			if name != "erfi" {
				exponent = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: exponent}
			}
			slope := int64(2)
			if name == "erfc" {
				slope = -2
			}
			scale := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(slope, 1)), ast.NewCall("sqrt", &ast.Symbol{Name: "pi"}))
			return multiplyByDerivative(ast.NewMul(scale, ast.NewCall("exp", exponent)), argDeriv), nil
		case "tanh":
			return multiplyByDerivative(ast.NewPower(ast.NewCall("sech", arg), ast.NewNumberLiteral(big.NewRat(2, 1))), argDeriv), nil
		case "sech":
			return multiplyByDerivative(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(ast.NewCall("sech", cloneExprAST(n.Args[0])), ast.NewCall("tanh", arg))}, argDeriv), nil
		case "csch":
			return multiplyByDerivative(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(ast.NewCall("csch", cloneExprAST(n.Args[0])), ast.NewCall("coth", arg))}, argDeriv), nil
		case "coth":
			return multiplyByDerivative(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewPower(ast.NewCall("csch", arg), ast.NewNumberLiteral(big.NewRat(2, 1)))}, argDeriv), nil
		case "abs", "modulus", "arg", "re", "im", "conj", "conjugate":
			return nil, fmt.Errorf("contains non-holomorphic operator %s", name)
		default:
			return nil, fmt.Errorf("unsupported complex elementary function %q", n.Callee.Name)
		}
	default:
		return nil, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func complexCartesianArgumentExpr(variable string) ast.Expr {
	return ast.NewAdd(
		&ast.Symbol{Name: "x"},
		ast.NewMul(&ast.Symbol{Name: "i"}, &ast.Symbol{Name: "y"}),
	)
}

func rewriteAbsSquaredToConjugateProduct(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return nil
		}
		if n.Op == ast.BinaryPow {
			if rat, ok := evalNumericRat(n.Right); ok && rat != nil && rat.Cmp(big.NewRat(2, 1)) == 0 {
				if call, ok := n.Left.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
					name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
					if name == "abs" || name == "modulus" {
						arg := rewriteAbsSquaredToConjugateProduct(call.Args[0])
						return ast.NewMul(cloneExprAST(arg), ast.NewCall("conjugate", cloneExprAST(arg)))
					}
				}
			}
		}
		return &ast.BinaryExpr{
			Op:    n.Op,
			Left:  rewriteAbsSquaredToConjugateProduct(n.Left),
			Right: rewriteAbsSquaredToConjugateProduct(n.Right),
		}
	case *ast.UnaryExpr:
		if n == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: rewriteAbsSquaredToConjugateProduct(n.Expr)}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return nil
		}
		args := make([]ast.Expr, 0, len(n.Args))
		for _, arg := range n.Args {
			args = append(args, rewriteAbsSquaredToConjugateProduct(arg))
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: n.Callee.Name}, Args: args}
	default:
		return cloneExprAST(expr)
	}
}

func buildCRData(expr, variable string) (map[string]string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	parsed = rewriteAbsSquaredToConjugateProduct(parsed)
	cartesian := substituteSymbolAST(cloneExprAST(parsed), variable, complexCartesianArgumentExpr(variable))
	cartesian = normalizeStandaloneExpr(cartesian, "x")
	cc, err := evalStandaloneComplexSymbolicExpr(cartesian)
	if err != nil {
		return nil, fmt.Errorf("cr_test currently supports expressions reducible to explicit x+iy real/imaginary parts: %w", err)
	}
	u := simplifyStandaloneFormattedExpr(cc.Re, "x")
	v := simplifyStandaloneFormattedExpr(cc.Im, "x")
	ux, err := DifferentiateString(u, "x")
	if err != nil {
		return nil, err
	}
	uy, err := DifferentiateString(u, "y")
	if err != nil {
		return nil, err
	}
	vx, err := DifferentiateString(v, "x")
	if err != nil {
		return nil, err
	}
	vy, err := DifferentiateString(v, "y")
	if err != nil {
		return nil, err
	}
	uxAST, err := parseStandaloneExpr(ux)
	if err != nil {
		return nil, err
	}
	uyAST, err := parseStandaloneExpr(uy)
	if err != nil {
		return nil, err
	}
	vxAST, err := parseStandaloneExpr(vx)
	if err != nil {
		return nil, err
	}
	vyAST, err := parseStandaloneExpr(vy)
	if err != nil {
		return nil, err
	}
	cr1 := simplifyStandaloneFormattedExpr(ast.NewSub(uxAST, vyAST), "x")
	cr2 := simplifyStandaloneFormattedExpr(ast.NewAdd(vxAST, uyAST), "x")
	satisfies := "false"
	if realExprCanonicalString(mustParseStandalone(cr1)) == "0" && realExprCanonicalString(mustParseStandalone(cr2)) == "0" {
		satisfies = "true"
	}
	return map[string]string{
		"u":           u,
		"v":           v,
		"ux":          ux,
		"uy":          uy,
		"vx":          vx,
		"vy":          vy,
		"ux_minus_vy": cr1,
		"vx_plus_uy":  cr2,
		"satisfies":   satisfies,
	}, nil
}

func mustParseStandalone(expr string) ast.Expr {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return zeroExprAST()
	}
	return normalizeStandaloneExpr(parsed, "x")
}

func formatStandaloneObject(fields []string) string {
	return "{" + strings.Join(fields, ", ") + "}"
}

func substituteXYIntoString(expr string, xVal, yVal ast.Expr) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	parsed = substituteSymbolAST(parsed, "x", xVal)
	parsed = substituteSymbolAST(parsed, "y", yVal)
	return simplifyStandaloneFormattedExpr(parsed, "x"), nil
}

func substituteSingleVarIntoString(expr, variable string, value ast.Expr) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	replacement := "(" + ast.Format(value) + ")"
	tokenPattern := regexp.MustCompile(`\b` + regexp.QuoteMeta(variable) + `\b`)
	substituted := tokenPattern.ReplaceAllString(ast.Format(parsed), replacement)
	substitutedAST, err := parseStandaloneExpr(substituted)
	if err != nil {
		return "", err
	}
	substitutedAST = normalizeStandaloneExpr(substitutedAST, variable)
	return simplifyStandaloneFormattedExpr(substitutedAST, variable), nil
}

func ComplexDifferentiateString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	analysis, err := analyzeComplexHolomorphic(parsed, variable)
	if err != nil {
		return "", err
	}
	if analysis.reason != "" && containsVariable(parsed, variable) {
		return "", fmt.Errorf("%s", analysis.reason)
	}
	deriv, err := complexDerivativeAST(parsed, variable)
	if err != nil {
		return "", err
	}
	deriv = rewriteSimpleComplexLiterals(rewriteNeutralElements(deriv))
	return finalizeComplexDerivative(deriv, variable), nil
}

func ComplexDifferentiateInfoString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	analysis, err := analyzeComplexHolomorphic(parsed, variable)
	if err != nil {
		return "", err
	}
	if analysis.reason != "" && containsVariable(parsed, variable) {
		return "", fmt.Errorf("%s", analysis.reason)
	}
	deriv, err := ComplexDifferentiateString(expr, variable)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"f' = " + deriv,
		"domain = " + analysis.region.String(),
	}), nil
}

func CRTestString(expr, variable string, pointExpr ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	data, err := buildCRData(expr, variable)
	if err != nil {
		return "", err
	}
	fields := []string{
		"u = " + data["u"],
		"v = " + data["v"],
		"ux = " + data["ux"],
		"uy = " + data["uy"],
		"vx = " + data["vx"],
		"vy = " + data["vy"],
		"ux-vy = " + data["ux_minus_vy"],
		"vx+uy = " + data["vx_plus_uy"],
	}
	if len(pointExpr) == 0 {
		fields = append(fields, "satisfies = "+data["satisfies"])
		return formatStandaloneObject(fields), nil
	}
	point, err := parseStandaloneComplexConst(pointExpr[0])
	if err != nil {
		return "", err
	}
	pointCR1, err := substituteXYIntoString(data["ux_minus_vy"], point.Re, point.Im)
	if err != nil {
		return "", err
	}
	pointCR2, err := substituteXYIntoString(data["vx_plus_uy"], point.Re, point.Im)
	if err != nil {
		return "", err
	}
	pointSat := "false"
	if realExprCanonicalString(mustParseStandalone(pointCR1)) == "0" && realExprCanonicalString(mustParseStandalone(pointCR2)) == "0" {
		pointSat = "true"
	}
	fields = append(fields,
		"point = "+pointExpr[0],
		"(ux-vy)(point) = "+pointCR1,
		"(vx+uy)(point) = "+pointCR2,
		"satisfies = "+pointSat,
	)
	return formatStandaloneObject(fields), nil
}

func HolomorphicString(expr, variable string, pointExpr ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	analysis, err := analyzeComplexHolomorphic(parsed, variable)
	if err != nil {
		return "", err
	}
	if len(pointExpr) == 0 {
		if analysis.reason != "" {
			return "{} (" + analysis.reason + ")", nil
		}
		return analysis.region.String(), nil
	}
	if analysis.reason != "" {
		if diffInfo, diffErr := DifferentiableAtString(expr, variable, pointExpr[0]); diffErr == nil && strings.HasPrefix(diffInfo, "true ") {
			return differentiableToHolomorphicFailure(diffInfo), nil
		}
		return "false (" + analysis.reason + ")", nil
	}
	pointAST, err := parseStandaloneExpr(pointExpr[0])
	if err != nil {
		return "", err
	}
	pointAST = normalizeStandaloneExpr(pointAST, variable)
	ok, reason, err := analysis.region.containsPoint(pointAST)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (holomorphic at " + pointExpr[0] + ")", nil
	}
	if diffInfo, diffErr := DifferentiableAtString(expr, variable, pointExpr[0]); diffErr == nil && strings.HasPrefix(diffInfo, "true ") {
		return differentiableToHolomorphicFailure(diffInfo), nil
	}
	return "false (" + reason + ")", nil
}

func AnalyticString(expr, variable string, pointExpr ...string) (string, error) {
	return HolomorphicString(expr, variable, pointExpr...)
}

func differentiableToHolomorphicFailure(diffInfo string) string {
	if strings.HasPrefix(diffInfo, "true (") && strings.HasSuffix(diffInfo, ")") {
		return "false (" + strings.TrimSuffix(strings.TrimPrefix(diffInfo, "true ("), ")") + ")"
	}
	return "false (" + diffInfo + ")"
}

func substitutePointIntoRealExpr(expr ast.Expr, xVal, yVal ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	out := substituteSymbolAST(cloneExprAST(expr), "x", xVal)
	out = substituteSymbolAST(out, "y", yVal)
	return normalizeStandaloneExpr(out, "x")
}

func certifyRealContinuityAtPoint(expr ast.Expr) (bool, string, error) {
	if expr == nil {
		return true, "", nil
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return true, "", nil
	case *ast.Symbol:
		if n == nil {
			return false, "invalid symbol", fmt.Errorf("invalid symbol")
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		if name == "pi" || name == "e" {
			return true, "", nil
		}
		return false, fmt.Sprintf("unbound real symbol %s", n.Name), nil
	case *ast.UnaryExpr:
		if n == nil || n.Expr == nil {
			return false, "invalid unary expression", fmt.Errorf("invalid unary expression")
		}
		return certifyRealContinuityAtPoint(n.Expr)
	case *ast.BinaryExpr:
		if n == nil || n.Left == nil || n.Right == nil {
			return false, "invalid binary expression", fmt.Errorf("invalid binary expression")
		}
		ok, reason, err := certifyRealContinuityAtPoint(n.Left)
		if err != nil || !ok {
			return ok, reason, err
		}
		ok, reason, err = certifyRealContinuityAtPoint(n.Right)
		if err != nil || !ok {
			return ok, reason, err
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return true, "", nil
		case ast.BinaryDiv:
			sign, err := realExprSign(n.Right)
			if err != nil {
				return false, "", err
			}
			if sign == 0 {
				return false, "denominator is zero at the point", nil
			}
			return true, "", nil
		case ast.BinaryPow:
			rat, ok := evalNumericRat(n.Right)
			if !ok || rat == nil {
				return false, "cannot certify continuity for non-constant exponent", nil
			}
			baseSign, err := realExprSign(n.Left)
			if err != nil {
				return false, "", err
			}
			if rat.IsInt() {
				if rat.Sign() < 0 && baseSign == 0 {
					return false, "negative integer power has zero base at the point", nil
				}
				return true, "", nil
			}
			if rat.Sign() < 0 && baseSign == 0 {
				return false, "negative rational power has zero base at the point", nil
			}
			den := rat.Denom()
			if den.Bit(0) == 0 && baseSign < 0 {
				return false, "even-denominator rational power has negative base at the point", nil
			}
			return true, "", nil
		default:
			return false, fmt.Sprintf("unsupported real operator %s", n.Op), nil
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return false, "unsupported real function form", fmt.Errorf("unsupported real function form")
		}
		ok, reason, err := certifyRealContinuityAtPoint(n.Args[0])
		if err != nil || !ok {
			return ok, reason, err
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "exp", "sin", "cos", "sinh", "cosh", "abs", "besseli", "bessel_i", "besselj", "bessel_j":
			return true, "", nil
		case "hypergeometric1f1", "hyp1f1", "kummerm", "laguerrel", "laguerre_l":
			return true, "", nil
		case "hyperu", "kummeru", "hypergeometricu", "tricomiu", "bessely", "bessel_y", "besselk", "bessel_k", "hankelh1", "hankel_h1", "hankel1", "besselh1", "bessel_h1", "hankelh2", "hankel_h2", "hankel2", "besselh2", "bessel_h2", "whittakerm", "whittaker_m", "whittakerw", "whittaker_w":
			sign, err := realExprSign(n.Args[len(n.Args)-1])
			if err != nil {
				return false, "", err
			}
			if sign <= 0 {
				return false, "branch-cut argument is on the non-positive real axis at the point", nil
			}
			return true, "", nil
		case "tan", "sec":
			sign, err := realExprSign(ast.NewCall("cos", cloneExprAST(n.Args[0])))
			if err != nil {
				return false, "", err
			}
			if sign == 0 {
				return false, "cos(arg) vanishes at the point", nil
			}
			return true, "", nil
		case "cot", "csc":
			sign, err := realExprSign(ast.NewCall("sin", cloneExprAST(n.Args[0])))
			if err != nil {
				return false, "", err
			}
			if sign == 0 {
				return false, "sin(arg) vanishes at the point", nil
			}
			return true, "", nil
		case "tanh", "sech":
			sign, err := realExprSign(ast.NewCall("cosh", cloneExprAST(n.Args[0])))
			if err != nil {
				return false, "", err
			}
			if sign == 0 {
				return false, "cosh(arg) vanishes at the point", nil
			}
			return true, "", nil
		case "coth", "csch":
			sign, err := realExprSign(ast.NewCall("sinh", cloneExprAST(n.Args[0])))
			if err != nil {
				return false, "", err
			}
			if sign == 0 {
				return false, "sinh(arg) vanishes at the point", nil
			}
			return true, "", nil
		case "sqrt":
			sign, err := realExprSign(n.Args[0])
			if err != nil {
				return false, "", err
			}
			if sign < 0 {
				return false, "sqrt argument is negative at the point", nil
			}
			return true, "", nil
		case "log", "ln":
			sign, err := realExprSign(n.Args[0])
			if err != nil {
				return false, "", err
			}
			if sign <= 0 {
				return false, "log argument is non-positive at the point", nil
			}
			return true, "", nil
		case "atan", "arctan", "asin", "arcsin", "acos", "arccos":
			return true, "", nil
		default:
			return false, fmt.Sprintf("unsupported real function %s", n.Callee.Name), nil
		}
	default:
		return false, fmt.Sprintf("unsupported real expression type %T", expr), nil
	}
}

func pointDerivativeFromCRData(data map[string]string, point *complexConstExpr) (string, bool, error) {
	if data == nil || point == nil {
		return "", false, fmt.Errorf("missing CR data")
	}
	pointCR1, err := substituteXYIntoString(data["ux_minus_vy"], point.Re, point.Im)
	if err != nil {
		return "", false, err
	}
	pointCR2, err := substituteXYIntoString(data["vx_plus_uy"], point.Re, point.Im)
	if err != nil {
		return "", false, err
	}
	if realExprCanonicalString(mustParseStandalone(pointCR1)) != "0" || realExprCanonicalString(mustParseStandalone(pointCR2)) != "0" {
		return "", false, nil
	}
	partials := []string{data["ux"], data["uy"], data["vx"], data["vy"]}
	for _, partial := range partials {
		parsed, err := parseStandaloneExpr(partial)
		if err != nil {
			return "", false, err
		}
		substituted := substitutePointIntoRealExpr(parsed, point.Re, point.Im)
		ok, reason, err := certifyRealContinuityAtPoint(substituted)
		if err != nil {
			return "", false, err
		}
		if !ok {
			return "", false, fmt.Errorf("unable to certify continuity of partial derivatives: %s", reason)
		}
	}
	uxPoint, err := substituteXYIntoString(data["ux"], point.Re, point.Im)
	if err != nil {
		return "", false, err
	}
	vxPoint, err := substituteXYIntoString(data["vx"], point.Re, point.Im)
	if err != nil {
		return "", false, err
	}
	deriv := uxPoint
	if realExprCanonicalString(mustParseStandalone(vxPoint)) != "0" {
		cc := collapseStandaloneComplexConstExpr(&complexConstExpr{
			Re: mustParseStandalone(uxPoint),
			Im: mustParseStandalone(vxPoint),
		})
		deriv = formatStandaloneComplexExpr(cc)
	}
	return deriv, true, nil
}

func DifferentiableAtString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	point, err := parseStandaloneComplexConst(pointExpr)
	if err != nil {
		return "", err
	}
	analysis, err := analyzeComplexHolomorphic(parsed, variable)
	if err == nil && analysis.reason == "" {
		pointAST := complexExprToAST(point)
		ok, reason, containsErr := analysis.region.containsPoint(pointAST)
		if containsErr != nil {
			return "", containsErr
		}
		if ok {
			deriv, derr := ComplexDifferentiateString(expr, variable)
			if derr != nil {
				return "", derr
			}
			pointDeriv, derr := complexDerivativeValueText(deriv, variable, pointExpr, pointAST)
			if derr != nil {
				return "", derr
			}
			return "true (analytic at " + pointExpr + ", f'(" + pointExpr + ") = " + pointDeriv + ")", nil
		}
		_ = reason
	}

	// Off the certified region the function may still be analytic: cos(sqrt(z)) is entire. Only a cut
	// or a pole that cannot cancel is a refutation (Ferratica-4u278).
	if _, continuity, cerr := analyzeComplexDomainAndContinuity(parsed, variable); cerr == nil {
		if ok, violated, perr := continuity.containsPoint(complexExprToAST(point)); perr == nil && !ok {
			if discontinuousAt(parsed, variable, complexExprToAST(point)) {
				return "false (not continuous at " + pointExpr + ": violates " + violated + ")", nil
			}
			return "", fmt.Errorf("differentiability at %s is undecided: the point is outside the region where the function was certified continuous (%s)", pointExpr, violated)
		}
	}
	data, err := buildCRData(expr, variable)
	if err != nil {
		return "", fmt.Errorf("differentiability at %s is undecided: %w", pointExpr, err)
	}
	deriv, ok, derr := pointDerivativeFromCRData(data, point)
	if derr != nil {
		return "", fmt.Errorf("differentiability at %s is undecided: %w", pointExpr, derr)
	}
	if ok {
		return "true (differentiable at " + pointExpr + " with f'(" + pointExpr + ") = " + deriv + ", but not analytic on any region there)", nil
	}
	return "false (Cauchy-Riemann equations fail at " + pointExpr + ")", nil
}
