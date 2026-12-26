package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

func quadraticDynamicsFormatExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	return simplifyStandaloneFormattedExpr(
		normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), variable),
		variable,
	)
}

func quadraticDynamicsFormatList(exprs []ast.Expr, variable string) string {
	parts := make([]string, 0, len(exprs))
	for _, expr := range exprs {
		parts = append(parts, quadraticDynamicsFormatExpr(expr, variable))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func parseQuadraticDynamicsExpr(expr, variable string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	return normalizeStandaloneExpr(parsed, variable), nil
}

func extractQuadraticTermCoeffPow(expr ast.Expr, variable string) (ast.Expr, int, bool) {
	if expr == nil {
		return nil, 0, false
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return nil, 0, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return extractQuadraticTermCoeffPow(n.Expr, variable)
		case ast.UnaryMinus:
			coeff, pow, ok := extractQuadraticTermCoeffPow(n.Expr, variable)
			if !ok {
				return nil, 0, false
			}
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coeff}, pow, true
		default:
			return nil, 0, false
		}
	case *ast.Symbol:
		if n != nil && strings.TrimSpace(n.Name) == variable {
			return flowOneExpr(), 1, true
		}
		if exprDependsOnVariable(expr, variable) {
			return nil, 0, false
		}
		return cloneExprAST(expr), 0, true
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return cloneExprAST(expr), 0, true
	case *ast.BinaryExpr:
		if n == nil {
			return nil, 0, false
		}
		switch n.Op {
		case ast.BinaryPow:
			if sym, ok := n.Left.(*ast.Symbol); ok && sym != nil && strings.TrimSpace(sym.Name) == variable {
				expRat, ok := evalNumericRationalConstant(n.Right)
				if !ok || expRat == nil || !expRat.IsInt() {
					return nil, 0, false
				}
				pow := int(expRat.Num().Int64())
				if pow < 0 || pow > 2 {
					return nil, 0, false
				}
				return flowOneExpr(), pow, true
			}
		case ast.BinaryMul:
			factors := make([]ast.Expr, 0, 4)
			var collect func(ast.Expr)
			collect = func(node ast.Expr) {
				if bin, ok := node.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
					collect(bin.Left)
					collect(bin.Right)
					return
				}
				factors = append(factors, node)
			}
			collect(expr)
			coeff := flowOneExpr()
			pow := 0
			for _, factor := range factors {
				termCoeff, termPow, ok := extractQuadraticTermCoeffPow(factor, variable)
				if !ok {
					return nil, 0, false
				}
				if termPow == 0 {
					coeff = ast.NewMul(coeff, termCoeff)
				} else {
					pow += termPow
					if pow > 2 || realExprCanonicalString(termCoeff) != "1" {
						return nil, 0, false
					}
				}
			}
			return coeff, pow, true
		case ast.BinaryDiv:
			numCoeff, numPow, ok := extractQuadraticTermCoeffPow(n.Left, variable)
			if !ok || exprDependsOnVariable(n.Right, variable) {
				return nil, 0, false
			}
			return ast.NewDiv(numCoeff, cloneExprAST(n.Right)), numPow, true
		}
	}
	if exprDependsOnVariable(expr, variable) {
		return nil, 0, false
	}
	return cloneExprAST(expr), 0, true
}

func extractSymbolicQuadraticCoeffs(expr ast.Expr, variable string) (ast.Expr, ast.Expr, ast.Expr, bool) {
	a := flowZeroExpr()
	b := flowZeroExpr()
	c := flowZeroExpr()
	for _, term := range collectAddTerms(expr) {
		coeff, pow, ok := extractQuadraticTermCoeffPow(term, variable)
		if !ok {
			return nil, nil, nil, false
		}
		switch pow {
		case 2:
			a = ast.NewAdd(a, coeff)
		case 1:
			b = ast.NewAdd(b, coeff)
		case 0:
			c = ast.NewAdd(c, coeff)
		default:
			return nil, nil, nil, false
		}
	}
	return normalizeStandaloneExpr(a, variable), normalizeStandaloneExpr(b, variable), normalizeStandaloneExpr(c, variable), true
}

func quadraticNormalParameterAST(a, b, c ast.Expr) ast.Expr {
	return normalizeStandaloneExpr(
		ast.NewAdd(
			ast.NewSub(
				ast.NewMul(cloneExprAST(a), cloneExprAST(c)),
				ast.NewDiv(flowSquareExpr(cloneExprAST(b)), ast.NewNumberLiteral(big.NewRat(4, 1))),
			),
			ast.NewDiv(cloneExprAST(b), ast.NewNumberLiteral(big.NewRat(2, 1))),
		),
		"z",
	)
}

func quadraticConjugacyMapAST(a, b ast.Expr) ast.Expr {
	return normalizeStandaloneExpr(
		ast.NewSub(
			ast.NewDiv(ast.NewVariable("w"), cloneExprAST(a)),
			ast.NewDiv(cloneExprAST(b), ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(a))),
		),
		"z",
	)
}

func quadraticConjugacyInverseAST(a, b ast.Expr, variable string) ast.Expr {
	return normalizeStandaloneExpr(
		ast.NewAdd(
			ast.NewMul(cloneExprAST(a), ast.NewVariable(variable)),
			ast.NewDiv(cloneExprAST(b), ast.NewNumberLiteral(big.NewRat(2, 1))),
		),
		variable,
	)
}

func quadraticRootsAST(a, b, c ast.Expr, variable string) ([]ast.Expr, error) {
	if realExprCanonicalString(a) == "0" {
		return nil, fmt.Errorf("quadratic coefficient must be nonzero")
	}
	discriminant := normalizeStandaloneExpr(
		ast.NewSub(flowSquareExpr(cloneExprAST(b)), ast.NewMul(ast.NewNumberLiteral(big.NewRat(4, 1)), ast.NewMul(cloneExprAST(a), cloneExprAST(c)))),
		variable,
	)
	sqrtDisc := ast.NewCall("sqrt", discriminant)
	den := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(a))
	return []ast.Expr{
		normalizeStandaloneExpr(ast.NewDiv(ast.NewAdd(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(b)}, cloneExprAST(sqrtDisc)), cloneExprAST(den)), variable),
		normalizeStandaloneExpr(ast.NewDiv(ast.NewSub(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(b)}, cloneExprAST(sqrtDisc)), cloneExprAST(den)), variable),
	}, nil
}

func iterateDynamicsAST(expr ast.Expr, variable string, start ast.Expr, n int) []ast.Expr {
	orbit := make([]ast.Expr, 0, n+1)
	current := normalizeStandaloneExpr(cloneExprAST(start), variable)
	orbit = append(orbit, current)
	for i := 0; i < n; i++ {
		current = normalizeStandaloneExpr(
			rewriteNeutralElements(substituteSymbolAST(cloneExprAST(expr), variable, current)),
			variable,
		)
		orbit = append(orbit, current)
	}
	return orbit
}

func classifyCycleMultiplier(multiplier ast.Expr, variable string) string {
	cc, err := evalStandaloneComplexConstExpr(normalizeStandaloneExpr(cloneExprAST(multiplier), variable))
	if err != nil {
		return "parameter-dependent"
	}
	modulus := complexModulusExpr(cc)
	sign, err := realExprSign(normalizeStandaloneExpr(ast.NewSub(modulus, flowOneExpr()), variable))
	if err != nil {
		return "parameter-dependent"
	}
	switch {
	case sign < 0:
		return "attracting"
	case sign > 0:
		return "repelling"
	default:
		return "indifferent"
	}
}

func QuadraticNormalFormString(aExpr, bExpr, cExpr, variable string) (string, error) {
	a, err := parseQuadraticDynamicsExpr(aExpr, variable)
	if err != nil {
		return "", err
	}
	b, err := parseQuadraticDynamicsExpr(bExpr, variable)
	if err != nil {
		return "", err
	}
	c, err := parseQuadraticDynamicsExpr(cExpr, variable)
	if err != nil {
		return "", err
	}
	param := quadraticNormalParameterAST(a, b, c)
	lines := []string{
		"normal_form = w^2 + " + quadraticDynamicsFormatExpr(param, variable),
		"conjugacy = " + quadraticDynamicsFormatExpr(quadraticConjugacyMapAST(a, b), variable),
		"inverse = " + quadraticDynamicsFormatExpr(quadraticConjugacyInverseAST(a, b, variable), variable),
	}
	return strings.Join(lines, "\n"), nil
}

func QuadraticConjugacyString(aExpr, bExpr, cExpr, variable string) (string, error) {
	return QuadraticNormalFormString(aExpr, bExpr, cExpr, variable)
}

func EscapeRadiusString(cExpr string) (string, error) {
	c, err := parseQuadraticDynamicsExpr(cExpr, "z")
	if err != nil {
		return "", err
	}
	radius := normalizeStandaloneExpr(
		ast.NewAdd(
			ast.NewDiv(flowOneExpr(), ast.NewNumberLiteral(big.NewRat(2, 1))),
			ast.NewCall("sqrt", ast.NewAdd(ast.NewDiv(flowOneExpr(), ast.NewNumberLiteral(big.NewRat(4, 1))), flowAbsExpr(c))),
		),
		"z",
	)
	return quadraticDynamicsFormatExpr(radius, "z"), nil
}

// OrbitString is the list of the iterates z0, f(z0), ..., f^n(z0): exact, or decimals with as many
// significant digits as the optional last argument says (iteration_numeric.go).
func OrbitString(exprText, z0Text, nText, variable string, digits ...string) (string, error) {
	orbit, err := iterates("orbit", exprText, z0Text, nText, variable, digits)
	if err != nil {
		return "", err
	}
	return "[" + strings.Join(orbit, ", ") + "]", nil
}

// IterateString is f^n(z0), exact or in decimals as for OrbitString.
func IterateString(exprText, z0Text, nText, variable string, digits ...string) (string, error) {
	orbit, err := iterates("iterate", exprText, z0Text, nText, variable, digits)
	if err != nil {
		return "", err
	}
	return orbit[len(orbit)-1], nil
}

func iterates(command, exprText, z0Text, nText, variable string, digits []string) ([]string, error) {
	n, err := parseStandaloneNonNegativeInt(nText)
	if err != nil {
		return nil, err
	}
	if len(digits) > 0 {
		return iterateDecimals(command, exprText, z0Text, n, variable, digits[0], command == "orbit")
	}
	return iterateExact(command, exprText, z0Text, n, variable)
}

func FixedPointsString(exprText, variable string) (string, error) {
	expr, err := parseQuadraticDynamicsExpr(exprText, variable)
	if err != nil {
		return "", err
	}
	a, b, c, ok := extractSymbolicQuadraticCoeffs(expr, variable)
	if !ok {
		return "", fmt.Errorf("fixed_points currently supports quadratic polynomials in %s", variable)
	}
	roots, err := quadraticRootsAST(a, ast.NewSub(cloneExprAST(b), flowOneExpr()), c, variable)
	if err != nil {
		return "", err
	}
	return "fixed_points = " + quadraticDynamicsFormatList(roots, variable), nil
}

func PeriodicPointsString(exprText, variable, periodText string) (string, error) {
	period, err := parseStandalonePositiveInt(periodText)
	if err != nil {
		return "", err
	}
	expr, err := parseQuadraticDynamicsExpr(exprText, variable)
	if err != nil {
		return "", err
	}
	a, b, c, ok := extractSymbolicQuadraticCoeffs(expr, variable)
	if !ok {
		return "", fmt.Errorf("periodic_points currently supports quadratic polynomials in %s", variable)
	}
	switch period {
	case 1:
		return FixedPointsString(exprText, variable)
	case 2:
		param := quadraticNormalParameterAST(a, b, c)
		wRoots, err := quadraticRootsAST(flowOneExpr(), flowOneExpr(), ast.NewAdd(param, flowOneExpr()), variable)
		if err != nil {
			return "", err
		}
		points := make([]ast.Expr, 0, len(wRoots))
		for _, root := range wRoots {
			points = append(points, normalizeStandaloneExpr(
				ast.NewSub(
					ast.NewDiv(cloneExprAST(root), cloneExprAST(a)),
					ast.NewDiv(cloneExprAST(b), ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(a))),
				),
				variable,
			))
		}
		return "periodic_points = " + quadraticDynamicsFormatList(points, variable), nil
	default:
		return "", fmt.Errorf("periodic_points currently supports exact periods 1 and 2 for quadratic families")
	}
}

func CycleMultiplierString(exprText, z0Text, periodText, variable string) (string, error) {
	period, err := parseStandalonePositiveInt(periodText)
	if err != nil {
		return "", err
	}
	expr, err := parseQuadraticDynamicsExpr(exprText, variable)
	if err != nil {
		return "", err
	}
	start, err := parseQuadraticDynamicsExpr(z0Text, variable)
	if err != nil {
		return "", err
	}
	derivText, err := DifferentiateString(quadraticDynamicsFormatExpr(expr, variable), variable)
	if err != nil {
		return "", err
	}
	derivExpr, err := parseQuadraticDynamicsExpr(derivText, variable)
	if err != nil {
		return "", err
	}
	orbit := iterateDynamicsAST(expr, variable, start, period-1)
	product := flowOneExpr()
	for _, point := range orbit {
		product = normalizeStandaloneExpr(
			ast.NewMul(product, substituteSymbolAST(cloneExprAST(derivExpr), variable, point)),
			variable,
		)
	}
	return "multiplier = " + quadraticDynamicsFormatExpr(product, variable), nil
}

func CycleTypeString(exprText, z0Text, periodText, variable string) (string, error) {
	multText, err := CycleMultiplierString(exprText, z0Text, periodText, variable)
	if err != nil {
		return "", err
	}
	raw := strings.TrimSpace(strings.TrimPrefix(multText, "multiplier = "))
	multExpr, err := parseQuadraticDynamicsExpr(raw, variable)
	if err != nil {
		return "", err
	}
	return "cycle_type = " + classifyCycleMultiplier(multExpr, variable) + "\n" + multText, nil
}

func MandelbrotEscapeTimeString(cText, nText string) (string, error) {
	n, err := parseStandalonePositiveInt(nText)
	if err != nil {
		return "", err
	}
	cExpr, err := parseQuadraticDynamicsExpr(cText, "z")
	if err != nil {
		return "", err
	}
	expr := normalizeStandaloneExpr(ast.NewAdd(flowSquareExpr(ast.NewVariable("z")), cloneExprAST(cExpr)), "z")
	orbit := iterateDynamicsAST(expr, "z", flowZeroExpr(), n)
	for i := 1; i < len(orbit); i++ {
		cc, err := evalStandaloneComplexConstExpr(orbit[i])
		if err != nil {
			return "escape_time = unresolved (symbolic parameter)", nil
		}
		if sign, err := realExprSign(ast.NewSub(complexModulusExpr(cc), ast.NewNumberLiteral(big.NewRat(2, 1)))); err == nil && sign > 0 {
			return fmt.Sprintf("escape_time = %d", i), nil
		}
	}
	return fmt.Sprintf("escape_time = >%d", n), nil
}

func MandelbrotMemberString(cText, nText string) (string, error) {
	escape, err := MandelbrotEscapeTimeString(cText, nText)
	if err != nil {
		return "", err
	}
	if strings.Contains(escape, "unresolved") {
		return "member = unresolved\n" + escape, nil
	}
	if strings.Contains(escape, ">") {
		return "member = bounded through " + nText + " steps\n" + escape, nil
	}
	return "member = false\n" + escape, nil
}

func JuliaOrbitString(cText, z0Text, nText string) (string, error) {
	n, err := parseStandaloneNonNegativeInt(nText)
	if err != nil {
		return "", err
	}
	cExpr, err := parseQuadraticDynamicsExpr(cText, "z")
	if err != nil {
		return "", err
	}
	start, err := parseQuadraticDynamicsExpr(z0Text, "z")
	if err != nil {
		return "", err
	}
	expr := normalizeStandaloneExpr(ast.NewAdd(flowSquareExpr(ast.NewVariable("z")), cloneExprAST(cExpr)), "z")
	return quadraticDynamicsFormatList(iterateDynamicsAST(expr, "z", start, n), "z"), nil
}

func JuliaBackwardIteratesString(cText, z0Text, depthText string) (string, error) {
	depth, err := parseStandaloneNonNegativeInt(depthText)
	if err != nil {
		return "", err
	}
	cExpr, err := parseQuadraticDynamicsExpr(cText, "z")
	if err != nil {
		return "", err
	}
	current, err := parseQuadraticDynamicsExpr(z0Text, "z")
	if err != nil {
		return "", err
	}
	levels := make([]string, 0, depth+1)
	levelExprs := []ast.Expr{current}
	levels = append(levels, "level_0 = "+quadraticDynamicsFormatList(levelExprs, "z"))
	for level := 1; level <= depth; level++ {
		next := make([]ast.Expr, 0, 2*len(levelExprs))
		for _, value := range levelExprs {
			discriminand := normalizeStandaloneExpr(ast.NewSub(cloneExprAST(value), cloneExprAST(cExpr)), "z")
			root := ast.NewCall("sqrt", discriminand)
			next = append(next, normalizeStandaloneExpr(cloneExprAST(root), "z"))
			next = append(next, normalizeStandaloneExpr(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(root)}, "z"))
		}
		levels = append(levels, fmt.Sprintf("level_%d = %s", level, quadraticDynamicsFormatList(next, "z")))
		levelExprs = next
	}
	return strings.Join(levels, "\n"), nil
}
