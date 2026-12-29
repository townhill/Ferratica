package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

type orthogonalBasisSpec struct {
	family    string
	orderAST  ast.Expr
	orderText string
}

// SturmLiouvilleSolveString recognizes supported classical Sturm-Liouville
// eigenproblems and reports the exact weight, eigenvalues, eigenfunctions, and
// normalization data needed for orthogonal expansions.
func SturmLiouvilleSolveString(operatorExpr, weightExpr, bcRaw, variable, lowerExpr, upperExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	lowerAST, err := parseStandaloneConstantAST(lowerExpr, variable, "left endpoint")
	if err != nil {
		return "", err
	}
	upperAST, err := parseStandaloneConstantAST(upperExpr, variable, "right endpoint")
	if err != nil {
		return "", err
	}
	leftBC, rightBC, err := parseSturmLiouvilleBoundaryConditions(bcRaw)
	if err != nil {
		return "", err
	}

	operatorAST, err := parseODEEquationToResidualAST(operatorExpr, variable)
	if err != nil {
		return "", err
	}
	// The input is read. From here on a problem that is not known is declined, and is no error of the input.
	operatorAST, err = expandSturmLiouvilleOperatorAST(operatorAST, "y", variable)
	if err != nil {
		return "", declineCommand("%v", err)
	}

	a2AST, a1AST, a0AST, freeAST, err := extractSecondOrderLinearODE(operatorAST, "y", variable)
	if err != nil {
		return "", declineCommand("sturm_liouville_solve needs a linear operator of the second order in y(%s)", variable)
	}
	if !odeExprIsZero(freeAST) {
		return "", declineCommand("sturm_liouville_solve expects an operator linear in y and its derivatives only")
	}

	a2RF, operatorBuilder, err := standaloneCoeffASTToRational(a2AST, variable)
	if err != nil {
		return "", declineCommand("failed to parse y'' coefficient: %v", err)
	}
	a1RF, a1Builder, err := standaloneCoeffASTToRational(a1AST, variable)
	if err != nil {
		return "", declineCommand("failed to parse y' coefficient: %v", err)
	}
	a0RF, a0Builder, err := standaloneCoeffASTToRational(a0AST, variable)
	if err != nil {
		return "", declineCommand("failed to parse y coefficient: %v", err)
	}
	if a1RF == nil {
		a1RF = NewRationalZero()
	}
	if a0RF == nil {
		a0RF = NewRationalZero()
	}

	if operatorBuilder == nil {
		operatorBuilder = a1Builder
	}
	if operatorBuilder == nil {
		operatorBuilder = a0Builder
	}

	if _, err := parseStandaloneExpr(weightExpr); err != nil {
		return "", fmt.Errorf("failed to parse weight %q: %w", weightExpr, err)
	}
	weightRF, weightBuilder, err := parseStandaloneRational(weightExpr, variable)
	if err != nil {
		return "", declineCommand("the weight %q is not a rational function: %v", weightExpr, err)
	}
	if weightRF == nil || weightRF.IsZero() {
		return "", declineCommand("weight must be non-zero")
	}
	if !seriesBuilderHasConstantDerivation(weightBuilder) {
		return "", declineCommand("sturm_liouville_solve currently requires a rational weight in %s", variable)
	}

	pRF := a2RF.Mul(NewRationalConst(big.NewRat(-1, 1))).Simplify()
	pText := formatRationalForODEOutput(pRF, operatorBuilder, variable)
	qText := formatRationalForODEOutput(a0RF, operatorBuilder, variable)
	weightText := formatRationalForODEOutput(weightRF, weightBuilder, variable)
	lines := []string{
		"operator = " + simplifyStandaloneFormattedExpr(operatorAST, variable),
		"p(" + variable + ") = " + pText,
		"q(" + variable + ") = " + qText,
		"weight = " + weightText,
		"interval = [" + ast.Format(lowerAST) + ", " + ast.Format(upperAST) + "]",
		"boundary_conditions = [" + leftBC + ", " + rightBC + "]",
	}

	if isLegendreSturmLiouville(a2RF, a1RF, a0RF, weightRF, variable) {
		if !isLegendreInterval(lowerAST, upperAST) {
			return "", declineCommand("Legendre Sturm-Liouville form requires interval [-1, 1]")
		}
		if !isLegendreBoundaryCondition(leftBC) || !isLegendreBoundaryCondition(rightBC) {
			return "", declineCommand("Legendre Sturm-Liouville form requires regular/finite endpoint conditions at x = ±1")
		}
		lines = append(lines,
			"family = Legendre",
			"eigenvalue_parameter = lambda",
			"eigenvalues = n*(n+1), n = 0, 1, 2, ...",
			"eigenfunctions = P_n("+variable+")",
			"orthogonality = int(P_m("+variable+")*P_n("+variable+"), "+variable+", -1, 1) = 0 for m != n",
			"normalization = int(P_n("+variable+")^2, "+variable+", -1, 1) = 2/(2*n+1)",
			"suggested_expansion = fourier_legendre(f, "+variable+", N)",
		)
		return strings.Join(lines, "\n"), nil
	}

	if orderText, ok := besselSturmLiouvilleOrder(a2RF, a1RF, a0RF, weightRF, variable); ok {
		if !isZeroStandaloneExpr(lowerAST) {
			return "", declineCommand("supported Fourier-Bessel Sturm-Liouville problems currently require left endpoint 0")
		}
		if !isBesselBoundaryCondition(leftBC) || !isDirichletBoundaryCondition(rightBC) {
			return "", declineCommand("supported Fourier-Bessel problems currently require [regular, dirichlet] boundary conditions")
		}
		upperText := ast.Format(upperAST)
		upperFactor := standaloneFactorText(upperText)
		lines = append(lines,
			"family = Fourier-Bessel",
			"order = "+orderText,
			"eigenvalue_parameter = lambda",
			"eigenvalues = (besselj_zero("+orderText+", n)/("+upperText+"))^2, n = 1, 2, 3, ...",
			"eigenfunctions = BesselJ("+orderText+", (besselj_zero("+orderText+", n)/("+upperText+"))*"+variable+")",
			"orthogonality = int("+variable+"*J_"+orderText+"(j_m*"+variable+"/"+upperFactor+")*J_"+orderText+"(j_n*"+variable+"/"+upperFactor+"), "+variable+", 0, "+upperText+") = 0 for m != n",
			"normalization = int("+variable+"*J_"+orderText+"(j_n*"+variable+"/"+upperFactor+")^2, "+variable+", 0, "+upperText+") = ("+upperFactor+"^2/2)*BesselJ("+incrementStandaloneExprText(orderText, 1)+", besselj_zero("+orderText+", n))^2",
			"suggested_expansion = fourier_bessel(f, "+variable+", N, "+orderText+")",
		)
		return strings.Join(lines, "\n"), nil
	}

	constant := func(text string) bool {
		e, err := parseStandaloneExpr(text)
		return err == nil && !containsVariable(e, variable)
	}
	if a1RF.IsZero() && constant(pText) && constant(qText) && constant(weightText) {
		problem := constantSturmLiouville{k: pText, q: qText, weight: weightText, variable: variable, lower: lowerAST, upper: upperAST, left: leftBC, right: rightBC}
		more, err := problem.lines() // sturm_liouville_constant.go
		if err != nil {
			return "", err
		}
		return strings.Join(append(lines, more...), "\n"), nil
	}

	return "", declineCommand("sturm_liouville_solve recognizes -k*y'' + q*y with a constant weight, and the classical Legendre and Fourier-Bessel families")
}

// OrthogonalExpandString expands a supported orthogonal-basis family on the
// requested interval and reports coefficient formulas together with a truncated
// partial sum.
func OrthogonalExpandString(expr, basisRaw, variable, lowerExpr, upperExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	order, err := parseNonNegativeIntExpr(orderExpr, "expansion order")
	if err != nil {
		return "", err
	}
	lowerAST, err := parseStandaloneConstantAST(lowerExpr, variable, "left endpoint")
	if err != nil {
		return "", err
	}
	upperAST, err := parseStandaloneConstantAST(upperExpr, variable, "right endpoint")
	if err != nil {
		return "", err
	}
	spec, err := parseOrthogonalBasisSpec(basisRaw, variable)
	if err != nil {
		return "", err
	}

	switch spec.family {
	case "legendre":
		return orthogonalExpandLegendre(expr, variable, lowerAST, upperAST, order)
	case "bessel":
		return orthogonalExpandBessel(expr, variable, lowerAST, upperAST, order, spec.orderText)
	default:
		fam, err := lookupOrthogonalPolynomialFamily(spec.family)
		if err != nil {
			return "", fmt.Errorf("unsupported orthogonal basis family %q", spec.family)
		}
		return orthogonalExpandFormalFamily(expr, variable, fam, lowerAST, upperAST, order)
	}
}

// FourierLegendreString expands f on [-1,1] in the classical Legendre basis.
func FourierLegendreString(expr, variable, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	return OrthogonalExpandString(expr, "legendre", variable, "-1", "1", orderExpr)
}

// FourierBesselString expands f on [0,1] in the classical Fourier-Bessel basis.
// The optional final argument is the Bessel order alpha; it defaults to 0.
func FourierBesselString(expr, variable, orderExpr string, optArgs ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	orderText := "0"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: fourier_bessel(f, x, N[, alpha])")
	}
	if len(optArgs) == 1 {
		orderAST, err := parseStandaloneConstantAST(optArgs[0], variable, "Bessel order")
		if err != nil {
			return "", err
		}
		orderText = simplifyStandaloneFormattedExpr(orderAST, variable)
	}
	return OrthogonalExpandString(expr, "bessel("+orderText+")", variable, "0", "1", orderExpr)
}

func orthogonalExpandLegendre(expr, variable string, lowerAST, upperAST ast.Expr, order int) (string, error) {
	if !isLegendreInterval(lowerAST, upperAST) {
		return "", fmt.Errorf("legendre expansion requires interval [-1, 1]")
	}
	lines := []string{
		"family = Fourier-Legendre",
		"weight = 1",
		"interval = [-1, 1]",
		"basis = P_n(" + variable + ")",
		"normalization = int(P_n(" + variable + ")^2, " + variable + ", -1, 1) = 2/(2*n+1)",
	}

	partialSum := "0"
	for n := 0; n <= order; n++ {
		basisText := formatPolynomialRat(legendrePolynomialRat(n), variable)
		prefactor := new(big.Rat).SetFrac(big.NewInt(int64(2*n+1)), big.NewInt(2))
		coeffFormula := "(" + prefactor.RatString() + ")*defint((" + expr + ")*(" + basisText + "), " + variable + ", -1, 1)"
		coeffValue := coeffFormula
		if integralValue, ierr := DefiniteIntegrateAliasString("(("+expr+"))*(("+basisText+"))", variable, "-1", "1"); ierr == nil {
			if scaled, serr := multiplyStandaloneStrings(prefactor.RatString(), integralValue, variable); serr == nil {
				coeffValue = scaled
			}
		}
		lines = append(lines,
			fmt.Sprintf("basis_%d = %s", n, basisText),
			fmt.Sprintf("coeff_%d_formula = %s", n, coeffFormula),
			fmt.Sprintf("coeff_%d = %s", n, coeffValue),
		)
		if strings.TrimSpace(coeffValue) == "0" {
			continue
		}
		term, err := multiplyStandaloneStrings(coeffValue, basisText, variable)
		if err != nil {
			return "", err
		}
		partialSum, err = addStandaloneStrings(partialSum, term, variable)
		if err != nil {
			return "", err
		}
	}
	lines = append(lines, fmt.Sprintf("partial_sum_%d = %s", order, partialSum))
	return strings.Join(lines, "\n"), nil
}

// standaloneFactorText is text ready to stand under a power or after a division sign: a sum, a
// product, a quotient or a sign gets parentheses, a number, a symbol or a call stays as it is.
func standaloneFactorText(text string) string {
	if parsed, err := parseStandaloneExpr(text); err == nil {
		switch n := parsed.(type) {
		case *ast.NumberLiteral:
			if n.Value.Sign() >= 0 && !strings.Contains(text, "/") {
				return text
			}
		case *ast.Symbol, *ast.CallExpr:
			return text
		}
	}
	return "(" + text + ")"
}

// orthogonalExpandBessel writes the Fourier-Bessel coefficients of f on [0, b],
// c_n = int(x*f*J_nu(j_n*x/b), x, 0, b)/h_n with the squared norm of the basis function
// h_n = int(x*J_nu(j_n*x/b)^2, x, 0, b) = (b^2/2)*J_{nu+1}(j_n)^2 (NIST Handbook 10.22.37 with
// J_nu'(j_n) = -J_{nu+1}(j_n), scaled from [0, 1]). The value of c_n is exact, or a number when the integral
// has no closed form here: a line "coeff_n_method = numeric" then follows it, and the partial sum has the
// decimals. Without either, the formula stands for it.
func orthogonalExpandBessel(expr, variable string, lowerAST, upperAST ast.Expr, order int, besselOrder string) (string, error) {
	if !isZeroStandaloneExpr(lowerAST) {
		return "", fmt.Errorf("Fourier-Bessel expansion requires left endpoint 0")
	}
	upperText := simplifyStandaloneFormattedExpr(upperAST, variable)
	upperFactor := standaloneFactorText(upperText)
	nextOrder := incrementStandaloneExprText(besselOrder, 1)
	lines := []string{
		"family = Fourier-Bessel",
		"order = " + besselOrder,
		"weight = " + variable,
		"interval = [0, " + upperText + "]",
		"basis = BesselJ(" + besselOrder + ", (besselj_zero(" + besselOrder + ", n)/(" + upperText + "))*" + variable + ")",
		"normalization = (" + upperFactor + "^2/2)*BesselJ(" + nextOrder + ", besselj_zero(" + besselOrder + ", n))^2",
	}

	integrals := newExpansionIntegrals(variable, "0", upperText)
	numeric := false
	var terms []string
	for n := 1; n <= order; n++ {
		zeroText := fmt.Sprintf("besselj_zero(%s, %d)", besselOrder, n)
		basisText := fmt.Sprintf("BesselJ(%s, ((%s)/(%s))*%s)", besselOrder, zeroText, upperText, variable)
		normText := fmt.Sprintf("(%s^2/2)*BesselJ(%s, %s)^2", upperFactor, nextOrder, zeroText)
		numerator := fmt.Sprintf("defint(%s*(%s)*(%s), %s, 0, %s)", variable, expr, basisText, variable, upperText)
		coeffFormula := fmt.Sprintf("(1/(%s))*%s", normText, numerator)
		integrand, factor := fmt.Sprintf("%s*(%s)*%s", variable, expr, basisText), "1/("+normText+")"
		integrals.zero = fmt.Sprintf("besselj(%s, %s)", besselOrder, zeroText) // J_nu(j_n)
		coeffValue, err := integrals.value(integrand, factor)
		if err != nil {
			return "", err
		}
		coeffValue = strings.ReplaceAll(coeffValue, "besselj(", "BesselJ(")
		method := ""
		if coeffValue == "" {
			number, ok := integrals.number(integrand, factor)
			if ok {
				coeffValue, method, numeric = number, "numeric", true
			} else {
				coeffValue = coeffFormula
			}
		}
		lines = append(lines,
			fmt.Sprintf("basis_%d = %s", n, basisText),
			fmt.Sprintf("coeff_%d_formula = %s", n, coeffFormula),
			fmt.Sprintf("coeff_%d = %s", n, coeffValue),
		)
		if method != "" {
			lines = append(lines, fmt.Sprintf("coeff_%d_method = %s", n, method))
		}
		terms = append(terms, coeffValue, basisText)
	}
	partialSum, err := besselPartialSum(terms, variable, numeric)
	if err != nil {
		return "", err
	}
	if len(integrals.conditions) > 0 {
		lines = append(lines, "conditions = "+strings.Join(integrals.conditions, ", "))
	}
	lines = append(lines, fmt.Sprintf("partial_sum_%d = %s", order, partialSum))
	return strings.Join(lines, "\n"), nil
}

// besselPartialSum is the sum of the products of coefficients and basis functions, which come in turn. With
// decimals among them it is written as it stands, so that they stay decimals.
func besselPartialSum(terms []string, variable string, numeric bool) (string, error) {
	if numeric {
		return signedSum(terms), nil
	}
	sum := "0"
	for i := 0; i < len(terms); i += 2 {
		term, err := multiplyStandaloneStrings(terms[i], terms[i+1], variable)
		if err != nil {
			return "", err
		}
		if sum, err = addStandaloneStrings(sum, term, variable); err != nil {
			return "", err
		}
	}
	return sum, nil
}

func parseOrthogonalBasisSpec(raw, variable string) (*orthogonalBasisSpec, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	switch n := parsed.(type) {
	case *ast.Symbol:
		name := strings.ToLower(strings.TrimSpace(n.Name))
		switch name {
		case "legendre", "fourier_legendre", "legendre_p":
			return &orthogonalBasisSpec{family: "legendre"}, nil
		case "bessel", "fourier_bessel":
			return &orthogonalBasisSpec{family: "bessel", orderText: "0", orderAST: zeroExprAST()}, nil
		default:
			if key, ok := orthogonalFamilyRecognized(name); ok {
				return &orthogonalBasisSpec{family: key}, nil
			}
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			break
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "bessel", "fourier_bessel":
			if len(n.Args) != 1 {
				return nil, fmt.Errorf("%s basis expects exactly one order parameter", name)
			}
			if containsVariable(n.Args[0], variable) {
				return nil, fmt.Errorf("Bessel basis order must be independent of %s", variable)
			}
			orderText := simplifyStandaloneFormattedExpr(n.Args[0], variable)
			return &orthogonalBasisSpec{family: "bessel", orderAST: cloneExprAST(n.Args[0]), orderText: orderText}, nil
		}
		if key, ok := orthogonalFamilyRecognized(name); ok {
			return &orthogonalBasisSpec{family: key}, nil
		}
	}
	return nil, fmt.Errorf("orthogonal_expand supports basis = legendre, basis = bessel(alpha), or a registered orthogonal family")
}

func parseStandaloneConstantAST(raw, variable, context string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	if containsVariable(parsed, variable) {
		return nil, fmt.Errorf("%s must be constant with respect to %s", context, variable)
	}
	return parsed, nil
}

func parseSturmLiouvilleBoundaryConditions(raw string) (string, string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return "", "", fmt.Errorf("boundary conditions must be supplied")
	}
	if strings.HasPrefix(trimmed, "[") || strings.HasPrefix(trimmed, "{") || strings.HasPrefix(trimmed, "(") {
		items, err := parseBracketCSVList(trimmed)
		if err != nil {
			return "", "", err
		}
		if len(items) != 2 {
			return "", "", fmt.Errorf("boundary conditions must contain exactly two entries")
		}
		return normalizeBoundaryToken(items[0]), normalizeBoundaryToken(items[1]), nil
	}
	items, err := splitTopLevelCSVStandalone(trimmed)
	if err != nil {
		return "", "", err
	}
	if len(items) != 2 {
		return "", "", fmt.Errorf("boundary conditions must contain exactly two entries")
	}
	return normalizeBoundaryToken(items[0]), normalizeBoundaryToken(items[1]), nil
}

func normalizeBoundaryToken(raw string) string {
	token := strings.ToLower(strings.TrimSpace(raw))
	token = strings.ReplaceAll(token, " ", "")
	token = strings.ReplaceAll(token, "_", "")
	token = strings.ReplaceAll(token, "-", "")
	return token
}

func isLegendreBoundaryCondition(token string) bool {
	switch normalizeBoundaryToken(token) {
	case "regular", "finite", "natural":
		return true
	default:
		return false
	}
}

func isBesselBoundaryCondition(token string) bool {
	switch normalizeBoundaryToken(token) {
	case "regular", "finite":
		return true
	default:
		return false
	}
}

func isDirichletBoundaryCondition(token string) bool {
	switch normalizeBoundaryToken(token) {
	case "dirichlet", "zero":
		return true
	default:
		return false
	}
}

func isLegendreInterval(lowerAST, upperAST ast.Expr) bool {
	lowerRat, okLower := evalNumericRat(lowerAST)
	upperRat, okUpper := evalNumericRat(upperAST)
	if !okLower || !okUpper || lowerRat == nil || upperRat == nil {
		return false
	}
	return lowerRat.Cmp(big.NewRat(-1, 1)) == 0 && upperRat.Cmp(big.NewRat(1, 1)) == 0
}

func isLegendreSturmLiouville(a2RF, a1RF, a0RF, weightRF *RationalFunc, variable string) bool {
	a2Want, _, err := parseStandaloneRational(variable+"^2 - 1", variable)
	if err != nil {
		return false
	}
	a1Want, _, err := parseStandaloneRational("2*"+variable, variable)
	if err != nil {
		return false
	}
	weightWant, _, err := parseStandaloneRational("1", variable)
	if err != nil {
		return false
	}
	return rationalFuncEqual(a2RF, a2Want) &&
		rationalFuncEqual(a1RF, a1Want) &&
		a0RF != nil && a0RF.IsZero() &&
		rationalFuncEqual(weightRF, weightWant)
}

func besselSturmLiouvilleOrder(a2RF, a1RF, a0RF, weightRF *RationalFunc, variable string) (string, bool) {
	a2Want, _, err := parseStandaloneRational("-"+variable, variable)
	if err != nil {
		return "", false
	}
	a1Want, _, err := parseStandaloneRational("-1", variable)
	if err != nil {
		return "", false
	}
	weightWant, _, err := parseStandaloneRational(variable, variable)
	if err != nil {
		return "", false
	}
	if !rationalFuncEqual(a2RF, a2Want) || !rationalFuncEqual(a1RF, a1Want) || !rationalFuncEqual(weightRF, weightWant) {
		return "", false
	}
	varRF, _, err := parseStandaloneRational(variable, variable)
	if err != nil {
		return "", false
	}
	orderSq := a0RF.Mul(varRF).Simplify()
	orderSqText := simplifyStandaloneFormattedExpr(rationalFuncToStandaloneAST(orderSq, nil, variable), variable)
	orderSqAST, err := parseStandaloneExpr(orderSqText)
	if err != nil {
		return "", false
	}
	orderSqAST = normalizeStandaloneExpr(orderSqAST, variable)
	if containsVariable(orderSqAST, variable) {
		return "", false
	}
	return sturmLiouvilleOrderText(orderSqAST, variable), true
}

func sturmLiouvilleOrderText(orderSq ast.Expr, variable string) string {
	if orderSq == nil {
		return "0"
	}
	orderSq = normalizeStandaloneExpr(orderSq, variable)
	if rat, ok := evalNumericRat(orderSq); ok && rat != nil {
		if root, exact := perfectSquareRat(rat); exact {
			return root.RatString()
		}
	}
	if pow, ok := orderSq.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if exp, ok := evalNumericRat(pow.Right); ok && exp != nil && exp.Cmp(big.NewRat(2, 1)) == 0 {
			return simplifyStandaloneFormattedExpr(pow.Left, variable)
		}
	}
	return "sqrt(" + simplifyStandaloneFormattedExpr(orderSq, variable) + ")"
}

func expandSturmLiouvilleOperatorAST(expr ast.Expr, depName, variable string) (ast.Expr, error) {
	if expr == nil {
		return nil, nil
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		left, err := expandSturmLiouvilleOperatorAST(n.Left, depName, variable)
		if err != nil {
			return nil, err
		}
		right, err := expandSturmLiouvilleOperatorAST(n.Right, depName, variable)
		if err != nil {
			return nil, err
		}
		return normalizeStandaloneExpr(&ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, variable), nil
	case *ast.UnaryExpr:
		inner, err := expandSturmLiouvilleOperatorAST(n.Expr, depName, variable)
		if err != nil {
			return nil, err
		}
		return normalizeStandaloneExpr(&ast.UnaryExpr{Op: n.Op, Expr: inner}, variable), nil
	case *ast.CallExpr:
		if base, order, ok := matchDiffCall(n, variable); ok && order == 1 {
			if expanded, ok, err := expandDifferentiatedWeightedDerivative(base, depName, variable); ok || err != nil {
				return expanded, err
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			expanded, err := expandSturmLiouvilleOperatorAST(arg, depName, variable)
			if err != nil {
				return nil, err
			}
			args[i] = expanded
		}
		return normalizeStandaloneExpr(ast.NewCall(n.Callee.Name, args...), variable), nil
	default:
		return cloneExprAST(expr), nil
	}
}

func expandDifferentiatedWeightedDerivative(base ast.Expr, depName, variable string) (ast.Expr, bool, error) {
	factors := flattenMul(base)
	if len(factors) < 2 {
		return nil, false, nil
	}
	depIndex := -1
	for i, factor := range factors {
		innerBase, innerOrder, ok := matchDiffCall(factor, variable)
		if ok && innerOrder == 1 && isDependentAtom(innerBase, depName, variable) {
			if depIndex >= 0 {
				return nil, false, fmt.Errorf("unsupported product with multiple dependent derivative factors")
			}
			depIndex = i
		}
	}
	if depIndex < 0 {
		return nil, false, nil
	}
	coeffFactors := make([]ast.Expr, 0, len(factors)-1)
	for i, factor := range factors {
		if i == depIndex {
			continue
		}
		if containsDependentReference(factor, depName, variable) {
			return nil, false, fmt.Errorf("unsupported dependent factor inside Sturm-Liouville operator coefficient")
		}
		coeffFactors = append(coeffFactors, cloneExprAST(factor))
	}
	coeffAST := rebuildMul(coeffFactors)
	coeffText := simplifyStandaloneFormattedExpr(coeffAST, variable)
	coeffDerivText, err := DifferentiateString(coeffText, variable)
	if err != nil {
		return nil, false, err
	}
	coeffDerivAST, err := parseStandaloneExpr(coeffDerivText)
	if err != nil {
		return nil, false, err
	}
	yPrime := ast.NewCall("diff", dependentAtomAST(depName, variable), ast.NewVariable(variable))
	ySecond := ast.NewCall("diff", dependentAtomAST(depName, variable), ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(2, 1)))
	expanded := ast.NewAdd(
		ast.NewMul(coeffDerivAST, yPrime),
		ast.NewMul(coeffAST, ySecond),
	)
	return normalizeStandaloneExpr(expanded, variable), true, nil
}

func dependentAtomAST(depName, variable string) ast.Expr {
	return ast.NewCall(depName, ast.NewVariable(variable))
}

func legendrePolynomialRat(n int) []*big.Rat {
	switch n {
	case 0:
		return []*big.Rat{big.NewRat(1, 1)}
	case 1:
		return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}
	}
	p0 := []*big.Rat{big.NewRat(1, 1)}
	p1 := []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}
	for k := 1; k < n; k++ {
		left := ratPolyScale(ratPolyMulX(p1), big.NewRat(int64(2*k+1), 1))
		right := ratPolyScale(p0, big.NewRat(int64(k), 1))
		next := ratPolyScale(ratPolySub(left, right), new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(int64(k+1))))
		p0, p1 = p1, next
	}
	return p1
}

func incrementStandaloneExprText(text string, delta int) string {
	if strings.TrimSpace(text) == "" {
		text = "0"
	}
	parsed, err := parseStandaloneExpr(text)
	if err == nil {
		shifted := normalizeStandaloneExpr(ast.NewAdd(parsed, ast.NewNumberLiteral(big.NewRat(int64(delta), 1))), "x")
		return simplifyStandaloneFormattedExpr(shifted, "x")
	}
	if delta >= 0 {
		return "(" + text + " + " + fmt.Sprintf("%d", delta) + ")"
	}
	return "(" + text + " - " + fmt.Sprintf("%d", -delta) + ")"
}
