package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// LaplaceSolveODEString solves an n-th order linear ODE with constant
// coefficients using the one-sided Laplace transform. Coefficients are given in
// descending derivative order [a_n, ..., a_0], and initial values are given as
// [y(0), y'(0), ..., y^(n-1)(0)].
func LaplaceSolveODEString(coeffsRaw, forcingRaw, initialsRaw, timeVar, transformVar, depName string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	// The transform variable and the name of the unknown are added by the answer. With "" for
	// either, it is s or y, or the first of s1, s2, ... or y1, y2, ... that the input leaves
	// unused: a forcing s has the transform s/s1, and with the variable s it would read s/s = 1.
	// A name that is given must not occur in the input.
	used := identifiersIn(coeffsRaw, forcingRaw, initialsRaw)
	used[timeVar] = true
	var err error
	if transformVar, err = madeUpSymbol("laplace_solve_ode", "transform variable", transformVar, used, "s"); err != nil {
		return "", err
	}
	if depName, err = madeUpSymbol("laplace_solve_ode", "name of the unknown function", depName, used, "y"); err != nil {
		return "", err
	}

	coeffsDesc, coeffTexts, err := parseLaplaceConstantList(coeffsRaw, timeVar, transformVar)
	if err != nil {
		return "", fmt.Errorf("coefficients: %w", err)
	}
	if len(coeffsDesc) < 2 {
		return "", fmt.Errorf("laplace_solve_ode requires at least first-order coefficients [a_n,...,a_0]")
	}
	order := len(coeffsDesc) - 1

	initials, _, err := parseLaplaceConstantList(initialsRaw, timeVar, transformVar)
	if err != nil {
		return "", fmt.Errorf("initial values: %w", err)
	}
	if len(initials) != order {
		return "", fmt.Errorf("laplace_solve_ode needs %d initial values for an order-%d equation", order, order)
	}

	forcingTransform, err := LaplaceString(forcingRaw, timeVar, transformVar)
	if err != nil {
		return "", fmt.Errorf("forcing transform: %w", err)
	}

	charAST := buildLaplacePolynomialDescAST(coeffsDesc, transformVar)
	charText := normalizeLaplaceRepeatedDenominatorDisplay(simplifyStandaloneFormattedExpr(charAST, transformVar), transformVar)
	initialPolyAST := buildLaplaceInitialPolynomialAST(coeffsDesc, initials, transformVar)
	initialPolyText := simplifyStandaloneFormattedExpr(initialPolyAST, transformVar)
	if laplaceTextIsZero(initialPolyText, transformVar) {
		initialPolyText = "0"
	}

	particularTransform := "0"
	if !laplaceTextIsZero(forcingTransform, transformVar) {
		particularTransform = normalizeLaplaceRepeatedDenominatorDisplay(
			formatStandaloneQuotient(forcingTransform, charText),
			transformVar,
		)
	}

	complementaryTransform := "0"
	if !laplaceTextIsZero(initialPolyText, transformVar) {
		complementaryTransform = normalizeLaplaceRepeatedDenominatorDisplay(
			formatStandaloneQuotient(initialPolyText, charText),
			transformVar,
		)
	}

	transformSolution := particularTransform
	if laplaceTextIsZero(transformSolution, transformVar) {
		transformSolution = complementaryTransform
	} else if !laplaceTextIsZero(complementaryTransform, transformVar) {
		transformSolution, err = addStandaloneStrings(particularTransform, complementaryTransform, transformVar)
		if err != nil {
			return "", err
		}
		transformSolution = normalizeLaplaceRepeatedDenominatorDisplay(transformSolution, transformVar)
	}

	lines := []string{
		"equation = " + buildLaplaceODEEquationText(coeffTexts, depName, timeVar) + " = " + forcingRaw,
		"characteristic = " + charText,
		"forcing_transform = " + forcingTransform,
		"initial_polynomial = " + initialPolyText,
		"transform_solution = " + transformSolution,
	}

	kernelTransform := normalizeLaplaceRepeatedDenominatorDisplay(formatStandaloneQuotient("1", charText), transformVar)
	lines = append(lines, "impulse_kernel_transform = "+kernelTransform)

	if kernelTime, ierr := InverseLaplaceString(kernelTransform, transformVar, timeVar); ierr == nil {
		lines = append(lines, "impulse_kernel = "+kernelTime)
		if !laplaceTextIsZero(particularTransform, transformVar) {
			if particularDirect, derr := InverseLaplaceString(particularTransform, transformVar, timeVar); derr == nil {
				lines = append(lines, "particular_solution = "+particularDirect)
			} else if convolution, cerr := laplaceConvolutionIntegralDisplay(forcingRaw, kernelTime, timeVar); cerr == nil {
				lines = append(lines, "particular_solution = "+convolution)
			}
		}
	}

	if !laplaceTextIsZero(complementaryTransform, transformVar) {
		if comp, ierr := InverseLaplaceString(complementaryTransform, transformVar, timeVar); ierr == nil {
			lines = append(lines, "complementary_solution = "+comp)
		} else {
			lines = append(lines, "complementary_solution = inverse_laplace("+complementaryTransform+", "+transformVar+", "+timeVar+")")
		}
	}

	if solution, ierr := InverseLaplaceString(transformSolution, transformVar, timeVar); ierr == nil {
		lines = append(lines, "solution = "+solution)
	} else {
		particularText := ""
		complementaryText := ""
		for _, line := range lines {
			if strings.HasPrefix(line, "particular_solution = ") {
				particularText = strings.TrimPrefix(line, "particular_solution = ")
			}
			if strings.HasPrefix(line, "complementary_solution = ") {
				complementaryText = strings.TrimPrefix(line, "complementary_solution = ")
			}
		}
		switch {
		case complementaryText != "" && particularText != "":
			sum, aerr := addTimeDomainOutputStrings(complementaryText, particularText, timeVar)
			if aerr == nil {
				lines = append(lines, "solution = "+sum)
			}
		case complementaryText != "":
			lines = append(lines, "solution = "+complementaryText)
		case particularText != "":
			lines = append(lines, "solution = "+particularText)
		}
	}

	return strings.Join(lines, "\n"), nil
}

// TransferFunctionString returns either a direct transfer function B(s)/A(s)
// from coefficient lists [b_m,...,b_0], [a_n,...,a_0], or the closed-loop
// feedback transfer P1*Q2/(P1*P2 + Q1*Q2) from four coefficient lists.
//
// The transform variable and the time variable t of the unit-step response are added by the
// answer. With "" for transformVar it is s, or the first of s1, s2, ... that the coefficients
// leave unused, and the time variable is t, or the first of t1, t2, .... A transform variable
// that is given must not occur in a coefficient.
func TransferFunctionString(transformVar string, raws ...string) (string, error) {
	used := identifiersIn(raws...)
	transformVar, err := madeUpSymbol("transfer_function", "transform variable", transformVar, used, "s")
	if err != nil {
		return "", err
	}
	timeVar := firstUnusedSymbol(used, "t")

	switch len(raws) {
	case 2:
		numCoeffs, _, err := parseLaplaceConstantList(raws[0], timeVar, transformVar)
		if err != nil {
			return "", fmt.Errorf("numerator coefficients: %w", err)
		}
		denCoeffs, _, err := parseLaplaceConstantList(raws[1], timeVar, transformVar)
		if err != nil {
			return "", fmt.Errorf("denominator coefficients: %w", err)
		}
		if len(denCoeffs) == 0 {
			return "", fmt.Errorf("denominator coefficient list must not be empty")
		}
		numText := simplifyStandaloneFormattedExpr(buildLaplacePolynomialDescAST(numCoeffs, transformVar), transformVar)
		denText := simplifyStandaloneFormattedExpr(buildLaplacePolynomialDescAST(denCoeffs, transformVar), transformVar)
		tf := normalizeLaplaceRepeatedDenominatorDisplay(formatStandaloneQuotient(numText, denText), transformVar)
		lines := []string{
			"numerator = " + numText,
			"denominator = " + denText,
			"transfer_function = " + tf,
			"characteristic = " + denText,
		}
		stepTransform := normalizeLaplaceRepeatedDenominatorDisplay(formatStandaloneQuotient(tf, transformVar), transformVar)
		lines = append(lines, "unit_step_response_transform = "+stepTransform)
		if stepResponse, err := InverseLaplaceString(stepTransform, transformVar, timeVar); err == nil {
			lines = append(lines, "unit_step_response = "+stepResponse)
		}
		return strings.Join(lines, "\n"), nil

	case 4:
		p1Coeffs, _, err := parseLaplaceConstantList(raws[0], timeVar, transformVar)
		if err != nil {
			return "", fmt.Errorf("P1 coefficients: %w", err)
		}
		q1Coeffs, _, err := parseLaplaceConstantList(raws[1], timeVar, transformVar)
		if err != nil {
			return "", fmt.Errorf("Q1 coefficients: %w", err)
		}
		p2Coeffs, _, err := parseLaplaceConstantList(raws[2], timeVar, transformVar)
		if err != nil {
			return "", fmt.Errorf("P2 coefficients: %w", err)
		}
		q2Coeffs, _, err := parseLaplaceConstantList(raws[3], timeVar, transformVar)
		if err != nil {
			return "", fmt.Errorf("Q2 coefficients: %w", err)
		}

		p1Text := simplifyStandaloneFormattedExpr(buildLaplacePolynomialDescAST(p1Coeffs, transformVar), transformVar)
		q1Text := simplifyStandaloneFormattedExpr(buildLaplacePolynomialDescAST(q1Coeffs, transformVar), transformVar)
		p2Text := simplifyStandaloneFormattedExpr(buildLaplacePolynomialDescAST(p2Coeffs, transformVar), transformVar)
		q2Text := simplifyStandaloneFormattedExpr(buildLaplacePolynomialDescAST(q2Coeffs, transformVar), transformVar)

		numerator, err := multiplyStandaloneStrings(p1Text, q2Text, transformVar)
		if err != nil {
			return "", err
		}
		forwardProduct, err := multiplyStandaloneStrings(p1Text, p2Text, transformVar)
		if err != nil {
			return "", err
		}
		feedbackProduct, err := multiplyStandaloneStrings(q1Text, q2Text, transformVar)
		if err != nil {
			return "", err
		}
		characteristic, err := addStandaloneStrings(forwardProduct, feedbackProduct, transformVar)
		if err != nil {
			return "", err
		}
		tf := normalizeLaplaceRepeatedDenominatorDisplay(formatStandaloneQuotient(numerator, characteristic), transformVar)
		return strings.Join([]string{
			"forward_path = " + formatStandaloneQuotient(p1Text, q1Text),
			"feedback_path = " + formatStandaloneQuotient(p2Text, q2Text),
			"transfer_function = " + tf,
			"characteristic = " + characteristic,
		}, "\n"), nil

	default:
		return "", fmt.Errorf("transfer_function expects either (num_coeffs, den_coeffs[, s]) or (P1, Q1, P2, Q2[, s])")
	}
}

func parseLaplaceConstantList(raw, timeVar, transformVar string) ([]ast.Expr, []string, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, nil, err
	}
	if len(parts) == 0 {
		return nil, nil, fmt.Errorf("expected a non-empty coefficient list")
	}
	exprs := make([]ast.Expr, len(parts))
	texts := make([]string, len(parts))
	for i, part := range parts {
		parsed, err := parseStandaloneExpr(part)
		if err != nil {
			return nil, nil, err
		}
		parsed = normalizeStandaloneExpr(parsed, transformVar)
		if containsVariable(parsed, timeVar) || containsVariable(parsed, transformVar) {
			return nil, nil, fmt.Errorf("entry %q must be constant with respect to %s and %s", part, timeVar, transformVar)
		}
		exprs[i] = parsed
		texts[i] = simplifyStandaloneFormattedExpr(parsed, transformVar)
	}
	return exprs, texts, nil
}

func buildLaplacePolynomialDescAST(coeffsDesc []ast.Expr, variable string) ast.Expr {
	if len(coeffsDesc) == 0 {
		return zeroExprAST()
	}
	degree := len(coeffsDesc) - 1
	sum := zeroExprAST()
	for i, coeff := range coeffsDesc {
		power := degree - i
		term := cloneExprAST(coeff)
		if power > 0 {
			var factor ast.Expr = ast.NewVariable(variable)
			if power > 1 {
				factor = ast.NewPower(
					ast.NewVariable(variable),
					ast.NewNumberLiteral(big.NewRat(int64(power), 1)),
				)
			}
			term = ast.NewMul(term, factor)
		}
		sum = ast.NewAdd(sum, term)
	}
	return sum
}

func buildLaplaceInitialPolynomialAST(coeffsDesc, initials []ast.Expr, transformVar string) ast.Expr {
	order := len(coeffsDesc) - 1
	coeffsAsc := make([]ast.Expr, len(coeffsDesc))
	for i := range coeffsDesc {
		coeffsAsc[i] = coeffsDesc[len(coeffsDesc)-1-i]
	}
	sum := zeroExprAST()
	for derivOrder := 1; derivOrder <= order; derivOrder++ {
		coeff := coeffsAsc[derivOrder]
		for initOrder := 0; initOrder < derivOrder; initOrder++ {
			term := ast.NewMul(cloneExprAST(coeff), cloneExprAST(initials[initOrder]))
			power := derivOrder - 1 - initOrder
			if power > 0 {
				var factor ast.Expr = ast.NewVariable(transformVar)
				if power > 1 {
					factor = ast.NewPower(
						ast.NewVariable(transformVar),
						ast.NewNumberLiteral(big.NewRat(int64(power), 1)),
					)
				}
				term = ast.NewMul(term, factor)
			}
			sum = ast.NewAdd(sum, term)
		}
	}
	return sum
}

func buildLaplaceODEEquationText(coeffTexts []string, depName, timeVar string) string {
	degree := len(coeffTexts) - 1
	parts := make([]string, 0, len(coeffTexts))
	for i, coeff := range coeffTexts {
		order := degree - i
		base := depName + "(" + timeVar + ")"
		switch order {
		case 0:
		case 1:
			base = "diff(" + base + ", " + timeVar + ")"
		default:
			base = "diff(" + base + ", " + timeVar + ", " + fmt.Sprintf("%d", order) + ")"
		}
		switch strings.TrimSpace(coeff) {
		case "1":
			parts = append(parts, base)
		case "-1":
			parts = append(parts, "-("+base+")")
		default:
			parts = append(parts, "("+coeff+")*("+base+")")
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	out := parts[0]
	for i := 1; i < len(parts); i++ {
		out = addOutputTermsRaw(out, parts[i])
	}
	return out
}

func laplaceTextIsZero(exprRaw, variable string) bool {
	parsed, err := parseStandaloneExpr(exprRaw)
	if err != nil {
		return strings.TrimSpace(exprRaw) == "0"
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	return parsed.IsZero()
}

func laplaceConvolutionIntegralDisplay(forcingRaw, kernelRaw, timeVar string) (string, error) {
	// The integration variable is one that neither factor writes: a parameter tau of the forcing
	// would otherwise be read as the variable.
	used := identifiersIn(forcingRaw, kernelRaw)
	used[timeVar] = true
	tauVar := firstUnusedSymbol(used, "tau", "sigma")
	forcingTau, err := substituteSingleVarIntoString(forcingRaw, timeVar, ast.NewVariable(tauVar))
	if err != nil {
		return "", err
	}
	shiftedKernel, err := substituteSingleVarIntoString(
		kernelRaw,
		timeVar,
		ast.NewSub(ast.NewVariable(timeVar), ast.NewVariable(tauVar)),
	)
	if err != nil {
		return "", err
	}
	return "int((" + forcingTau + ")*(" + shiftedKernel + "), " + tauVar + ", 0, " + timeVar + ")", nil
}
