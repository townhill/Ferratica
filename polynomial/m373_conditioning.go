package polynomial

import (
	"fmt"
	"math"
)

func RootConditionDataString(exprRaw, rootRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: root_condition_data(f, alpha[, var])")
	}
	variable := normalizeStandaloneVariable("", "x")
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	root, err := parseStandaloneRealFloat(rootRaw)
	if err != nil {
		return "", fmt.Errorf("invalid root value: %w", err)
	}
	f, df, _, err := compileNumericDerivatives1D(exprRaw, variable, 1)
	if err != nil {
		return "", err
	}
	fx, err := f(root)
	if err != nil {
		return "", err
	}
	dfx, err := df(root)
	if err != nil {
		return "", err
	}
	if dfx == 0 {
		return "", fmt.Errorf("root_condition_data requires a simple root with nonzero derivative")
	}
	absCond := 1 / math.Abs(dfx)
	residual := math.Abs(fx)
	errorEstimate := absCond * residual
	relPerAbs := math.Inf(1)
	if root != 0 {
		relPerAbs = absCond / math.Abs(root)
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 scalar inverse-function conditioning",
		fmt.Sprintf("root = %s", formatEigenFloat(root, decimalPlaces)),
		fmt.Sprintf("f(root) = %s", formatEigenFloat(fx, decimalPlaces)),
		fmt.Sprintf("f'(root) = %s", formatEigenFloat(dfx, decimalPlaces)),
		fmt.Sprintf("absolute_condition = %s", formatEigenFloat(absCond, decimalPlaces)),
		fmt.Sprintf("relative_root_error_per_absolute_residual = %s", formatEigenFloat(relPerAbs, decimalPlaces)),
		fmt.Sprintf("residual = %s", formatEigenFloat(residual, decimalPlaces)),
		fmt.Sprintf("local_error_estimate = %s", formatEigenFloat(errorEstimate, decimalPlaces)),
	), nil
}

func ExpressionConditionDataString(exprRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: expression_condition_data(f, x0[, var])")
	}
	variable := normalizeStandaloneVariable("", "x")
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	f, df, _, err := compileNumericDerivatives1D(exprRaw, variable, 1)
	if err != nil {
		return "", err
	}
	fx, err := f(point)
	if err != nil {
		return "", err
	}
	dfx, err := df(point)
	if err != nil {
		return "", err
	}
	absCond := math.Abs(dfx)
	relCond := math.Inf(1)
	if fx != 0 {
		relCond = math.Abs(point * dfx / fx)
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 expression-evaluation conditioning",
		fmt.Sprintf("point = %s", formatEigenFloat(point, decimalPlaces)),
		fmt.Sprintf("value = %s", formatEigenFloat(fx, decimalPlaces)),
		fmt.Sprintf("derivative = %s", formatEigenFloat(dfx, decimalPlaces)),
		fmt.Sprintf("absolute_condition = %s", formatEigenFloat(absCond, decimalPlaces)),
		fmt.Sprintf("relative_condition = %s", formatEigenFloat(relCond, decimalPlaces)),
	), nil
}

func LinearResidualBoundDataString(matrixRaw, rhsRaw, approxRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: linear_residual_bound_data(A, b, xhat[, tol[, N]])")
	}
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseNumericVectorLiteral(rhsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right-hand side vector: %w", err)
	}
	xhat, err := parseNumericVectorLiteral(approxRaw)
	if err != nil {
		return "", fmt.Errorf("invalid approximate solution vector: %w", err)
	}
	if len(A) != len(b) || len(A) != len(xhat) {
		return "", fmt.Errorf("dimension mismatch between A, b, and xhat")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	cond, err := linearConditionDiagnostics(A, tol, maxIter)
	if err != nil {
		return "", err
	}
	r := residualVector(A, xhat, b)
	resNorm := infNorm(r)
	bNorm := infNorm(b)
	xNorm := infNorm(xhat)
	relResidual := math.Inf(1)
	if bNorm != 0 {
		relResidual = resNorm / bNorm
	}
	relErrorBound := cond.Condition * relResidual
	absErrorBound := math.Inf(1)
	if !math.IsInf(relErrorBound, 0) && !math.IsNaN(relErrorBound) {
		absErrorBound = relErrorBound * xNorm
	}
	return formatBlumFields(
		"status = certified_approximate",
		"method = M373 residual-vector perturbation bound",
		fmt.Sprintf("residual = %s", formatNonlinearVectorString(r, decimalPlaces)),
		fmt.Sprintf("residual_inf_norm = %s", formatEigenFloat(resNorm, decimalPlaces)),
		fmt.Sprintf("rhs_inf_norm = %s", formatEigenFloat(bNorm, decimalPlaces)),
		fmt.Sprintf("condition = %s", formatEigenFloat(cond.Condition, decimalPlaces)),
		fmt.Sprintf("relative_residual = %s", formatEigenFloat(relResidual, decimalPlaces)),
		fmt.Sprintf("relative_error_bound = %s", formatEigenFloat(relErrorBound, decimalPlaces)),
		fmt.Sprintf("absolute_error_bound = %s", formatEigenFloat(absErrorBound, decimalPlaces)),
	), nil
}

func PFigureRoundDataString(valueRaw, figuresRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: p_figure_round_data(x, p[, exact])")
	}
	value, err := parseStandaloneRealFloat(valueRaw)
	if err != nil {
		return "", fmt.Errorf("invalid value: %w", err)
	}
	figures, err := parseStandalonePositiveInt(figuresRaw)
	if err != nil {
		return "", fmt.Errorf("invalid figure count: %w", err)
	}
	rounded := roundToSignificantFigures(value, figures)
	fields := []string{
		"status = proved_feasible",
		"method = M373 p-figure arithmetic rounding",
		fmt.Sprintf("input = %s", formatEigenFloat(value, decimalPlaces)),
		fmt.Sprintf("figures = %d", figures),
		fmt.Sprintf("rounded = %s", formatEigenFloat(rounded, decimalPlaces)),
	}
	if len(optArgs) == 1 {
		exact, err := parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid exact value: %w", err)
		}
		absErr := math.Abs(rounded - exact)
		relErr := math.Inf(1)
		if exact != 0 {
			relErr = absErr / math.Abs(exact)
		}
		fields = append(fields,
			fmt.Sprintf("exact = %s", formatEigenFloat(exact, decimalPlaces)),
			fmt.Sprintf("absolute_error = %s", formatEigenFloat(absErr, decimalPlaces)),
			fmt.Sprintf("relative_error = %s", formatEigenFloat(relErr, decimalPlaces)),
		)
	}
	return formatBlumFields(fields...), nil
}

func InducedInstabilityDataString(exprRaw, pointRaw, perturbRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: induced_instability_data(f, x0, dx[, var])")
	}
	variable := normalizeStandaloneVariable("", "x")
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	perturb, err := parseStandaloneRealFloat(perturbRaw)
	if err != nil {
		return "", fmt.Errorf("invalid perturbation: %w", err)
	}
	f, err := compileNumericFunction1D(exprRaw, variable)
	if err != nil {
		return "", err
	}
	y0, err := f(point)
	if err != nil {
		return "", err
	}
	y1, err := f(point + perturb)
	if err != nil {
		return "", err
	}
	absInput := math.Abs(perturb)
	absOutput := math.Abs(y1 - y0)
	relInput := math.Inf(1)
	if point != 0 {
		relInput = absInput / math.Abs(point)
	}
	relOutput := math.Inf(1)
	if y0 != 0 {
		relOutput = absOutput / math.Abs(y0)
	}
	amplification := math.Inf(1)
	if relInput != 0 {
		amplification = relOutput / relInput
	}
	return formatBlumFields(
		"status = certified_approximate",
		"method = M373 induced-instability perturbation experiment",
		fmt.Sprintf("x0 = %s", formatEigenFloat(point, decimalPlaces)),
		fmt.Sprintf("dx = %s", formatEigenFloat(perturb, decimalPlaces)),
		fmt.Sprintf("f(x0) = %s", formatEigenFloat(y0, decimalPlaces)),
		fmt.Sprintf("f(x0+dx) = %s", formatEigenFloat(y1, decimalPlaces)),
		fmt.Sprintf("absolute_input_change = %s", formatEigenFloat(absInput, decimalPlaces)),
		fmt.Sprintf("absolute_output_change = %s", formatEigenFloat(absOutput, decimalPlaces)),
		fmt.Sprintf("relative_input_change = %s", formatEigenFloat(relInput, decimalPlaces)),
		fmt.Sprintf("relative_output_change = %s", formatEigenFloat(relOutput, decimalPlaces)),
		fmt.Sprintf("observed_amplification = %s", formatEigenFloat(amplification, decimalPlaces)),
	), nil
}

func roundToSignificantFigures(x float64, figures int) float64 {
	if x == 0 || math.IsNaN(x) || math.IsInf(x, 0) {
		return x
	}
	scale := math.Pow(10, float64(figures)-1-math.Floor(math.Log10(math.Abs(x))))
	return math.Round(x*scale) / scale
}
