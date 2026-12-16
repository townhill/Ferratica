package polynomial

import (
	"fmt"
	"math"
)

func RootToleranceDataString(kindRaw, digitsRaw string, decimalPlaces int) (string, error) {
	kind := normalizeStandaloneVariable(kindRaw, "")
	digits, err := parseStandalonePositiveInt(digitsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid digit count: %w", err)
	}
	var tol float64
	switch kind {
	case "decimal", "decimals", "dp":
		tol = 0.5 * math.Pow10(-digits)
	case "significant", "significant_figures", "sf", "sigfig":
		tol = 0.5 * math.Pow10(1-digits)
	default:
		return "", fmt.Errorf("unsupported tolerance kind %q; use decimal or significant", kindRaw)
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 accuracy-to-tolerance rule",
		fmt.Sprintf("kind = %s", kind),
		fmt.Sprintf("digits = %d", digits),
		fmt.Sprintf("tolerance = %s", formatEigenFloat(tol, decimalPlaces)),
	), nil
}

func SimpleIterationStoppingDataString(lipschitzRaw, targetRaw string, decimalPlaces int) (string, error) {
	L, err := parseStandaloneRealFloat(lipschitzRaw)
	if err != nil {
		return "", fmt.Errorf("invalid Lipschitz constant: %w", err)
	}
	if L < 0 || L >= 1 {
		return "", fmt.Errorf("simple_iteration_stopping_data requires 0 <= L < 1")
	}
	target, err := parseStandalonePositiveFloat(targetRaw)
	if err != nil {
		return "", fmt.Errorf("invalid target tolerance: %w", err)
	}
	stepTol := target
	if L > 0.5 {
		stepTol = (1 - L) * target / L
	}
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 contraction stopping tolerance",
		fmt.Sprintf("lipschitz_bound = %s", formatEigenFloat(L, decimalPlaces)),
		fmt.Sprintf("target_error = %s", formatEigenFloat(target, decimalPlaces)),
		fmt.Sprintf("successive_iterate_tolerance = %s", formatEigenFloat(stepTol, decimalPlaces)),
	), nil
}

func AddNxIterationString(exprRaw, x0Raw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: add_nx_iteration(f, x0, n[, tol[, max_iter]])")
	}
	f, err := compileNumericFunction1D(exprRaw, "x")
	if err != nil {
		return "", err
	}
	x, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial value: %w", err)
	}
	n, err := parseStandaloneRealFloat(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	if n == 0 {
		return "", fmt.Errorf("n must be nonzero")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	lastStep := math.Inf(1)
	iterations := 0
	for k := 1; k <= maxIter; k++ {
		fx, err := f(x)
		if err != nil {
			return "", err
		}
		step := fx / n
		x += step
		lastStep = math.Abs(step)
		iterations = k
		if lastStep < tol {
			break
		}
	}
	fx, err := f(x)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"status = certified_approximate",
		"method = M373 add-nx scalar iteration",
		fmt.Sprintf("x = %s", formatEigenFloat(x, decimalPlaces)),
		fmt.Sprintf("f(x) = %s", formatEigenFloat(fx, decimalPlaces)),
		fmt.Sprintf("last_step = %s", formatEigenFloat(lastStep, decimalPlaces)),
		fmt.Sprintf("iterations = %d", iterations),
	), nil
}

func ContractionIntervalDataString(mapRaw, aRaw, bRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: contraction_interval_data(g, a, b[, var])")
	}
	variable := "x"
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid interval left endpoint: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid interval right endpoint: %w", err)
	}
	if a > b {
		a, b = b, a
	}
	g, dg, _, err := compileNumericDerivatives1D(mapRaw, variable, 1)
	if err != nil {
		return "", err
	}
	// g' is constant only if g'' is proved identically zero; samples prove
	// nothing (6x^5-15x^4+10x^3 has g'' = 0 at 0, 1/2, 1 but g'(1/2) = 15/8).
	if !m373ExprIsAffine(mapRaw, []string{variable}) {
		return "", fmt.Errorf("contraction_interval_data currently certifies affine iteration maps only; could not prove %s affine in %s", mapRaw, variable)
	}
	ga, err := g(a)
	if err != nil {
		return "", err
	}
	gb, err := g(b)
	if err != nil {
		return "", err
	}
	da, err := dg(a)
	if err != nil {
		return "", err
	}
	db, err := dg(b)
	if err != nil {
		return "", err
	}
	L := math.Max(math.Abs(da), math.Abs(db))
	mapsInto := ga >= a && ga <= b && gb >= a && gb <= b
	return formatBlumFields(
		"status = proved_feasible",
		"method = M373 contraction mapping theorem, affine interval certificate",
		fmt.Sprintf("g(a) = %s", formatEigenFloat(ga, decimalPlaces)),
		fmt.Sprintf("g(b) = %s", formatEigenFloat(gb, decimalPlaces)),
		fmt.Sprintf("lipschitz_bound = %s", formatEigenFloat(L, decimalPlaces)),
		fmt.Sprintf("maps_interval_into_itself = %t", mapsInto),
		fmt.Sprintf("is_contraction = %t", mapsInto && L < 1),
	), nil
}

func IterationRateDataString(mapRaw, rootRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: iteration_rate_data(g, alpha[, var])")
	}
	variable := "x"
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	root, err := parseStandaloneRealFloat(rootRaw)
	if err != nil {
		return "", fmt.Errorf("invalid root: %w", err)
	}
	g, dg, d2g, err := compileNumericDerivatives1D(mapRaw, variable, 2)
	if err != nil {
		return "", err
	}
	tol, _, err := parseNumericMethodOptions(decimalPlaces)
	if err != nil {
		return "", err
	}
	// The order of convergence is defined at a root of x = g(x) (M373 Unit I.1
	// §3.3), so alpha must be a fixed point to the working precision.
	galpha, err := g(root)
	if err != nil {
		return "", err
	}
	residual := math.Abs(galpha - root)
	if residual > tol*math.Max(1, math.Abs(root)) {
		return "", fmt.Errorf("iteration_rate_data: alpha is not a fixed point of g: |g(alpha) - alpha| = %g", residual)
	}
	gp, err := dg(root)
	if err != nil {
		return "", err
	}
	gpp, err := d2g(root)
	if err != nil {
		return "", err
	}
	// M373 Unit I.1 Theorem 3.3: |g'(alpha)| < 1 gives a contraction interval
	// around alpha, |g'(alpha)| > 1 rules one out, and |g'(alpha)| = 1 is left
	// open by the theorem.
	status := "proved_feasible"
	var order string
	switch {
	case math.Abs(math.Abs(gp)-1) <= tol:
		return "", fmt.Errorf("iteration_rate_data: |g'(alpha)| = 1, so Theorem 3.3 does not decide local convergence")
	case math.Abs(gp) > 1:
		status = "proved_infeasible"
		order = "none (repelling fixed point, |g'(alpha)| > 1)"
	case math.Abs(gp) < 1e-10:
		order = "at least quadratic"
	default:
		order = "linear"
	}
	return formatBlumFields(
		"status = "+status,
		"method = M373 local fixed-point convergence-rate test",
		fmt.Sprintf("fixed_point_residual = %s", formatEigenFloat(residual, decimalPlaces)),
		fmt.Sprintf("g'(alpha) = %s", formatEigenFloat(gp, decimalPlaces)),
		fmt.Sprintf("g''(alpha) = %s", formatEigenFloat(gpp, decimalPlaces)),
		fmt.Sprintf("local_order = %s", order),
	), nil
}
