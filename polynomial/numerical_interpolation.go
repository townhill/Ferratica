package polynomial

import (
	"fmt"
	"math"
	"strings"
)

type dividedDifferenceResult struct {
	Variable         string
	Nodes            []float64
	Values           []float64
	Table            [][]float64
	Diagonal         []float64
	PolynomialCoeffs []float64
}

type hermiteInterpolationResult struct {
	Variable         string
	Nodes            []float64
	Values           []float64
	Derivatives      []float64
	Z                []float64
	Table            [][]float64
	Diagonal         []float64
	PolynomialCoeffs []float64
}

type numericCubicSplineResult struct {
	Variable string
	X        []float64
	A        []float64
	B        []float64
	C        []float64
	D        []float64
}

type numericParametricCurveResult struct {
	Variable string
	XCoeffs  []float64
	YCoeffs  []float64
}

type numericBezierCurveResult struct {
	Variable string
	X        [][4]float64
	Y        [][4]float64
}

type numericInterpolationEvalResult struct {
	Approximation float64
	Degree        int
	S             *float64
	Step          *float64
}

type numericLagrangeResult struct {
	Variable         string
	Nodes            []float64
	Values           []float64
	BasisCoeffs      [][]float64
	PolynomialCoeffs []float64
}

type numericNevilleResult struct {
	Point float64
	X     []float64
	Q     [][]float64
}

func DividedDifferencesString(xRaw, yRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: divided_differences(x, y[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := buildDividedDifferenceResult(x, y, variable)
	if err != nil {
		return "", err
	}
	return formatDividedDifferenceResultString(res, decimalPlaces, true), nil
}

func LagrangeInterpolationString(xRaw, yRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: lagrange_interp(x, y[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := buildLagrangeInterpolationResult(x, y, variable)
	if err != nil {
		return "", err
	}
	return formatLagrangeInterpolationResultString(res, decimalPlaces), nil
}

func LagrangeInterpolationEvalString(xRaw, yRaw, pointRaw string, decimalPlaces int) (string, error) {
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	value, err := lagrangeInterpolationEval(x, y, point)
	if err != nil {
		return "", err
	}
	return formatInterpolationEvalResultString(&numericInterpolationEvalResult{
		Approximation: value,
		Degree:        len(x) - 1,
	}, decimalPlaces), nil
}

func NevilleInterpolationString(xRaw, yRaw, pointRaw string, decimalPlaces int) (string, error) {
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := nevilleInterpolation(x, y, point)
	if err != nil {
		return "", err
	}
	return formatNevilleInterpolationResultString(res, decimalPlaces), nil
}

func NewtonInterpolationString(xRaw, yRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: newton_interp(x, y[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := buildDividedDifferenceResult(x, y, variable)
	if err != nil {
		return "", err
	}
	return formatDividedDifferenceResultString(res, decimalPlaces, false), nil
}

func NewtonInterpolationEvalString(xRaw, yRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	degree := -1
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: newton_interp_eval(x, y, point[, degree[, var]])")
	}
	if len(optArgs) >= 1 {
		if isSimpleStandaloneIdentifier(optArgs[0]) {
			if len(optArgs) > 1 {
				return "", fmt.Errorf("usage: newton_interp_eval(x, y, point[, degree[, var]])")
			}
		} else {
			deg, err := parseStandaloneNonNegativeInt(optArgs[0])
			if err != nil {
				return "", fmt.Errorf("invalid degree: %w", err)
			}
			degree = deg
		}
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := newtonInterpolationEval(x, y, point, degree)
	if err != nil {
		return "", err
	}
	return formatInterpolationEvalResultString(res, decimalPlaces), nil
}

func NewtonForwardString(xRaw, yRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	degree, err := parseInterpolationDegreeOption(optArgs, "newton_forward")
	if err != nil {
		return "", err
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := newtonForwardInterpolationEval(x, y, point, degree)
	if err != nil {
		return "", err
	}
	return formatInterpolationEvalResultString(res, decimalPlaces), nil
}

func NewtonBackwardString(xRaw, yRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	degree, err := parseInterpolationDegreeOption(optArgs, "newton_backward")
	if err != nil {
		return "", err
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := newtonBackwardInterpolationEval(x, y, point, degree)
	if err != nil {
		return "", err
	}
	return formatInterpolationEvalResultString(res, decimalPlaces), nil
}

func HermiteInterpolationString(xRaw, yRaw, ypRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: hermite_interp(x, y, yp[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, yp, err := parseHermiteData(xRaw, yRaw, ypRaw)
	if err != nil {
		return "", err
	}
	res, err := buildHermiteInterpolationResult(x, y, yp, variable)
	if err != nil {
		return "", err
	}
	return formatHermiteInterpolationResultString(res, decimalPlaces, false), nil
}

func HermiteInterpolationEvalString(xRaw, yRaw, ypRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: hermite_interp_eval(x, y, yp, point[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, yp, err := parseHermiteData(xRaw, yRaw, ypRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := buildHermiteInterpolationResult(x, y, yp, variable)
	if err != nil {
		return "", err
	}
	value := evalNewtonForm(res.Diagonal, res.Z, point)
	return formatInterpolationEvalResultString(&numericInterpolationEvalResult{
		Approximation: value,
		Degree:        len(res.Diagonal) - 1,
	}, decimalPlaces), nil
}

func NaturalCubicSplineString(xRaw, yRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: natural_cubic_spline(x, y[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := naturalCubicSpline(x, y, variable)
	if err != nil {
		return "", err
	}
	return formatCubicSplineResultString(res, decimalPlaces), nil
}

func NaturalCubicSplineEvalString(xRaw, yRaw, pointRaw string, decimalPlaces int) (string, error) {
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := naturalCubicSpline(x, y, "x")
	if err != nil {
		return "", err
	}
	value, interval, err := evalCubicSpline(res, point)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{p = %s, interval = [%s, %s]}",
		formatEigenFloat(value, decimalPlaces),
		formatEigenFloat(res.X[interval], decimalPlaces),
		formatEigenFloat(res.X[interval+1], decimalPlaces),
	), nil
}

func ClampedCubicSplineString(xRaw, yRaw, fp0Raw, fpnRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: clamped_cubic_spline(x, y, fp0, fpn[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	fp0, err := parseStandaloneRealFloat(fp0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid fp0: %w", err)
	}
	fpn, err := parseStandaloneRealFloat(fpnRaw)
	if err != nil {
		return "", fmt.Errorf("invalid fpn: %w", err)
	}
	res, err := clampedCubicSpline(x, y, fp0, fpn, variable)
	if err != nil {
		return "", err
	}
	return formatCubicSplineResultString(res, decimalPlaces), nil
}

func ClampedCubicSplineEvalString(xRaw, yRaw, fp0Raw, fpnRaw, pointRaw string, decimalPlaces int) (string, error) {
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	fp0, err := parseStandaloneRealFloat(fp0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid fp0: %w", err)
	}
	fpn, err := parseStandaloneRealFloat(fpnRaw)
	if err != nil {
		return "", fmt.Errorf("invalid fpn: %w", err)
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	res, err := clampedCubicSpline(x, y, fp0, fpn, "x")
	if err != nil {
		return "", err
	}
	value, interval, err := evalCubicSpline(res, point)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{p = %s, interval = [%s, %s]}",
		formatEigenFloat(value, decimalPlaces),
		formatEigenFloat(res.X[interval], decimalPlaces),
		formatEigenFloat(res.X[interval+1], decimalPlaces),
	), nil
}

func ParametricLagrangeString(tRaw, xRaw, yRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "t"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: parametric_lagrange(t, x, y[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "t")
	}
	t, xVals, err := parseInterpolationData(tRaw, xRaw)
	if err != nil {
		return "", err
	}
	_, yVals, err := parseInterpolationData(tRaw, yRaw)
	if err != nil {
		return "", err
	}
	xRes, err := buildDividedDifferenceResult(t, xVals, variable)
	if err != nil {
		return "", err
	}
	yRes, err := buildDividedDifferenceResult(t, yVals, variable)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{x(%s) = %s, y(%s) = %s}",
		xRes.Variable,
		formatPolynomialFloat(xRes.PolynomialCoeffs, xRes.Variable, decimalPlaces),
		yRes.Variable,
		formatPolynomialFloat(yRes.PolynomialCoeffs, yRes.Variable, decimalPlaces),
	), nil
}

func ParametricLagrangeEvalString(tRaw, xRaw, yRaw, pointRaw string, decimalPlaces int) (string, error) {
	t, xVals, err := parseInterpolationData(tRaw, xRaw)
	if err != nil {
		return "", err
	}
	_, yVals, err := parseInterpolationData(tRaw, yRaw)
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid parameter value: %w", err)
	}
	xRes, err := newtonInterpolationEval(t, xVals, point, -1)
	if err != nil {
		return "", err
	}
	yRes, err := newtonInterpolationEval(t, yVals, point, -1)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{x = %s, y = %s}",
		formatEigenFloat(xRes.Approximation, decimalPlaces),
		formatEigenFloat(yRes.Approximation, decimalPlaces),
	), nil
}

func ParametricHermiteCurveString(p0Raw, p1Raw, g0Raw, g1Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "t"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: parametric_hermite_curve(p0, p1, g0, g1[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "t")
	}
	res, err := buildParametricHermiteCurve(p0Raw, p1Raw, g0Raw, g1Raw, variable)
	if err != nil {
		return "", err
	}
	return formatParametricCurveString(res, decimalPlaces), nil
}

func ParametricHermiteEvalString(p0Raw, p1Raw, g0Raw, g1Raw, pointRaw string, decimalPlaces int) (string, error) {
	res, err := buildParametricHermiteCurve(p0Raw, p1Raw, g0Raw, g1Raw, "t")
	if err != nil {
		return "", err
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid parameter value: %w", err)
	}
	return formatParametricPoint(evalParametricCurve(res, point), decimalPlaces), nil
}

func BezierCurveString(nodesRaw, leftGuidesRaw, rightGuidesRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "t"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: bezier_curve(nodes, left_guides, right_guides[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "t")
	}
	res, err := buildBezierCurve(nodesRaw, leftGuidesRaw, rightGuidesRaw, variable)
	if err != nil {
		return "", err
	}
	return formatBezierCurveString(res, decimalPlaces), nil
}

func BezierCurveEvalString(nodesRaw, leftGuidesRaw, rightGuidesRaw, segmentRaw, pointRaw string, decimalPlaces int) (string, error) {
	res, err := buildBezierCurve(nodesRaw, leftGuidesRaw, rightGuidesRaw, "t")
	if err != nil {
		return "", err
	}
	segment, err := parseStandaloneNonNegativeInt(segmentRaw)
	if err != nil {
		return "", fmt.Errorf("invalid segment index: %w", err)
	}
	if segment >= len(res.X) {
		return "", fmt.Errorf("segment index out of range")
	}
	point, err := parseStandaloneRealFloat(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid parameter value: %w", err)
	}
	return formatParametricPoint([2]float64{
		evalPolynomialFloat4(res.X[segment], point),
		evalPolynomialFloat4(res.Y[segment], point),
	}, decimalPlaces), nil
}

func parseInterpolationDegreeOption(optArgs []string, name string) (int, error) {
	if len(optArgs) > 1 {
		return 0, fmt.Errorf("usage: %s(x, y, point[, degree])", name)
	}
	if len(optArgs) == 0 {
		return -1, nil
	}
	deg, err := parseStandaloneNonNegativeInt(optArgs[0])
	if err != nil {
		return 0, fmt.Errorf("invalid degree: %w", err)
	}
	return deg, nil
}

func parseInterpolationData(xRaw, yRaw string) ([]float64, []float64, error) {
	x, err := parseNumericVectorLiteral(xRaw)
	if err != nil {
		return nil, nil, fmt.Errorf("invalid x data vector: %w", err)
	}
	y, err := parseNumericVectorLiteral(yRaw)
	if err != nil {
		return nil, nil, fmt.Errorf("invalid y data vector: %w", err)
	}
	if len(x) != len(y) {
		return nil, nil, fmt.Errorf("x and y vectors must have the same length")
	}
	if len(x) < 2 {
		return nil, nil, fmt.Errorf("at least two interpolation nodes are required")
	}
	for i := 0; i < len(x); i++ {
		for j := i + 1; j < len(x); j++ {
			if math.Abs(x[i]-x[j]) <= 1e-12*math.Max(1, math.Max(math.Abs(x[i]), math.Abs(x[j]))) {
				return nil, nil, fmt.Errorf("interpolation nodes must be distinct")
			}
		}
	}
	return x, y, nil
}

func parseHermiteData(xRaw, yRaw, ypRaw string) ([]float64, []float64, []float64, error) {
	x, y, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return nil, nil, nil, err
	}
	yp, err := parseNumericVectorLiteral(ypRaw)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("invalid derivative data vector: %w", err)
	}
	if len(yp) != len(x) {
		return nil, nil, nil, fmt.Errorf("x, y, and yp vectors must have the same length")
	}
	return x, y, yp, nil
}

func validateIncreasingNodes(x []float64) error {
	for i := 1; i < len(x); i++ {
		if !(x[i] > x[i-1]) {
			return fmt.Errorf("interpolation nodes must be strictly increasing")
		}
	}
	return nil
}

func buildDividedDifferenceResult(x, y []float64, variable string) (*dividedDifferenceResult, error) {
	table, err := dividedDifferenceTable(x, y)
	if err != nil {
		return nil, err
	}
	diag := make([]float64, len(x))
	for i := range table {
		diag[i] = table[i][i]
	}
	poly := newtonToMonomial(diag, x)
	return &dividedDifferenceResult{
		Variable:         normalizeStandaloneVariable(variable, "x"),
		Nodes:            append([]float64(nil), x...),
		Values:           append([]float64(nil), y...),
		Table:            table,
		Diagonal:         diag,
		PolynomialCoeffs: poly,
	}, nil
}

func buildLagrangeInterpolationResult(x, y []float64, variable string) (*numericLagrangeResult, error) {
	basis, err := lagrangeBasisCoefficients(x)
	if err != nil {
		return nil, err
	}
	poly := make([]float64, 1)
	for k, coeffs := range basis {
		poly = addPolys(poly, scalePoly(coeffs, y[k]))
	}
	return &numericLagrangeResult{
		Variable:         normalizeStandaloneVariable(variable, "x"),
		Nodes:            append([]float64(nil), x...),
		Values:           append([]float64(nil), y...),
		BasisCoeffs:      basis,
		PolynomialCoeffs: trimTrailingNearZero(poly),
	}, nil
}

func buildHermiteInterpolationResult(x, y, yp []float64, variable string) (*hermiteInterpolationResult, error) {
	z, table, err := hermiteDividedDifferenceTable(x, y, yp)
	if err != nil {
		return nil, err
	}
	diag := make([]float64, len(z))
	for i := range diag {
		diag[i] = table[i][i]
	}
	poly := newtonToMonomial(diag, z)
	return &hermiteInterpolationResult{
		Variable:         normalizeStandaloneVariable(variable, "x"),
		Nodes:            append([]float64(nil), x...),
		Values:           append([]float64(nil), y...),
		Derivatives:      append([]float64(nil), yp...),
		Z:                z,
		Table:            table,
		Diagonal:         diag,
		PolynomialCoeffs: poly,
	}, nil
}

func naturalCubicSpline(x, y []float64, variable string) (*numericCubicSplineResult, error) {
	if err := validateIncreasingNodes(x); err != nil {
		return nil, err
	}
	n := len(x) - 1
	h := make([]float64, n)
	for i := 0; i < n; i++ {
		h[i] = x[i+1] - x[i]
	}
	alpha := make([]float64, n)
	for i := 1; i < n; i++ {
		alpha[i] = 3*(y[i+1]-y[i])/h[i] - 3*(y[i]-y[i-1])/h[i-1]
	}
	l := make([]float64, n+1)
	mu := make([]float64, n+1)
	z := make([]float64, n+1)
	c := make([]float64, n+1)
	b := make([]float64, n)
	d := make([]float64, n)
	a := append([]float64(nil), y[:n]...)

	l[0] = 1
	mu[0] = 0
	z[0] = 0
	for i := 1; i < n; i++ {
		l[i] = 2*(x[i+1]-x[i-1]) - h[i-1]*mu[i-1]
		if math.Abs(l[i]) <= 1e-15 {
			return nil, fmt.Errorf("singular natural spline system")
		}
		mu[i] = h[i] / l[i]
		z[i] = (alpha[i] - h[i-1]*z[i-1]) / l[i]
	}
	l[n] = 1
	z[n] = 0
	c[n] = 0
	for j := n - 1; j >= 0; j-- {
		c[j] = z[j] - mu[j]*c[j+1]
		b[j] = (y[j+1]-y[j])/h[j] - h[j]*(c[j+1]+2*c[j])/3
		d[j] = (c[j+1] - c[j]) / (3 * h[j])
	}

	return &numericCubicSplineResult{
		Variable: normalizeStandaloneVariable(variable, "x"),
		X:        append([]float64(nil), x...),
		A:        a,
		B:        b,
		C:        c[:n],
		D:        d,
	}, nil
}

func clampedCubicSpline(x, y []float64, fp0, fpn float64, variable string) (*numericCubicSplineResult, error) {
	if err := validateIncreasingNodes(x); err != nil {
		return nil, err
	}
	n := len(x) - 1
	h := make([]float64, n)
	for i := 0; i < n; i++ {
		h[i] = x[i+1] - x[i]
	}
	alpha := make([]float64, n+1)
	alpha[0] = 3*(y[1]-y[0])/h[0] - 3*fp0
	alpha[n] = 3*fpn - 3*(y[n]-y[n-1])/h[n-1]
	for i := 1; i < n; i++ {
		alpha[i] = 3*(y[i+1]-y[i])/h[i] - 3*(y[i]-y[i-1])/h[i-1]
	}
	l := make([]float64, n+1)
	mu := make([]float64, n+1)
	z := make([]float64, n+1)
	c := make([]float64, n+1)
	b := make([]float64, n)
	d := make([]float64, n)
	a := append([]float64(nil), y[:n]...)

	l[0] = 2 * h[0]
	if math.Abs(l[0]) <= 1e-15 {
		return nil, fmt.Errorf("singular clamped spline system")
	}
	mu[0] = 0.5
	z[0] = alpha[0] / l[0]
	for i := 1; i < n; i++ {
		l[i] = 2*(x[i+1]-x[i-1]) - h[i-1]*mu[i-1]
		if math.Abs(l[i]) <= 1e-15 {
			return nil, fmt.Errorf("singular clamped spline system")
		}
		mu[i] = h[i] / l[i]
		z[i] = (alpha[i] - h[i-1]*z[i-1]) / l[i]
	}
	l[n] = h[n-1] * (2 - mu[n-1])
	if math.Abs(l[n]) <= 1e-15 {
		return nil, fmt.Errorf("singular clamped spline system")
	}
	z[n] = (alpha[n] - h[n-1]*z[n-1]) / l[n]
	c[n] = z[n]
	for j := n - 1; j >= 0; j-- {
		c[j] = z[j] - mu[j]*c[j+1]
		b[j] = (y[j+1]-y[j])/h[j] - h[j]*(c[j+1]+2*c[j])/3
		d[j] = (c[j+1] - c[j]) / (3 * h[j])
	}

	return &numericCubicSplineResult{
		Variable: normalizeStandaloneVariable(variable, "x"),
		X:        append([]float64(nil), x...),
		A:        a,
		B:        b,
		C:        c[:n],
		D:        d,
	}, nil
}

func buildParametricHermiteCurve(p0Raw, p1Raw, g0Raw, g1Raw, variable string) (*numericParametricCurveResult, error) {
	p0, err := parsePointLiteral(p0Raw)
	if err != nil {
		return nil, fmt.Errorf("invalid left endpoint: %w", err)
	}
	p1, err := parsePointLiteral(p1Raw)
	if err != nil {
		return nil, fmt.Errorf("invalid right endpoint: %w", err)
	}
	g0, err := parsePointLiteral(g0Raw)
	if err != nil {
		return nil, fmt.Errorf("invalid left guidepoint: %w", err)
	}
	g1, err := parsePointLiteral(g1Raw)
	if err != nil {
		return nil, fmt.Errorf("invalid right guidepoint: %w", err)
	}
	alpha0 := g0[0] - p0[0]
	beta0 := g0[1] - p0[1]
	alpha1 := p1[0] - g1[0]
	beta1 := p1[1] - g1[1]
	return &numericParametricCurveResult{
		Variable: normalizeStandaloneVariable(variable, "t"),
		XCoeffs: []float64{
			p0[0],
			alpha0,
			3*(p1[0]-p0[0]) - (alpha1 + 2*alpha0),
			2*(p0[0]-p1[0]) + (alpha0 + alpha1),
		},
		YCoeffs: []float64{
			p0[1],
			beta0,
			3*(p1[1]-p0[1]) - (beta1 + 2*beta0),
			2*(p0[1]-p1[1]) + (beta0 + beta1),
		},
	}, nil
}

func buildBezierCurve(nodesRaw, leftGuidesRaw, rightGuidesRaw, variable string) (*numericBezierCurveResult, error) {
	nodes, err := parsePointMatrixLiteral(nodesRaw)
	if err != nil {
		return nil, fmt.Errorf("invalid node list: %w", err)
	}
	leftGuides, err := parsePointMatrixLiteral(leftGuidesRaw)
	if err != nil {
		return nil, fmt.Errorf("invalid left guidepoint list: %w", err)
	}
	rightGuides, err := parsePointMatrixLiteral(rightGuidesRaw)
	if err != nil {
		return nil, fmt.Errorf("invalid right guidepoint list: %w", err)
	}
	segments := len(nodes) - 1
	if segments < 1 {
		return nil, fmt.Errorf("at least two nodes are required")
	}
	if len(leftGuides) != segments || len(rightGuides) != segments {
		return nil, fmt.Errorf("left and right guidepoint lists must have one entry per segment")
	}
	res := &numericBezierCurveResult{
		Variable: normalizeStandaloneVariable(variable, "t"),
		X:        make([][4]float64, segments),
		Y:        make([][4]float64, segments),
	}
	for i := 0; i < segments; i++ {
		xi, yi := nodes[i][0], nodes[i][1]
		xip1, yip1 := nodes[i+1][0], nodes[i+1][1]
		xiplus, yiplus := leftGuides[i][0], leftGuides[i][1]
		xip1minus, yip1minus := rightGuides[i][0], rightGuides[i][1]
		res.X[i] = [4]float64{
			xi,
			3 * (xiplus - xi),
			3 * (xi + xip1minus - 2*xiplus),
			xip1 - xi + 3*xiplus - 3*xip1minus,
		}
		res.Y[i] = [4]float64{
			yi,
			3 * (yiplus - yi),
			3 * (yi + yip1minus - 2*yiplus),
			yip1 - yi + 3*yiplus - 3*yip1minus,
		}
	}
	return res, nil
}

func lagrangeBasisCoefficients(x []float64) ([][]float64, error) {
	basis := make([][]float64, len(x))
	for k := range x {
		coeffs := []float64{1}
		denom := 1.0
		for i := range x {
			if i == k {
				continue
			}
			coeffs = multiplyPolyByLinearFactor(coeffs, -x[i])
			denom *= x[k] - x[i]
		}
		if math.Abs(denom) <= 1e-15 {
			return nil, fmt.Errorf("Lagrange basis denominator vanished")
		}
		basis[k] = scalePoly(coeffs, 1/denom)
	}
	return basis, nil
}

func lagrangeInterpolationEval(x, y []float64, point float64) (float64, error) {
	basis, err := lagrangeBasisCoefficients(x)
	if err != nil {
		return 0, err
	}
	value := 0.0
	for k, coeffs := range basis {
		value += y[k] * evalPolynomialSlice(coeffs, point)
	}
	return value, nil
}

func nevilleInterpolation(x, y []float64, point float64) (*numericNevilleResult, error) {
	n := len(x)
	Q := make([][]float64, n)
	for i := 0; i < n; i++ {
		Q[i] = make([]float64, i+1)
		Q[i][0] = y[i]
	}
	for i := 1; i < n; i++ {
		for j := 1; j <= i; j++ {
			denom := x[i] - x[i-j]
			if math.Abs(denom) <= 1e-15 {
				return nil, fmt.Errorf("Neville denominator vanished")
			}
			Q[i][j] = ((point-x[i-j])*Q[i][j-1] - (point-x[i])*Q[i-1][j-1]) / denom
		}
	}
	return &numericNevilleResult{
		Point: point,
		X:     append([]float64(nil), x...),
		Q:     Q,
	}, nil
}

func dividedDifferenceTable(x, y []float64) ([][]float64, error) {
	n := len(x)
	table := make([][]float64, n)
	for i := 0; i < n; i++ {
		table[i] = make([]float64, i+1)
		table[i][0] = y[i]
	}
	for i := 1; i < n; i++ {
		for j := 1; j <= i; j++ {
			denom := x[i] - x[i-j]
			if math.Abs(denom) <= 1e-15 {
				return nil, fmt.Errorf("divided-difference denominator vanished")
			}
			table[i][j] = (table[i][j-1] - table[i-1][j-1]) / denom
		}
	}
	return table, nil
}

func hermiteDividedDifferenceTable(x, y, yp []float64) ([]float64, [][]float64, error) {
	n := len(x)
	m := 2 * n
	z := make([]float64, m)
	table := make([][]float64, m)
	for i := 0; i < m; i++ {
		table[i] = make([]float64, i+1)
	}
	for i := 0; i < n; i++ {
		z[2*i] = x[i]
		z[2*i+1] = x[i]
		table[2*i][0] = y[i]
		table[2*i+1][0] = y[i]
		table[2*i+1][1] = yp[i]
		if i == 0 {
			table[0][0] = y[0]
		} else {
			denom := z[2*i] - z[2*i-1]
			if math.Abs(denom) <= 1e-15 {
				return nil, nil, fmt.Errorf("Hermite first divided-difference denominator vanished")
			}
			table[2*i][1] = (table[2*i][0] - table[2*i-1][0]) / denom
		}
	}
	for i := 2; i < m; i++ {
		for j := 2; j <= i; j++ {
			denom := z[i] - z[i-j]
			if math.Abs(denom) <= 1e-15 {
				return nil, nil, fmt.Errorf("Hermite divided-difference denominator vanished")
			}
			table[i][j] = (table[i][j-1] - table[i-1][j-1]) / denom
		}
	}
	return z, table, nil
}

func newtonInterpolationEval(x, y []float64, point float64, degree int) (*numericInterpolationEvalResult, error) {
	if degree < 0 {
		degree = len(x) - 1
	}
	if degree >= len(x) {
		return nil, fmt.Errorf("degree must be less than the number of nodes")
	}
	table, err := dividedDifferenceTable(x[:degree+1], y[:degree+1])
	if err != nil {
		return nil, err
	}
	diag := make([]float64, degree+1)
	for i := range diag {
		diag[i] = table[i][i]
	}
	return &numericInterpolationEvalResult{Approximation: evalNewtonForm(diag, x[:degree+1], point), Degree: degree}, nil
}

func parsePointLiteral(raw string) ([2]float64, error) {
	vec, err := parseNumericVectorLiteral(raw)
	if err != nil {
		return [2]float64{}, err
	}
	if len(vec) != 2 {
		return [2]float64{}, fmt.Errorf("point must have exactly two coordinates")
	}
	return [2]float64{vec[0], vec[1]}, nil
}

func parsePointMatrixLiteral(raw string) ([][2]float64, error) {
	rows, err := parseNumericRectMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	points := make([][2]float64, len(rows))
	for i, row := range rows {
		if len(row) != 2 {
			return nil, fmt.Errorf("row %d must have exactly two coordinates", i+1)
		}
		points[i] = [2]float64{row[0], row[1]}
	}
	return points, nil
}

func newtonToMonomial(diag, x []float64) []float64 {
	poly := []float64{diag[0]}
	basis := []float64{1}
	for k := 1; k < len(diag); k++ {
		basis = multiplyPolyByLinearFactor(basis, -x[k-1])
		term := scalePoly(basis, diag[k])
		poly = addPolys(poly, term)
	}
	return trimTrailingNearZero(poly)
}

func evalNewtonForm(diag, x []float64, point float64) float64 {
	value := diag[len(diag)-1]
	for k := len(diag) - 2; k >= 0; k-- {
		value = diag[k] + (point-x[k])*value
	}
	return value
}

func evalPolynomialFloat4(coeffs [4]float64, t float64) float64 {
	return ((coeffs[3]*t+coeffs[2])*t+coeffs[1])*t + coeffs[0]
}

func evalParametricCurve(res *numericParametricCurveResult, t float64) [2]float64 {
	return [2]float64{
		evalPolynomialSlice(res.XCoeffs, t),
		evalPolynomialSlice(res.YCoeffs, t),
	}
}

func evalPolynomialSlice(coeffs []float64, t float64) float64 {
	value := 0.0
	for i := len(coeffs) - 1; i >= 0; i-- {
		value = value*t + coeffs[i]
	}
	return value
}

func multiplyPolyByLinearFactor(coeffs []float64, constant float64) []float64 {
	out := make([]float64, len(coeffs)+1)
	for i, c := range coeffs {
		out[i] += constant * c
		out[i+1] += c
	}
	return out
}

func scalePoly(coeffs []float64, scalar float64) []float64 {
	out := make([]float64, len(coeffs))
	for i, c := range coeffs {
		out[i] = scalar * c
	}
	return out
}

func addPolys(a, b []float64) []float64 {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]float64, n)
	for i := 0; i < len(a); i++ {
		out[i] += a[i]
	}
	for i := 0; i < len(b); i++ {
		out[i] += b[i]
	}
	return trimTrailingNearZero(out)
}

func trimTrailingNearZero(coeffs []float64) []float64 {
	last := len(coeffs) - 1
	for last > 0 && math.Abs(coeffs[last]) <= 1e-14 {
		last--
	}
	return coeffs[:last+1]
}

func formatParametricCurveString(res *numericParametricCurveResult, decimalPlaces int) string {
	return fmt.Sprintf("{x(%s) = %s, y(%s) = %s}",
		res.Variable,
		formatPolynomialFloat(res.XCoeffs, res.Variable, decimalPlaces),
		res.Variable,
		formatPolynomialFloat(res.YCoeffs, res.Variable, decimalPlaces),
	)
}

func formatLagrangeInterpolationResultString(res *numericLagrangeResult, decimalPlaces int) string {
	basis := make([]string, len(res.BasisCoeffs))
	for i, coeffs := range res.BasisCoeffs {
		basis[i] = fmt.Sprintf("L%d = %s", i, formatPolynomialFloat(coeffs, res.Variable, decimalPlaces))
	}
	return fmt.Sprintf("{basis = [%s], polynomial = %s}",
		strings.Join(basis, ", "),
		formatPolynomialFloat(res.PolynomialCoeffs, res.Variable, decimalPlaces),
	)
}

func formatNevilleInterpolationResultString(res *numericNevilleResult, decimalPlaces int) string {
	rows := make([]string, len(res.Q))
	for i := range res.Q {
		entries := make([]string, len(res.Q[i]))
		for j, value := range res.Q[i] {
			entries[j] = fmt.Sprintf("Q[%d,%d] = %s", i, j, formatEigenFloat(value, decimalPlaces))
		}
		rows[i] = fmt.Sprintf("{x = %s, row = [%s]}",
			formatEigenFloat(res.X[i], decimalPlaces),
			strings.Join(entries, ", "),
		)
	}
	return fmt.Sprintf("{x = %s, p = %s, table = [%s]}",
		formatEigenFloat(res.Point, decimalPlaces),
		formatEigenFloat(res.Q[len(res.Q)-1][len(res.Q)-1], decimalPlaces),
		strings.Join(rows, ", "),
	)
}

func formatBezierCurveString(res *numericBezierCurveResult, decimalPlaces int) string {
	segments := make([]string, len(res.X))
	for i := range res.X {
		segments[i] = fmt.Sprintf("{segment = %d, x(%s) = %s, y(%s) = %s}",
			i,
			res.Variable,
			formatPolynomialFloat(res.X[i][:], res.Variable, decimalPlaces),
			res.Variable,
			formatPolynomialFloat(res.Y[i][:], res.Variable, decimalPlaces),
		)
	}
	return fmt.Sprintf("{curves = [%s]}", strings.Join(segments, ", "))
}

func formatParametricPoint(point [2]float64, decimalPlaces int) string {
	return fmt.Sprintf("{x = %s, y = %s}",
		formatEigenFloat(point[0], decimalPlaces),
		formatEigenFloat(point[1], decimalPlaces),
	)
}

func newtonForwardInterpolationEval(x, y []float64, point float64, degree int) (*numericInterpolationEvalResult, error) {
	h, err := equallySpacedStep(x)
	if err != nil {
		return nil, err
	}
	if degree < 0 {
		degree = len(x) - 1
	}
	if degree >= len(x) {
		return nil, fmt.Errorf("degree must be less than the number of nodes")
	}
	diffs := finiteDifferenceColumns(y[:degree+1])
	s := (point - x[0]) / h
	value := y[0]
	coeff := 1.0
	for k := 1; k <= degree; k++ {
		coeff *= (s - float64(k-1)) / float64(k)
		value += coeff * diffs[k][0]
	}
	return &numericInterpolationEvalResult{Approximation: value, Degree: degree, S: &s, Step: &h}, nil
}

func newtonBackwardInterpolationEval(x, y []float64, point float64, degree int) (*numericInterpolationEvalResult, error) {
	h, err := equallySpacedStep(x)
	if err != nil {
		return nil, err
	}
	if degree < 0 {
		degree = len(x) - 1
	}
	if degree >= len(x) {
		return nil, fmt.Errorf("degree must be less than the number of nodes")
	}
	start := len(x) - (degree + 1)
	xUse := x[start:]
	yUse := y[start:]
	diffs := finiteDifferenceColumns(yUse)
	s := (point - xUse[len(xUse)-1]) / h
	value := yUse[len(yUse)-1]
	coeff := 1.0
	for k := 1; k <= degree; k++ {
		coeff *= (s + float64(k-1)) / float64(k)
		col := diffs[k]
		value += coeff * col[len(col)-1]
	}
	return &numericInterpolationEvalResult{Approximation: value, Degree: degree, S: &s, Step: &h}, nil
}

func finiteDifferenceColumns(y []float64) [][]float64 {
	cols := make([][]float64, 1, len(y))
	cols[0] = append([]float64(nil), y...)
	for len(cols[len(cols)-1]) > 1 {
		prev := cols[len(cols)-1]
		next := make([]float64, len(prev)-1)
		for i := 0; i < len(next); i++ {
			next[i] = prev[i+1] - prev[i]
		}
		cols = append(cols, next)
	}
	return cols
}

func equallySpacedStep(x []float64) (float64, error) {
	if len(x) < 2 {
		return 0, fmt.Errorf("at least two nodes are required")
	}
	h := x[1] - x[0]
	if math.Abs(h) <= 1e-15 {
		return 0, fmt.Errorf("equally spaced nodes require nonzero spacing")
	}
	for i := 2; i < len(x); i++ {
		delta := x[i] - x[i-1]
		if math.Abs(delta-h) > 1e-9*math.Max(1, math.Max(math.Abs(h), math.Abs(delta))) {
			return 0, fmt.Errorf("Newton forward/backward formulas require equally spaced nodes")
		}
	}
	return h, nil
}

func evalCubicSpline(res *numericCubicSplineResult, point float64) (float64, int, error) {
	if res == nil || len(res.X) < 2 {
		return 0, 0, fmt.Errorf("spline data are empty")
	}
	if point < res.X[0]-1e-12 || point > res.X[len(res.X)-1]+1e-12 {
		return 0, 0, fmt.Errorf("point lies outside spline interval")
	}
	interval := len(res.X) - 2
	for i := 0; i < len(res.X)-1; i++ {
		if point <= res.X[i+1]+1e-12 {
			interval = i
			break
		}
	}
	dx := point - res.X[interval]
	value := res.A[interval] + res.B[interval]*dx + res.C[interval]*dx*dx + res.D[interval]*dx*dx*dx
	return value, interval, nil
}

func formatDividedDifferenceResultString(res *dividedDifferenceResult, decimalPlaces int, includeTable bool) string {
	if res == nil {
		return "{}"
	}
	parts := []string{
		fmt.Sprintf("coeffs = %s", formatNumericVectorString(res.Diagonal, decimalPlaces)),
		fmt.Sprintf("newton = %s", formatNewtonBasisFloat(res.Diagonal, res.Nodes, res.Variable, decimalPlaces)),
		fmt.Sprintf("polynomial = %s", formatPolynomialFloat(res.PolynomialCoeffs, res.Variable, decimalPlaces)),
	}
	if includeTable {
		parts = append(parts, fmt.Sprintf("table = %s", formatDividedDifferenceTable(res.Table, decimalPlaces)))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func formatHermiteInterpolationResultString(res *hermiteInterpolationResult, decimalPlaces int, includeTable bool) string {
	if res == nil {
		return "{}"
	}
	parts := []string{
		fmt.Sprintf("coeffs = %s", formatNumericVectorString(res.Diagonal, decimalPlaces)),
		fmt.Sprintf("newton = %s", formatNewtonBasisFloat(res.Diagonal, res.Z, res.Variable, decimalPlaces)),
		fmt.Sprintf("polynomial = %s", formatPolynomialFloat(res.PolynomialCoeffs, res.Variable, decimalPlaces)),
	}
	if includeTable {
		parts = append(parts, fmt.Sprintf("table = %s", formatDividedDifferenceTable(res.Table, decimalPlaces)))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func formatInterpolationEvalResultString(res *numericInterpolationEvalResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	parts := []string{
		fmt.Sprintf("p = %s", formatEigenFloat(res.Approximation, decimalPlaces)),
		fmt.Sprintf("degree = %d", res.Degree),
	}
	if res.Step != nil {
		parts = append(parts, fmt.Sprintf("h = %s", formatEigenFloat(*res.Step, decimalPlaces)))
	}
	if res.S != nil {
		parts = append(parts, fmt.Sprintf("s = %s", formatEigenFloat(*res.S, decimalPlaces)))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func formatDividedDifferenceTable(table [][]float64, decimalPlaces int) string {
	rows := make([]string, len(table))
	for i := range table {
		rows[i] = formatNumericVectorString(table[i], decimalPlaces)
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func formatNewtonBasisFloat(diag, nodes []float64, variable string, decimalPlaces int) string {
	if len(diag) == 0 {
		return "0"
	}
	parts := make([]string, 0, len(diag))
	for k := range diag {
		coeff := diag[k]
		if math.Abs(coeff) <= 1e-14 {
			continue
		}
		sign := "+"
		if coeff < 0 {
			sign = "-"
			coeff = -coeff
		}
		term := formatEigenFloat(coeff, decimalPlaces)
		for j := 0; j < k; j++ {
			term += "*" + formatNewtonFactor(variable, nodes[j], decimalPlaces)
		}
		if len(parts) == 0 {
			if sign == "-" {
				parts = append(parts, "-"+term)
			} else {
				parts = append(parts, term)
			}
		} else {
			parts = append(parts, sign+" "+term)
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " ")
}

func formatNewtonFactor(variable string, node float64, decimalPlaces int) string {
	if math.Abs(node) <= 1e-14 {
		return variable
	}
	if node > 0 {
		return fmt.Sprintf("(%s - %s)", variable, formatEigenFloat(node, decimalPlaces))
	}
	return fmt.Sprintf("(%s + %s)", variable, formatEigenFloat(-node, decimalPlaces))
}

func formatCubicSplineResultString(res *numericCubicSplineResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{a = %s, b = %s, c = %s, d = %s, pieces = [%s]}",
		formatNumericVectorString(res.A, decimalPlaces),
		formatNumericVectorString(res.B, decimalPlaces),
		formatNumericVectorString(res.C, decimalPlaces),
		formatNumericVectorString(res.D, decimalPlaces),
		formatCubicSplinePieces(res, decimalPlaces),
	)
}

func formatCubicSplinePieces(res *numericCubicSplineResult, decimalPlaces int) string {
	parts := make([]string, len(res.A))
	for i := range res.A {
		poly := formatShiftedCubic(res.Variable, res.X[i], res.A[i], res.B[i], res.C[i], res.D[i], decimalPlaces)
		parts[i] = fmt.Sprintf("%s on [%s, %s]",
			poly,
			formatEigenFloat(res.X[i], decimalPlaces),
			formatEigenFloat(res.X[i+1], decimalPlaces),
		)
	}
	return strings.Join(parts, ", ")
}

func formatShiftedCubic(variable string, base, a, b, c, d float64, decimalPlaces int) string {
	terms := []string{formatEigenFloat(a, decimalPlaces)}
	factor := formatNewtonFactor(variable, base, decimalPlaces)
	addShiftedTerm := func(coeff float64, power int) {
		if math.Abs(coeff) <= 1e-14 {
			return
		}
		sign := "+"
		if coeff < 0 {
			sign = "-"
			coeff = -coeff
		}
		term := formatEigenFloat(coeff, decimalPlaces)
		for i := 0; i < power; i++ {
			term += "*" + factor
		}
		terms = append(terms, sign+" "+term)
	}
	addShiftedTerm(b, 1)
	addShiftedTerm(c, 2)
	addShiftedTerm(d, 3)
	return strings.Join(terms, " ")
}
