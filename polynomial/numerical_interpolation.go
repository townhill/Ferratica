package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
)

type dividedDifferenceResult struct {
	Variable   string
	Nodes      []float64
	Values     []float64
	Table      [][]float64
	Diagonal   []float64
	Polynomial []*big.Rat // exact, ascending
	Rational   bool       // the data are rational numbers, not float64 approximations
}

type hermiteInterpolationResult struct {
	Variable   string
	Z          []float64 // every node twice
	Diagonal   []float64
	Polynomial []*big.Rat // exact, ascending
	Rational   bool       // the data are rational numbers, not float64 approximations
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
	Variable   string
	Nodes      []float64
	Values     []float64
	Basis      [][]*big.Rat // exact, ascending
	Polynomial []*big.Rat   // exact, ascending
	Rational   bool         // the data are rational numbers, not float64 approximations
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
	data, err := parseExactInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := buildDividedDifferenceResult(x, y, data, variable)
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
	data, err := parseExactInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := buildLagrangeInterpolationResult(x, y, data, variable)
	if err != nil {
		return "", err
	}
	return formatLagrangeInterpolationResultString(res, decimalPlaces), nil
}

func LagrangeInterpolationEvalString(xRaw, yRaw, pointRaw string, decimalPlaces int) (string, error) {
	x, _, err := parseInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	data, err := parseExactInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	value, err := data.valueAt(pointRaw)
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
	data, err := parseExactInterpolationData(xRaw, yRaw)
	if err != nil {
		return "", err
	}
	res, err := buildDividedDifferenceResult(x, y, data, variable)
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
	if _, _, _, err := parseHermiteData(xRaw, yRaw, ypRaw); err != nil {
		return "", err
	}
	data, err := parseExactHermiteData(xRaw, yRaw, ypRaw)
	if err != nil {
		return "", err
	}
	return formatHermiteInterpolationResultString(buildHermiteInterpolationResult(data, variable), decimalPlaces), nil
}

func HermiteInterpolationEvalString(xRaw, yRaw, ypRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: hermite_interp_eval(x, y, yp, point[, var])")
	}
	if _, _, _, err := parseHermiteData(xRaw, yRaw, ypRaw); err != nil {
		return "", err
	}
	data, err := parseExactHermiteData(xRaw, yRaw, ypRaw)
	if err != nil {
		return "", err
	}
	value, err := data.valueAt(pointRaw)
	if err != nil {
		return "", err
	}
	return formatInterpolationEvalResultString(&numericInterpolationEvalResult{
		Approximation: value,
		Degree:        len(data.nodes) - 1,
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
	if _, _, err := parseInterpolationData(tRaw, xRaw); err != nil {
		return "", err
	}
	if _, _, err := parseInterpolationData(tRaw, yRaw); err != nil {
		return "", err
	}
	xData, err := parseExactInterpolationData(tRaw, xRaw)
	if err != nil {
		return "", err
	}
	yData, err := parseExactInterpolationData(tRaw, yRaw)
	if err != nil {
		return "", err
	}
	xPoly := xData.polynomial()
	yPoly := yData.polynomial()
	parts := []string{
		fmt.Sprintf("x(%s) = %s", variable, roundedPolynomialText(xPoly, variable, decimalPlaces)),
		fmt.Sprintf("y(%s) = %s", variable, roundedPolynomialText(yPoly, variable, decimalPlaces)),
	}
	if !printsExactly(xPoly, decimalPlaces) || !printsExactly(yPoly, decimalPlaces) {
		parts = append(parts,
			fmt.Sprintf("exact_x(%s) = %s", variable, formatPolynomialRat(xPoly, variable)),
			fmt.Sprintf("exact_y(%s) = %s", variable, formatPolynomialRat(yPoly, variable)),
			fmt.Sprintf("note = the coefficients of x(%[1]s) and y(%[1]s) are rounded and the curve does not go through the points; exact_x(%[1]s) and exact_y(%[1]s) do%[2]s",
				variable, inexactDataNote(xData.rational && yData.rational)),
		)
	}
	return "{" + strings.Join(parts, ", ") + "}", nil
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

// exactInterpolationData holds the points as rational numbers. A node that occurs twice in a row
// (Hermite data) comes with the derivative there, in slopes at the index of its second place.
//
// The printed polynomials, lagrange_interp_eval and the Hermite commands are calculated from it. In
// float64 the terms of an expanded polynomial can exceed its value by many orders of magnitude and
// cancel to noise: with 19 points at 73, ..., 91 they reach 1e23 where the values are about 40.
type exactInterpolationData struct {
	nodes, values, slopes []*big.Rat
	rational              bool // false when an entry, such as sqrt(2), is its float64 approximation
}

// parseExactReal reads a finite real number as parseStandaloneRealFloat does, without rounding it
// where it is a rational number; otherwise it is the float64 value, and the second result is false.
func parseExactReal(raw string) (*big.Rat, bool, error) {
	raw = strings.TrimSpace(raw)
	v, err := parseStandaloneRealFloat(raw)
	if err != nil {
		return nil, false, err
	}
	approx := new(big.Rat).SetFloat64(v)
	if _, err := strconv.ParseFloat(raw, 64); err == nil {
		// A literal below the range of float64, such as 1e-999999999, would be expensive to expand.
		if v != 0 {
			if exact, ok := new(big.Rat).SetString(raw); ok {
				return exact, true, nil
			}
		}
		mantissa, _, _ := strings.Cut(strings.ToLower(raw), "e")
		return approx, v == 0 && !strings.ContainsAny(mantissa, "123456789"), nil
	}
	if parsed, err := parseStandaloneExpr(raw); err == nil && smallPowersOnly(parsed) {
		if exact, ok := evalNumericRationalConstant(parsed); ok {
			return exact, true, nil
		}
	}
	return approx, false, nil
}

// smallPowersOnly reports whether no exponent in e exceeds 1000, so that expanding its powers
// exactly is cheap; (1 + 10^(-9))^(10^9) is left to float64.
func smallPowersOnly(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return smallPowersOnly(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			exponent, ok := evalNumericRat(n.Right)
			if !ok || exponent.Abs(exponent).Cmp(big.NewRat(1000, 1)) > 0 {
				return false
			}
		}
		return smallPowersOnly(n.Left) && smallPowersOnly(n.Right)
	}
	return true
}

func parseExactVector(raw string) ([]*big.Rat, bool, error) {
	raw = strings.TrimSpace(raw)
	parts, err := splitNumericBracketArgs(strings.TrimSuffix(strings.TrimPrefix(raw, "["), "]"))
	if err != nil {
		return nil, false, err
	}
	out, rational := make([]*big.Rat, len(parts)), true
	for i, part := range parts {
		value, exact, err := parseExactReal(part)
		if err != nil {
			return nil, false, fmt.Errorf("vector entry %d: %w", i+1, err)
		}
		out[i], rational = value, rational && exact
	}
	return out, rational, nil
}

// parseExactInterpolationData reads data that parseInterpolationData has accepted: vectors of one
// length and distinct nodes.
func parseExactInterpolationData(xRaw, yRaw string) (*exactInterpolationData, error) {
	x, xRational, err := parseExactVector(xRaw)
	if err != nil {
		return nil, err
	}
	y, yRational, err := parseExactVector(yRaw)
	if err != nil {
		return nil, err
	}
	return &exactInterpolationData{nodes: x, values: y, rational: xRational && yRational}, nil
}

// parseExactHermiteData reads data that parseHermiteData has accepted, with every node doubled.
func parseExactHermiteData(xRaw, yRaw, ypRaw string) (*exactInterpolationData, error) {
	data, err := parseExactInterpolationData(xRaw, yRaw)
	if err != nil {
		return nil, err
	}
	yp, rational, err := parseExactVector(ypRaw)
	if err != nil {
		return nil, err
	}
	doubled := &exactInterpolationData{rational: data.rational && rational}
	for i, node := range data.nodes {
		doubled.nodes = append(doubled.nodes, node, node)
		doubled.values = append(doubled.values, data.values[i], data.values[i])
		doubled.slopes = append(doubled.slopes, nil, yp[i])
	}
	return doubled, nil
}

// newtonCoefficients returns the divided differences f[x_0], f[x_0,x_1], ..., exactly.
func (d *exactInterpolationData) newtonCoefficients() []*big.Rat {
	diffs := append([]*big.Rat(nil), d.values...)
	for order := 1; order < len(diffs); order++ {
		for i := len(diffs) - 1; i >= order; i-- {
			width := new(big.Rat).Sub(d.nodes[i], d.nodes[i-order])
			if width.Sign() == 0 {
				diffs[i] = d.slopes[i]
				continue
			}
			diffs[i] = width.Quo(new(big.Rat).Sub(diffs[i], diffs[i-1]), width)
		}
	}
	return diffs
}

// polynomial returns the coefficients of the interpolating polynomial, ascending.
func (d *exactInterpolationData) polynomial() []*big.Rat {
	return newtonToMonomialRat(d.newtonCoefficients(), d.nodes)
}

// valueAt evaluates the interpolating polynomial exactly and rounds only the result.
func (d *exactInterpolationData) valueAt(pointRaw string) (float64, error) {
	at, _, err := parseExactReal(pointRaw)
	if err != nil {
		return 0, fmt.Errorf("invalid point: %w", err)
	}
	coeffs := d.newtonCoefficients()
	value := new(big.Rat)
	for k := len(coeffs) - 1; k >= 0; k-- {
		value.Add(value.Mul(value, new(big.Rat).Sub(at, d.nodes[k])), coeffs[k])
	}
	out, _ := value.Float64()
	if math.IsInf(out, 0) {
		return 0, fmt.Errorf("the value at %s is too large for float64", strings.TrimSpace(pointRaw))
	}
	return out, nil
}

// newtonToMonomialRat expands sum_k c_k*prod_{i<k} (x - x_i), by Horner's rule.
func newtonToMonomialRat(coeffs, nodes []*big.Rat) []*big.Rat {
	last := len(coeffs) - 1
	poly := []*big.Rat{new(big.Rat).Set(coeffs[last])}
	for k := last - 1; k >= 0; k-- {
		poly = multiplyByLinearFactorRat(poly, nodes[k])
		poly[0].Add(poly[0], coeffs[k])
	}
	return poly
}

// multiplyByLinearFactorRat returns p(x)*(x - node), coefficients ascending.
func multiplyByLinearFactorRat(p []*big.Rat, node *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(p)+1)
	out[len(p)] = new(big.Rat).Set(p[len(p)-1])
	for i := len(p) - 1; i >= 0; i-- {
		out[i] = new(big.Rat).Mul(p[i], node)
		out[i].Neg(out[i])
		if i > 0 {
			out[i].Add(out[i], p[i-1])
		}
	}
	return out
}

func evalPolynomialRat(coeffs []*big.Rat, at *big.Rat) *big.Rat {
	value := new(big.Rat)
	for i := len(coeffs) - 1; i >= 0; i-- {
		value.Add(value.Mul(value, at), coeffs[i])
	}
	return value
}

// roundedPolynomialText prints an exact polynomial with decimal coefficients.
func roundedPolynomialText(coeffs []*big.Rat, variable string, decimalPlaces int) string {
	rounded := make([]float64, len(coeffs))
	for i, c := range coeffs {
		rounded[i], _ = c.Float64()
		if math.IsInf(rounded[i], 0) {
			return formatPolynomialRat(coeffs, variable) // too large for a decimal in float64
		}
	}
	return formatPolynomialFloat(rounded, variable, decimalPlaces)
}

// printsExactly reports whether roundedPolynomialText still describes coeffs, by reading it back.
func printsExactly(coeffs []*big.Rat, decimalPlaces int) bool {
	printed, err := parseStandalonePoly(roundedPolynomialText(coeffs, "x", decimalPlaces), "x")
	if err != nil {
		return false
	}
	back, err := polyOverFieldDenseRatCoeffs(printed)
	if err != nil || len(back) > len(coeffs) {
		return false
	}
	for i, c := range coeffs {
		if i < len(back) && c.Cmp(back[i]) != 0 || i >= len(back) && c.Sign() != 0 {
			return false
		}
	}
	return true
}

// interpolatingPolynomialFields prints the field polynomial and, when its rounded coefficients no
// longer describe the interpolating polynomial, the exact one beside it with a note that says so.
func interpolatingPolynomialFields(coeffs []*big.Rat, rational bool, variable string, decimalPlaces int, fault string) []string {
	fields := []string{"polynomial = " + roundedPolynomialText(coeffs, variable, decimalPlaces)}
	if !printsExactly(coeffs, decimalPlaces) {
		fields = append(fields,
			"exact_polynomial = "+formatPolynomialRat(coeffs, variable),
			"note = the decimal coefficients are rounded and polynomial does not "+fault+"; exact_polynomial does"+inexactDataNote(rational),
		)
	}
	return fields
}

func inexactDataNote(rational bool) string {
	if rational {
		return ""
	}
	return " for the data rounded to float64"
}

func validateIncreasingNodes(x []float64) error {
	for i := 1; i < len(x); i++ {
		if !(x[i] > x[i-1]) {
			return fmt.Errorf("interpolation nodes must be strictly increasing")
		}
	}
	return nil
}

func buildDividedDifferenceResult(x, y []float64, data *exactInterpolationData, variable string) (*dividedDifferenceResult, error) {
	table, err := dividedDifferenceTable(x, y)
	if err != nil {
		return nil, err
	}
	diag := make([]float64, len(x))
	for i := range table {
		diag[i] = table[i][i]
	}
	return &dividedDifferenceResult{
		Variable:   normalizeStandaloneVariable(variable, "x"),
		Nodes:      append([]float64(nil), x...),
		Values:     append([]float64(nil), y...),
		Table:      table,
		Diagonal:   diag,
		Polynomial: data.polynomial(),
		Rational:   data.rational,
	}, nil
}

func buildLagrangeInterpolationResult(x, y []float64, data *exactInterpolationData, variable string) (*numericLagrangeResult, error) {
	return &numericLagrangeResult{
		Variable:   normalizeStandaloneVariable(variable, "x"),
		Nodes:      append([]float64(nil), x...),
		Values:     append([]float64(nil), y...),
		Basis:      lagrangeBasisCoefficients(data.nodes),
		Polynomial: data.polynomial(),
		Rational:   data.rational,
	}, nil
}

func buildHermiteInterpolationResult(data *exactInterpolationData, variable string) *hermiteInterpolationResult {
	coeffs := data.newtonCoefficients()
	res := &hermiteInterpolationResult{
		Variable:   normalizeStandaloneVariable(variable, "x"),
		Z:          make([]float64, len(coeffs)),
		Diagonal:   make([]float64, len(coeffs)),
		Polynomial: newtonToMonomialRat(coeffs, data.nodes),
		Rational:   data.rational,
	}
	for i := range coeffs {
		res.Z[i], _ = data.nodes[i].Float64()
		res.Diagonal[i], _ = coeffs[i].Float64()
	}
	return res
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

// lagrangeBasisCoefficients expands L_k(x) = prod_{i != k} (x - x_i)/(x_k - x_i) exactly: each
// numerator is prod_i (x - x_i) divided by its factor x - x_k, by synthetic division.
func lagrangeBasisCoefficients(nodes []*big.Rat) [][]*big.Rat {
	product := []*big.Rat{big.NewRat(1, 1)}
	for _, node := range nodes {
		product = multiplyByLinearFactorRat(product, node)
	}
	basis := make([][]*big.Rat, len(nodes))
	for k, node := range nodes {
		quotient := make([]*big.Rat, len(nodes))
		carry := new(big.Rat)
		for i := len(nodes) - 1; i >= 0; i-- {
			carry = new(big.Rat).Add(product[i+1], new(big.Rat).Mul(carry, node))
			quotient[i] = carry
		}
		scale := new(big.Rat).Inv(evalPolynomialRat(quotient, node))
		for i, c := range quotient {
			quotient[i] = new(big.Rat).Mul(c, scale)
		}
		basis[k] = quotient
	}
	return basis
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

func formatParametricCurveString(res *numericParametricCurveResult, decimalPlaces int) string {
	return fmt.Sprintf("{x(%s) = %s, y(%s) = %s}",
		res.Variable,
		formatPolynomialFloat(res.XCoeffs, res.Variable, decimalPlaces),
		res.Variable,
		formatPolynomialFloat(res.YCoeffs, res.Variable, decimalPlaces),
	)
}

func formatLagrangeInterpolationResultString(res *numericLagrangeResult, decimalPlaces int) string {
	basis := make([]string, len(res.Basis))
	for i, coeffs := range res.Basis {
		basis[i] = fmt.Sprintf("L%d = %s", i, roundedPolynomialText(coeffs, res.Variable, decimalPlaces))
	}
	parts := append([]string{fmt.Sprintf("basis = [%s]", strings.Join(basis, ", "))},
		interpolatingPolynomialFields(res.Polynomial, res.Rational, res.Variable, decimalPlaces, "go through the points")...)
	return "{" + strings.Join(parts, ", ") + "}"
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
	}
	parts = append(parts, interpolatingPolynomialFields(res.Polynomial, res.Rational, res.Variable, decimalPlaces, "go through the points")...)
	if includeTable {
		parts = append(parts, fmt.Sprintf("table = %s", formatDividedDifferenceTable(res.Table, decimalPlaces)))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func formatHermiteInterpolationResultString(res *hermiteInterpolationResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	parts := []string{
		fmt.Sprintf("coeffs = %s", formatNumericVectorString(res.Diagonal, decimalPlaces)),
		fmt.Sprintf("newton = %s", formatNewtonBasisFloat(res.Diagonal, res.Z, res.Variable, decimalPlaces)),
	}
	parts = append(parts, interpolatingPolynomialFields(res.Polynomial, res.Rational, res.Variable, decimalPlaces, "match the values and derivatives")...)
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
