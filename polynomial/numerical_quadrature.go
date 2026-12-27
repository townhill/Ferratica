package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/big"
	"strings"
)

type richardsonDiffResult struct {
	Table         [][]float64
	Approximation float64
}

type rombergIntegrationResult struct {
	Table         [][]float64
	Approximation float64
}

type improperQuadratureResult struct {
	Dominant      float64
	Correction    float64
	Approximation float64
}

func EndpointDiff3String(expr, x0Raw, hRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: endpoint_diff3(f, x0, h[, var])")
	if err != nil {
		return "", err
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	h, err := parseStandaloneRealFloat(hRaw)
	if err != nil {
		return "", fmt.Errorf("invalid h: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	val, err := endpointDiff3(f, x0, h)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func MidpointDiff3String(expr, x0Raw, hRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: midpoint_diff3(f, x0, h[, var])")
	if err != nil {
		return "", err
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	h, err := parseStandaloneRealFloat(hRaw)
	if err != nil {
		return "", fmt.Errorf("invalid h: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	val, err := midpointDiff3(f, x0, h)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func MidpointDiff5String(expr, x0Raw, hRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: midpoint_diff5(f, x0, h[, var])")
	if err != nil {
		return "", err
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	h, err := parseStandaloneRealFloat(hRaw)
	if err != nil {
		return "", fmt.Errorf("invalid h: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	val, err := midpointDiff5(f, x0, h)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func EndpointDiff5String(expr, x0Raw, hRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: endpoint_diff5(f, x0, h[, var])")
	if err != nil {
		return "", err
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	h, err := parseStandaloneRealFloat(hRaw)
	if err != nil {
		return "", fmt.Errorf("invalid h: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	val, err := endpointDiff5(f, x0, h)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func SecondDerivativeMidpointString(expr, x0Raw, hRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: second_derivative_midpoint(f, x0, h[, var])")
	if err != nil {
		return "", err
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	h, err := parseStandaloneRealFloat(hRaw)
	if err != nil {
		return "", fmt.Errorf("invalid h: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	val, err := secondDerivativeMidpoint(f, x0, h)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func RichardsonDiffString(expr, x0Raw, hRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	levels := 2
	switch len(optArgs) {
	case 0:
	case 1:
		if isSimpleStandaloneIdentifier(optArgs[0]) {
			variable = normalizeStandaloneVariable(optArgs[0], "x")
		} else {
			var parsed int
			var err error
			parsed, err = parseStandalonePositiveInt(optArgs[0])
			if err != nil {
				return "", fmt.Errorf("invalid levels: %w", err)
			}
			levels = parsed
		}
	case 2:
		var err error
		levels, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid levels: %w", err)
		}
		variable = normalizeStandaloneVariable(optArgs[1], "x")
	default:
		return "", fmt.Errorf("usage: richardson_diff(f, x0, h[, levels[, var]])")
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid x0: %w", err)
	}
	h, err := parseStandaloneRealFloat(hRaw)
	if err != nil {
		return "", fmt.Errorf("invalid h: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := richardsonDiff(f, x0, h, levels)
	if err != nil {
		return "", err
	}
	return formatRichardsonDiffResultString(res, decimalPlaces), nil
}

func TrapezoidRuleString(expr, aRaw, bRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: trapezoid_rule(f, a, b[, var])")
	if err != nil {
		return "", err
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := trapezoidRule(f, a, b)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func SimpsonRuleString(expr, aRaw, bRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: simpson_rule(f, a, b[, var])")
	if err != nil {
		return "", err
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := simpsonRule(f, a, b)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func NewtonCotesClosedString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: newton_cotes_closed(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := newtonCotesClosed(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func NewtonCotesOpenString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: newton_cotes_open(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := newtonCotesOpen(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func CompositeTrapezoidString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: composite_trapezoid(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := compositeTrapezoid(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func CompositeMidpointString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: composite_midpoint(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	if n%2 != 0 {
		return "", fmt.Errorf("composite midpoint requires an even n")
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := compositeMidpoint(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func CompositeSimpsonString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: composite_simpson(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := compositeSimpson(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func RombergString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: romberg(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	res, err := rombergIntegration(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatRombergResultString(res, decimalPlaces), nil
}

func AdaptiveQuadratureString(expr, aRaw, bRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxLevels, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := adaptiveQuadrature(f, a, b, tol, maxLevels)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func GaussianQuadratureString(expr, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: gaussian_quadrature(f, a, b, n[, var])")
	if err != nil {
		return "", err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	a, b, f, err := parseQuadrature1D(expr, variable, aRaw, bRaw)
	if err != nil {
		return "", err
	}
	val, err := gaussianQuadrature(f, a, b, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func GaussianDoubleIntegralString(fRaw, aRaw, bRaw, cRaw, dRaw, mRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	xVar, yVar, err := parseTwoVariableOptional(optArgs, "x", "y", "usage: gaussian_double_integral(f, a, b, c(x), d(x), m, n[, xvar[, yvar]])")
	if err != nil {
		return "", err
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	m, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	f, err := compileNumericFunction2D(fRaw, xVar, yVar)
	if err != nil {
		return "", fmt.Errorf("invalid integrand: %w", err)
	}
	c, err := compileNumericFunction1D(cRaw, xVar)
	if err != nil {
		return "", fmt.Errorf("invalid lower limit c(%s): %w", xVar, err)
	}
	d, err := compileNumericFunction1D(dRaw, xVar)
	if err != nil {
		return "", fmt.Errorf("invalid upper limit d(%s): %w", xVar, err)
	}
	val, err := gaussianDoubleIntegral(f, c, d, a, b, m, n)
	if err != nil {
		return "", err
	}
	return formatEigenFloat(val, decimalPlaces), nil
}

func ImproperEndpointString(gExpr, aRaw, bRaw, pRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, side, err := parseImproperQuadratureOptions(optArgs...)
	if err != nil {
		return "", err
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	p, err := parseStandalonePositiveFloat(pRaw)
	if err != nil {
		return "", fmt.Errorf("invalid p: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	res, err := improperEndpointQuadrature(gExpr, variable, a, b, p, n, side)
	if err != nil {
		return "", err
	}
	return formatImproperQuadratureResultString(res, decimalPlaces), nil
}

func ImproperInfiniteString(expr, aRaw, pRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable, err := parseSingleVariableOptional(optArgs, "x", "usage: improper_infinite(f, a, p, n[, var])")
	if err != nil {
		return "", err
	}
	a, err := parseStandalonePositiveFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	p, err := parseStandalonePositiveFloat(pRaw)
	if err != nil {
		return "", fmt.Errorf("invalid p: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	res, err := improperInfiniteQuadrature(expr, variable, a, p, n)
	if err != nil {
		return "", err
	}
	return formatImproperQuadratureResultString(res, decimalPlaces), nil
}

func parseQuadrature1D(expr, variable, aRaw, bRaw string) (float64, float64, func(float64) (float64, error), error) {
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return 0, 0, nil, fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return 0, 0, nil, fmt.Errorf("invalid b: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return 0, 0, nil, err
	}
	return a, b, f, nil
}

func parseImproperQuadratureOptions(optArgs ...string) (string, string, error) {
	variable := "x"
	side := "left"
	switch len(optArgs) {
	case 0:
		return variable, side, nil
	case 1:
		arg := strings.TrimSpace(optArgs[0])
		switch strings.ToLower(arg) {
		case "left", "right":
			return variable, strings.ToLower(arg), nil
		default:
			return normalizeStandaloneVariable(arg, "x"), side, nil
		}
	case 2:
		variable = normalizeStandaloneVariable(optArgs[0], "x")
		side = strings.ToLower(strings.TrimSpace(optArgs[1]))
		if side != "left" && side != "right" {
			return "", "", fmt.Errorf("improper_endpoint side must be left or right")
		}
		return variable, side, nil
	default:
		return "", "", fmt.Errorf("usage: improper_endpoint(g, a, b, p, n[, var[, side]])")
	}
}

func parseSingleVariableOptional(optArgs []string, fallbackVar, usage string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("%s", usage)
	}
	if len(optArgs) == 0 {
		return normalizeStandaloneVariable(fallbackVar, "x"), nil
	}
	return normalizeStandaloneVariable(optArgs[0], fallbackVar), nil
}

func parseTwoVariableOptional(optArgs []string, fallbackX, fallbackY, usage string) (string, string, error) {
	switch len(optArgs) {
	case 0:
		return normalizeStandaloneVariable(fallbackX, "x"), normalizeStandaloneVariable(fallbackY, "y"), nil
	case 1:
		return normalizeStandaloneVariable(optArgs[0], fallbackX), normalizeStandaloneVariable(fallbackY, "y"), nil
	case 2:
		return normalizeStandaloneVariable(optArgs[0], fallbackX), normalizeStandaloneVariable(optArgs[1], fallbackY), nil
	default:
		return "", "", fmt.Errorf("%s", usage)
	}
}

func endpointDiff3(f func(float64) (float64, error), x0, h float64) (float64, error) {
	if almostZero(h) {
		return 0, fmt.Errorf("h must be nonzero")
	}
	f0, err := f(x0)
	if err != nil {
		return 0, err
	}
	f1, err := f(x0 + h)
	if err != nil {
		return 0, err
	}
	f2, err := f(x0 + 2*h)
	if err != nil {
		return 0, err
	}
	return (-3*f0 + 4*f1 - f2) / (2 * h), nil
}

func midpointDiff3(f func(float64) (float64, error), x0, h float64) (float64, error) {
	if almostZero(h) {
		return 0, fmt.Errorf("h must be nonzero")
	}
	left, err := f(x0 - h)
	if err != nil {
		return 0, err
	}
	right, err := f(x0 + h)
	if err != nil {
		return 0, err
	}
	return (right - left) / (2 * h), nil
}

func midpointDiff5(f func(float64) (float64, error), x0, h float64) (float64, error) {
	if almostZero(h) {
		return 0, fmt.Errorf("h must be nonzero")
	}
	fm2, err := f(x0 - 2*h)
	if err != nil {
		return 0, err
	}
	fm1, err := f(x0 - h)
	if err != nil {
		return 0, err
	}
	fp1, err := f(x0 + h)
	if err != nil {
		return 0, err
	}
	fp2, err := f(x0 + 2*h)
	if err != nil {
		return 0, err
	}
	return (fm2 - 8*fm1 + 8*fp1 - fp2) / (12 * h), nil
}

func endpointDiff5(f func(float64) (float64, error), x0, h float64) (float64, error) {
	if almostZero(h) {
		return 0, fmt.Errorf("h must be nonzero")
	}
	f0, err := f(x0)
	if err != nil {
		return 0, err
	}
	f1, err := f(x0 + h)
	if err != nil {
		return 0, err
	}
	f2, err := f(x0 + 2*h)
	if err != nil {
		return 0, err
	}
	f3, err := f(x0 + 3*h)
	if err != nil {
		return 0, err
	}
	f4, err := f(x0 + 4*h)
	if err != nil {
		return 0, err
	}
	return (-25*f0 + 48*f1 - 36*f2 + 16*f3 - 3*f4) / (12 * h), nil
}

func secondDerivativeMidpoint(f func(float64) (float64, error), x0, h float64) (float64, error) {
	if almostZero(h) {
		return 0, fmt.Errorf("h must be nonzero")
	}
	fm1, err := f(x0 - h)
	if err != nil {
		return 0, err
	}
	f0, err := f(x0)
	if err != nil {
		return 0, err
	}
	fp1, err := f(x0 + h)
	if err != nil {
		return 0, err
	}
	return (fm1 - 2*f0 + fp1) / (h * h), nil
}

func richardsonDiff(f func(float64) (float64, error), x0, h float64, levels int) (*richardsonDiffResult, error) {
	if levels <= 0 {
		return nil, fmt.Errorf("levels must be positive")
	}
	table := make([][]float64, levels)
	currentH := h
	for i := 0; i < levels; i++ {
		table[i] = make([]float64, i+1)
		base, err := midpointDiff3(f, x0, currentH)
		if err != nil {
			return nil, err
		}
		table[i][0] = base
		for j := 1; j <= i; j++ {
			factor := math.Pow(4, float64(j)) - 1
			table[i][j] = table[i][j-1] + (table[i][j-1]-table[i-1][j-1])/factor
		}
		currentH /= 2
	}
	return &richardsonDiffResult{
		Table:         table,
		Approximation: table[levels-1][levels-1],
	}, nil
}

func trapezoidRule(f func(float64) (float64, error), a, b float64) (float64, error) {
	fa, err := f(a)
	if err != nil {
		return 0, err
	}
	fb, err := f(b)
	if err != nil {
		return 0, err
	}
	return (b - a) * (fa + fb) / 2, nil
}

func simpsonRule(f func(float64) (float64, error), a, b float64) (float64, error) {
	fa, err := f(a)
	if err != nil {
		return 0, err
	}
	fb, err := f(b)
	if err != nil {
		return 0, err
	}
	mid := (a + b) / 2
	fm, err := f(mid)
	if err != nil {
		return 0, err
	}
	return (b - a) * (fa + 4*fm + fb) / 6, nil
}

func newtonCotesClosed(f func(float64) (float64, error), a, b float64, n int) (float64, error) {
	nodes := make([]float64, n+1)
	for i := range nodes {
		nodes[i] = float64(i) / float64(n)
	}
	weights, err := lagrangeQuadratureWeights(nodes)
	if err != nil {
		return 0, err
	}
	sum := 0.0
	for i, node := range nodes {
		x := a + (b-a)*node
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		sum += weights[i] * fx
	}
	return (b - a) * sum, nil
}

func newtonCotesOpen(f func(float64) (float64, error), a, b float64, n int) (float64, error) {
	nodes := make([]float64, n+1)
	den := float64(n + 2)
	for i := range nodes {
		nodes[i] = float64(i+1) / den
	}
	weights, err := lagrangeQuadratureWeights(nodes)
	if err != nil {
		return 0, err
	}
	sum := 0.0
	for i, node := range nodes {
		x := a + (b-a)*node
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		sum += weights[i] * fx
	}
	return (b - a) * sum, nil
}

func lagrangeQuadratureWeights(nodes []float64) ([]float64, error) {
	weights := make([]float64, len(nodes))
	for i := range nodes {
		poly := []float64{1}
		den := 1.0
		xi := nodes[i]
		for j := range nodes {
			if i == j {
				continue
			}
			poly = polyMulFloat(poly, []float64{-nodes[j], 1})
			den *= xi - nodes[j]
		}
		if almostZero(den) {
			return nil, fmt.Errorf("duplicate quadrature nodes")
		}
		integral := 0.0
		for k, coeff := range poly {
			integral += coeff / float64(k+1)
		}
		weights[i] = integral / den
	}
	return weights, nil
}

func polyMulFloat(a, b []float64) []float64 {
	out := make([]float64, len(a)+len(b)-1)
	for i := range a {
		for j := range b {
			out[i+j] += a[i] * b[j]
		}
	}
	return out
}

func compositeTrapezoid(f func(float64) (float64, error), a, b float64, n int) (float64, error) {
	h := (b - a) / float64(n)
	fa, err := f(a)
	if err != nil {
		return 0, err
	}
	fb, err := f(b)
	if err != nil {
		return 0, err
	}
	sum := 0.0
	for j := 1; j < n; j++ {
		x := a + float64(j)*h
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		sum += fx
	}
	return h * (fa + 2*sum + fb) / 2, nil
}

func compositeMidpoint(f func(float64) (float64, error), a, b float64, n int) (float64, error) {
	h := (b - a) / float64(n)
	sum := 0.0
	for i := 0; i < n; i++ {
		x := a + (float64(i)+0.5)*h
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		sum += fx
	}
	return h * sum, nil
}

func compositeSimpson(f func(float64) (float64, error), a, b float64, n int) (float64, error) {
	if n <= 0 || n%2 != 0 {
		return 0, fmt.Errorf("composite Simpson requires a positive even n")
	}
	h := (b - a) / float64(n)
	xi0Start, err := f(a)
	if err != nil {
		return 0, err
	}
	xi0End, err := f(b)
	if err != nil {
		return 0, err
	}
	xi1 := 0.0
	xi2 := 0.0
	for i := 1; i < n; i++ {
		x := a + float64(i)*h
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		if i%2 == 0 {
			xi2 += fx
		} else {
			xi1 += fx
		}
	}
	return h * (xi0Start + xi0End + 2*xi2 + 4*xi1) / 3, nil
}

func rombergIntegration(f func(float64) (float64, error), a, b float64, n int) (*rombergIntegrationResult, error) {
	table := make([][]float64, n)
	table[0] = make([]float64, 1)
	h := b - a
	fa, err := f(a)
	if err != nil {
		return nil, err
	}
	fb, err := f(b)
	if err != nil {
		return nil, err
	}
	table[0][0] = h * (fa + fb) / 2
	for i := 2; i <= n; i++ {
		row := make([]float64, i)
		sum := 0.0
		for k := 1; k <= 1<<(i-2); k++ {
			x := a + (float64(k)-0.5)*h
			fx, err := f(x)
			if err != nil {
				return nil, err
			}
			sum += fx
		}
		row[0] = 0.5 * (table[i-2][0] + h*sum)
		for j := 2; j <= i; j++ {
			row[j-1] = row[j-2] + (row[j-2]-table[i-2][j-2])/(math.Pow(4, float64(j-1))-1)
		}
		table[i-1] = row
		h /= 2
	}
	return &rombergIntegrationResult{
		Table:         table,
		Approximation: table[n-1][n-1],
	}, nil
}

type adaptiveFrame struct {
	a     float64
	h     float64
	fa    float64
	fc    float64
	fb    float64
	s     float64
	tol   float64
	level int
}

func adaptiveQuadrature(f func(float64) (float64, error), a, b, tol float64, maxLevels int) (float64, error) {
	if maxLevels <= 0 {
		return 0, fmt.Errorf("max levels must be positive")
	}
	fa, err := f(a)
	if err != nil {
		return 0, err
	}
	fb, err := f(b)
	if err != nil {
		return 0, err
	}
	h := (b - a) / 2
	fc, err := f(a + h)
	if err != nil {
		return 0, err
	}
	initial := adaptiveFrame{
		a:     a,
		h:     h,
		fa:    fa,
		fc:    fc,
		fb:    fb,
		s:     h * (fa + 4*fc + fb) / 3,
		tol:   10 * tol,
		level: 1,
	}
	app := 0.0
	stack := []adaptiveFrame{initial}
	for len(stack) > 0 {
		frame := stack[len(stack)-1]
		stack = stack[:len(stack)-1]

		fd, err := f(frame.a + frame.h/2)
		if err != nil {
			return 0, err
		}
		fe, err := f(frame.a + 3*frame.h/2)
		if err != nil {
			return 0, err
		}
		s1 := frame.h * (frame.fa + 4*fd + frame.fc) / 6
		s2 := frame.h * (frame.fc + 4*fe + frame.fb) / 6

		if math.Abs(s1+s2-frame.s) < frame.tol {
			app += s1 + s2
			continue
		}
		if frame.level >= maxLevels {
			return 0, fmt.Errorf("level exceeded")
		}
		right := adaptiveFrame{
			a:     frame.a + frame.h,
			h:     frame.h / 2,
			fa:    frame.fc,
			fc:    fe,
			fb:    frame.fb,
			s:     s2,
			tol:   frame.tol / 2,
			level: frame.level + 1,
		}
		left := adaptiveFrame{
			a:     frame.a,
			h:     frame.h / 2,
			fa:    frame.fa,
			fc:    fd,
			fb:    frame.fc,
			s:     s1,
			tol:   frame.tol / 2,
			level: frame.level + 1,
		}
		stack = append(stack, right, left)
	}
	return app, nil
}

func gaussianQuadrature(f func(float64) (float64, error), a, b float64, n int) (float64, error) {
	roots, weights, err := gaussianTable(n)
	if err != nil {
		return 0, err
	}
	h1 := (b - a) / 2
	h2 := (b + a) / 2
	sum := 0.0
	for i := range roots {
		x := h1*roots[i] + h2
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		sum += weights[i] * fx
	}
	return h1 * sum, nil
}

func gaussianDoubleIntegral(
	f func(float64, float64) (float64, error),
	c func(float64) (float64, error),
	d func(float64) (float64, error),
	a, b float64,
	m, n int,
) (float64, error) {
	outerRoots, outerWeights, err := gaussianTable(m)
	if err != nil {
		return 0, err
	}
	innerRoots, innerWeights, err := gaussianTable(n)
	if err != nil {
		return 0, err
	}
	h1 := (b - a) / 2
	h2 := (b + a) / 2
	J := 0.0
	for i := range outerRoots {
		x := h1*outerRoots[i] + h2
		d1, err := d(x)
		if err != nil {
			return 0, err
		}
		c1, err := c(x)
		if err != nil {
			return 0, err
		}
		k1 := (d1 - c1) / 2
		k2 := (d1 + c1) / 2
		jx := 0.0
		for j := range innerRoots {
			y := k1*innerRoots[j] + k2
			q, err := f(x, y)
			if err != nil {
				return 0, err
			}
			jx += innerWeights[j] * q
		}
		J += outerWeights[i] * k1 * jx
	}
	return h1 * J, nil
}

// gaussianTable has the nodes and weights of the Gauss-Legendre rule with n points on [-1, 1], to the last digit
// of a float64. They are numbers in square roots: the nodes are the zeros of the Legendre polynomial P_n, and the
// weight of the node x is 2/((1 - x^2)*P_n'(x)^2).
//
//	n = 2: ±1/sqrt(3), 1
//	n = 3: 0, 8/9; ±sqrt(3/5), 5/9
//	n = 4: ±sqrt(3/7 ∓ 2/7*sqrt(6/5)), (18 ± sqrt(30))/36
//	n = 5: 0, 128/225; ±1/3*sqrt(5 ∓ 2*sqrt(10/7)), (322 ± 13*sqrt(70))/900
func gaussianTable(n int) ([]float64, []float64, error) {
	switch n {
	case 2:
		const x = 0.57735026918962576451
		return []float64{x, -x}, []float64{1, 1}, nil
	case 3:
		const x = 0.77459666924148337704
		return []float64{x, 0, -x}, []float64{5.0 / 9, 8.0 / 9, 5.0 / 9}, nil
	case 4:
		const (
			outer, outerWeight = 0.86113631159405257522, 0.34785484513745385737
			inner, innerWeight = 0.33998104358485626480, 0.65214515486254614263
		)
		return []float64{outer, inner, -inner, -outer}, []float64{outerWeight, innerWeight, innerWeight, outerWeight}, nil
	case 5:
		const (
			outer, outerWeight = 0.90617984593866399280, 0.23692688505618908751
			inner, innerWeight = 0.53846931010568309104, 0.47862867049936646804
		)
		return []float64{outer, inner, 0, -inner, -outer}, []float64{outerWeight, innerWeight, 128.0 / 225, innerWeight, outerWeight}, nil
	default:
		return nil, nil, fmt.Errorf("Gaussian quadrature currently supports n = 2, 3, 4, or 5")
	}
}

func improperEndpointQuadrature(gExpr, variable string, a, b, p float64, n int, side string) (*improperQuadratureResult, error) {
	if !(a < b) {
		return nil, fmt.Errorf("improper endpoint quadrature requires a < b")
	}
	if !(p > 0 && p < 1) {
		return nil, fmt.Errorf("improper endpoint quadrature requires 0 < p < 1")
	}
	if n <= 0 || n%2 != 0 {
		return nil, fmt.Errorf("improper endpoint quadrature requires a positive even n")
	}
	if side != "left" && side != "right" {
		return nil, fmt.Errorf("improper endpoint quadrature side must be left or right")
	}
	g, err := compileNumericFunction1D(gExpr, variable)
	if err != nil {
		return nil, err
	}
	derivs, err := endpointDerivativeValues(gExpr, variable, map[bool]float64{true: a, false: b}[side == "left"])
	if err != nil {
		return nil, err
	}
	length := b - a
	dominant := 0.0
	for k, deriv := range derivs {
		term := deriv / float64(factorialInt(k)) / (float64(k) + 1 - p) * math.Pow(length, float64(k)+1-p)
		if side == "right" && k%2 == 1 {
			term = -term
		}
		dominant += term
	}
	correctionFunc := func(x float64) (float64, error) {
		switch side {
		case "left":
			if math.Abs(x-a) < 1e-14 {
				return 0, nil
			}
			gx, err := g(x)
			if err != nil {
				return 0, err
			}
			return (gx - evalTaylorAboutEndpoint(derivs, a, x)) / math.Pow(x-a, p), nil
		default:
			if math.Abs(x-b) < 1e-14 {
				return 0, nil
			}
			gx, err := g(x)
			if err != nil {
				return 0, err
			}
			return (gx - evalTaylorAboutEndpoint(derivs, b, x)) / math.Pow(b-x, p), nil
		}
	}
	correction, err := compositeSimpson(correctionFunc, a, b, n)
	if err != nil {
		return nil, err
	}
	return &improperQuadratureResult{
		Dominant:      dominant,
		Correction:    correction,
		Approximation: dominant + correction,
	}, nil
}

func improperInfiniteQuadrature(expr, variable string, a, p float64, n int) (*improperQuadratureResult, error) {
	if !(a > 0) {
		return nil, fmt.Errorf("improper infinite quadrature requires a > 0")
	}
	if !(p > 0 && p < 1) {
		return nil, fmt.Errorf("improper infinite quadrature requires 0 < p < 1")
	}
	if n <= 0 || n%2 != 0 {
		return nil, fmt.Errorf("improper infinite quadrature requires a positive even n")
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	variable = normalizeStandaloneVariable(variable, "x")
	parsed = normalizeStandaloneExpr(parsed, variable)
	auxVar := chooseFreshAuxVar(parsed, "t")
	invSub := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVariable(auxVar))
	substituted := substituteSymbolAST(cloneExprAST(parsed), variable, invSub)
	pExpr, err := parseStandaloneExpr(formatEigenFloat(p, 12))
	if err != nil {
		return nil, err
	}
	exponent := ast.NewSub(cloneExprAST(pExpr), ast.NewNumberLiteral(big.NewRat(2, 1)))
	var transformed ast.Expr = ast.NewMul(ast.NewPower(ast.NewVariable(auxVar), exponent), substituted)
	transformed = simplifyImproperInfiniteTransformAST(rewriteNeutralElements(transformed))
	transformed = rewriteNeutralElements(transformed)
	transformedStr := formatExpr(transformed)
	return improperEndpointQuadrature(transformedStr, auxVar, 0, 1/a, p, n, "left")
}

func simplifyImproperInfiniteTransformAST(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return cloneExprAST(expr)
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		inner := simplifyImproperInfiniteTransformAST(e.Expr)
		if e.Op == ast.UnaryPlus {
			return inner
		}
		if lit, ok := inner.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil {
			if e.Op == ast.UnaryMinus {
				return ast.NewNumberLiteral(new(big.Rat).Neg(lit.Value))
			}
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = simplifyImproperInfiniteTransformAST(arg)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := simplifyImproperInfiniteTransformAST(e.Left)
		right := simplifyImproperInfiniteTransformAST(e.Right)
		switch e.Op {
		case ast.BinaryAdd:
			if lRat, ok := extractSimpleRationalLiteral(left); ok {
				if rRat, ok := extractSimpleRationalLiteral(right); ok {
					return ast.NewNumberLiteral(new(big.Rat).Add(lRat, rRat))
				}
			}
			return rewriteNeutralElements(ast.NewAdd(left, right))
		case ast.BinarySub:
			if lRat, ok := extractSimpleRationalLiteral(left); ok {
				if rRat, ok := extractSimpleRationalLiteral(right); ok {
					return ast.NewNumberLiteral(new(big.Rat).Sub(lRat, rRat))
				}
			}
			return rewriteNeutralElements(ast.NewSub(left, right))
		case ast.BinaryDiv:
			if lRat, ok := extractSimpleRationalLiteral(left); ok {
				if rRat, ok := extractSimpleRationalLiteral(right); ok && rRat.Sign() != 0 {
					return ast.NewNumberLiteral(new(big.Rat).Quo(lRat, rRat))
				}
			}
			if isNumberLiteralOneForImproper(left) {
				if inner, ok := extractReciprocalDenominator(right); ok {
					return simplifyImproperInfiniteTransformAST(inner)
				}
			}
			return rewriteNeutralElements(ast.NewDiv(left, right))
		case ast.BinaryPow:
			if rat, ok := extractSimpleRationalLiteral(right); ok {
				if rat.Sign() == 0 {
					return ast.NewNumberLiteral(big.NewRat(1, 1))
				}
				if rat.Cmp(big.NewRat(1, 1)) == 0 {
					return left
				}
				if inner, ok := extractReciprocalDenominator(left); ok {
					return simplifyImproperInfiniteTransformAST(ast.NewPower(inner, ast.NewNumberLiteral(new(big.Rat).Neg(rat))))
				}
			}
			return ast.NewPower(left, right)
		case ast.BinaryMul:
			if lRat, ok := extractSimpleRationalLiteral(left); ok {
				if rRat, ok := extractSimpleRationalLiteral(right); ok {
					return ast.NewNumberLiteral(new(big.Rat).Mul(lRat, rRat))
				}
			}
			return simplifyImproperInfiniteMul(left, right)
		default:
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		}
	default:
		return cloneExprAST(expr)
	}
}

func simplifyImproperInfiniteMul(left, right ast.Expr) ast.Expr {
	factors := make([]ast.Expr, 0, 4)
	flattenMulFactorsImproper(left, &factors)
	flattenMulFactorsImproper(right, &factors)

	constant := big.NewRat(1, 1)
	order := make([]string, 0, len(factors))
	bases := make(map[string]ast.Expr)
	exponents := make(map[string]*big.Rat)

	for _, factor := range factors {
		if factor == nil {
			continue
		}
		if rat, ok := extractSimpleRationalLiteral(factor); ok {
			constant.Mul(constant, rat)
			continue
		}
		base, exp := splitImproperPowerFactor(factor)
		key := ast.Format(rewriteNeutralElements(cloneExprAST(base)))
		if _, ok := exponents[key]; !ok {
			exponents[key] = big.NewRat(0, 1)
			bases[key] = base
			order = append(order, key)
		}
		exponents[key].Add(exponents[key], exp)
	}

	if constant.Sign() == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}

	out := make([]ast.Expr, 0, len(order)+1)
	if constant.Cmp(big.NewRat(1, 1)) != 0 || len(order) == 0 {
		out = append(out, ast.NewNumberLiteral(constant))
	}
	for _, key := range order {
		exp := exponents[key]
		if exp == nil || exp.Sign() == 0 {
			continue
		}
		base := bases[key]
		if exp.Cmp(big.NewRat(1, 1)) == 0 {
			out = append(out, base)
		} else {
			out = append(out, ast.NewPower(base, ast.NewNumberLiteral(exp)))
		}
	}
	if len(out) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	result := out[0]
	for i := 1; i < len(out); i++ {
		result = ast.NewMul(result, out[i])
	}
	return rewriteNeutralElements(result)
}

func flattenMulFactorsImproper(expr ast.Expr, out *[]ast.Expr) {
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		flattenMulFactorsImproper(bin.Left, out)
		flattenMulFactorsImproper(bin.Right, out)
		return
	}
	*out = append(*out, expr)
}

func splitImproperPowerFactor(expr ast.Expr) (ast.Expr, *big.Rat) {
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if rat, ok := extractSimpleRationalLiteral(pow.Right); ok {
			return pow.Left, new(big.Rat).Set(rat)
		}
	}
	return expr, big.NewRat(1, 1)
}

func extractReciprocalDenominator(expr ast.Expr) (ast.Expr, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return nil, false
	}
	if !isNumberLiteralOneForImproper(div.Left) || div.Right == nil {
		return nil, false
	}
	return div.Right, true
}

func isNumberLiteralOneForImproper(expr ast.Expr) bool {
	lit, ok := expr.(*ast.NumberLiteral)
	return ok && lit != nil && lit.Value != nil && lit.Value.Cmp(big.NewRat(1, 1)) == 0
}

func endpointDerivativeValues(gExpr, variable string, point float64) ([]float64, error) {
	parsed, err := parseStandaloneExpr(gExpr)
	if err != nil {
		return nil, err
	}
	variable = normalizeStandaloneVariable(variable, "x")
	parsed = normalizeStandaloneExpr(parsed, variable)

	jet, err := evalTaylorJet(parsed, variable, point, 4)
	if err != nil {
		return nil, err
	}
	values := make([]float64, 5)
	fact := 1.0
	for k := 0; k < len(values); k++ {
		if k > 0 {
			fact *= float64(k)
		}
		values[k] = jet[k] * fact
	}
	return values, nil
}

func evalTaylorAboutEndpoint(derivs []float64, center, x float64) float64 {
	delta := x - center
	sum := 0.0
	for k, deriv := range derivs {
		sum += deriv / float64(factorialInt(k)) * math.Pow(delta, float64(k))
	}
	return sum
}

type taylorJet [5]float64

func evalTaylorJet(expr ast.Expr, variable string, point float64, order int) (taylorJet, error) {
	if order != 4 {
		return taylorJet{}, fmt.Errorf("taylor jet currently supports order 4 only")
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		var out taylorJet
		if n != nil && n.Value != nil {
			out[0], _ = n.Value.Float64()
		}
		return out, nil
	case *ast.Symbol:
		var out taylorJet
		if n == nil {
			return out, fmt.Errorf("invalid symbol")
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		switch name {
		case strings.ToLower(variable):
			out[0] = point
			out[1] = 1
			return out, nil
		case "pi":
			out[0] = math.Pi
			return out, nil
		case "e":
			out[0] = math.E
			return out, nil
		default:
			return out, fmt.Errorf("non-numeric symbol %q", n.Name)
		}
	case *ast.UnaryExpr:
		inner, err := evalTaylorJet(n.Expr, variable, point, order)
		if err != nil {
			return taylorJet{}, err
		}
		if n.Op == ast.UnaryMinus {
			return jetScale(inner, -1), nil
		}
		return inner, nil
	case *ast.BinaryExpr:
		left, err := evalTaylorJet(n.Left, variable, point, order)
		if err != nil {
			return taylorJet{}, err
		}
		right, err := evalTaylorJet(n.Right, variable, point, order)
		if err != nil {
			return taylorJet{}, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return jetAdd(left, right), nil
		case ast.BinarySub:
			return jetSub(left, right), nil
		case ast.BinaryMul:
			return jetMul(left, right), nil
		case ast.BinaryDiv:
			return jetDiv(left, right)
		case ast.BinaryPow:
			if expRat, ok := extractSimpleRationalLiteral(n.Right); ok {
				exp, _ := expRat.Float64()
				return jetPowConst(left, exp)
			}
			if !jetIsConstant(right) {
				logLeft, err := jetLog(left)
				if err != nil {
					return taylorJet{}, err
				}
				return jetExp(jetMul(right, logLeft))
			}
			return jetPowConst(left, right[0])
		default:
			return taylorJet{}, fmt.Errorf("unsupported binary operator")
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return taylorJet{}, fmt.Errorf("invalid function call")
		}
		arg, err := evalTaylorJet(n.Args[0], variable, point, order)
		if err != nil {
			return taylorJet{}, err
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "sin":
			s, _ := jetSinCos(arg)
			return s, nil
		case "cos":
			_, c := jetSinCos(arg)
			return c, nil
		case "tan":
			s, c := jetSinCos(arg)
			return jetDiv(s, c)
		case "exp":
			return jetExp(arg)
		case "log", "ln":
			return jetLog(arg)
		case "sqrt":
			return jetPowConst(arg, 0.5)
		case "sinh":
			s, _ := jetSinhCosh(arg)
			return s, nil
		case "cosh":
			_, c := jetSinhCosh(arg)
			return c, nil
		case "tanh":
			s, c := jetSinhCosh(arg)
			return jetDiv(s, c)
		case "atan", "arctan":
			return jetAtan(arg)
		case "asin", "arcsin":
			return jetAsin(arg)
		case "acos", "arccos":
			return jetAcos(arg)
		default:
			return taylorJet{}, fmt.Errorf("unsupported function %s", n.Callee.Name)
		}
	default:
		return taylorJet{}, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func jetIsConstant(j taylorJet) bool {
	for i := 1; i < len(j); i++ {
		if math.Abs(j[i]) > 1e-14 {
			return false
		}
	}
	return true
}

func jetAdd(a, b taylorJet) taylorJet {
	var out taylorJet
	for i := range out {
		out[i] = a[i] + b[i]
	}
	return out
}

func jetSub(a, b taylorJet) taylorJet {
	var out taylorJet
	for i := range out {
		out[i] = a[i] - b[i]
	}
	return out
}

func jetScale(a taylorJet, c float64) taylorJet {
	var out taylorJet
	for i := range out {
		out[i] = c * a[i]
	}
	return out
}

func jetMul(a, b taylorJet) taylorJet {
	var out taylorJet
	for n := 0; n < len(out); n++ {
		sum := 0.0
		for k := 0; k <= n; k++ {
			sum += a[k] * b[n-k]
		}
		out[n] = sum
	}
	return out
}

func jetReciprocal(a taylorJet) (taylorJet, error) {
	if math.Abs(a[0]) <= 1e-15 {
		return taylorJet{}, fmt.Errorf("series reciprocal undefined at zero constant term")
	}
	var out taylorJet
	out[0] = 1 / a[0]
	for n := 1; n < len(out); n++ {
		sum := 0.0
		for k := 1; k <= n; k++ {
			sum += a[k] * out[n-k]
		}
		out[n] = -sum / a[0]
	}
	return out, nil
}

func jetDiv(a, b taylorJet) (taylorJet, error) {
	recip, err := jetReciprocal(b)
	if err != nil {
		return taylorJet{}, err
	}
	return jetMul(a, recip), nil
}

func jetDerivative(a taylorJet) taylorJet {
	var out taylorJet
	for n := 0; n < len(out)-1; n++ {
		out[n] = float64(n+1) * a[n+1]
	}
	return out
}

func jetIntegral(a taylorJet, c0 float64) taylorJet {
	var out taylorJet
	out[0] = c0
	for n := 0; n < len(out)-1; n++ {
		out[n+1] = a[n] / float64(n+1)
	}
	return out
}

func jetExp(a taylorJet) (taylorJet, error) {
	var out taylorJet
	out[0] = math.Exp(a[0])
	for n := 1; n < len(out); n++ {
		sum := 0.0
		for k := 1; k <= n; k++ {
			sum += float64(k) * a[k] * out[n-k]
		}
		out[n] = sum / float64(n)
	}
	return out, nil
}

func jetLog(a taylorJet) (taylorJet, error) {
	if !(a[0] > 0) {
		return taylorJet{}, fmt.Errorf("log jet requires positive constant term")
	}
	deriv := jetDerivative(a)
	recip, err := jetReciprocal(a)
	if err != nil {
		return taylorJet{}, err
	}
	return jetIntegral(jetMul(deriv, recip), math.Log(a[0])), nil
}

func jetPowConst(a taylorJet, exp float64) (taylorJet, error) {
	if math.Abs(exp-math.Round(exp)) <= 1e-12 {
		return jetPowInt(a, int(math.Round(exp)))
	}
	if !(a[0] > 0) {
		return taylorJet{}, fmt.Errorf("fractional-power jet requires positive constant term")
	}
	logA, err := jetLog(a)
	if err != nil {
		return taylorJet{}, err
	}
	return jetExp(jetScale(logA, exp))
}

func jetPowInt(a taylorJet, n int) (taylorJet, error) {
	if n == 0 {
		var out taylorJet
		out[0] = 1
		return out, nil
	}
	if n < 0 {
		pos, err := jetPowInt(a, -n)
		if err != nil {
			return taylorJet{}, err
		}
		return jetReciprocal(pos)
	}
	out := a
	result := taylorJet{1, 0, 0, 0, 0}
	for n > 0 {
		if n&1 == 1 {
			result = jetMul(result, out)
		}
		n >>= 1
		if n > 0 {
			out = jetMul(out, out)
		}
	}
	return result, nil
}

func jetSinCos(a taylorJet) (taylorJet, taylorJet) {
	var s, c taylorJet
	s[0] = math.Sin(a[0])
	c[0] = math.Cos(a[0])
	for n := 1; n < len(s); n++ {
		sumS := 0.0
		sumC := 0.0
		for k := 1; k <= n; k++ {
			sumS += float64(k) * a[k] * c[n-k]
			sumC += float64(k) * a[k] * s[n-k]
		}
		s[n] = sumS / float64(n)
		c[n] = -sumC / float64(n)
	}
	return s, c
}

func jetSinhCosh(a taylorJet) (taylorJet, taylorJet) {
	var s, c taylorJet
	s[0] = math.Sinh(a[0])
	c[0] = math.Cosh(a[0])
	for n := 1; n < len(s); n++ {
		sumS := 0.0
		sumC := 0.0
		for k := 1; k <= n; k++ {
			sumS += float64(k) * a[k] * c[n-k]
			sumC += float64(k) * a[k] * s[n-k]
		}
		s[n] = sumS / float64(n)
		c[n] = sumC / float64(n)
	}
	return s, c
}

func jetAtan(a taylorJet) (taylorJet, error) {
	onePlusSq := jetAdd(taylorJet{1, 0, 0, 0, 0}, jetMul(a, a))
	q, err := jetDiv(jetDerivative(a), onePlusSq)
	if err != nil {
		return taylorJet{}, err
	}
	return jetIntegral(q, math.Atan(a[0])), nil
}

func jetAsin(a taylorJet) (taylorJet, error) {
	oneMinusSq := jetSub(taylorJet{1, 0, 0, 0, 0}, jetMul(a, a))
	root, err := jetPowConst(oneMinusSq, 0.5)
	if err != nil {
		return taylorJet{}, err
	}
	q, err := jetDiv(jetDerivative(a), root)
	if err != nil {
		return taylorJet{}, err
	}
	return jetIntegral(q, math.Asin(a[0])), nil
}

func jetAcos(a taylorJet) (taylorJet, error) {
	asin, err := jetAsin(a)
	if err != nil {
		return taylorJet{}, err
	}
	return jetAdd(taylorJet{math.Acos(a[0]) + math.Asin(a[0]), 0, 0, 0, 0}, jetScale(asin, -1)), nil
}

func factorialInt(n int) int {
	if n <= 1 {
		return 1
	}
	out := 1
	for i := 2; i <= n; i++ {
		out *= i
	}
	return out
}

func formatRichardsonDiffResultString(res *richardsonDiffResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{table = %s, approximation = %s}",
		formatRaggedFloatRows(res.Table, decimalPlaces),
		formatEigenFloat(res.Approximation, decimalPlaces))
}

func formatRombergResultString(res *rombergIntegrationResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{table = %s, approximation = %s}",
		formatRaggedFloatRows(res.Table, decimalPlaces),
		formatEigenFloat(res.Approximation, decimalPlaces))
}

func formatImproperQuadratureResultString(res *improperQuadratureResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{dominant = %s, correction = %s, approximation = %s}",
		formatEigenFloat(res.Dominant, decimalPlaces),
		formatEigenFloat(res.Correction, decimalPlaces),
		formatEigenFloat(res.Approximation, decimalPlaces))
}

func formatRaggedFloatRows(rows [][]float64, decimalPlaces int) string {
	if len(rows) == 0 {
		return "[]"
	}
	parts := make([]string, len(rows))
	for i, row := range rows {
		parts[i] = formatNumericVectorString(row, decimalPlaces)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
