package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/big"
	"strings"
)

type orthogonalLeastSquaresResult struct {
	A, B            float64
	Degree          int
	Variable        string
	Weight          string
	BasisCoeffs     [][]float64
	BasisAmplitudes []float64
	MonomialCoeffs  []float64
}

type chebyshevEconomizeResult struct {
	Variable          string
	Original          []*big.Rat
	Reduced           []*big.Rat
	BaseError         *big.Rat
	AddedError        *big.Rat
	TotalError        *big.Rat
	StepBounds        []*big.Rat
	AppliedReductions int
}

type chebyshevRationalApproxResult struct {
	Variable          string
	DegreeNumerator   int
	DegreeDenominator int
	SeriesCoeffs      []float64
	NumeratorCheb     []float64
	DenominatorCheb   []float64
	NumeratorPower    []float64
	DenominatorPower  []float64
}

type padeApproxResult struct {
	Variable          string
	DegreeNumerator   int
	DegreeDenominator int
	SeriesCoeffs      []*big.Rat
	Numerator         []*big.Rat
	Denominator       []*big.Rat
}

type trigLeastSquaresResult struct {
	Variable string
	A        float64
	B        float64
	Degree   int
	Ak       []float64
	Bk       []float64
}

type trigDiscreteLeastSquaresResult struct {
	Variable string
	A        float64
	B        float64
	M        int
	Degree   int
	Ak       []float64
	Bk       []float64
	Error    float64
}

type discreteLeastSquaresPolyResult struct {
	Variable string
	Degree   int
	X        []float64
	Y        []float64
	Coeffs   []float64
	Error    float64
}

func OrthogonalLeastSquaresString(fRaw, aRaw, bRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	weightRaw := "1"
	variable := "x"
	switch len(optArgs) {
	case 0:
	case 1:
		if isSimpleStandaloneIdentifier(optArgs[0]) {
			variable = normalizeStandaloneVariable(optArgs[0], "x")
		} else {
			weightRaw = optArgs[0]
		}
	case 2:
		weightRaw = optArgs[0]
		variable = normalizeStandaloneVariable(optArgs[1], "x")
	default:
		return "", fmt.Errorf("usage: orthogonal_least_squares(f, a, b, n[, w[, var]])")
	}

	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	f, err := compileNumericFunction1D(fRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid f(%s): %w", variable, err)
	}
	w, err := compileNumericFunction1D(weightRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid w(%s): %w", variable, err)
	}
	tol := math.Pow(10, -float64(minInt(maxInt(decimalPlaces, 8), 12)))
	res, err := orthogonalLeastSquaresApproximation(f, w, a, b, n, tol)
	if err != nil {
		return "", err
	}
	res.Variable = variable
	res.Weight = weightRaw
	return formatOrthogonalLeastSquaresResultString(res, decimalPlaces), nil
}

func DiscreteLeastSquaresString(xRaw, yRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: discrete_least_squares(x, y, n[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	x, err := parseNumericVectorLiteral(xRaw)
	if err != nil {
		return "", fmt.Errorf("invalid x data vector: %w", err)
	}
	y, err := parseNumericVectorLiteral(yRaw)
	if err != nil {
		return "", fmt.Errorf("invalid y data vector: %w", err)
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	res, err := discreteLeastSquaresApproximation(x, y, n)
	if err != nil {
		return "", err
	}
	res.Variable = variable
	return formatDiscreteLeastSquaresResultString(res, decimalPlaces), nil
}

func ChebyshevPolynomialString(nRaw string, monic bool, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: chebyshev_%s(n[, var])", ternaryString(monic, "monic", "t"))
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	var coeffs []*big.Rat
	if monic {
		coeffs = chebyshevMonicRat(n)
	} else {
		coeffs = chebyshevStandardRat(n)
	}
	return formatPolynomialRat(coeffs, variable), nil
}

func ChebyshevEconomizeString(polyRaw, tolRaw string, optArgs ...string) (string, error) {
	baseErrRaw := "0"
	variable := "x"
	switch len(optArgs) {
	case 0:
	case 1:
		if isSimpleStandaloneIdentifier(optArgs[0]) {
			variable = normalizeStandaloneVariable(optArgs[0], "x")
		} else {
			baseErrRaw = optArgs[0]
		}
	case 2:
		baseErrRaw = optArgs[0]
		variable = normalizeStandaloneVariable(optArgs[1], "x")
	default:
		return "", fmt.Errorf("usage: chebyshev_economize(poly, tol[, base_err[, var]])")
	}

	polyCoeffs, err := parseStandalonePolynomialRats(polyRaw, variable)
	if err != nil {
		return "", err
	}
	tol, err := parseStandaloneRatLiteral(rawOrDefault(tolRaw, "0"))
	if err != nil {
		return "", fmt.Errorf("invalid tolerance: %w", err)
	}
	if tol.Sign() <= 0 {
		return "", fmt.Errorf("tolerance must be positive")
	}
	baseErr, err := parseStandaloneRatLiteral(rawOrDefault(baseErrRaw, "0"))
	if err != nil {
		return "", fmt.Errorf("invalid base error: %w", err)
	}

	res, err := chebyshevEconomize(polyCoeffs, tol, baseErr)
	if err != nil {
		return "", err
	}
	res.Variable = variable
	return formatChebyshevEconomizeResultString(res), nil
}

func ChebyshevRationalApproximationString(fRaw, nRaw, mRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: chebyshev_rational_approx(f, n, m[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	m, err := parseStandaloneNonNegativeInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	f, err := compileNumericFunction1D(fRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid f(%s): %w", variable, err)
	}
	tol := math.Pow(10, -float64(minInt(maxInt(decimalPlaces, 8), 12)))
	res, err := chebyshevRationalApproximation(f, n, m, tol)
	if err != nil {
		return "", err
	}
	res.Variable = variable
	return formatChebyshevRationalApproximationResultString(res, decimalPlaces), nil
}

func PadeApproximationString(exprRaw, nRaw, mRaw string, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: pade_approx(f, n, m[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	m, err := parseStandaloneNonNegativeInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	res, err := padeApproximation(exprRaw, variable, n, m)
	if err != nil {
		return "", err
	}
	return formatPadeApproximationResultString(res), nil
}

func TrigLeastSquaresString(exprRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	a := -math.Pi
	b := math.Pi
	switch len(optArgs) {
	case 0:
	case 1:
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	case 2:
		var err error
		a, err = parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid interval left endpoint: %w", err)
		}
		b, err = parseStandaloneRealFloat(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid interval right endpoint: %w", err)
		}
	case 3:
		var err error
		a, err = parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid interval left endpoint: %w", err)
		}
		b, err = parseStandaloneRealFloat(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid interval right endpoint: %w", err)
		}
		variable = normalizeStandaloneVariable(optArgs[2], "x")
	default:
		return "", fmt.Errorf("usage: trig_least_squares(f, n[, a, b[, var]])")
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	f, err := compileNumericFunction1D(exprRaw, variable)
	if err != nil {
		return "", err
	}
	tol := math.Pow(10, -float64(minInt(maxInt(decimalPlaces, 8), 12)))
	res, err := trigLeastSquaresApproximation(f, a, b, n, tol)
	if err != nil {
		return "", err
	}
	res.Variable = variable
	return formatTrigLeastSquaresResultString(res, decimalPlaces), nil
}

func TrigLeastSquaresDiscreteString(exprRaw, aRaw, bRaw, mRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: trig_least_squares_discrete(f, a, b, m, n[, var])")
	}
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
	m, err := parseStandaloneNonNegativeInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	n, err := parseStandaloneNonNegativeInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	f, err := compileNumericFunction1D(exprRaw, variable)
	if err != nil {
		return "", err
	}
	res, err := trigLeastSquaresDiscreteApproximation(f, a, b, m, n)
	if err != nil {
		return "", err
	}
	res.Variable = variable
	return formatTrigDiscreteLeastSquaresResultString(res, decimalPlaces), nil
}

func orthogonalLeastSquaresApproximation(
	f, weight func(float64) (float64, error),
	a, b float64,
	n int,
	tol float64,
) (*orthogonalLeastSquaresResult, error) {
	if f == nil || weight == nil {
		return nil, fmt.Errorf("approximation functions must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if n < 0 {
		return nil, fmt.Errorf("degree must be non-negative")
	}
	if !(tol > 0) {
		return nil, fmt.Errorf("tolerance must be > 0")
	}

	basis := make([][]float64, n+1)
	basis[0] = []float64{1}
	if n >= 1 {
		num, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			return x * wv, nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		den, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			return weight(x)
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		if math.Abs(den) <= 1e-14 {
			return nil, fmt.Errorf("orthogonal basis construction failed: zero norm for phi_0")
		}
		b1 := num / den
		basis[1] = []float64{-b1, 1}
	}
	for k := 2; k <= n; k++ {
		prev := basis[k-1]
		prev2 := basis[k-2]
		numB, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			pv := evalPolyFloat(prev, x)
			return x * wv * pv * pv, nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		denB, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			pv := evalPolyFloat(prev, x)
			return wv * pv * pv, nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		if math.Abs(denB) <= 1e-14 {
			return nil, fmt.Errorf("orthogonal basis construction failed: zero norm for phi_%d", k-1)
		}
		numC, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			return x * wv * evalPolyFloat(prev, x) * evalPolyFloat(prev2, x), nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		denC, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			pv := evalPolyFloat(prev2, x)
			return wv * pv * pv, nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		if math.Abs(denC) <= 1e-14 {
			return nil, fmt.Errorf("orthogonal basis construction failed: zero norm for phi_%d", k-2)
		}
		bk := numB / denB
		ck := numC / denC
		basis[k] = polySubFloat(polyMulXMinusScalar(prev, bk), polyScaleFloat(prev2, ck))
	}

	amps := make([]float64, n+1)
	monomial := make([]float64, n+1)
	for j := 0; j <= n; j++ {
		phi := basis[j]
		num, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			fv, err := f(x)
			if err != nil {
				return 0, err
			}
			return wv * evalPolyFloat(phi, x) * fv, nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		den, err := integrateAdaptiveSimpson(func(x float64) (float64, error) {
			wv, err := weight(x)
			if err != nil {
				return 0, err
			}
			pv := evalPolyFloat(phi, x)
			return wv * pv * pv, nil
		}, a, b, tol)
		if err != nil {
			return nil, err
		}
		if math.Abs(den) <= 1e-14 {
			return nil, fmt.Errorf("least-squares coefficient failed: zero norm for phi_%d", j)
		}
		amps[j] = num / den
		monomial = polyAddFloat(monomial, polyScaleFloat(phi, amps[j]))
	}

	return &orthogonalLeastSquaresResult{
		A:               a,
		B:               b,
		Degree:          n,
		Weight:          "1",
		BasisCoeffs:     basis,
		BasisAmplitudes: amps,
		MonomialCoeffs:  trimTrailingFloatZeros(monomial),
	}, nil
}

func integrateAdaptiveSimpson(f func(float64) (float64, error), a, b, tol float64) (float64, error) {
	fa, err := f(a)
	if err != nil {
		return 0, err
	}
	fb, err := f(b)
	if err != nil {
		return 0, err
	}
	c := (a + b) / 2
	fc, err := f(c)
	if err != nil {
		return 0, err
	}
	whole := simpsonEstimate(a, b, fa, fb, fc)
	return integrateAdaptiveSimpsonRec(f, a, b, tol, whole, fa, fb, fc, 0)
}

func integrateAdaptiveSimpsonRec(
	f func(float64) (float64, error),
	a, b, tol, whole, fa, fb, fc float64,
	depth int,
) (float64, error) {
	if depth > 20 {
		return whole, nil
	}
	c := (a + b) / 2
	leftMid := (a + c) / 2
	rightMid := (c + b) / 2
	fLeftMid, err := f(leftMid)
	if err != nil {
		return 0, err
	}
	fRightMid, err := f(rightMid)
	if err != nil {
		return 0, err
	}
	left := simpsonEstimate(a, c, fa, fc, fLeftMid)
	right := simpsonEstimate(c, b, fc, fb, fRightMid)
	if math.Abs(left+right-whole) <= 15*tol {
		return left + right + (left+right-whole)/15, nil
	}
	lv, err := integrateAdaptiveSimpsonRec(f, a, c, tol/2, left, fa, fc, fLeftMid, depth+1)
	if err != nil {
		return 0, err
	}
	rv, err := integrateAdaptiveSimpsonRec(f, c, b, tol/2, right, fc, fb, fRightMid, depth+1)
	if err != nil {
		return 0, err
	}
	return lv + rv, nil
}

func simpsonEstimate(a, b, fa, fb, fm float64) float64 {
	return (b - a) * (fa + 4*fm + fb) / 6
}

func evalPolyFloat(coeffs []float64, x float64) float64 {
	out := 0.0
	for i := len(coeffs) - 1; i >= 0; i-- {
		out = out*x + coeffs[i]
	}
	return out
}

func polyMulXMinusScalar(coeffs []float64, c float64) []float64 {
	out := make([]float64, len(coeffs)+1)
	for i := range coeffs {
		out[i+1] += coeffs[i]
		out[i] -= c * coeffs[i]
	}
	return trimTrailingFloatZeros(out)
}

func polyScaleFloat(coeffs []float64, scale float64) []float64 {
	out := make([]float64, len(coeffs))
	for i, coeff := range coeffs {
		out[i] = coeff * scale
	}
	return trimTrailingFloatZeros(out)
}

func polyAddFloat(a, b []float64) []float64 {
	n := maxInt(len(a), len(b))
	out := make([]float64, n)
	for i := 0; i < n; i++ {
		if i < len(a) {
			out[i] += a[i]
		}
		if i < len(b) {
			out[i] += b[i]
		}
	}
	return trimTrailingFloatZeros(out)
}

func polySubFloat(a, b []float64) []float64 {
	n := maxInt(len(a), len(b))
	out := make([]float64, n)
	for i := 0; i < n; i++ {
		if i < len(a) {
			out[i] += a[i]
		}
		if i < len(b) {
			out[i] -= b[i]
		}
	}
	return trimTrailingFloatZeros(out)
}

func trimTrailingFloatZeros(coeffs []float64) []float64 {
	last := len(coeffs) - 1
	for last > 0 && math.Abs(coeffs[last]) <= 1e-14 {
		last--
	}
	return coeffs[:last+1]
}

func formatOrthogonalLeastSquaresResultString(res *orthogonalLeastSquaresResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	basisParts := make([]string, len(res.BasisCoeffs))
	for i, coeffs := range res.BasisCoeffs {
		basisParts[i] = formatPolynomialFloat(coeffs, res.Variable, decimalPlaces)
	}
	return fmt.Sprintf("{basis = [%s], a = %s, p = %s}",
		strings.Join(basisParts, ", "),
		formatNumericVectorString(res.BasisAmplitudes, decimalPlaces),
		formatPolynomialFloat(res.MonomialCoeffs, res.Variable, decimalPlaces),
	)
}

func formatPolynomialFloat(coeffs []float64, variable string, decimalPlaces int) string {
	if len(coeffs) == 0 {
		return "0"
	}
	if variable == "" {
		variable = "x"
	}
	parts := make([]string, 0, len(coeffs))
	for i := len(coeffs) - 1; i >= 0; i-- {
		coeff := coeffs[i]
		if math.Abs(coeff) <= 1e-14 {
			continue
		}
		sign := "+"
		if coeff < 0 {
			sign = "-"
			coeff = -coeff
		}
		var term string
		switch i {
		case 0:
			term = formatEigenFloat(coeff, decimalPlaces)
		case 1:
			if math.Abs(coeff-1) <= 1e-14 {
				term = variable
			} else {
				term = fmt.Sprintf("%s*%s", formatEigenFloat(coeff, decimalPlaces), variable)
			}
		default:
			if math.Abs(coeff-1) <= 1e-14 {
				term = fmt.Sprintf("%s^%d", variable, i)
			} else {
				term = fmt.Sprintf("%s*%s^%d", formatEigenFloat(coeff, decimalPlaces), variable, i)
			}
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

func isSimpleStandaloneIdentifier(raw string) bool {
	raw = strings.TrimSpace(raw)
	if raw == "" {
		return false
	}
	for i, r := range raw {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || r == '_' || (i > 0 && r >= '0' && r <= '9') {
			continue
		}
		return false
	}
	return true
}

func parseStandaloneNonNegativeInt(raw string) (int, error) {
	v, err := parseStandaloneRealFloat(raw)
	if err != nil {
		return 0, err
	}
	if v < 0 {
		return 0, fmt.Errorf("value must be non-negative")
	}
	n := int(math.Round(v))
	if math.Abs(v-float64(n)) > 1e-9 {
		return 0, fmt.Errorf("value must be an integer")
	}
	return n, nil
}

func parseStandaloneRatLiteral(raw string) (*big.Rat, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	r, ok := extractSimpleRationalLiteral(parsed)
	if !ok {
		return nil, fmt.Errorf("expected rational literal")
	}
	return new(big.Rat).Set(r), nil
}

func parseStandalonePolynomialRats(raw, variable string) ([]*big.Rat, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, fmt.Errorf("invalid polynomial: %w", err)
	}
	coeffs, ok := astToRatPolynomial(parsed, variable)
	if !ok {
		return nil, fmt.Errorf("expected a polynomial in %s with rational coefficients", variable)
	}
	return trimTrailingRatZeros(coeffs), nil
}

func astToRatPolynomial(expr ast.Expr, variable string) ([]*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return nil, false
		}
		return []*big.Rat{new(big.Rat).Set(e.Value)}, true
	case *ast.Symbol:
		if e.Name != variable {
			return nil, false
		}
		return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}, true
	case *ast.UnaryExpr:
		p, ok := astToRatPolynomial(e.Expr, variable)
		if !ok {
			return nil, false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return p, true
		case ast.UnaryMinus:
			return ratPolyScale(p, big.NewRat(-1, 1)), true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd:
			a, okA := astToRatPolynomial(e.Left, variable)
			b, okB := astToRatPolynomial(e.Right, variable)
			if !okA || !okB {
				return nil, false
			}
			return ratPolyAdd(a, b), true
		case ast.BinarySub:
			a, okA := astToRatPolynomial(e.Left, variable)
			b, okB := astToRatPolynomial(e.Right, variable)
			if !okA || !okB {
				return nil, false
			}
			return ratPolySub(a, b), true
		case ast.BinaryMul:
			a, okA := astToRatPolynomial(e.Left, variable)
			b, okB := astToRatPolynomial(e.Right, variable)
			if !okA || !okB {
				return nil, false
			}
			return ratPolyMul(a, b), true
		case ast.BinaryDiv:
			a, ok := astToRatPolynomial(e.Left, variable)
			if !ok {
				return nil, false
			}
			den, ok := extractSimpleRationalLiteral(e.Right)
			if !ok || den.Sign() == 0 {
				return nil, false
			}
			return ratPolyScale(a, new(big.Rat).Inv(new(big.Rat).Set(den))), true
		case ast.BinaryPow:
			base, ok := astToRatPolynomial(e.Left, variable)
			if !ok {
				return nil, false
			}
			exp, ok := extractSimpleRationalLiteral(e.Right)
			if !ok || exp.Sign() < 0 || !exp.IsInt() {
				return nil, false
			}
			n := int(exp.Num().Int64())
			out := []*big.Rat{big.NewRat(1, 1)}
			for i := 0; i < n; i++ {
				out = ratPolyMul(out, base)
			}
			return out, true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func chebyshevEconomize(coeffs []*big.Rat, tol, baseErr *big.Rat) (*chebyshevEconomizeResult, error) {
	current := trimTrailingRatZeros(cloneRatPoly(coeffs))
	if len(current) == 0 {
		current = []*big.Rat{big.NewRat(0, 1)}
	}
	base := absRatApprox(baseErr)
	total := new(big.Rat).Set(base)
	steps := make([]*big.Rat, 0)
	applied := 0
	for len(current) > 1 {
		deg := len(current) - 1
		lead := new(big.Rat).Set(current[deg])
		if lead.Sign() == 0 {
			current = trimTrailingRatZeros(current)
			continue
		}
		delta := new(big.Rat).Mul(absRatApprox(lead), chebyshevMonicSupNorm(deg))
		nextTotal := new(big.Rat).Add(total, delta)
		if nextTotal.Cmp(tol) > 0 {
			break
		}
		current = ratPolySub(current, ratPolyScale(chebyshevMonicRat(deg), lead))
		current = trimTrailingRatZeros(current)
		total = nextTotal
		steps = append(steps, delta)
		applied++
	}
	return &chebyshevEconomizeResult{
		Original:          trimTrailingRatZeros(cloneRatPoly(coeffs)),
		Reduced:           current,
		BaseError:         base,
		AddedError:        new(big.Rat).Sub(total, base),
		TotalError:        total,
		StepBounds:        steps,
		AppliedReductions: applied,
	}, nil
}

func chebyshevStandardRat(n int) []*big.Rat {
	switch n {
	case 0:
		return []*big.Rat{big.NewRat(1, 1)}
	case 1:
		return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}
	}
	t0 := []*big.Rat{big.NewRat(1, 1)}
	t1 := []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1)}
	for k := 1; k < n; k++ {
		next := ratPolySub(ratPolyScale(ratPolyMulX(t1), big.NewRat(2, 1)), t0)
		t0, t1 = t1, next
	}
	return t1
}

func chebyshevMonicRat(n int) []*big.Rat {
	if n == 0 {
		return []*big.Rat{big.NewRat(1, 1)}
	}
	out := cloneRatPoly(chebyshevStandardRat(n))
	scale := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(n-1)))
	return ratPolyScale(out, new(big.Rat).Inv(scale))
}

func chebyshevMonicSupNorm(n int) *big.Rat {
	if n <= 0 {
		return big.NewRat(1, 1)
	}
	return new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(n-1)))
}

func ratPolyAdd(a, b []*big.Rat) []*big.Rat {
	n := maxInt(len(a), len(b))
	out := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewRat(0, 1)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			out[i].Add(out[i], b[i])
		}
	}
	return trimTrailingRatZeros(out)
}

func ratPolySub(a, b []*big.Rat) []*big.Rat {
	n := maxInt(len(a), len(b))
	out := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewRat(0, 1)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			out[i].Sub(out[i], b[i])
		}
	}
	return trimTrailingRatZeros(out)
}

func ratPolyScale(a []*big.Rat, scale *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i, coeff := range a {
		out[i] = new(big.Rat).Mul(coeff, scale)
	}
	return trimTrailingRatZeros(out)
}

func ratPolyMul(a, b []*big.Rat) []*big.Rat {
	if len(a) == 0 || len(b) == 0 {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewRat(0, 1)
	}
	for i, ca := range a {
		for j, cb := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(ca, cb))
		}
	}
	return trimTrailingRatZeros(out)
}

func ratPolyMulX(a []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a)+1)
	out[0] = big.NewRat(0, 1)
	for i := range a {
		out[i+1] = new(big.Rat).Set(a[i])
	}
	return trimTrailingRatZeros(out)
}

func trimTrailingRatZeros(coeffs []*big.Rat) []*big.Rat {
	if len(coeffs) == 0 {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	last := len(coeffs) - 1
	for last > 0 {
		if coeffs[last] != nil && coeffs[last].Sign() != 0 {
			break
		}
		last--
	}
	out := make([]*big.Rat, last+1)
	for i := 0; i <= last; i++ {
		if coeffs[i] == nil {
			out[i] = big.NewRat(0, 1)
		} else {
			out[i] = new(big.Rat).Set(coeffs[i])
		}
	}
	return out
}

func cloneRatPoly(coeffs []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(coeffs))
	for i, coeff := range coeffs {
		if coeff == nil {
			out[i] = big.NewRat(0, 1)
		} else {
			out[i] = new(big.Rat).Set(coeff)
		}
	}
	return out
}

func absRatApprox(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Abs(new(big.Rat).Set(r))
}

func formatPolynomialRat(coeffs []*big.Rat, variable string) string {
	if len(coeffs) == 0 {
		return "0"
	}
	if variable == "" {
		variable = "x"
	}
	parts := make([]string, 0, len(coeffs))
	for i := len(coeffs) - 1; i >= 0; i-- {
		coeff := coeffs[i]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		sign := "+"
		abs := new(big.Rat).Set(coeff)
		if coeff.Sign() < 0 {
			sign = "-"
			abs.Neg(abs)
		}
		coeffStr := ratExpr(abs)
		var term string
		coeffTerm := coeffStr
		if abs.Denom().Cmp(big.NewInt(1)) != 0 {
			coeffTerm = "(" + coeffStr + ")"
		}
		switch i {
		case 0:
			term = coeffStr
		case 1:
			if abs.Cmp(big.NewRat(1, 1)) == 0 {
				term = variable
			} else {
				term = fmt.Sprintf("%s*%s", coeffTerm, variable)
			}
		default:
			if abs.Cmp(big.NewRat(1, 1)) == 0 {
				term = fmt.Sprintf("%s^%d", variable, i)
			} else {
				term = fmt.Sprintf("%s*%s^%d", coeffTerm, variable, i)
			}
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

func formatRatVector(values []*big.Rat) string {
	parts := make([]string, len(values))
	for i, v := range values {
		if v == nil {
			parts[i] = "0"
		} else {
			parts[i] = ratExpr(v)
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatChebyshevEconomizeResultString(res *chebyshevEconomizeResult) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{p = %s, degree = %d, base_error = %s, added_error = %s, total_error = %s, step_bounds = %s}",
		formatPolynomialRat(res.Reduced, res.Variable),
		len(res.Reduced)-1,
		ratExpr(res.BaseError),
		ratExpr(res.AddedError),
		ratExpr(res.TotalError),
		formatRatVector(res.StepBounds),
	)
}

func padeApproximation(exprRaw, variable string, n, m int) (*padeApproxResult, error) {
	if n < 0 || m < 0 {
		return nil, fmt.Errorf("degrees must be non-negative")
	}
	N := n + m
	seriesRaw, err := SeriesString(exprRaw, variable, "0", fmt.Sprintf("%d", N))
	if err != nil {
		return nil, fmt.Errorf("could not obtain Maclaurin series: %w", err)
	}
	coeffs, err := parseStandalonePolynomialRats(seriesRaw, variable)
	if err != nil {
		return nil, fmt.Errorf("Padé approximation requires a polynomial Maclaurin truncation through degree %d: %w", N, err)
	}
	a := make([]*big.Rat, N+1)
	for i := 0; i <= N; i++ {
		a[i] = big.NewRat(0, 1)
		if i < len(coeffs) && coeffs[i] != nil {
			a[i] = new(big.Rat).Set(coeffs[i])
		}
	}

	M := make([][]*big.Rat, N+1)
	b := make([]*big.Rat, N+1)
	for k := 0; k <= N; k++ {
		row := make([]*big.Rat, N+1)
		for i := range row {
			row[i] = big.NewRat(0, 1)
		}
		if k <= n {
			row[k] = big.NewRat(1, 1)
		}
		for j := 1; j <= minInt(k, m); j++ {
			row[n+j].Sub(row[n+j], a[k-j])
		}
		M[k] = row
		b[k] = new(big.Rat).Set(a[k])
	}

	sol, err := SolveLinearSystemBigRat(M, b)
	if err != nil {
		return nil, fmt.Errorf("Padé linear system failed: %w", err)
	}
	p := make([]*big.Rat, n+1)
	for i := 0; i <= n; i++ {
		p[i] = new(big.Rat).Set(sol[i])
	}
	q := make([]*big.Rat, m+1)
	q[0] = big.NewRat(1, 1)
	for j := 1; j <= m; j++ {
		q[j] = new(big.Rat).Set(sol[n+j])
	}
	return &padeApproxResult{
		Variable:          variable,
		DegreeNumerator:   n,
		DegreeDenominator: m,
		SeriesCoeffs:      a,
		Numerator:         trimTrailingRatZeros(p),
		Denominator:       trimTrailingRatZeros(q),
	}, nil
}

func trigLeastSquaresApproximation(
	f func(float64) (float64, error),
	a, b float64,
	n int,
	tol float64,
) (*trigLeastSquaresResult, error) {
	if f == nil {
		return nil, fmt.Errorf("approximation function must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if n < 0 {
		return nil, fmt.Errorf("degree must be non-negative")
	}
	if !(tol > 0) {
		return nil, fmt.Errorf("tolerance must be positive")
	}
	ak := make([]float64, n+1)
	bk := make([]float64, maxInt(n, 1))
	scale := 2 / (b - a)
	mid := (a + b) / 2
	half := (b - a) / 2
	panels := maxInt(512, 64*maxInt(1, n))
	if panels%2 != 0 {
		panels++
	}
	for k := 0; k <= n; k++ {
		kk := float64(k)
		val, err := integrateCompositeSimpsonFixed(func(x float64) (float64, error) {
			fv, err := f(x)
			if err != nil {
				return 0, err
			}
			z := math.Pi * (x - mid) / half
			return fv * math.Cos(kk*z), nil
		}, a, b, panels)
		if err != nil {
			return nil, err
		}
		ak[k] = scale * val
	}
	for k := 1; k < n; k++ {
		kk := float64(k)
		val, err := integrateCompositeSimpsonFixed(func(x float64) (float64, error) {
			fv, err := f(x)
			if err != nil {
				return 0, err
			}
			z := math.Pi * (x - mid) / half
			return fv * math.Sin(kk*z), nil
		}, a, b, panels)
		if err != nil {
			return nil, err
		}
		bk[k] = scale * val
	}
	return &trigLeastSquaresResult{
		A:      a,
		B:      b,
		Degree: n,
		Ak:     ak,
		Bk:     bk,
	}, nil
}

func trigLeastSquaresDiscreteApproximation(
	f func(float64) (float64, error),
	a, b float64,
	m, n int,
) (*trigDiscreteLeastSquaresResult, error) {
	if f == nil {
		return nil, fmt.Errorf("approximation function must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if m <= 0 {
		return nil, fmt.Errorf("m must be positive")
	}
	if n < 0 || n > m {
		return nil, fmt.Errorf("expected 0 <= n <= m")
	}
	ak := make([]float64, n+1)
	bk := make([]float64, maxInt(n, 1))
	xs := make([]float64, 2*m)
	ys := make([]float64, 2*m)
	for j := 0; j < 2*m; j++ {
		x := a + (b-a)*float64(j)/float64(2*m)
		y, err := f(x)
		if err != nil {
			return nil, err
		}
		xs[j] = x
		ys[j] = y
		z := -math.Pi + math.Pi*float64(j)/float64(m)
		for k := 0; k <= n; k++ {
			ak[k] += y * math.Cos(float64(k)*z)
		}
		for k := 1; k < n; k++ {
			bk[k] += y * math.Sin(float64(k)*z)
		}
	}
	scale := 1 / float64(m)
	for k := 0; k <= n; k++ {
		ak[k] *= scale
	}
	for k := 1; k < n; k++ {
		bk[k] *= scale
	}
	errSum := 0.0
	for j, x := range xs {
		approx := evalTrigLeastSquaresAt(ak, bk, n, a, b, x)
		d := ys[j] - approx
		errSum += d * d
	}
	return &trigDiscreteLeastSquaresResult{
		A:      a,
		B:      b,
		M:      m,
		Degree: n,
		Ak:     ak,
		Bk:     bk,
		Error:  errSum,
	}, nil
}

func chebyshevRationalApproximation(
	f func(float64) (float64, error),
	n, m int,
	tol float64,
) (*chebyshevRationalApproxResult, error) {
	if f == nil {
		return nil, fmt.Errorf("approximation function must not be nil")
	}
	if n < 0 || m < 0 {
		return nil, fmt.Errorf("degrees must be non-negative")
	}
	if !(tol > 0) {
		return nil, fmt.Errorf("tolerance must be positive")
	}
	N := n + m
	a := make([]float64, N+m+1)
	pi := math.Pi
	panels := maxInt(2048, 256*maxInt(1, N+m))
	if panels%2 != 0 {
		panels++
	}
	integrand0 := func(theta float64) (float64, error) {
		return f(math.Cos(theta))
	}
	i0, err := integrateCompositeSimpsonFixed(integrand0, 0, pi, panels)
	if err != nil {
		return nil, err
	}
	a[0] = (2 / pi) * i0
	for k := 1; k <= N+m; k++ {
		kk := float64(k)
		ik, err := integrateCompositeSimpsonFixed(func(theta float64) (float64, error) {
			fv, err := f(math.Cos(theta))
			if err != nil {
				return 0, err
			}
			return fv * math.Cos(kk*theta), nil
		}, 0, pi, panels)
		if err != nil {
			return nil, err
		}
		a[k] = (2 / pi) * ik
	}

	A := make([][]float64, N+1)
	b := make([]float64, N+1)
	for i := 0; i <= N; i++ {
		row := make([]float64, N+1)
		if i <= n {
			row[i] = 1
		}
		for j := n + 1; j <= N; j++ {
			s := j - n
			if i != 0 {
				row[j] = -0.5 * (a[i+s] + a[absInt(i-s)])
			} else {
				row[j] = -0.5 * a[s]
			}
		}
		A[i] = row
		if i != 0 {
			b[i] = a[i]
		} else {
			b[i] = 0.5 * a[0]
		}
	}

	sol, err := solveLinearSystemFloat(A, b)
	if err != nil {
		return nil, err
	}
	pCheb := make([]float64, n+1)
	copy(pCheb, sol[:n+1])
	qCheb := make([]float64, m+1)
	qCheb[0] = 1
	if m > 0 {
		copy(qCheb[1:], sol[n+1:])
	}
	numPower := chebyshevSeriesToPower(pCheb)
	denPower := chebyshevSeriesToPower(qCheb)
	return &chebyshevRationalApproxResult{
		DegreeNumerator:   n,
		DegreeDenominator: m,
		SeriesCoeffs:      a[:N+1],
		NumeratorCheb:     pCheb,
		DenominatorCheb:   qCheb,
		NumeratorPower:    trimTrailingFloatZeros(numPower),
		DenominatorPower:  trimTrailingFloatZeros(denPower),
	}, nil
}

func chebyshevSeriesToPower(coeffs []float64) []float64 {
	out := []float64{0}
	for k, coeff := range coeffs {
		if math.Abs(coeff) <= 1e-14 {
			continue
		}
		out = polyAddFloat(out, polyScaleFloat(chebyshevRatToFloat(chebyshevStandardRat(k)), coeff))
	}
	return trimTrailingFloatZeros(out)
}

func chebyshevRatToFloat(coeffs []*big.Rat) []float64 {
	out := make([]float64, len(coeffs))
	for i, coeff := range coeffs {
		if coeff == nil {
			continue
		}
		v, _ := coeff.Float64()
		out[i] = v
	}
	return out
}

func formatChebyshevSeriesFloat(coeffs []float64, variable string, decimalPlaces int) string {
	if len(coeffs) == 0 {
		return "0"
	}
	parts := make([]string, 0, len(coeffs))
	for i := len(coeffs) - 1; i >= 0; i-- {
		coeff := coeffs[i]
		if math.Abs(coeff) <= 1e-14 {
			continue
		}
		sign := "+"
		if coeff < 0 {
			sign = "-"
			coeff = -coeff
		}
		coeffStr := formatEigenFloat(coeff, decimalPlaces)
		var term string
		switch i {
		case 0:
			term = coeffStr + "*T_0(" + variable + ")"
		default:
			term = coeffStr + "*T_" + fmt.Sprintf("%d", i) + "(" + variable + ")"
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

func formatChebyshevRationalApproximationResultString(res *chebyshevRationalApproxResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	variable := res.Variable
	if variable == "" {
		variable = "x"
	}
	return fmt.Sprintf("{pT = %s, qT = %s, rT = (%s) / (%s)}",
		formatChebyshevSeriesFloat(res.NumeratorCheb, variable, decimalPlaces),
		formatChebyshevSeriesFloat(res.DenominatorCheb, variable, decimalPlaces),
		formatPolynomialFloat(res.NumeratorPower, variable, decimalPlaces),
		formatPolynomialFloat(res.DenominatorPower, variable, decimalPlaces),
	)
}

func formatPadeApproximationResultString(res *padeApproxResult) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{p = %s, q = %s, r = (%s) / (%s)}",
		formatPolynomialRat(res.Numerator, res.Variable),
		formatPolynomialRat(res.Denominator, res.Variable),
		formatPolynomialRat(res.Numerator, res.Variable),
		formatPolynomialRat(res.Denominator, res.Variable),
	)
}

func formatTrigLeastSquaresResultString(res *trigLeastSquaresResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{a = %s, b = %s, S = %s}",
		formatNumericVectorString(res.Ak, decimalPlaces),
		formatNumericVectorString(trimTrailingFloatZeros(res.Bk), decimalPlaces),
		formatTrigLeastSquaresExpression(res.Variable, res.A, res.B, res.Degree, res.Ak, res.Bk, decimalPlaces),
	)
}

func formatDiscreteLeastSquaresResultString(res *discreteLeastSquaresPolyResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{a = %s, E = %s, P = %s}",
		formatNumericVectorString(res.Coeffs, decimalPlaces),
		formatEigenFloat(res.Error, decimalPlaces),
		formatPolynomialFloat(res.Coeffs, res.Variable, decimalPlaces),
	)
}

func formatTrigDiscreteLeastSquaresResultString(res *trigDiscreteLeastSquaresResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{a = %s, b = %s, E = %s, S = %s}",
		formatNumericVectorString(res.Ak, decimalPlaces),
		formatNumericVectorString(trimTrailingFloatZeros(res.Bk), decimalPlaces),
		formatEigenFloat(res.Error, decimalPlaces),
		formatTrigLeastSquaresExpression(res.Variable, res.A, res.B, res.Degree, res.Ak, res.Bk, decimalPlaces),
	)
}

func formatTrigLeastSquaresExpression(variable string, a, b float64, n int, ak, bk []float64, decimalPlaces int) string {
	if variable == "" {
		variable = "x"
	}
	arg := trigIntervalArgument(variable, a, b, decimalPlaces)
	terms := make([]string, 0, 2*n+1)
	if len(ak) > 0 && math.Abs(ak[0]) > 1e-14 {
		terms = append(terms, formatSignedStandaloneTerm(ak[0]/2, "", decimalPlaces))
	}
	for k := 1; k < n; k++ {
		if math.Abs(ak[k]) > 1e-14 {
			terms = append(terms, formatSignedStandaloneTerm(ak[k], fmt.Sprintf("cos(%d*(%s))", k, arg), decimalPlaces))
		}
		if k < len(bk) && math.Abs(bk[k]) > 1e-14 {
			terms = append(terms, formatSignedStandaloneTerm(bk[k], fmt.Sprintf("sin(%d*(%s))", k, arg), decimalPlaces))
		}
	}
	if n > 0 && n < len(ak) && math.Abs(ak[n]) > 1e-14 {
		terms = append(terms, formatSignedStandaloneTerm(ak[n], fmt.Sprintf("cos(%d*(%s))", n, arg), decimalPlaces))
	}
	if len(terms) == 0 {
		return "0"
	}
	return joinSignedStandaloneTerms(terms)
}

func trigIntervalArgument(variable string, a, b float64, decimalPlaces int) string {
	mid := (a + b) / 2
	half := (b - a) / 2
	if math.Abs(mid) <= 1e-12 && math.Abs(half-math.Pi) <= 1e-12 {
		return variable
	}
	return fmt.Sprintf("pi*((%s)-(%s))/%s", variable, formatEigenFloat(mid, decimalPlaces), formatEigenFloat(half, decimalPlaces))
}

func formatSignedStandaloneTerm(coeff float64, basis string, decimalPlaces int) string {
	sign := "+"
	if coeff < 0 {
		sign = "-"
		coeff = -coeff
	}
	var term string
	if basis == "" {
		term = formatEigenFloat(coeff, decimalPlaces)
	} else if math.Abs(coeff-1) <= 1e-14 {
		term = basis
	} else {
		term = fmt.Sprintf("%s*%s", formatEigenFloat(coeff, decimalPlaces), basis)
	}
	if sign == "-" {
		return "-" + term
	}
	return term
}

func joinSignedStandaloneTerms(terms []string) string {
	if len(terms) == 0 {
		return "0"
	}
	out := terms[0]
	for i := 1; i < len(terms); i++ {
		if strings.HasPrefix(terms[i], "-") {
			out += " - " + strings.TrimPrefix(terms[i], "-")
		} else {
			out += " + " + terms[i]
		}
	}
	return out
}

func discreteLeastSquaresApproximation(x, y []float64, n int) (*discreteLeastSquaresPolyResult, error) {
	if len(x) == 0 || len(y) == 0 {
		return nil, fmt.Errorf("data vectors must not be empty")
	}
	if len(x) != len(y) {
		return nil, fmt.Errorf("x and y data vectors must have the same length")
	}
	if n < 0 {
		return nil, fmt.Errorf("degree must be non-negative")
	}
	m := len(x)
	if n >= m {
		return nil, fmt.Errorf("degree must satisfy n < number of data points")
	}
	for i := range x {
		for j := i + 1; j < len(x); j++ {
			if math.Abs(x[i]-x[j]) <= 1e-12 {
				return nil, fmt.Errorf("x data points must be distinct")
			}
		}
	}

	powerSums := make([]float64, 2*n+1)
	for p := 0; p <= 2*n; p++ {
		sum := 0.0
		for _, xv := range x {
			sum += math.Pow(xv, float64(p))
		}
		powerSums[p] = sum
	}
	momentSums := make([]float64, n+1)
	for p := 0; p <= n; p++ {
		sum := 0.0
		for i, xv := range x {
			sum += y[i] * math.Pow(xv, float64(p))
		}
		momentSums[p] = sum
	}

	A := make([][]float64, n+1)
	bvec := make([]float64, n+1)
	for j := 0; j <= n; j++ {
		row := make([]float64, n+1)
		for k := 0; k <= n; k++ {
			row[k] = powerSums[j+k]
		}
		A[j] = row
		bvec[j] = momentSums[j]
	}

	coeffs, err := solveLinearSystemFloat(A, bvec)
	if err != nil {
		return nil, err
	}
	errSq := 0.0
	for i, xv := range x {
		diff := y[i] - evalPolynomialFloat(coeffs, xv)
		errSq += diff * diff
	}

	return &discreteLeastSquaresPolyResult{
		Degree: n,
		X:      cloneNumericVector(x),
		Y:      cloneNumericVector(y),
		Coeffs: coeffs,
		Error:  errSq,
	}, nil
}

func evalPolynomialFloat(coeffs []float64, x float64) float64 {
	sum := 0.0
	for i := len(coeffs) - 1; i >= 0; i-- {
		sum = sum*x + coeffs[i]
	}
	return sum
}

func evalTrigLeastSquaresAt(ak, bk []float64, n int, a, b, x float64) float64 {
	z := math.Pi * (x - (a+b)/2) / ((b - a) / 2)
	sum := 0.0
	if len(ak) > 0 {
		sum += ak[0] / 2
	}
	for k := 1; k < n; k++ {
		sum += ak[k] * math.Cos(float64(k)*z)
		if k < len(bk) {
			sum += bk[k] * math.Sin(float64(k)*z)
		}
	}
	if n > 0 && n < len(ak) {
		sum += ak[n] * math.Cos(float64(n)*z)
	}
	return sum
}

func integrateCompositeSimpsonFixed(f func(float64) (float64, error), a, b float64, panels int) (float64, error) {
	if panels <= 0 {
		return 0, fmt.Errorf("panels must be positive")
	}
	if panels%2 != 0 {
		panels++
	}
	h := (b - a) / float64(panels)
	sum0 := 0.0
	sum1 := 0.0
	sum2 := 0.0
	for i := 0; i <= panels; i++ {
		x := a + float64(i)*h
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		switch {
		case i == 0 || i == panels:
			sum0 += fx
		case i%2 == 1:
			sum1 += fx
		default:
			sum2 += fx
		}
	}
	return (h / 3) * (sum0 + 4*sum1 + 2*sum2), nil
}

func rawOrDefault(raw, fallback string) string {
	raw = strings.TrimSpace(raw)
	if raw == "" {
		return fallback
	}
	return raw
}

func ternaryString(cond bool, a, b string) string {
	if cond {
		return a
	}
	return b
}
