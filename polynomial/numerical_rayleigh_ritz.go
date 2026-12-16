package polynomial

import (
	"fmt"
	"math"
)

type numericRayleighRitzResult struct {
	Nodes        []float64
	Intervals    []float64
	Coefficients []float64
	Values       []float64
}

func RayleighRitzCubicSplineString(pRaw, qRaw, fRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: rayleigh_ritz_cubic_spline(p, q, f, n[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	p, err := compileNumericFunction1D(pRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid p(%s): %w", variable, err)
	}
	q, err := compileNumericFunction1D(qRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid q(%s): %w", variable, err)
	}
	f, err := compileNumericFunction1D(fRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid f(%s): %w", variable, err)
	}
	res, err := cubicSplineRayleighRitz(p, q, f, n)
	if err != nil {
		return "", err
	}
	return formatRayleighRitzResultString(res, decimalPlaces), nil
}

func RayleighRitzLinearString(pRaw, qRaw, fRaw, nodesRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: rayleigh_ritz_linear(p, q, f, nodes[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	nodes, err := parseNumericVectorLiteral(nodesRaw)
	if err != nil {
		return "", fmt.Errorf("invalid nodes: %w", err)
	}
	p, err := compileNumericFunction1D(pRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid p(%s): %w", variable, err)
	}
	q, err := compileNumericFunction1D(qRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid q(%s): %w", variable, err)
	}
	f, err := compileNumericFunction1D(fRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid f(%s): %w", variable, err)
	}
	res, err := piecewiseLinearRayleighRitz(p, q, f, nodes)
	if err != nil {
		return "", err
	}
	return formatRayleighRitzResultString(res, decimalPlaces), nil
}

func piecewiseLinearRayleighRitz(
	p, q, f func(float64) (float64, error),
	nodes []float64,
) (*numericRayleighRitzResult, error) {
	if p == nil || q == nil || f == nil {
		return nil, fmt.Errorf("coefficient functions must not be nil")
	}
	if len(nodes) < 3 {
		return nil, fmt.Errorf("nodes must include at least one interior point")
	}
	if absFloat64(nodes[0]) > 1e-12 || absFloat64(nodes[len(nodes)-1]-1) > 1e-12 {
		return nil, fmt.Errorf("nodes must start at 0 and end at 1")
	}
	for i := 1; i < len(nodes); i++ {
		if !(nodes[i] > nodes[i-1]) {
			return nil, fmt.Errorf("nodes must be strictly increasing")
		}
	}

	n := len(nodes) - 2
	h := make([]float64, len(nodes)-1)
	for i := range h {
		h[i] = nodes[i+1] - nodes[i]
	}

	alpha := make([]float64, n)
	beta := make([]float64, n-1)
	rhs := make([]float64, n)

	for i := 1; i <= n; i++ {
		left := nodes[i-1]
		center := nodes[i]
		right := nodes[i+1]
		q2, err := simpsonIntegrate(left, center, rayleighRitzPanels, func(x float64) (float64, error) {
			qv, err := q(x)
			if err != nil {
				return 0, err
			}
			return ((x - left) * (x - left) / (h[i-1] * h[i-1])) * qv, nil
		})
		if err != nil {
			return nil, fmt.Errorf("Q2_%d: %w", i, err)
		}
		q3, err := simpsonIntegrate(center, right, rayleighRitzPanels, func(x float64) (float64, error) {
			qv, err := q(x)
			if err != nil {
				return 0, err
			}
			return ((right - x) * (right - x) / (h[i] * h[i])) * qv, nil
		})
		if err != nil {
			return nil, fmt.Errorf("Q3_%d: %w", i, err)
		}
		q4i, err := simpsonIntegrate(left, center, rayleighRitzPanels, func(x float64) (float64, error) {
			pv, err := p(x)
			if err != nil {
				return 0, err
			}
			return pv / (h[i-1] * h[i-1]), nil
		})
		if err != nil {
			return nil, fmt.Errorf("Q4_%d: %w", i, err)
		}
		q4ip1, err := simpsonIntegrate(center, right, rayleighRitzPanels, func(x float64) (float64, error) {
			pv, err := p(x)
			if err != nil {
				return 0, err
			}
			return pv / (h[i] * h[i]), nil
		})
		if err != nil {
			return nil, fmt.Errorf("Q4_%d: %w", i+1, err)
		}
		q5, err := simpsonIntegrate(left, center, rayleighRitzPanels, func(x float64) (float64, error) {
			fv, err := f(x)
			if err != nil {
				return 0, err
			}
			return ((x - left) / h[i-1]) * fv, nil
		})
		if err != nil {
			return nil, fmt.Errorf("Q5_%d: %w", i, err)
		}
		q6, err := simpsonIntegrate(center, right, rayleighRitzPanels, func(x float64) (float64, error) {
			fv, err := f(x)
			if err != nil {
				return 0, err
			}
			return ((right - x) / h[i]) * fv, nil
		})
		if err != nil {
			return nil, fmt.Errorf("Q6_%d: %w", i, err)
		}
		alpha[i-1] = q4i + q4ip1 + q2 + q3
		rhs[i-1] = q5 + q6
		if i <= n-1 {
			q1, err := simpsonIntegrate(center, right, rayleighRitzPanels, func(x float64) (float64, error) {
				qv, err := q(x)
				if err != nil {
					return 0, err
				}
				return ((right - x) * (x - center) / (h[i] * h[i])) * qv, nil
			})
			if err != nil {
				return nil, fmt.Errorf("Q1_%d: %w", i, err)
			}
			beta[i-1] = q1 - q4ip1
		}
	}

	coeffs, err := solveSymmetricTridiagonal(alpha, beta, rhs)
	if err != nil {
		return nil, err
	}
	values := make([]float64, len(nodes))
	copy(values[1:], coeffs)
	return &numericRayleighRitzResult{
		Nodes:        append([]float64(nil), nodes...),
		Intervals:    h,
		Coefficients: coeffs,
		Values:       values,
	}, nil
}

func cubicSplineRayleighRitz(
	p, q, f func(float64) (float64, error),
	n int,
) (*numericRayleighRitzResult, error) {
	if p == nil || q == nil || f == nil {
		return nil, fmt.Errorf("coefficient functions must not be nil")
	}
	if n < 1 {
		return nil, fmt.Errorf("n must be at least 1")
	}
	h := 1.0 / float64(n+1)
	nodes := make([]float64, n+2)
	for i := range nodes {
		nodes[i] = float64(i) * h
	}
	size := n + 2
	A := make([][]float64, size)
	for i := range A {
		A[i] = make([]float64, size)
	}
	b := make([]float64, size)
	for i := 0; i <= n+1; i++ {
		for j := i; j <= minInt(i+3, n+1); j++ {
			L := math.Max(0, float64(j-2)*h)
			U := math.Min(1, float64(i+2)*h)
			if !(U > L) {
				continue
			}
			val, err := simpsonIntegrate(L, U, rayleighRitzCubicPanels, func(x float64) (float64, error) {
				pi, err := p(x)
				if err != nil {
					return 0, err
				}
				qi, err := q(x)
				if err != nil {
					return 0, err
				}
				phiI := cubicSplineBasis(i, n, h, x)
				phiJ := cubicSplineBasis(j, n, h, x)
				dphiI := cubicSplineBasisDerivative(i, n, h, x)
				dphiJ := cubicSplineBasisDerivative(j, n, h, x)
				return pi*dphiI*dphiJ + qi*phiI*phiJ, nil
			})
			if err != nil {
				return nil, fmt.Errorf("a_%d,%d: %w", i, j, err)
			}
			A[i][j] = val
			A[j][i] = val
		}
		L := math.Max(0, float64(i-2)*h)
		U := math.Min(1, float64(i+2)*h)
		val, err := simpsonIntegrate(L, U, rayleighRitzCubicPanels, func(x float64) (float64, error) {
			fv, err := f(x)
			if err != nil {
				return 0, err
			}
			return fv * cubicSplineBasis(i, n, h, x), nil
		})
		if err != nil {
			return nil, fmt.Errorf("b_%d: %w", i, err)
		}
		b[i] = val
	}
	coeffs, err := solveLinearSystemFloat(A, b)
	if err != nil {
		return nil, err
	}
	values := make([]float64, len(nodes))
	for k, x := range nodes {
		total := 0.0
		for i := range coeffs {
			total += coeffs[i] * cubicSplineBasis(i, n, h, x)
		}
		values[k] = total
	}
	return &numericRayleighRitzResult{
		Nodes:        nodes,
		Intervals:    makeUniformIntervals(len(nodes)-1, h),
		Coefficients: coeffs,
		Values:       values,
	}, nil
}

const rayleighRitzPanels = 64
const rayleighRitzCubicPanels = 1024

func solveSymmetricTridiagonal(alpha, beta, rhs []float64) ([]float64, error) {
	n := len(alpha)
	if n == 0 {
		return nil, fmt.Errorf("symmetric tridiagonal system must not be empty")
	}
	if len(rhs) != n {
		return nil, fmt.Errorf("rhs length mismatch")
	}
	if n == 1 {
		if absFloat64(alpha[0]) <= 1e-14 {
			return nil, fmt.Errorf("singular symmetric tridiagonal system")
		}
		return []float64{rhs[0] / alpha[0]}, nil
	}
	if len(beta) != n-1 {
		return nil, fmt.Errorf("off-diagonal length mismatch")
	}

	aDiag := make([]float64, n)
	zeta := make([]float64, n-1)
	z := make([]float64, n)
	aDiag[0] = alpha[0]
	if absFloat64(aDiag[0]) <= 1e-14 {
		return nil, fmt.Errorf("singular symmetric tridiagonal system")
	}
	zeta[0] = beta[0] / alpha[0]
	z[0] = rhs[0] / aDiag[0]
	for i := 1; i <= n-2; i++ {
		aDiag[i] = alpha[i] - beta[i-1]*zeta[i-1]
		if absFloat64(aDiag[i]) <= 1e-14 {
			return nil, fmt.Errorf("singular symmetric tridiagonal system")
		}
		zeta[i] = beta[i] / aDiag[i]
		z[i] = (rhs[i] - beta[i-1]*z[i-1]) / aDiag[i]
	}
	aDiag[n-1] = alpha[n-1] - beta[n-2]*zeta[n-2]
	if absFloat64(aDiag[n-1]) <= 1e-14 {
		return nil, fmt.Errorf("singular symmetric tridiagonal system")
	}
	z[n-1] = (rhs[n-1] - beta[n-2]*z[n-2]) / aDiag[n-1]

	c := make([]float64, n)
	c[n-1] = z[n-1]
	for i := n - 2; i >= 0; i-- {
		c[i] = z[i] - zeta[i]*c[i+1]
	}
	return c, nil
}

func formatRayleighRitzResultString(res *numericRayleighRitzResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{nodes = %s, h = %s, c = %s, values = %s}",
		formatNumericVectorString(res.Nodes, decimalPlaces),
		formatNumericVectorString(res.Intervals, decimalPlaces),
		formatNumericVectorString(res.Coefficients, decimalPlaces),
		formatNumericVectorString(res.Values, decimalPlaces),
	)
}

func absFloat64(v float64) float64 {
	if v < 0 {
		return -v
	}
	return v
}

func makeUniformIntervals(n int, h float64) []float64 {
	out := make([]float64, n)
	for i := range out {
		out[i] = h
	}
	return out
}

func splineS(x float64) float64 {
	switch {
	case x <= -2:
		return 0
	case x <= -1:
		return 0.25 * math.Pow(2+x, 3)
	case x <= 0:
		return 0.25 * (math.Pow(2+x, 3) - 4*math.Pow(1+x, 3))
	case x <= 1:
		return 0.25 * (math.Pow(2-x, 3) - 4*math.Pow(1-x, 3))
	case x <= 2:
		return 0.25 * math.Pow(2-x, 3)
	default:
		return 0
	}
}

func splineSDerivative(x float64) float64 {
	switch {
	case x <= -2:
		return 0
	case x <= -1:
		return 0.75 * math.Pow(2+x, 2)
	case x <= 0:
		return 0.75 * (math.Pow(2+x, 2) - 4*math.Pow(1+x, 2))
	case x <= 1:
		return 0.75 * (-math.Pow(2-x, 2) + 4*math.Pow(1-x, 2))
	case x <= 2:
		return -0.75 * math.Pow(2-x, 2)
	default:
		return 0
	}
}

func cubicSplineBasis(i, n int, h, x float64) float64 {
	switch {
	case i == 0:
		return splineS(x/h) - 4*splineS((x+h)/h)
	case i == 1:
		return splineS((x-h)/h) - splineS((x+h)/h)
	case 2 <= i && i <= n-1:
		return splineS((x - float64(i)*h) / h)
	case i == n:
		return splineS((x-float64(n)*h)/h) - splineS((x-float64(n+2)*h)/h)
	case i == n+1:
		return splineS((x-float64(n+1)*h)/h) - 4*splineS((x-float64(n+2)*h)/h)
	default:
		return 0
	}
}

func cubicSplineBasisDerivative(i, n int, h, x float64) float64 {
	scale := 1 / h
	switch {
	case i == 0:
		return scale * (splineSDerivative(x/h) - 4*splineSDerivative((x+h)/h))
	case i == 1:
		return scale * (splineSDerivative((x-h)/h) - splineSDerivative((x+h)/h))
	case 2 <= i && i <= n-1:
		return scale * splineSDerivative((x-float64(i)*h)/h)
	case i == n:
		return scale * (splineSDerivative((x-float64(n)*h)/h) - splineSDerivative((x-float64(n+2)*h)/h))
	case i == n+1:
		return scale * (splineSDerivative((x-float64(n+1)*h)/h) - 4*splineSDerivative((x-float64(n+2)*h)/h))
	default:
		return 0
	}
}

func simpsonIntegrate(a, b float64, panels int, f func(float64) (float64, error)) (float64, error) {
	if !(b > a) {
		return 0, fmt.Errorf("expected integration interval with b > a")
	}
	if panels < 2 {
		panels = 2
	}
	if panels%2 != 0 {
		panels++
	}
	h := (b - a) / float64(panels)
	sumOdd := 0.0
	sumEven := 0.0
	fa, err := f(a)
	if err != nil {
		return 0, err
	}
	fb, err := f(b)
	if err != nil {
		return 0, err
	}
	for i := 1; i < panels; i++ {
		x := a + float64(i)*h
		fx, err := f(x)
		if err != nil {
			return 0, err
		}
		if i%2 == 0 {
			sumEven += fx
		} else {
			sumOdd += fx
		}
	}
	return (h / 3) * (fa + fb + 4*sumOdd + 2*sumEven), nil
}
