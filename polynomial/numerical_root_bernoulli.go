package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
)

type numericBernoulliResult struct {
	Root       complex128
	Ratio      complex128
	Iterations int
}

type numericQDResult struct {
	G          []complex128
	F          []complex128
	Iterations int
}

type numericLehmerSchurResult struct {
	ValuesAtZero []float64
	Status       string
}

func BernoulliRootString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := bernoulliDominantRoot(coeffs, tol, maxIter)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{root = %s, ratio = %s, iterations = %d}",
		formatComplexFloat(res.Root, decimalPlaces),
		formatComplexFloat(res.Ratio, decimalPlaces),
		res.Iterations,
	), nil
}

func QDRootsString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	maxIter := 20
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: qd_roots(coeffs[, N])")
	}
	if len(optArgs) == 1 {
		maxIter, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid iteration count: %w", err)
		}
	}
	res, err := qdRoots(coeffs, maxIter)
	if err != nil {
		return "", err
	}
	estimates := append([]complex128(nil), res.G...)
	if len(estimates) > 1 {
		for i, j := 0, len(estimates)-1; i < j; i, j = i+1, j-1 {
			estimates[i], estimates[j] = estimates[j], estimates[i]
		}
	}
	return fmt.Sprintf("{root_estimates = %s, q = %s, iterations = %d}",
		formatComplexVectorString(estimates, decimalPlaces),
		formatComplexVectorString(res.F, decimalPlaces),
		res.Iterations,
	), nil
}

func LehmerSchurString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol := math.Pow(10, -float64(min(decimalPlaces, 12)))
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: lehmer_schur(coeffs[, tol])")
	}
	if len(optArgs) == 1 {
		tol, err = parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid tolerance: %w", err)
		}
	}
	res, err := lehmerSchurTransform(coeffs, tol)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{T0 = %s, status = %s}",
		formatNumericVectorString(res.ValuesAtZero, decimalPlaces),
		res.Status,
	), nil
}

func bernoulliDominantRoot(coeffs []complex128, tol float64, maxIter int) (*numericBernoulliResult, error) {
	n := len(coeffs) - 1
	if n < 1 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	lead := coeffs[0]
	if cmplx.Abs(lead) == 0 {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	if n == 1 {
		root := -coeffs[1] / coeffs[0]
		return &numericBernoulliResult{Root: root, Ratio: root, Iterations: 0}, nil
	}
	x := make([]complex128, n)
	x[n-1] = 1
	prevRatio := complex(0, 0)
	for iter := 1; iter <= maxIter; iter++ {
		next := complex(0, 0)
		for j := 1; j <= n; j++ {
			next -= coeffs[j] * x[n-j]
		}
		next /= lead
		ratio := next / x[n-1]
		copy(x, x[1:])
		x[n-1] = next
		maxAbs := 0.0
		for _, v := range x {
			if a := cmplx.Abs(v); a > maxAbs {
				maxAbs = a
			}
		}
		if maxAbs > 1e100 || (maxAbs > 0 && maxAbs < 1e-100) {
			for i := range x {
				x[i] /= complex(maxAbs, 0)
			}
		}
		if iter > 1 && cmplx.Abs(ratio-prevRatio) <= tol {
			return &numericBernoulliResult{Root: ratio, Ratio: ratio, Iterations: iter}, nil
		}
		prevRatio = ratio
	}
	return &numericBernoulliResult{Root: prevRatio, Ratio: prevRatio, Iterations: maxIter}, nil
}

func qdRoots(coeffs []complex128, maxIter int) (*numericQDResult, error) {
	n := len(coeffs) - 1
	if n < 1 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	for i := 0; i < n; i++ {
		if cmplx.Abs(coeffs[i]) == 0 {
			return nil, fmt.Errorf("qd method requires non-zero adjacent coefficients in the starting ratios")
		}
	}
	F := make([]complex128, n+2)
	G := make([]complex128, n+1)
	for k := 1; k <= n; k++ {
		G[k] = -coeffs[k] / coeffs[k-1]
	}
	for k := 2; k <= n; k++ {
		F[k] = coeffs[k] / coeffs[k-1]
	}
	for iter := 0; iter < maxIter; iter++ {
		nextF := make([]complex128, n+2)
		nextG := make([]complex128, n+1)
		nextG[1] = G[1] + F[2]
		for k := 2; k <= n; k++ {
			denom := G[k-1] + F[k]
			if cmplx.Abs(denom) == 0 {
				return nil, fmt.Errorf("qd method encountered a zero denominator")
			}
			nextF[k] = F[k] * (G[k] + F[k+1]) / denom
			nextG[k] = G[k] + F[k+1] - nextF[k]
		}
		F, G = nextF, nextG
	}
	return &numericQDResult{
		G:          append([]complex128(nil), G[1:]...),
		F:          append([]complex128(nil), F[2:n+1]...),
		Iterations: maxIter,
	}, nil
}

func lehmerSchurTransform(coeffsDesc []complex128, tol float64) (*numericLehmerSchurResult, error) {
	p := reverseComplexSliceBernoulli(coeffsDesc)
	values := make([]float64, 0, len(p))
	status := "inconclusive"
	for len(p) > 1 {
		t0 := cmplx.Abs(p[0])*cmplx.Abs(p[0]) - cmplx.Abs(p[len(p)-1])*cmplx.Abs(p[len(p)-1])
		values = append(values, t0)
		if t0 < -tol {
			status = "has_root_in_unit_disc"
			return &numericLehmerSchurResult{ValuesAtZero: values, Status: status}, nil
		}
		pStar := reverseConjugateComplexSlice(p)
		next := make([]complex128, len(p))
		c0Bar := cmplx.Conj(p[0])
		cn := p[len(p)-1]
		for i := range p {
			next[i] = c0Bar*p[i] - cn*pStar[i]
		}
		p = trimTrailingNearZeroComplex(next, tol)
		if len(p) == 0 {
			break
		}
	}
	if len(values) > 0 {
		allPositive := true
		for _, v := range values {
			if v <= tol {
				allPositive = false
				break
			}
		}
		if allPositive {
			status = "no_root_in_unit_disc"
		}
	}
	return &numericLehmerSchurResult{ValuesAtZero: values, Status: status}, nil
}

func reverseComplexSliceBernoulli(v []complex128) []complex128 {
	out := make([]complex128, len(v))
	for i := range v {
		out[len(v)-1-i] = v[i]
	}
	return out
}

func reverseConjugateComplexSlice(v []complex128) []complex128 {
	out := make([]complex128, len(v))
	for i := range v {
		out[len(v)-1-i] = cmplx.Conj(v[i])
	}
	return out
}

func trimTrailingNearZeroComplex(v []complex128, tol float64) []complex128 {
	end := len(v)
	for end > 0 && cmplx.Abs(v[end-1]) <= tol {
		end--
	}
	out := append([]complex128(nil), v[:end]...)
	if len(out) == 0 {
		return out
	}
	for len(out) > 1 && cmplx.Abs(out[len(out)-1]) <= tol {
		out = out[:len(out)-1]
	}
	return out
}
