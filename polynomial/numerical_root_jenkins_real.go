package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"sort"
)

type numericRealQuadraticFactorResult struct {
	Quotient  []float64
	U         float64
	V         float64
	Remainder [2]float64
}

func isNearlyRealComplexVector(coeffs []complex128, tol float64) bool {
	for _, coeff := range coeffs {
		if math.Abs(imag(coeff)) > tol {
			return false
		}
	}
	return true
}

func complexToRealCoeffVector(coeffs []complex128) []float64 {
	out := make([]float64, len(coeffs))
	for i, coeff := range coeffs {
		out[i] = real(coeff)
	}
	return out
}

func normalizeMonicRealPolynomial(coeffs []float64, tol float64) ([]float64, error) {
	coeffs, err := normalizeNumericPolynomialCoeffs(coeffs)
	if err != nil {
		return nil, err
	}
	lead := coeffs[0]
	if math.Abs(lead) <= tol {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	out := make([]float64, len(coeffs))
	for i := range coeffs {
		out[i] = coeffs[i] / lead
	}
	return out, nil
}

func derivativeRealPolynomial(coeffs []float64) []float64 {
	if len(coeffs) <= 1 {
		return []float64{0}
	}
	n := len(coeffs) - 1
	out := make([]float64, n)
	for i := 0; i < n; i++ {
		out[i] = float64(n-i) * coeffs[i]
	}
	return out
}

func scaleRealPolynomial(coeffs []float64, scale float64) []float64 {
	out := make([]float64, len(coeffs))
	for i, coeff := range coeffs {
		out[i] = scale * coeff
	}
	return out
}

func jenkinsTraubBetaReal(coeffs []float64, tol float64) float64 {
	complexCoeffs := make([]complex128, len(coeffs))
	for i, coeff := range coeffs {
		complexCoeffs[i] = complex(coeff, 0)
	}
	return jenkinsTraubBeta(complexCoeffs, tol)
}

func normalizedEvalReal(coeffs []float64, z complex128, tol float64) (complex128, error) {
	if len(coeffs) == 0 {
		return 0, fmt.Errorf("polynomial must not be empty")
	}
	lead := coeffs[0]
	if math.Abs(lead) <= tol {
		return 0, fmt.Errorf("leading coefficient must be non-zero")
	}
	value, err := hornerEvaluateComplex(coeffs, z)
	if err != nil {
		return 0, err
	}
	return value / complex(lead, 0), nil
}

func realToComplexPolynomial(coeffs []float64) []complex128 {
	out := make([]complex128, len(coeffs))
	for i, coeff := range coeffs {
		out[i] = complex(coeff, 0)
	}
	return out
}

func divideRealPolynomialByQuadratic(coeffs []float64, u, v float64) ([]float64, float64, float64, error) {
	if len(coeffs) < 3 {
		return nil, 0, 0, fmt.Errorf("quadratic division requires degree at least 2")
	}
	work := append([]float64(nil), coeffs...)
	quotient := make([]float64, len(coeffs)-2)
	for i := 0; i < len(quotient); i++ {
		coef := work[i]
		quotient[i] = coef
		work[i+1] -= coef * u
		work[i+2] -= coef * v
	}
	return quotient, work[len(work)-2], work[len(work)-1], nil
}

func quadraticRemainderReal(coeffs []float64, u, v float64) (float64, float64, error) {
	_, a, b, err := divideRealPolynomialByQuadratic(coeffs, u, v)
	return a, b, err
}

func quadraticShiftSolveAB(aP, bP, aK, bK, u, v float64, tol float64) (float64, float64, error) {
	m11 := bP - aP*u
	m12 := aP
	m21 := -aP * v
	m22 := bP
	det := m11*m22 - m12*m21
	if math.Abs(det) <= tol {
		return 0, 0, fmt.Errorf("quadratic shift system is singular")
	}
	A := ((-aK)*m22 - m12*(-bK)) / det
	B := (m11*(-bK) - (-aK)*m21) / det
	return A, B, nil
}

func addLinearTimesPolynomialToK(h, p []float64, A, B float64) []float64 {
	numer := make([]float64, len(p)+1)
	for i := range p {
		numer[i] += A * p[i]
		numer[i+1] += B * p[i]
	}
	for i := range h {
		numer[i+2] += h[i]
	}
	return numer
}

func realQuadraticShiftStep(h, p []float64, u, v, tol float64) ([]float64, error) {
	aP, bP, err := quadraticRemainderReal(p, u, v)
	if err != nil {
		return nil, err
	}
	if math.Abs(aP)+math.Abs(bP) <= tol {
		return nil, fmt.Errorf("quadratic shift is already an approximate factor")
	}
	aK, bK, err := quadraticRemainderReal(h, u, v)
	if err != nil {
		return nil, err
	}
	A, B, err := quadraticShiftSolveAB(aP, bP, aK, bK, u, v, tol)
	if err != nil {
		return nil, err
	}
	numer := addLinearTimesPolynomialToK(h, p, A, B)
	quotient, remA, remB, err := divideRealPolynomialByQuadratic(numer, u, v)
	if err != nil {
		return nil, err
	}
	if math.Abs(remA)+math.Abs(remB) > 1e4*tol*(1+realPolynomialNorm1(numer)) {
		return nil, fmt.Errorf("quadratic shift recurrence lost divisibility")
	}
	return quotient, nil
}

func realPolynomialNorm1(coeffs []float64) float64 {
	acc := 0.0
	for _, coeff := range coeffs {
		acc += math.Abs(coeff)
	}
	return acc
}

func zeroShiftStepReal(h, p []float64, tol float64) ([]float64, error) {
	if len(h) == 0 || len(p) == 0 {
		return nil, fmt.Errorf("zero-shift step requires non-empty polynomials")
	}
	p0 := p[len(p)-1]
	if math.Abs(p0) <= tol {
		return nil, fmt.Errorf("zero-shift step requires non-zero constant term")
	}
	alpha := h[len(h)-1] / p0
	numer := make([]float64, len(p))
	numer[0] = -alpha * p[0]
	for i := 1; i < len(p); i++ {
		var hCoeff float64
		if i-1 < len(h) {
			hCoeff = h[i-1]
		}
		numer[i] = hCoeff - alpha*p[i]
	}
	if math.Abs(numer[len(numer)-1]) > 1e3*tol {
		return nil, fmt.Errorf("zero-shift recurrence lost divisibility at z = 0")
	}
	return append([]float64(nil), numer[:len(numer)-1]...), nil
}

func quadraticShiftSigmaFromK(k, p []float64, u, v, tol float64) (float64, float64, error) {
	k1, err := zeroShiftStepReal(k, p, tol)
	if err != nil {
		return 0, 0, err
	}
	k2, err := zeroShiftStepReal(k1, p, tol)
	if err != nil {
		return 0, 0, err
	}
	a0, b0, err := quadraticRemainderReal(k, u, v)
	if err != nil {
		return 0, 0, err
	}
	a1, b1, err := quadraticRemainderReal(k1, u, v)
	if err != nil {
		return 0, 0, err
	}
	a2, b2, err := quadraticRemainderReal(k2, u, v)
	if err != nil {
		return 0, 0, err
	}
	den := a1*b2 - a2*b1
	if math.Abs(den) <= tol {
		return 0, 0, fmt.Errorf("quadratic sigma update is singular")
	}
	uNext := -(a0*b2 - a2*b0) / den
	vNext := (a0*b1 - a1*b0) / den
	return uNext, vNext, nil
}

func quadraticResidualNorm(p []float64, u, v float64) (float64, error) {
	a, b, err := quadraticRemainderReal(p, u, v)
	if err != nil {
		return 0, err
	}
	return math.Hypot(a, b), nil
}

func quadraticRootsFromUV(u, v float64) (complex128, complex128) {
	disc := complex(u*u-4*v, 0)
	sqrtDisc := cmplx.Sqrt(disc)
	return (-complex(u, 0) + sqrtDisc) / 2, (-complex(u, 0) - sqrtDisc) / 2
}

func quadraticConvergenceTest(values []float64) bool {
	if len(values) < 3 {
		return false
	}
	n := len(values)
	d1 := math.Abs(values[n-2] - values[n-3])
	d2 := math.Abs(values[n-1] - values[n-2])
	return d1 <= 0.5*math.Abs(values[n-3]) && d2 <= 0.5*math.Abs(values[n-2])
}

func extractQuadraticFactorJenkinsTraubReal(p []float64, tol float64, maxIter int) (*numericRealQuadraticFactorResult, error) {
	p, err := normalizeMonicRealPolynomial(p, tol)
	if err != nil {
		return nil, err
	}
	if len(p) < 3 {
		return nil, fmt.Errorf("quadratic factor extraction requires degree at least 2")
	}
	if len(p) == 3 {
		return &numericRealQuadraticFactorResult{
			Quotient:  []float64{1},
			U:         p[1],
			V:         p[2],
			Remainder: [2]float64{0, 0},
		}, nil
	}

	const stage1Iterations = 5
	n := len(p) - 1
	kBase := scaleRealPolynomial(derivativeRealPolynomial(p), 1/float64(n))
	for i := 0; i < stage1Iterations; i++ {
		kBase, err = zeroShiftStepReal(kBase, p, tol)
		if err != nil {
			return nil, err
		}
	}

	beta := 0.95 * jenkinsTraubBetaReal(p, tol)
	if beta <= tol {
		return nil, fmt.Errorf("Jenkins-Traub real quadratic shift requires non-zero beta")
	}

	for restart := 0; restart < 12; restart++ {
		angle := (49.0 + 94.0*float64(restart)) * math.Pi / 180.0
		uFixed := -2 * beta * math.Cos(angle)
		vFixed := beta * beta
		s1Fixed, _ := quadraticRootsFromUV(uFixed, vFixed)
		kFixed := append([]float64(nil), kBase...)
		tValues := make([]float64, 0, maxIter+1)
		vValues := make([]float64, 0, maxIter+1)
		var uStage3, vStage3 float64
		stage2Passed := false

		for iter := 0; iter < maxIter; iter++ {
			kFixed, err = realQuadraticShiftStep(kFixed, p, uFixed, vFixed, tol)
			if err != nil {
				break
			}
			kVal, err := normalizedEvalReal(kFixed, s1Fixed, tol)
			if err != nil || cmplx.Abs(kVal) <= tol {
				break
			}
			pVal, err := hornerEvaluateComplex(p, s1Fixed)
			if err != nil {
				break
			}
			tValues = append(tValues, real(s1Fixed-pVal/kVal))
			uCand, vCand, err := quadraticShiftSigmaFromK(kFixed, p, uFixed, vFixed, tol)
			if err != nil {
				break
			}
			uStage3, vStage3 = uCand, vCand
			vValues = append(vValues, vCand)
			if quadraticConvergenceTest(tValues) || quadraticConvergenceTest(vValues) {
				stage2Passed = true
				break
			}
		}
		if !stage2Passed && len(vValues) > 0 {
			stage2Passed = true
		}
		if !stage2Passed {
			continue
		}

		kVar := append([]float64(nil), kFixed...)
		currentU, currentV := uStage3, vStage3
		for iter := 0; iter < maxIter; iter++ {
			residual, err := quadraticResidualNorm(p, currentU, currentV)
			if err != nil {
				break
			}
			if residual <= 1e3*tol*(1+realPolynomialNorm1(p)) {
				quotient, remA, remB, err := divideRealPolynomialByQuadratic(p, currentU, currentV)
				if err != nil {
					break
				}
				return &numericRealQuadraticFactorResult{
					Quotient:  trimLeadingRealPolynomial(quotient, tol),
					U:         currentU,
					V:         currentV,
					Remainder: [2]float64{remA, remB},
				}, nil
			}
			kVar, err = realQuadraticShiftStep(kVar, p, currentU, currentV, tol)
			if err != nil {
				break
			}
			nextU, nextV, err := quadraticShiftSigmaFromK(kVar, p, currentU, currentV, tol)
			if err != nil {
				break
			}
			if math.Abs(nextU-currentU) <= tol && math.Abs(nextV-currentV) <= tol {
				currentU, currentV = nextU, nextV
				continue
			}
			currentU, currentV = nextU, nextV
		}
	}
	return nil, fmt.Errorf("Jenkins-Traub real quadratic-shift specialization failed after N0 iterations, N0 = %d", maxIter)
}

func trimLeadingRealPolynomial(coeffs []float64, tol float64) []float64 {
	start := 0
	for start < len(coeffs)-1 && math.Abs(coeffs[start]) <= tol {
		start++
	}
	out := make([]float64, len(coeffs)-start)
	copy(out, coeffs[start:])
	return out
}

func jenkinsTraubRootsPolynomialReal(coeffs []float64, tol float64, maxIter int) (*numericAllComplexRootsResult, error) {
	p, err := normalizeMonicRealPolynomial(coeffs, tol)
	if err != nil {
		return nil, err
	}
	original := append([]float64(nil), p...)
	roots := make([]complex128, 0, len(p)-1)
	totalIterations := 0
	for len(p) > 1 {
		if math.Abs(p[len(p)-1]) <= tol {
			roots = append(roots, 0)
			p = trimLeadingRealPolynomial(p[:len(p)-1], tol)
			continue
		}
		switch len(p) {
		case 2:
			roots = append(roots, complex(-p[1]/p[0], 0))
			p = []float64{1}
			continue
		case 3:
			r1, r2 := quadraticRootsFromUV(p[1]/p[0], p[2]/p[0])
			roots = append(roots, r1, r2)
			p = []float64{1}
			continue
		}
		factor, err := extractQuadraticFactorJenkinsTraubReal(p, tol, maxIter)
		if err != nil {
			return nil, err
		}
		r1, r2 := quadraticRootsFromUV(factor.U, factor.V)
		roots = append(roots, r1, r2)
		p = factor.Quotient
		totalIterations += maxIter
	}
	sort.Slice(roots, func(i, j int) bool {
		if math.Abs(real(roots[i])-real(roots[j])) > 1e-12 {
			return real(roots[i]) < real(roots[j])
		}
		return imag(roots[i]) < imag(roots[j])
	})
	maxResidual := 0.0
	for _, root := range roots {
		if residual := cmplx.Abs(evalComplexPolynomial(realToComplexPolynomial(original), root)); residual > maxResidual {
			maxResidual = residual
		}
	}
	return &numericAllComplexRootsResult{
		Roots:         roots,
		MaxResidual:   maxResidual,
		MaxCorrection: tol,
		Iterations:    totalIterations,
	}, nil
}
