package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"sort"
)

type numericBairstowFactorResult struct {
	Quotient      []float64
	U             float64
	V             float64
	RemainderR    float64
	RemainderS    float64
	MaxCorrection float64
	Iterations    int
	Roots         []complex128
}

func bairstowRootsPolynomial(coeffsDesc []float64, u0, v0, tol float64, maxIter int) (*numericAllComplexRootsResult, error) {
	if len(coeffsDesc) < 3 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 2")
	}
	if coeffsDesc[0] == 0 {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	current := trimLeadingRealPolynomial(append([]float64(nil), coeffsDesc...), tol)
	roots := make([]complex128, 0, len(current)-1)
	totalIterations := 0
	maxCorrection := 0.0
	u := u0
	v := v0
	for len(current) > 3 {
		factor, err := bairstowExtractQuadraticFactor(current, u, v, tol, maxIter)
		if err != nil {
			return nil, err
		}
		current = factor.Quotient
		roots = append(roots, factor.Roots...)
		totalIterations += factor.Iterations
		if factor.MaxCorrection > maxCorrection {
			maxCorrection = factor.MaxCorrection
		}
		u, v = factor.U, factor.V
	}
	switch len(current) {
	case 3:
		roots = append(roots, quadraticRootsRealMonic(current[1]/current[0], current[2]/current[0])...)
	case 2:
		roots = append(roots, complex(-current[1]/current[0], 0))
	default:
		return nil, fmt.Errorf("unexpected deflated polynomial degree")
	}
	sort.Slice(roots, func(i, j int) bool {
		if math.Abs(real(roots[i])-real(roots[j])) > 1e-12 {
			return real(roots[i]) < real(roots[j])
		}
		return imag(roots[i]) < imag(roots[j])
	})
	maxResidual := 0.0
	for _, root := range roots {
		value, err := hornerEvaluateComplex(coeffsDesc, root)
		if err != nil {
			return nil, err
		}
		if residual := cmplx.Abs(value); residual > maxResidual {
			maxResidual = residual
		}
	}
	return &numericAllComplexRootsResult{
		Roots:         roots,
		MaxResidual:   maxResidual,
		MaxCorrection: maxCorrection,
		Iterations:    totalIterations,
	}, nil
}

func bairstowExtractQuadraticFactor(coeffsDesc []float64, u0, v0, tol float64, maxIter int) (*numericBairstowFactorResult, error) {
	if len(coeffsDesc) < 3 {
		return nil, fmt.Errorf("Bairstow requires a real polynomial of degree at least 2")
	}
	scale := realPolynomialNorm1(coeffsDesc)
	if scale == 0 {
		scale = 1
	}
	aAsc := reverseFloatSlice(coeffsDesc)
	u := u0
	v := v0
	bestResidual := math.Inf(1)
	bestU := u
	bestV := v
	bestR := 0.0
	bestS := 0.0
	var bestQDesc []float64
	for iter := 1; iter <= maxIter; iter++ {
		b, du, dv := bairstowRecurrences(aAsc, u, v)
		r, s := b[1], b[0]
		residual := math.Max(math.Abs(r), math.Abs(s))
		quotDesc := reverseFloatSlice(b[2:])
		if residual < bestResidual {
			bestResidual = residual
			bestU = u
			bestV = v
			bestR = r
			bestS = s
			bestQDesc = append([]float64(nil), quotDesc...)
		}
		j11, j12 := du[1], dv[1]
		j21, j22 := du[0], dv[0]
		det := j11*j22 - j12*j21
		if math.Abs(det) <= tol*math.Max(1, math.Abs(j11)+math.Abs(j12)+math.Abs(j21)+math.Abs(j22)) {
			u += 0.125 + 0.125*math.Copysign(1, 1+u)
			v += 0.125 + 0.125*math.Copysign(1, 1+v)
			continue
		}
		duStep := (-r*j22 + j12*s) / det
		dvStep := (-j11*s + r*j21) / det
		u += duStep
		v += dvStep
		maxStep := math.Max(math.Abs(duStep), math.Abs(dvStep))
		if residual <= tol*scale && maxStep <= math.Max(tol, math.Sqrt(tol)) {
			return &numericBairstowFactorResult{
				Quotient:      trimLeadingRealPolynomial(quotDesc, tol),
				U:             u,
				V:             v,
				RemainderR:    r,
				RemainderS:    s,
				MaxCorrection: maxStep,
				Iterations:    iter,
				Roots:         quadraticRootsRealMonic(u, v),
			}, nil
		}
	}
	if bestQDesc != nil && bestResidual <= 100*tol*scale {
		return &numericBairstowFactorResult{
			Quotient:      trimLeadingRealPolynomial(bestQDesc, tol),
			U:             bestU,
			V:             bestV,
			RemainderR:    bestR,
			RemainderS:    bestS,
			MaxCorrection: 0,
			Iterations:    maxIter,
			Roots:         quadraticRootsRealMonic(bestU, bestV),
		}, nil
	}
	return nil, fmt.Errorf("Bairstow failed after N0 iterations, N0 = %d", maxIter)
}

func bairstowRecurrences(aAsc []float64, u, v float64) ([]float64, []float64, []float64) {
	n := len(aAsc) - 1
	b := make([]float64, n+1)
	du := make([]float64, n+1)
	dv := make([]float64, n+1)
	b[n] = aAsc[n]
	if n == 0 {
		return b, du, dv
	}
	b[n-1] = aAsc[n-1] - u*b[n]
	du[n-1] = -b[n]
	dv[n-1] = 0
	for i := n - 2; i >= 0; i-- {
		b[i] = aAsc[i] - u*b[i+1] - v*b[i+2]
		du[i] = -b[i+1] - u*du[i+1] - v*du[i+2]
		dv[i] = -b[i+2] - u*dv[i+1] - v*dv[i+2]
	}
	return b, du, dv
}

func reverseFloatSlice(v []float64) []float64 {
	out := make([]float64, len(v))
	for i := range v {
		out[len(v)-1-i] = v[i]
	}
	return out
}

func quadraticRootsRealMonic(u, v float64) []complex128 {
	discriminant := complex(u*u-4*v, 0)
	sqrtDisc := cmplx.Sqrt(discriminant)
	return []complex128{
		(-complex(u, 0) - sqrtDisc) / 2,
		(-complex(u, 0) + sqrtDisc) / 2,
	}
}
