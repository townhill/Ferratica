package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
)

func GraeffeSquareString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	iters := 1
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: graeffe_square(coeffs[, k])")
	}
	if len(optArgs) == 1 {
		iters, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid iteration count: %w", err)
		}
	}
	out, err := graeffeSquare(coeffs, iters)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{coeffs = %s, iterations = %d}", formatComplexVectorString(out, decimalPlaces), iters), nil
}

func GraeffeModuliString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	iters := 4
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: graeffe_moduli(coeffs[, k])")
	}
	if len(optArgs) == 1 {
		iters, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid iteration count: %w", err)
		}
	}
	transformed, err := graeffeSquare(coeffs, iters)
	if err != nil {
		return "", err
	}
	moduli := graeffeModuliFromCoeffs(transformed, iters)
	return fmt.Sprintf("{moduli = %s, coeffs = %s, iterations = %d}",
		formatNumericVectorString(moduli, decimalPlaces),
		formatComplexVectorString(transformed, decimalPlaces),
		iters,
	), nil
}

func graeffeSquare(coeffsDesc []complex128, iterations int) ([]complex128, error) {
	if len(coeffsDesc) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	if cmplx.Abs(coeffsDesc[0]) == 0 {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	current := append([]complex128(nil), coeffsDesc...)
	for i := 0; i < iterations; i++ {
		next, err := graeffeStep(current)
		if err != nil {
			return nil, err
		}
		current = next
	}
	return current, nil
}

func graeffeStep(coeffsDesc []complex128) ([]complex128, error) {
	n := len(coeffsDesc) - 1
	if n < 1 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	aAsc := reverseComplexSlice(coeffsDesc)
	even := make([]complex128, 0, (len(aAsc)+1)/2)
	odd := make([]complex128, 0, len(aAsc)/2)
	for i, coeff := range aAsc {
		if i%2 == 0 {
			even = append(even, coeff)
		} else {
			odd = append(odd, coeff)
		}
	}
	evenSq := convolveComplex(even, even)
	oddSq := convolveComplex(odd, odd)
	qAsc := make([]complex128, n+1)
	for i := range qAsc {
		if i < len(evenSq) {
			qAsc[i] += evenSq[i]
		}
		if i > 0 && i-1 < len(oddSq) {
			qAsc[i] -= oddSq[i-1]
		}
	}
	if n%2 == 1 {
		for i := range qAsc {
			qAsc[i] = -qAsc[i]
		}
	}
	qDesc := trimLeadingZeroComplexDesc(reverseComplexSlice(qAsc))
	if len(qDesc) == 0 || cmplx.Abs(qDesc[0]) == 0 {
		return nil, fmt.Errorf("Graeffe step produced a zero leading coefficient")
	}
	scale := 0.0
	for _, coeff := range qDesc {
		if absCoeff := cmplx.Abs(coeff); absCoeff > scale {
			scale = absCoeff
		}
	}
	if scale > 1e50 || (scale > 0 && scale < 1e-50) {
		for i := range qDesc {
			qDesc[i] /= complex(scale, 0)
		}
	}
	return qDesc, nil
}

func graeffeModuliFromCoeffs(coeffsDesc []complex128, iterations int) []float64 {
	if iterations < 0 {
		iterations = 0
	}
	power := math.Exp2(float64(iterations))
	moduli := make([]float64, 0, len(coeffsDesc)-1)
	for i := 1; i < len(coeffsDesc); i++ {
		num := cmplx.Abs(coeffsDesc[i])
		den := cmplx.Abs(coeffsDesc[i-1])
		if num == 0 || den == 0 {
			moduli = append(moduli, 0)
			continue
		}
		moduli = append(moduli, math.Pow(num/den, 1/power))
	}
	return moduli
}

func convolveComplex(a, b []complex128) []complex128 {
	out := make([]complex128, len(a)+len(b)-1)
	for i, av := range a {
		for j, bv := range b {
			out[i+j] += av * bv
		}
	}
	return out
}
