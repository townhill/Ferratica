package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
)

type numericPanMultipointResult struct {
	Points []complex128
	Values []complex128
	Delta  complex128
	Gamma  float64
	Q      float64
	L      int
}

func PanMultipointString(coeffsRaw, pointsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: pan_multipoint(coeffs, points[, eps])")
	}
	eps := 1e-8
	if len(optArgs) == 1 {
		v, err := parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid epsilon: %w", err)
		}
		if v <= 0 {
			return "", fmt.Errorf("epsilon must be > 0")
		}
		eps = v
	}
	coeffsRat, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	coeffsDesc := make([]complex128, len(coeffsRat))
	for i, c := range coeffsRat {
		v, _ := c.Float64()
		coeffsDesc[i] = complex(v, 0)
	}
	points, err := parseStandaloneComplexVector(pointsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid points vector: %w", err)
	}
	res, err := panMultipointEvaluate(coeffsDesc, points, eps)
	if err != nil {
		return "", err
	}
	return formatPanMultipointResultString(res, decimalPlaces), nil
}

func panMultipointEvaluate(coeffsDesc, points []complex128, eps float64) (*numericPanMultipointResult, error) {
	if len(coeffsDesc) == 0 {
		return nil, fmt.Errorf("coefficient vector must not be empty")
	}
	if len(points) == 0 {
		return nil, fmt.Errorf("points vector must not be empty")
	}
	if len(coeffsDesc) == 1 {
		values := make([]complex128, len(points))
		for i := range values {
			values[i] = coeffsDesc[0]
		}
		return &numericPanMultipointResult{Points: points, Values: values, Delta: 0, Gamma: 0, Q: 0, L: 1}, nil
	}

	delta := complex(0, 0)
	for _, z := range points {
		delta += z
	}
	delta /= complex(float64(len(points)), 0)
	maxRadius := 0.0
	for _, z := range points {
		if r := cmplx.Abs(z - delta); r > maxRadius {
			maxRadius = r
		}
	}
	if maxRadius == 0 {
		values := make([]complex128, len(points))
		for i := range values {
			values[i] = evalComplexPolyDesc(coeffsDesc, points[i])
		}
		return &numericPanMultipointResult{Points: points, Values: values, Delta: delta, Gamma: 0, Q: 0, L: 1}, nil
	}

	gamma := 1.2 * maxRadius
	y := make([]complex128, len(points))
	qmax := 0.0
	for i, x := range points {
		y[i] = (x - delta) / complex(gamma, 0)
		if q := cmplx.Abs(y[i]); q > qmax {
			qmax = q
		}
	}
	if qmax >= 1 {
		values := make([]complex128, len(points))
		for i := range values {
			values[i] = evalComplexPolyDesc(coeffsDesc, points[i])
		}
		return &numericPanMultipointResult{Points: points, Values: values, Delta: delta, Gamma: gamma, Q: qmax, L: 0}, nil
	}

	transformedDesc := affineTransformPolyDescComplex(coeffsDesc, delta, complex(gamma, 0))
	transformedAsc := reverseComplexSlice(transformedDesc)
	n := nextPowerOfTwo(max(len(transformedAsc), len(points)))
	padded := make([]complex128, n)
	copy(padded, transformedAsc)
	fftVals := fftComplex(padded, false)
	alpha := 0.0
	u := make([]complex128, n)
	for i := range fftVals {
		// By (1.68), u_k = (1/sqrt(n) F c)_k = p(w_k) / n because
		// sqrt(n) F c gives the FFT samples p(w_k).
		u[i] = fftVals[i] / complex(float64(n), 0)
		if a := cmplx.Abs(u[i]); a > alpha {
			alpha = a
		}
	}
	b := 0.0
	for _, yi := range y {
		v := cmplx.Abs(1 - cmplx.Pow(yi, complex(float64(n), 0)))
		if v > b {
			b = v
		}
	}
	L := 1
	if qmax > 0 {
		ratio := alpha * float64(n) * b / ((1 - qmax) * eps)
		if ratio > 1 {
			L = int(math.Ceil(math.Log(ratio) / math.Log(1/qmax)))
		}
	}
	if L < 1 {
		L = 1
	}

	// A_j is n-periodic because w_k^n = 1, so only one period needs to be
	// materialized even when the truncation length L is much larger than n.
	A := make([]complex128, n)
	for j := 0; j < n; j++ {
		sum := complex(0, 0)
		for k := 0; k < n; k++ {
			angle := -2 * math.Pi * float64(k*j) / float64(n)
			sum += u[k] * cmplx.Exp(complex(0, angle))
		}
		A[j] = sum
	}

	values := make([]complex128, len(points))
	for i, yi := range y {
		pow := complex(1, 0)
		sum := complex(0, 0)
		for j := 0; j < L; j++ {
			sum += A[j%n] * pow
			pow *= yi
		}
		values[i] = (1 - cmplx.Pow(yi, complex(float64(n), 0))) * sum
	}
	return &numericPanMultipointResult{
		Points: points,
		Values: values,
		Delta:  delta,
		Gamma:  gamma,
		Q:      qmax,
		L:      L,
	}, nil
}

func parseStandaloneComplexVector(raw string) ([]complex128, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	out := make([]complex128, len(parts))
	for i, part := range parts {
		value, err := parseStandaloneComplex128(part)
		if err != nil {
			return nil, err
		}
		out[i] = value
	}
	return out, nil
}

func affineTransformPolyDescComplex(coeffsDesc []complex128, delta, gamma complex128) []complex128 {
	acc := []complex128{coeffsDesc[0]}
	for _, coeff := range coeffsDesc[1:] {
		acc = addComplexPolyAsc(mulComplexPolyAsc(acc, []complex128{delta, gamma}), []complex128{coeff})
	}
	return trimLeadingZeroComplexDesc(reverseComplexSlice(acc))
}

func evalComplexPolyDesc(coeffsDesc []complex128, x complex128) complex128 {
	acc := complex(0, 0)
	for _, coeff := range coeffsDesc {
		acc = acc*x + coeff
	}
	return acc
}

func nextPowerOfTwo(n int) int {
	if n <= 1 {
		return 1
	}
	p := 1
	for p < n {
		p <<= 1
	}
	return p
}

func fftComplex(a []complex128, invert bool) []complex128 {
	n := len(a)
	out := make([]complex128, n)
	copy(out, a)
	for i, j := 1, 0; i < n; i++ {
		bit := n >> 1
		for ; j&bit != 0; bit >>= 1 {
			j ^= bit
		}
		j ^= bit
		if i < j {
			out[i], out[j] = out[j], out[i]
		}
	}
	for length := 2; length <= n; length <<= 1 {
		angle := 2 * math.Pi / float64(length)
		if invert {
			angle = -angle
		}
		wlen := cmplx.Exp(complex(0, angle))
		for i := 0; i < n; i += length {
			w := complex(1, 0)
			for j := 0; j < length/2; j++ {
				u := out[i+j]
				v := out[i+j+length/2] * w
				out[i+j] = u + v
				out[i+j+length/2] = u - v
				w *= wlen
			}
		}
	}
	if invert {
		scale := complex(float64(n), 0)
		for i := range out {
			out[i] /= scale
		}
	}
	return out
}

func addComplexPolyAsc(a, b []complex128) []complex128 {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]complex128, n)
	for i := 0; i < n; i++ {
		if i < len(a) {
			out[i] += a[i]
		}
		if i < len(b) {
			out[i] += b[i]
		}
	}
	return trimTrailingZeroComplexAsc(out)
}

func mulComplexPolyAsc(a, b []complex128) []complex128 {
	if len(a) == 0 || len(b) == 0 {
		return []complex128{0}
	}
	out := make([]complex128, len(a)+len(b)-1)
	for i := range a {
		for j := range b {
			out[i+j] += a[i] * b[j]
		}
	}
	return trimTrailingZeroComplexAsc(out)
}

func trimTrailingZeroComplexAsc(a []complex128) []complex128 {
	last := len(a) - 1
	for last > 0 && cmplx.Abs(a[last]) < 1e-15 {
		last--
	}
	out := make([]complex128, last+1)
	copy(out, a[:last+1])
	return out
}

func trimLeadingZeroComplexDesc(a []complex128) []complex128 {
	idx := 0
	for idx < len(a)-1 && cmplx.Abs(a[idx]) < 1e-15 {
		idx++
	}
	out := make([]complex128, len(a)-idx)
	copy(out, a[idx:])
	return out
}

func reverseComplexSlice(a []complex128) []complex128 {
	out := make([]complex128, len(a))
	for i := range a {
		out[len(a)-1-i] = a[i]
	}
	return out
}

func formatPanMultipointResultString(res *numericPanMultipointResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	points := make([]string, len(res.Points))
	values := make([]string, len(res.Values))
	for i := range res.Points {
		points[i] = formatComplexFloat(res.Points[i], decimalPlaces)
		values[i] = formatComplexFloat(res.Values[i], decimalPlaces)
	}
	return fmt.Sprintf("{points = [%s], values = [%s], delta = %s, gamma = %s, q = %s, L = %d}",
		strings.Join(points, ", "),
		strings.Join(values, ", "),
		formatComplexFloat(res.Delta, decimalPlaces),
		formatEigenFloat(res.Gamma, decimalPlaces),
		formatEigenFloat(res.Q, decimalPlaces),
		res.L,
	)
}
