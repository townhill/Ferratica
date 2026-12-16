package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"sort"
	"strings"
)

type numericRootRadiiResult struct {
	Center       complex128
	Transformed  []complex128
	Radii        []float64
	HullEdges    [][2]int
	GraeffeSteps int
	ApproxFactor float64
}

type numericRecursiveSplitResult struct {
	Factors     [][]complex128
	SplitRadii  []float64
	GapRatios   []float64
	MaxResidual float64
	MaxDepth    int
}

func RootRadiiString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	center := complex(0, 0)
	steps := 6
	switch len(optArgs) {
	case 0:
	case 1:
		if k, err := parseStandalonePositiveInt(optArgs[0]); err == nil {
			steps = k
		} else {
			c, err := parseStandaloneComplex128(optArgs[0])
			if err != nil {
				return "", fmt.Errorf("usage: root_radii(coeffs[, center[, k]])")
			}
			center = c
		}
	case 2:
		c, err := parseStandaloneComplex128(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid center: %w", err)
		}
		k, err := parseStandalonePositiveInt(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid Graeffe step count: %w", err)
		}
		center = c
		steps = k
	default:
		return "", fmt.Errorf("usage: root_radii(coeffs[, center[, k]])")
	}
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	res, err := estimateRootRadii(coeffs, center, steps, 1e-14)
	if err != nil {
		return "", err
	}
	return formatRootRadiiResultString(res, decimalPlaces), nil
}

func RecursiveRadiusSplitString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	steps := 6
	samples := 128
	gapMin := 2.0
	if len(optArgs) > 3 {
		return "", fmt.Errorf("usage: recursive_radius_split(coeffs[, k[, samples[, gap]]])")
	}
	if len(optArgs) >= 1 {
		k, err := parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid Graeffe step count: %w", err)
		}
		steps = k
	}
	if len(optArgs) >= 2 {
		m, err := parseStandalonePositiveInt(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid sample count: %w", err)
		}
		samples = m
	}
	if len(optArgs) == 3 {
		v, err := parseStandaloneRealFloat(optArgs[2])
		if err != nil {
			return "", fmt.Errorf("invalid gap ratio: %w", err)
		}
		if v <= 1 {
			return "", fmt.Errorf("gap ratio must be > 1")
		}
		gapMin = v
	}
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	res, err := recursiveRadiusSplit(coeffs, steps, samples, gapMin, 0, 1e-10)
	if err != nil {
		return "", err
	}
	return formatRecursiveSplitResultString(res, decimalPlaces), nil
}

func estimateRootRadii(coeffsDesc []complex128, center complex128, graeffeSteps int, tol float64) (*numericRootRadiiResult, error) {
	coeffsDesc, err := normalizeMonicComplexPolynomial(coeffsDesc, tol)
	if err != nil {
		return nil, err
	}
	if cmplx.Abs(center) > tol {
		coeffsDesc = shiftComplexPolynomialDesc(coeffsDesc, center)
		coeffsDesc = trimLeadingComplexPolynomial(coeffsDesc, tol)
	}
	transformed := append([]complex128(nil), coeffsDesc...)
	if graeffeSteps > 0 {
		transformed, err = graeffeSquare(transformed, graeffeSteps)
		if err != nil {
			return nil, err
		}
	}
	coeffsAsc := reverseComplexSlice(transformed)
	hull, err := upperNewtonPolygon(coeffsAsc, tol)
	if err != nil {
		return nil, err
	}
	degree := len(coeffsDesc) - 1
	radii := make([]float64, degree)
	for s := 1; s <= degree; s++ {
		target := degree + 1 - s
		edge := findHullEdgeForTarget(hull, target)
		if edge[1] <= edge[0] {
			return nil, fmt.Errorf("could not locate Newton-polygon edge for root radius %d", s)
		}
		num := cmplx.Abs(coeffsAsc[edge[0]])
		den := cmplx.Abs(coeffsAsc[edge[1]])
		if num == 0 || den == 0 {
			return nil, fmt.Errorf("Newton-polygon edge uses a zero coefficient")
		}
		r := math.Pow(num/den, 1/float64(edge[1]-edge[0]))
		if graeffeSteps > 0 {
			r = math.Pow(r, 1/math.Pow(2, float64(graeffeSteps)))
		}
		radii[s-1] = r
	}
	return &numericRootRadiiResult{
		Center:       center,
		Transformed:  transformed,
		Radii:        radii,
		HullEdges:    hull,
		GraeffeSteps: graeffeSteps,
		ApproxFactor: math.Pow(2*float64(degree), 1/math.Pow(2, float64(graeffeSteps))),
	}, nil
}

func recursiveRadiusSplit(coeffsDesc []complex128, graeffeSteps, samples int, gapMin float64, depth int, tol float64) (*numericRecursiveSplitResult, error) {
	coeffsDesc, err := normalizeMonicComplexPolynomial(coeffsDesc, tol)
	if err != nil {
		return nil, err
	}
	factors, circles, gaps, maxDepth, err := recursiveRadiusSplitFactors(coeffsDesc, graeffeSteps, samples, gapMin, depth, tol)
	if err != nil {
		return nil, err
	}
	sortComplexFactorsByDegreeAndLead(factors)
	product := []complex128{1}
	for _, factor := range factors {
		product = reverseComplexSlice(mulComplexPolyAsc(reverseComplexSlice(product), reverseComplexSlice(factor)))
	}
	maxResidual := 0.0
	for i := 0; i < len(product) && i < len(coeffsDesc); i++ {
		if d := cmplx.Abs(product[i] - coeffsDesc[i]); d > maxResidual {
			maxResidual = d
		}
	}
	if len(product) != len(coeffsDesc) {
		maxResidual = math.Max(maxResidual, 1)
	}
	return &numericRecursiveSplitResult{
		Factors:     factors,
		SplitRadii:  circles,
		GapRatios:   gaps,
		MaxResidual: maxResidual,
		MaxDepth:    maxDepth,
	}, nil
}

func recursiveRadiusSplitFactors(coeffsDesc []complex128, graeffeSteps, samples int, gapMin float64, depth int, tol float64) ([][]complex128, []float64, []float64, int, error) {
	degree := len(coeffsDesc) - 1
	if degree <= 1 {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	radiiRes, err := estimateRootRadii(coeffsDesc, 0, graeffeSteps, tol)
	if err != nil {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	splitIdx, gapRatio := chooseRootRadiusGap(radiiRes.Radii, gapMin)
	if splitIdx < 0 {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	outerCount := splitIdx + 1
	innerCount := degree - outerCount
	if innerCount <= 0 || outerCount <= 0 {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	outerRadius := radiiRes.Radii[splitIdx]
	innerRadius := radiiRes.Radii[splitIdx+1]
	splitRadius := math.Sqrt(outerRadius * innerRadius)
	if !(splitRadius > 0) || math.IsInf(splitRadius, 0) || math.IsNaN(splitRadius) {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	innerFactor, err := contourFactorFromCircle(coeffsDesc, innerCount, splitRadius, samples, tol)
	if err != nil {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	outerFactor, remainder, err := divideComplexPolynomialDesc(coeffsDesc, innerFactor, tol)
	if err != nil {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	if remainder > math.Sqrt(tol) {
		return [][]complex128{append([]complex128(nil), coeffsDesc...)}, nil, nil, depth, nil
	}
	leftFactors, leftCircles, leftGaps, leftDepth, err := recursiveRadiusSplitFactors(innerFactor, graeffeSteps, samples, gapMin, depth+1, tol)
	if err != nil {
		return nil, nil, nil, depth, err
	}
	rightFactors, rightCircles, rightGaps, rightDepth, err := recursiveRadiusSplitFactors(outerFactor, graeffeSteps, samples, gapMin, depth+1, tol)
	if err != nil {
		return nil, nil, nil, depth, err
	}
	maxDepth := leftDepth
	if rightDepth > maxDepth {
		maxDepth = rightDepth
	}
	factors := append(append([][]complex128{}, leftFactors...), rightFactors...)
	circles := append([]float64{splitRadius}, append(leftCircles, rightCircles...)...)
	gaps := append([]float64{gapRatio}, append(leftGaps, rightGaps...)...)
	return factors, circles, gaps, maxDepth, nil
}

func contourFactorFromCircle(coeffsDesc []complex128, innerCount int, radius float64, samples int, tol float64) ([]complex128, error) {
	if innerCount <= 0 || innerCount >= len(coeffsDesc) {
		return nil, fmt.Errorf("invalid inner factor degree %d", innerCount)
	}
	if samples < 32 {
		samples = 32
	}
	if samples%2 != 0 {
		samples++
	}
	sums := make([]complex128, innerCount)
	for q := 0; q < samples; q++ {
		theta := 2 * math.Pi * float64(q) / float64(samples)
		z := complex(radius*math.Cos(theta), radius*math.Sin(theta))
		pz, dpz := evalComplexPolynomialAndDerivative(coeffsDesc, z)
		if cmplx.Abs(pz) <= tol {
			return nil, fmt.Errorf("splitting contour intersects a root")
		}
		phi := z * dpz / pz
		zpow := z
		for m := 0; m < innerCount; m++ {
			sums[m] += zpow * phi
			zpow *= z
		}
	}
	scale := complex(float64(samples), 0)
	for i := range sums {
		sums[i] /= scale
	}
	return factorFromPowerSums(sums)
}

func factorFromPowerSums(powerSums []complex128) ([]complex128, error) {
	k := len(powerSums)
	if k == 0 {
		return []complex128{1}, nil
	}
	e := make([]complex128, k+1)
	e[0] = 1
	for m := 1; m <= k; m++ {
		acc := complex(0, 0)
		for i := 1; i <= m; i++ {
			term := e[m-i] * powerSums[i-1]
			if i%2 == 0 {
				acc -= term
			} else {
				acc += term
			}
		}
		e[m] = acc / complex(float64(m), 0)
	}
	coeffs := make([]complex128, k+1)
	coeffs[0] = 1
	for m := 1; m <= k; m++ {
		coeff := e[m]
		if m%2 == 1 {
			coeff = -coeff
		}
		coeffs[m] = coeff
	}
	return trimLeadingComplexPolynomial(coeffs, 1e-12), nil
}

func divideComplexPolynomialDesc(dividendDesc, divisorDesc []complex128, tol float64) ([]complex128, float64, error) {
	if len(divisorDesc) == 0 || len(dividendDesc) < len(divisorDesc) {
		return nil, 0, fmt.Errorf("invalid polynomial division")
	}
	divisorDesc = trimLeadingComplexPolynomial(divisorDesc, tol)
	if cmplx.Abs(divisorDesc[0]) <= tol {
		return nil, 0, fmt.Errorf("divisor leading coefficient must be non-zero")
	}
	r := append([]complex128(nil), dividendDesc...)
	q := make([]complex128, len(dividendDesc)-len(divisorDesc)+1)
	for i := 0; i < len(q); i++ {
		coeff := r[i] / divisorDesc[0]
		q[i] = coeff
		for j := 0; j < len(divisorDesc); j++ {
			r[i+j] -= coeff * divisorDesc[j]
		}
	}
	remNorm := 0.0
	for _, c := range r[len(q):] {
		remNorm += cmplx.Abs(c)
	}
	return trimLeadingComplexPolynomial(q, tol), remNorm, nil
}

func chooseRootRadiusGap(radii []float64, gapMin float64) (int, float64) {
	bestIdx := -1
	bestGap := gapMin
	bestBalance := math.MaxInt
	for i := 0; i < len(radii)-1; i++ {
		if radii[i+1] <= 0 {
			continue
		}
		gap := radii[i] / radii[i+1]
		if gap < gapMin {
			continue
		}
		left := i + 1
		right := len(radii) - left
		balance := absInt(left - right)
		if bestIdx < 0 || gap > bestGap*(1+1e-12) || (math.Abs(gap-bestGap) <= 1e-12 && balance < bestBalance) {
			bestIdx = i
			bestGap = gap
			bestBalance = balance
		}
	}
	return bestIdx, bestGap
}

func shiftComplexPolynomialDesc(coeffsDesc []complex128, center complex128) []complex128 {
	if cmplx.Abs(center) == 0 {
		return append([]complex128(nil), coeffsDesc...)
	}
	accAsc := []complex128{coeffsDesc[0]}
	for _, coeff := range coeffsDesc[1:] {
		accAsc = addComplexPolyAsc(mulComplexPolyAsc(accAsc, []complex128{center, 1}), []complex128{coeff})
	}
	return trimLeadingComplexPolynomial(reverseComplexSlice(accAsc), 1e-15)
}

func upperNewtonPolygon(coeffsAsc []complex128, tol float64) ([][2]int, error) {
	type pt struct {
		x int
		y float64
	}
	points := make([]pt, 0, len(coeffsAsc))
	for i, coeff := range coeffsAsc {
		abs := cmplx.Abs(coeff)
		if abs <= tol {
			continue
		}
		points = append(points, pt{x: i, y: math.Log(abs)})
	}
	if len(points) < 2 {
		return nil, fmt.Errorf("need at least two non-zero coefficients for a Newton polygon")
	}
	hull := make([]pt, 0, len(points))
	for _, p := range points {
		for len(hull) >= 2 && upperHullCross(hull[len(hull)-2], hull[len(hull)-1], p) >= 0 {
			hull = hull[:len(hull)-1]
		}
		hull = append(hull, p)
	}
	edges := make([][2]int, 0, len(hull)-1)
	for i := 0; i < len(hull)-1; i++ {
		edges = append(edges, [2]int{hull[i].x, hull[i+1].x})
	}
	return edges, nil
}

func findHullEdgeForTarget(edges [][2]int, target int) [2]int {
	for _, edge := range edges {
		if edge[0] < target && target <= edge[1] {
			return edge
		}
	}
	if len(edges) > 0 {
		return edges[len(edges)-1]
	}
	return [2]int{}
}

func upperHullCross(a, b, c struct {
	x int
	y float64
}) float64 {
	return float64(b.x-a.x)*(c.y-a.y) - (b.y-a.y)*float64(c.x-a.x)
}

func formatRootRadiiResultString(res *numericRootRadiiResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	parts := make([]string, len(res.Radii))
	for i, r := range res.Radii {
		parts[i] = formatEigenFloat(r, decimalPlaces)
	}
	edges := make([]string, len(res.HullEdges))
	for i, edge := range res.HullEdges {
		edges[i] = fmt.Sprintf("[%d,%d]", edge[0], edge[1])
	}
	return fmt.Sprintf("{center = %s, radii = [%s], graeffe_steps = %d, factor_guarantee = %s, hull = [%s]}",
		formatComplexFloat(res.Center, decimalPlaces),
		strings.Join(parts, ", "),
		res.GraeffeSteps,
		formatEigenFloat(res.ApproxFactor, decimalPlaces),
		strings.Join(edges, ", "),
	)
}

func formatRecursiveSplitResultString(res *numericRecursiveSplitResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	factors := make([]string, len(res.Factors))
	for i, factor := range res.Factors {
		factors[i] = formatComplexVectorString(factor, decimalPlaces)
	}
	circles := make([]string, len(res.SplitRadii))
	for i, r := range res.SplitRadii {
		circles[i] = formatEigenFloat(r, decimalPlaces)
	}
	gaps := make([]string, len(res.GapRatios))
	for i, g := range res.GapRatios {
		gaps[i] = formatEigenFloat(g, decimalPlaces)
	}
	return fmt.Sprintf("{factors = [%s], split_radii = [%s], gap_ratios = [%s], max_residual = %s, depth = %d}",
		strings.Join(factors, ", "),
		strings.Join(circles, ", "),
		strings.Join(gaps, ", "),
		formatEigenFloat(res.MaxResidual, decimalPlaces),
		res.MaxDepth,
	)
}

func sortComplexFactorsByDegreeAndLead(factors [][]complex128) {
	sort.Slice(factors, func(i, j int) bool {
		if len(factors[i]) != len(factors[j]) {
			return len(factors[i]) < len(factors[j])
		}
		for k := 0; k < len(factors[i]); k++ {
			if math.Abs(real(factors[i][k])-real(factors[j][k])) > 1e-12 {
				return real(factors[i][k]) < real(factors[j][k])
			}
			if math.Abs(imag(factors[i][k])-imag(factors[j][k])) > 1e-12 {
				return imag(factors[i][k]) < imag(factors[j][k])
			}
		}
		return false
	})
}
