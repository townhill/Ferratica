package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
)

type numericRouthHurwitzResult struct {
	Stable         bool
	RightHalfPlane int
	FirstColumn    []float64
	RouthArray     [][]float64
	HurwitzMinors  []float64
	Borderline     bool
}

type numericSchurStabilityResult struct {
	Stable     bool
	Reflection []float64
	Steps      int
	Boundary   bool
}

type numericNyquistStabilityResult struct {
	Stable         bool
	Applicable     bool
	Degree         int
	RightHalfPlane int
	ImagAxisRoots  int
	DeltaArgPi     int
}

type numericFeedbackStabilityResult struct {
	ClosedLoopStable         bool
	OpenLoopStable           bool
	Proper                   bool
	SimpleCriterionApplies   bool
	OpenLoopRightHalfPlane   int
	ClosedLoopRightHalfPlane int
	OpenLoopImagAxisRoots    int
	ClosedLoopImagAxisRoots  int
	EncirclementsMinusOne    int
	OpenLoopCharacteristic   []float64
	ClosedLoopCharacteristic []float64
}

const numericStabilityTol = 1e-12
const numericStabilityRootTol = 1e-7
const numericStabilityRootResidualTol = 1e-6
const numericStabilityMaxRootIter = 100

func RouthHurwitzString(coeffsRaw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	res, err := routhHurwitzAnalyze(coeffs)
	if err != nil {
		return "", err
	}
	return formatRouthHurwitzResultString(res, decimalPlaces), nil
}

func SchurStabilityString(coeffsRaw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	res, err := schurStabilityAnalyze(coeffs)
	if err != nil {
		return "", err
	}
	return formatSchurStabilityResultString(res, decimalPlaces), nil
}

func HurwitzStableString(coeffsRaw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	p, err := normalizeStabilityPolynomial(coeffs)
	if err != nil {
		return "", err
	}
	res, err := routhHurwitzAnalyze(p)
	if err != nil {
		return "", err
	}
	return formatHurwitzStableResultString(res, len(p)-1, decimalPlaces), nil
}

func NyquistStableString(coeffsRaw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	res, err := nyquistStabilityAnalyze(coeffs)
	if err != nil {
		return "", err
	}
	return formatNyquistStabilityResultString(res), nil
}

func FeedbackStabilityString(p1Raw, q1Raw, p2Raw, q2Raw string, decimalPlaces int) (string, error) {
	p1, err := parseNumericVectorLiteral(p1Raw)
	if err != nil {
		return "", fmt.Errorf("invalid P1 coefficient vector: %w", err)
	}
	q1, err := parseNumericVectorLiteral(q1Raw)
	if err != nil {
		return "", fmt.Errorf("invalid Q1 coefficient vector: %w", err)
	}
	p2, err := parseNumericVectorLiteral(p2Raw)
	if err != nil {
		return "", fmt.Errorf("invalid P2 coefficient vector: %w", err)
	}
	q2, err := parseNumericVectorLiteral(q2Raw)
	if err != nil {
		return "", fmt.Errorf("invalid Q2 coefficient vector: %w", err)
	}
	res, err := feedbackStabilityAnalyze(p1, q1, p2, q2)
	if err != nil {
		return "", err
	}
	return formatFeedbackStabilityResultString(res, decimalPlaces), nil
}

func routhHurwitzAnalyze(coeffs []float64) (*numericRouthHurwitzResult, error) {
	p, err := normalizeNumericPolynomialCoeffs(coeffs)
	if err != nil {
		return nil, err
	}
	if len(p) < 2 {
		return nil, fmt.Errorf("routh_hurwitz requires degree at least 1")
	}
	if p[0] < 0 {
		for i := range p {
			p[i] = -p[i]
		}
	}
	n := len(p) - 1
	cols := (n + 2) / 2
	table := make([][]float64, n+1)
	for i := range table {
		table[i] = make([]float64, cols)
	}
	for j, idx := 0, 0; idx < len(p); j, idx = j+1, idx+2 {
		table[0][j] = p[idx]
	}
	for j, idx := 0, 1; idx < len(p); j, idx = j+1, idx+2 {
		table[1][j] = p[idx]
	}

	borderline := false
	for row := 2; row <= n; row++ {
		if rowIsNumericallyZero(table[row-1]) {
			replaceRouthZeroRow(table, row-1, n)
			borderline = true
		}
		if math.Abs(table[row-1][0]) <= numericStabilityTol {
			table[row-1][0] = routhLeadingEpsilon(table[row-1], table[row-2])
			borderline = true
		}
		for col := 0; col < cols-1; col++ {
			a := table[row-1][0]
			b := table[row-2][0]
			c := table[row-2][col+1]
			d := table[row-1][col+1]
			table[row][col] = (a*c - b*d) / a
		}
	}

	firstColumn := make([]float64, n+1)
	for i := range table {
		firstColumn[i] = table[i][0]
	}
	minors := hurwitzDeterminants(p)
	signs := signedFirstColumn(firstColumn)
	signChanges := 0
	last := 0
	for _, s := range signs {
		if s == 0 {
			continue
		}
		if last != 0 && s != last {
			signChanges++
		}
		last = s
	}
	stable := signChanges == 0 && !borderline
	for _, v := range firstColumn {
		if v <= numericStabilityTol {
			stable = false
			break
		}
	}
	for _, d := range minors {
		if d <= numericStabilityTol {
			stable = false
			break
		}
	}
	return &numericRouthHurwitzResult{
		Stable:         stable,
		RightHalfPlane: signChanges,
		FirstColumn:    firstColumn,
		RouthArray:     table,
		HurwitzMinors:  minors,
		Borderline:     borderline,
	}, nil
}

func schurStabilityAnalyze(coeffs []float64) (*numericSchurStabilityResult, error) {
	curr, err := normalizeNumericPolynomialCoeffs(coeffs)
	if err != nil {
		return nil, err
	}
	if len(curr) < 2 {
		return nil, fmt.Errorf("schur_stability requires degree at least 1")
	}
	reflection := make([]float64, 0, len(curr)-1)
	borderline := false
	for len(curr) > 1 {
		c0 := curr[0]
		cn := curr[len(curr)-1]
		if math.Abs(c0) <= numericStabilityTol {
			return nil, fmt.Errorf("leading coefficient must be non-zero")
		}
		kappa := cn / c0
		reflection = append(reflection, kappa)
		if math.Abs(kappa) >= 1-numericStabilityTol {
			if math.Abs(math.Abs(kappa)-1) <= numericStabilityTol {
				borderline = true
			}
			return &numericSchurStabilityResult{
				Stable:     false,
				Reflection: reflection,
				Steps:      len(reflection),
				Boundary:   borderline || math.Abs(math.Abs(kappa)-1) <= numericStabilityTol,
			}, nil
		}
		next := make([]float64, len(curr)-1)
		for i := 0; i < len(next); i++ {
			next[i] = curr[i] - kappa*curr[len(curr)-1-i]
		}
		curr = trimTrailingNearZeroStability(next)
		if len(curr) == 0 {
			borderline = true
			break
		}
	}
	return &numericSchurStabilityResult{
		Stable:     !borderline,
		Reflection: reflection,
		Steps:      len(reflection),
		Boundary:   borderline,
	}, nil
}

func normalizeNumericPolynomialCoeffs(coeffs []float64) ([]float64, error) {
	if len(coeffs) == 0 {
		return nil, fmt.Errorf("coefficient vector must not be empty")
	}
	start := 0
	for start < len(coeffs) && math.Abs(coeffs[start]) <= numericStabilityTol {
		start++
	}
	if start == len(coeffs) {
		return nil, fmt.Errorf("polynomial must not be identically zero")
	}
	out := make([]float64, len(coeffs)-start)
	copy(out, coeffs[start:])
	for _, v := range out {
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return nil, fmt.Errorf("coefficients must be finite")
		}
	}
	return out, nil
}

func trimTrailingNearZeroStability(coeffs []float64) []float64 {
	end := len(coeffs)
	for end > 0 && math.Abs(coeffs[end-1]) <= numericStabilityTol {
		end--
	}
	if end == 0 {
		return nil
	}
	out := make([]float64, end)
	copy(out, coeffs[:end])
	return out
}

func rowIsNumericallyZero(row []float64) bool {
	for _, v := range row {
		if math.Abs(v) > numericStabilityTol {
			return false
		}
	}
	return true
}

func replaceRouthZeroRow(table [][]float64, row, degree int) {
	prev := table[row-1]
	power := degree - (row - 1)
	for j := range table[row] {
		exponent := power - 2*j
		if exponent <= 0 {
			table[row][j] = 0
			continue
		}
		table[row][j] = float64(exponent) * prev[j]
	}
}

func routhLeadingEpsilon(rowAbove, rowTwoAbove []float64) float64 {
	scale := 1.0
	for _, row := range [][]float64{rowAbove, rowTwoAbove} {
		for _, v := range row {
			if abs := math.Abs(v); abs > scale {
				scale = abs
			}
		}
	}
	return scale * 1e-12
}

func signedFirstColumn(column []float64) []int {
	signs := make([]int, len(column))
	for i, v := range column {
		switch {
		case v > numericStabilityTol:
			signs[i] = 1
		case v < -numericStabilityTol:
			signs[i] = -1
		default:
			signs[i] = 0
		}
	}
	for i := range signs {
		if signs[i] != 0 {
			continue
		}
		for j := i + 1; j < len(signs); j++ {
			if signs[j] != 0 {
				signs[i] = signs[j]
				break
			}
		}
	}
	return signs
}

func hurwitzDeterminants(coeffs []float64) []float64 {
	n := len(coeffs) - 1
	H := make([][]float64, n)
	for i := range H {
		H[i] = make([]float64, n)
		for j := 0; j < n; j++ {
			idx := 2*j - i + 1
			if idx >= 0 && idx < len(coeffs) {
				H[i][j] = coeffs[idx]
			}
		}
	}
	dets := make([]float64, n)
	for k := 1; k <= n; k++ {
		sub := make([][]float64, k)
		for i := 0; i < k; i++ {
			sub[i] = make([]float64, k)
			copy(sub[i], H[i][:k])
		}
		dets[k-1] = determinantFloat(sub)
	}
	return dets
}

func determinantFloat(A [][]float64) float64 {
	n := len(A)
	if n == 0 {
		return 1
	}
	sign := 1.0
	for i := 0; i < n; i++ {
		pivot := i
		best := math.Abs(A[i][i])
		for r := i + 1; r < n; r++ {
			if v := math.Abs(A[r][i]); v > best {
				best = v
				pivot = r
			}
		}
		if best <= numericStabilityTol {
			return 0
		}
		if pivot != i {
			A[i], A[pivot] = A[pivot], A[i]
			sign = -sign
		}
		p := A[i][i]
		for r := i + 1; r < n; r++ {
			factor := A[r][i] / p
			if math.Abs(factor) <= numericStabilityTol {
				continue
			}
			for c := i; c < n; c++ {
				A[r][c] -= factor * A[i][c]
			}
		}
	}
	det := sign
	for i := 0; i < n; i++ {
		det *= A[i][i]
	}
	return det
}

func formatRouthHurwitzResultString(res *numericRouthHurwitzResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{stable = %t, rhp_roots = %d, first_column = %s, hurwitz = %s, borderline = %t, routh = %s}",
		res.Stable,
		res.RightHalfPlane,
		formatNumericVectorString(res.FirstColumn, decimalPlaces),
		formatNumericVectorString(res.HurwitzMinors, decimalPlaces),
		res.Borderline,
		formatNumericMatrixString(res.RouthArray, decimalPlaces),
	)
}

func formatSchurStabilityResultString(res *numericSchurStabilityResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{stable = %t, reflection = %s, steps = %d, borderline = %t}",
		res.Stable,
		formatNumericVectorString(res.Reflection, decimalPlaces),
		res.Steps,
		res.Boundary,
	)
}

func nyquistStabilityAnalyze(coeffs []float64) (*numericNyquistStabilityResult, error) {
	p, err := normalizeStabilityPolynomial(coeffs)
	if err != nil {
		return nil, err
	}
	res, err := routhHurwitzAnalyze(p)
	if err != nil {
		return nil, err
	}
	imagAxisRoots := countImagAxisRootsWithFallback(p, res.Borderline)
	return &numericNyquistStabilityResult{
		Stable:         imagAxisRoots == 0 && res.RightHalfPlane == 0 && !res.Borderline,
		Applicable:     imagAxisRoots == 0,
		Degree:         len(p) - 1,
		RightHalfPlane: res.RightHalfPlane,
		ImagAxisRoots:  imagAxisRoots,
		DeltaArgPi:     (len(p) - 1) - 2*res.RightHalfPlane,
	}, nil
}

func feedbackStabilityAnalyze(p1, q1, p2, q2 []float64) (*numericFeedbackStabilityResult, error) {
	p1, err := normalizeTransferPolynomial(p1, "P1")
	if err != nil {
		return nil, err
	}
	q1, err = normalizeTransferPolynomial(q1, "Q1")
	if err != nil {
		return nil, err
	}
	p2, err = normalizeTransferPolynomial(p2, "P2")
	if err != nil {
		return nil, err
	}
	q2, err = normalizeTransferPolynomial(q2, "Q2")
	if err != nil {
		return nil, err
	}

	openLoopCharacteristic := convolveRealPolynomialDesc(q1, q2)
	closedLoopCharacteristic := addRealPolynomialDesc(convolveRealPolynomialDesc(p1, p2), openLoopCharacteristic)
	openRes, err := routhHurwitzAnalyze(openLoopCharacteristic)
	if err != nil {
		return nil, fmt.Errorf("open-loop characteristic: %w", err)
	}
	closedRes, err := routhHurwitzAnalyze(closedLoopCharacteristic)
	if err != nil {
		return nil, fmt.Errorf("closed-loop characteristic: %w", err)
	}
	openImagAxisRoots := countImagAxisRootsWithFallback(openLoopCharacteristic, openRes.Borderline)
	closedImagAxisRoots := countImagAxisRootsWithFallback(closedLoopCharacteristic, closedRes.Borderline)
	openLoopStable := openImagAxisRoots == 0 && openRes.RightHalfPlane == 0 && !openRes.Borderline
	closedLoopStable := closedImagAxisRoots == 0 && closedRes.RightHalfPlane == 0 && !closedRes.Borderline
	proper := len(convolveRealPolynomialDesc(p1, p2)) <= len(openLoopCharacteristic)

	return &numericFeedbackStabilityResult{
		ClosedLoopStable:         closedLoopStable,
		OpenLoopStable:           openLoopStable,
		Proper:                   proper,
		SimpleCriterionApplies:   proper && openLoopStable && openImagAxisRoots == 0 && closedImagAxisRoots == 0,
		OpenLoopRightHalfPlane:   openRes.RightHalfPlane,
		ClosedLoopRightHalfPlane: closedRes.RightHalfPlane,
		OpenLoopImagAxisRoots:    openImagAxisRoots,
		ClosedLoopImagAxisRoots:  closedImagAxisRoots,
		EncirclementsMinusOne:    openRes.RightHalfPlane - closedRes.RightHalfPlane,
		OpenLoopCharacteristic:   openLoopCharacteristic,
		ClosedLoopCharacteristic: closedLoopCharacteristic,
	}, nil
}

func normalizeStabilityPolynomial(coeffs []float64) ([]float64, error) {
	p, err := normalizeNumericPolynomialCoeffs(coeffs)
	if err != nil {
		return nil, err
	}
	if len(p) < 2 {
		return nil, fmt.Errorf("stability test requires degree at least 1")
	}
	if p[0] < 0 {
		for i := range p {
			p[i] = -p[i]
		}
	}
	return p, nil
}

func normalizeTransferPolynomial(coeffs []float64, name string) ([]float64, error) {
	p, err := normalizeNumericPolynomialCoeffs(coeffs)
	if err != nil {
		return nil, fmt.Errorf("%s must define a non-zero polynomial: %w", name, err)
	}
	return p, nil
}

func convolveRealPolynomialDesc(a, b []float64) []float64 {
	out := make([]float64, len(a)+len(b)-1)
	for i, av := range a {
		for j, bv := range b {
			out[i+j] += av * bv
		}
	}
	return trimLeadingNearZeroStability(out)
}

func addRealPolynomialDesc(a, b []float64) []float64 {
	if len(a) < len(b) {
		a, b = b, a
	}
	out := make([]float64, len(a))
	copy(out, a)
	offset := len(a) - len(b)
	for i, v := range b {
		out[offset+i] += v
	}
	return trimLeadingNearZeroStability(out)
}

func trimLeadingNearZeroStability(coeffs []float64) []float64 {
	start := 0
	for start < len(coeffs)-1 && math.Abs(coeffs[start]) <= numericStabilityTol {
		start++
	}
	out := make([]float64, len(coeffs)-start)
	copy(out, coeffs[start:])
	return out
}

func countImagAxisRootsWithFallback(coeffs []float64, borderline bool) int {
	count, err := countImagAxisRootsRealPolynomial(coeffs)
	if err == nil {
		return count
	}
	if borderline {
		return 1
	}
	return 0
}

func countImagAxisRootsRealPolynomial(coeffs []float64) (int, error) {
	roots, err := jenkinsTraubRootsPolynomialReal(coeffs, numericStabilityTol, numericStabilityMaxRootIter)
	if err != nil {
		return 0, err
	}
	poly := realToComplexPolynomial(coeffs)
	count := 0
	for _, root := range roots.Roots {
		if math.Abs(real(root)) > numericStabilityRootTol*(1+cmplx.Abs(root)) {
			continue
		}
		if cmplx.Abs(evalComplexPolynomial(poly, root)) > numericStabilityRootResidualTol {
			continue
		}
		count++
	}
	return count, nil
}

func formatHurwitzStableResultString(res *numericRouthHurwitzResult, degree, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	reason := "all Hurwitz determinants are positive"
	if !res.Stable {
		reason = "at least one Hurwitz determinant is non-positive or the polynomial is borderline on the imaginary axis"
	}
	return formatBlumFields(
		fmt.Sprintf("stable = %t", res.Stable),
		fmt.Sprintf("degree = %d", degree),
		fmt.Sprintf("hurwitz = %s", formatNumericVectorString(res.HurwitzMinors, decimalPlaces)),
		fmt.Sprintf("rhp_roots = %d", res.RightHalfPlane),
		fmt.Sprintf("borderline = %t", res.Borderline),
		"criterion = hurwitz_determinants_positive",
		"reason = "+reason,
	)
}

func formatNyquistStabilityResultString(res *numericNyquistStabilityResult) string {
	if res == nil {
		return "{}"
	}
	reason := "change in argument equals n*pi, so all roots lie in Re(z) < 0"
	if !res.Applicable {
		reason = "Nyquist criterion requires Q(i*y) to stay non-zero on the imaginary axis"
	} else if !res.Stable {
		reason = fmt.Sprintf("change in argument is %s, so the polynomial has %d right-half-plane root(s)", formatPiMultiple(res.DeltaArgPi), res.RightHalfPlane)
	}
	return formatBlumFields(
		fmt.Sprintf("stable = %t", res.Stable),
		fmt.Sprintf("applicable = %t", res.Applicable),
		fmt.Sprintf("degree = %d", res.Degree),
		fmt.Sprintf("delta_arg = %s", formatPiMultiple(res.DeltaArgPi)),
		fmt.Sprintf("expected = %s", formatPiMultiple(res.Degree)),
		fmt.Sprintf("rhp_roots = %d", res.RightHalfPlane),
		fmt.Sprintf("imag_axis_roots = %d", res.ImagAxisRoots),
		"criterion = delta_arg(Q(i*y)) = n*pi",
		"reason = "+reason,
	)
}

func formatFeedbackStabilityResultString(res *numericFeedbackStabilityResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	reason := "generalized Nyquist count gives encirclements(-1) = N - M"
	switch {
	case res.SimpleCriterionApplies && res.ClosedLoopStable:
		reason = "open loop is stable and the Nyquist curve does not enclose -1"
	case res.SimpleCriterionApplies && !res.ClosedLoopStable:
		reason = "open loop is stable but the Nyquist curve encloses -1"
	case !res.Proper:
		reason = "Dettman's simple feedback criterion assumes the open-loop transfer tends to a finite limit at infinity"
	case !res.OpenLoopStable:
		reason = "open loop is unstable, so the generalized encirclement count N - M must be used instead of the simple avoid-(-1) test"
	case res.OpenLoopImagAxisRoots > 0 || res.ClosedLoopImagAxisRoots > 0:
		reason = "imaginary-axis poles or zeros make the direct Nyquist enclosure test singular"
	}
	return formatBlumFields(
		fmt.Sprintf("closed_loop_stable = %t", res.ClosedLoopStable),
		fmt.Sprintf("open_loop_stable = %t", res.OpenLoopStable),
		fmt.Sprintf("proper_open_loop = %t", res.Proper),
		fmt.Sprintf("simple_criterion_applicable = %t", res.SimpleCriterionApplies),
		fmt.Sprintf("open_loop_rhp = %d", res.OpenLoopRightHalfPlane),
		fmt.Sprintf("closed_loop_rhp = %d", res.ClosedLoopRightHalfPlane),
		fmt.Sprintf("encirclements_minus1 = %d", res.EncirclementsMinusOne),
		fmt.Sprintf("open_loop_imag_axis_roots = %d", res.OpenLoopImagAxisRoots),
		fmt.Sprintf("closed_loop_imag_axis_roots = %d", res.ClosedLoopImagAxisRoots),
		fmt.Sprintf("open_loop_characteristic = %s", formatNumericVectorString(res.OpenLoopCharacteristic, decimalPlaces)),
		fmt.Sprintf("closed_loop_characteristic = %s", formatNumericVectorString(res.ClosedLoopCharacteristic, decimalPlaces)),
		"criterion = encirclements(-1) = open_loop_rhp - closed_loop_rhp",
		"reason = "+reason,
	)
}

func formatPiMultiple(k int) string {
	switch k {
	case 0:
		return "0"
	case 1:
		return "pi"
	case -1:
		return "-pi"
	default:
		return fmt.Sprintf("%d*pi", k)
	}
}
