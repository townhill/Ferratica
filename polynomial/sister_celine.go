package polynomial

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"ferratica/ast"
)

const sisterCelineDefaultSpan = 2
const sisterCelineMaxSpan = 5

// SisterCelineString implements Sister Mary Celine Fasenmyer's recurrence
// discovery step for proper hypergeometric summands. It searches for a
// k-free relation
//
//	sum_{i=0}^I sum_{j=0}^J a_{i,j}(n) F(n-j,k-i) = 0,
//
// by dividing by F(n,k), collecting over a common denominator as a polynomial
// in k, and solving the resulting homogeneous linear system over Q(n,params).
func SisterCelineString(summandRaw, nRaw, kRaw string, opts ...string) (string, error) {
	nVar := normalizeStandaloneVariable(nRaw, "n")
	kVar := normalizeStandaloneVariable(kRaw, "k")
	maxI, maxJ, err := parseSisterCelineOptions(opts...)
	if err != nil {
		return "", err
	}
	FExpr, FText, err := wzStandardizedSummand(summandRaw, "")
	if err != nil {
		return "", err
	}
	result, err := sisterCelineSearch(FExpr, FText, nVar, kVar, maxI, maxJ)
	if err != nil {
		return "", err
	}

	boundLine := sisterCelineBoundLine(FExpr, nVar, kVar)
	if result == nil {
		return strings.Join([]string{
			"source = A=B Sister Celine algorithm lines 1902-1923 and proper-hypergeometric bound lines 2131-2177",
			"summand = " + FText,
			"method = divide trial shifts by F(n,k), clear denominators, collect in " + kVar + ", and solve the homogeneous k-coefficient system",
			boundLine,
			fmt.Sprintf("max_span = I<=%d, J<=%d", maxI, maxJ),
			"result = no k-free Sister Celine recurrence found in the requested bounded search",
			"proof_scope = bounded exact search; increase I/J up to the command guard if the proper-term theorem predicts a larger span",
		}, "\n"), nil
	}

	lines := []string{
		"source = A=B Sister Celine algorithm lines 1902-1923 and proper-hypergeometric bound lines 2131-2177",
		"summand = " + FText,
		"field = Q(" + nVar + "," + kVar + ", parameters)",
		"method = exact homogeneous linear algebra after clearing the common denominator and collecting powers of " + kVar,
		"shift_convention = F(" + nVar + "-j," + kVar + "-i)",
		boundLine,
		fmt.Sprintf("trial_span = I=%d, J=%d", result.I, result.J),
		"F_n_shift_ratio = " + result.NShiftRatio.String(),
		"F_k_shift_ratio = " + result.KShiftRatio.String(),
	}
	for idx, term := range result.Terms {
		coeff := result.ScaledCoefficients[idx]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		lines = append(lines, fmt.Sprintf("coefficient_i%d_j%d = %s", term.I, term.J, coeff.String()))
	}
	lines = append(lines,
		"summand_recurrence = "+result.SummandRelation,
		"residual = "+result.Residual.String(),
		"residual_verified = true",
		"sum_recurrence = "+result.SumRecurrence,
		"boundary_obligations = sum over all integer "+kVar+" with finite support, or independently verify that shifted boundary terms vanish",
		"conclusion = the displayed recurrence holds for the definite sum once the boundary obligations are discharged",
	)
	return strings.Join(lines, "\n"), nil
}

type sisterCelineTerm struct {
	I     int
	J     int
	Ratio *RationalFunc
}

type sisterCelineResult struct {
	I                  int
	J                  int
	Terms              []sisterCelineTerm
	Coefficients       []*RationalFunc
	ScaledCoefficients []*PolyMV
	Residual           *RationalFunc
	NShiftRatio        *RationalFunc
	KShiftRatio        *RationalFunc
	SummandRelation    string
	SumRecurrence      string
}

func parseSisterCelineOptions(opts ...string) (int, int, error) {
	maxI, maxJ := sisterCelineDefaultSpan, sisterCelineDefaultSpan
	positional := 0
	for _, opt := range opts {
		opt = strings.TrimSpace(opt)
		if opt == "" {
			continue
		}
		lower := strings.ToLower(opt)
		key, value, hasKey := strings.Cut(lower, "=")
		if hasKey {
			n, err := parseSisterCelineSpan(value)
			if err != nil {
				return 0, 0, err
			}
			switch strings.TrimSpace(key) {
			case "i", "max_i", "maxi":
				maxI = n
			case "j", "max_j", "maxj":
				maxJ = n
			case "span", "max_span", "maxspan":
				maxI, maxJ = n, n
			default:
				return 0, 0, fmt.Errorf("sister_celine: unknown option %q", opt)
			}
			continue
		}
		n, err := parseSisterCelineSpan(opt)
		if err != nil {
			return 0, 0, err
		}
		switch positional {
		case 0:
			maxI, maxJ = n, n
		case 1:
			maxJ = n
		default:
			return 0, 0, fmt.Errorf("usage: sister_celine(summand, n, k[, max_span | I, J | I=..,J=..])")
		}
		positional++
	}
	return maxI, maxJ, nil
}

func parseSisterCelineSpan(raw string) (int, error) {
	n, err := strconv.Atoi(strings.TrimSpace(raw))
	if err != nil || n < 0 {
		return 0, fmt.Errorf("sister_celine: span must be a non-negative integer")
	}
	if n > sisterCelineMaxSpan {
		return 0, fmt.Errorf("sister_celine: span %d exceeds exact search guard %d", n, sisterCelineMaxSpan)
	}
	return n, nil
}

func sisterCelineSearch(FExpr ast.Expr, FText, nVar, kVar string, maxI, maxJ int) (*sisterCelineResult, error) {
	fnRatio, err := wzShiftRatioExpr(FExpr, nVar)
	if err != nil {
		return nil, fmt.Errorf("sister_celine: failed F(n+1,k)/F(n,k): %w", err)
	}
	fkRatio, err := wzShiftRatioExpr(FExpr, kVar)
	if err != nil {
		return nil, fmt.Errorf("sister_celine: failed F(n,k+1)/F(n,k): %w", err)
	}
	for total := 1; total <= maxI+maxJ; total++ {
		for I := 0; I <= maxI; I++ {
			J := total - I
			if J < 0 || J > maxJ {
				continue
			}
			result, ok, err := sisterCelineSolveSpan(fnRatio, fkRatio, FText, nVar, kVar, I, J)
			if err != nil {
				return nil, err
			}
			if ok {
				return result, nil
			}
		}
	}
	return nil, nil
}

func sisterCelineSolveSpan(fnRatio, fkRatio *RationalFunc, FText, nVar, kVar string, I, J int) (*sisterCelineResult, bool, error) {
	var terms []sisterCelineTerm
	for j := 0; j <= J; j++ {
		for i := 0; i <= I; i++ {
			ratio, err := sisterCelineShiftRatio(fnRatio, fkRatio, nVar, kVar, -j, -i)
			if err != nil {
				return nil, false, err
			}
			terms = append(terms, sisterCelineTerm{I: i, J: j, Ratio: ratio.Simplify()})
		}
	}
	if len(terms) < 2 {
		return nil, false, nil
	}
	coeffs, ok, err := sisterCelineSolveHomogeneousTerms(terms, kVar)
	if err != nil || !ok {
		return nil, ok, err
	}
	scaled, err := creativeTelescopingScaleCoefficients(coeffs)
	if err != nil {
		return nil, false, err
	}
	if creativeTelescopingAllScaledZero(scaled) {
		return nil, false, nil
	}
	for _, coeff := range scaled {
		if polyMVDependsOnVar(coeff, kVar) {
			return nil, false, nil
		}
	}
	residual := sisterCelineResidual(terms, scaled)
	if residual == nil || !residual.Simplify().IsZero() {
		return nil, false, nil
	}
	result := &sisterCelineResult{
		I:                  I,
		J:                  J,
		Terms:              terms,
		Coefficients:       coeffs,
		ScaledCoefficients: scaled,
		Residual:           residual.Simplify(),
		NShiftRatio:        fnRatio,
		KShiftRatio:        fkRatio,
	}
	result.SummandRelation = sisterCelineSummandRelationString(terms, scaled, nVar, kVar, FText)
	result.SumRecurrence = sisterCelineSumRecurrenceString(terms, scaled, nVar)
	return result, true, nil
}

func sisterCelineShiftRatio(fnRatio, fkRatio *RationalFunc, nVar, kVar string, nShift, kShift int) (*RationalFunc, error) {
	out := rationalOne
	if nShift > 0 {
		for h := 0; h < nShift; h++ {
			shifted, err := algorithmHyperShiftRationalFunc(fnRatio, nVar, h)
			if err != nil {
				return nil, err
			}
			out = out.Mul(shifted).Simplify()
		}
	} else if nShift < 0 {
		for h := 1; h <= -nShift; h++ {
			shifted, err := algorithmHyperShiftRationalFunc(fnRatio, nVar, -h)
			if err != nil {
				return nil, err
			}
			out = out.Div(shifted).Simplify()
		}
	}
	kBase := fkRatio
	if nShift != 0 {
		shifted, err := algorithmHyperShiftRationalFunc(kBase, nVar, nShift)
		if err != nil {
			return nil, err
		}
		kBase = shifted
	}
	if kShift > 0 {
		for h := 0; h < kShift; h++ {
			shifted, err := algorithmHyperShiftRationalFunc(kBase, kVar, h)
			if err != nil {
				return nil, err
			}
			out = out.Mul(shifted).Simplify()
		}
	} else if kShift < 0 {
		for h := 1; h <= -kShift; h++ {
			shifted, err := algorithmHyperShiftRationalFunc(kBase, kVar, -h)
			if err != nil {
				return nil, err
			}
			out = out.Div(shifted).Simplify()
		}
	}
	return out.Simplify(), nil
}

func sisterCelineSolveHomogeneousTerms(terms []sisterCelineTerm, kVar string) ([]*RationalFunc, bool, error) {
	commonDen := polyOne
	for _, term := range terms {
		if term.Ratio == nil || term.Ratio.Den == nil || term.Ratio.Den.IsZero() {
			return nil, false, fmt.Errorf("sister_celine: invalid shift-ratio denominator")
		}
		commonDen = commonDen.Mul(term.Ratio.Den)
	}
	scaled := make([]*PolyOverField, len(terms))
	maxDeg := 0
	for i, term := range terms {
		poly, err := wzScaleRationalNumeratorByCommonDen(term.Ratio, commonDen, kVar)
		if err != nil {
			return nil, false, err
		}
		scaled[i] = poly
		if poly != nil && !poly.IsZero() && poly.Degree() > maxDeg {
			maxDeg = poly.Degree()
		}
	}
	mat := NewRFMatrix(maxDeg+1, len(terms))
	for exp := 0; exp <= maxDeg; exp++ {
		for col, poly := range scaled {
			mat.Set(exp, col, getCoefficientForNonlinear(poly, exp).Simplify())
		}
	}
	sol, ok := sisterCelineHomogeneousNullVector(mat)
	if !ok {
		return nil, false, nil
	}
	if !sisterCelineMatrixResidualZero(mat, sol) {
		return nil, false, nil
	}
	return sol, true, nil
}

func sisterCelineHomogeneousNullVector(mat *RFMatrix) ([]*RationalFunc, bool) {
	if mat == nil || mat.Rows == 0 || mat.Cols == 0 {
		return nil, false
	}
	work := mat.Clone()
	pivotRow := 0
	pivotCols := make([]int, work.Cols)
	for i := range pivotCols {
		pivotCols[i] = -1
	}
	for col := 0; col < work.Cols && pivotRow < work.Rows; col++ {
		pivotIdx := -1
		for row := pivotRow; row < work.Rows; row++ {
			if !work.Get(row, col).Simplify().IsZero() {
				pivotIdx = row
				break
			}
		}
		if pivotIdx < 0 {
			continue
		}
		if pivotIdx != pivotRow {
			work.SwapRows(pivotRow, pivotIdx)
		}
		pivot := work.Get(pivotRow, col).Simplify()
		work.ScaleRow(pivotRow, pivot.Inv())
		for row := 0; row < work.Rows; row++ {
			if row == pivotRow {
				continue
			}
			entry := work.Get(row, col).Simplify()
			if entry.IsZero() {
				continue
			}
			work.AddScaledRow(row, pivotRow, entry.Neg())
		}
		pivotCols[col] = pivotRow
		pivotRow++
	}
	freeCol := -1
	for col := work.Cols - 1; col >= 0; col-- {
		if pivotCols[col] < 0 {
			freeCol = col
			break
		}
	}
	if freeCol < 0 {
		return nil, false
	}
	sol := make([]*RationalFunc, work.Cols)
	for col := range sol {
		sol[col] = rationalZero
	}
	sol[freeCol] = rationalOne
	for col, row := range pivotCols {
		if row < 0 {
			continue
		}
		sol[col] = work.Get(row, freeCol).Neg().Simplify()
	}
	return sol, true
}

func sisterCelineMatrixResidualZero(mat *RFMatrix, sol []*RationalFunc) bool {
	if mat == nil || len(sol) != mat.Cols {
		return false
	}
	for row := 0; row < mat.Rows; row++ {
		sum := rationalZero
		for col := 0; col < mat.Cols; col++ {
			sum = sum.Add(mat.Get(row, col).Mul(sol[col])).Simplify()
		}
		if !sum.IsZero() {
			return false
		}
	}
	return true
}

func sisterCelineResidual(terms []sisterCelineTerm, coeffs []*PolyMV) *RationalFunc {
	sum := rationalZero
	for i, term := range terms {
		if i >= len(coeffs) || coeffs[i] == nil || coeffs[i].IsZero() {
			continue
		}
		sum = sum.Add(NewRationalFunc(coeffs[i], polyOne).Mul(term.Ratio)).Simplify()
	}
	return sum.Simplify()
}

func sisterCelineSummandRelationString(terms []sisterCelineTerm, coeffs []*PolyMV, nVar, kVar, summand string) string {
	var pieces []string
	for idx, term := range terms {
		if idx >= len(coeffs) || coeffs[idx] == nil || coeffs[idx].IsZero() {
			continue
		}
		pieces = append(pieces, fmt.Sprintf("(%s)*F(%s,%s)", coeffs[idx].String(), sisterCelineShiftedName(nVar, -term.J), sisterCelineShiftedName(kVar, -term.I)))
	}
	if len(pieces) == 0 {
		pieces = []string{"0"}
	}
	return strings.Join(pieces, " + ") + " = 0, F=" + summand
}

func sisterCelineSumRecurrenceString(terms []sisterCelineTerm, coeffs []*PolyMV, nVar string) string {
	maxJ := 0
	for _, term := range terms {
		if term.J > maxJ {
			maxJ = term.J
		}
	}
	grouped := make([]*PolyMV, maxJ+1)
	for j := range grouped {
		grouped[j] = polyZero
	}
	for idx, term := range terms {
		if idx >= len(coeffs) || coeffs[idx] == nil || coeffs[idx].IsZero() {
			continue
		}
		grouped[term.J] = grouped[term.J].Add(coeffs[idx])
	}
	var pieces []string
	for j, coeff := range grouped {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		pieces = append(pieces, fmt.Sprintf("(%s)*S(%s)", coeff.String(), sisterCelineShiftedName(nVar, -j)))
	}
	if len(pieces) == 0 {
		pieces = []string{"0"}
	}
	return strings.Join(pieces, " + ") + " = 0"
}

func sisterCelineShiftedName(name string, shift int) string {
	if shift == 0 {
		return name
	}
	if shift > 0 {
		return fmt.Sprintf("%s+%d", name, shift)
	}
	return fmt.Sprintf("%s-%d", name, -shift)
}

type sisterCelineProperStats struct {
	sumA        int
	sumB        int
	degP        int
	sawProper   bool
	unsupported bool
}

func sisterCelineBoundLine(expr ast.Expr, nVar, kVar string) string {
	var stats sisterCelineProperStats
	sisterCelineCollectProperStats(expr, 1, nVar, kVar, &stats)
	if stats.unsupported || !stats.sawProper {
		return "proper_term_bound = unavailable (summand was not fully parseable as factorial/binomial proper-hypergeometric data)"
	}
	J := stats.sumB
	I := 1 + stats.degP + J*(stats.sumA-1)
	if I < 0 {
		I = 0
	}
	return fmt.Sprintf("proper_term_bound = I*=%d, J*=%d (deg(P)=%d, sum_abs_n_coeffs=%d, sum_abs_k_coeffs=%d)", I, J, stats.degP, stats.sumA, stats.sumB)
}

func sisterCelineCollectProperStats(expr ast.Expr, sign int, nVar, kVar string, stats *sisterCelineProperStats) {
	if expr == nil || stats == nil || stats.unsupported {
		return
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return
	case *ast.Symbol:
		if e.Name == nVar || e.Name == kVar {
			stats.degP += int(math.Abs(float64(sign)))
		}
		return
	case *ast.UnaryExpr:
		sisterCelineCollectProperStats(e.Expr, sign, nVar, kVar, stats)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			sisterCelineCollectProperStats(e.Left, sign, nVar, kVar, stats)
			sisterCelineCollectProperStats(e.Right, sign, nVar, kVar, stats)
		case ast.BinaryDiv:
			sisterCelineCollectProperStats(e.Left, sign, nVar, kVar, stats)
			sisterCelineCollectProperStats(e.Right, -sign, nVar, kVar, stats)
		case ast.BinaryPow:
			if lit, ok := e.Right.(*ast.NumberLiteral); ok && lit.Value != nil && lit.Value.IsInt() && lit.Value.Num().IsInt64() {
				exp := int(lit.Value.Num().Int64())
				sisterCelineCollectProperStats(e.Left, sign*exp, nVar, kVar, stats)
				return
			}
			if !exprDependsOnVariable(e.Left, nVar) && !exprDependsOnVariable(e.Left, kVar) {
				return
			}
			stats.unsupported = true
		default:
			sisterCelineCollectPolynomialFactor(expr, sign, nVar, kVar, stats)
		}
	case *ast.CallExpr:
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		switch name {
		case "factorial":
			if len(e.Args) != 1 {
				stats.unsupported = true
				return
			}
			sisterCelineAddAffineFactor(e.Args[0], nVar, kVar, stats)
		case "binomial", "binom", "choose":
			if len(e.Args) != 2 {
				stats.unsupported = true
				return
			}
			sisterCelineAddAffineFactor(e.Args[0], nVar, kVar, stats)
			sisterCelineAddAffineFactor(e.Args[1], nVar, kVar, stats)
			diff, err := parseStandaloneExpr("(" + ast.Format(e.Args[0]) + ")-(" + ast.Format(e.Args[1]) + ")")
			if err != nil {
				stats.unsupported = true
				return
			}
			sisterCelineAddAffineFactor(diff, nVar, kVar, stats)
		default:
			if exprDependsOnVariable(expr, nVar) || exprDependsOnVariable(expr, kVar) {
				stats.unsupported = true
			}
		}
	default:
		sisterCelineCollectPolynomialFactor(expr, sign, nVar, kVar, stats)
	}
}

func sisterCelineAddAffineFactor(expr ast.Expr, nVar, kVar string, stats *sisterCelineProperStats) {
	a, okA := wzExprShiftDelta(expr, nVar)
	b, okB := wzExprShiftDelta(expr, kVar)
	if !okA || !okB {
		stats.unsupported = true
		return
	}
	stats.sumA += sisterCelineAbsInt(a)
	stats.sumB += sisterCelineAbsInt(b)
	stats.sawProper = true
}

func sisterCelineCollectPolynomialFactor(expr ast.Expr, sign int, nVar, kVar string, stats *sisterCelineProperStats) {
	if !exprDependsOnVariable(expr, nVar) && !exprDependsOnVariable(expr, kVar) {
		return
	}
	rf, _, err := parseStandaloneRational(ast.Format(expr), kVar)
	if err != nil || rf == nil || rf.Den == nil || !rf.Den.IsOne() {
		stats.unsupported = true
		return
	}
	stats.degP += sisterCelineAbsInt(sign) * sisterCelineTotalDegreeIn(rf.Num, nVar, kVar)
}

func sisterCelineTotalDegreeIn(p *PolyMV, nVar, kVar string) int {
	if p == nil || p.IsZero() || p.IsConstant() {
		return 0
	}
	best := 0
	for t := p.Head; t != nil; t = t.Next {
		deg := sisterCelineTotalDegreeIn(t.Coeff, nVar, kVar)
		if p.Var == nVar || p.Var == kVar {
			deg += t.Exp
		}
		if deg > best {
			best = deg
		}
	}
	return best
}

func sisterCelineAbsInt(n int) int {
	if n < 0 {
		return -n
	}
	return n
}
