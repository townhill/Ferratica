package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// AlgorithmHyperString implements Petkovsek's Algorithm Hyper over Q(n) for
// homogeneous polynomial-coefficient recurrences
//
//	sum_{i=0}^d p_i(n) y(n+i) = 0.
//
// It enumerates the monic Q-divisors prescribed by A=B Algorithm Hyper,
// solves the leading z-equation over Q, solves the auxiliary polynomial
// recurrence by Algorithm Poly's degree bound, and verifies each returned
// ratio against the original recurrence.
func AlgorithmHyperString(coeffsRaw, indexRaw string, opts ...string) (string, error) {
	index := normalizeStandaloneVariable(indexRaw, "n")
	rec, err := parseAlgorithmHyperRecurrence(coeffsRaw, index)
	if err != nil {
		return "", err
	}
	allSolutions := false
	for _, opt := range opts {
		switch strings.ToLower(strings.TrimSpace(opt)) {
		case "", "first":
		case "all", "solutions=all":
			allSolutions = true
		default:
			return "", fmt.Errorf("algorithm_hyper: unsupported option %q; supported option is all", opt)
		}
	}

	solutions, stats, err := algorithmHyperSolve(rec, allSolutions)
	if err != nil {
		return "", err
	}

	var b strings.Builder
	b.WriteString("source = A=B Algorithm Hyper lines 5363-5403; correctness Theorem 8.4.1 lines 5405-5432\n")
	b.WriteString("field = Q(" + rec.IndexVariable + ")\n")
	b.WriteString("recurrence = ")
	b.WriteString(rec.RecurrenceString("y"))
	b.WriteString("\n")
	b.WriteString(fmt.Sprintf("order = %d\n", rec.Order()))
	b.WriteString(fmt.Sprintf("a_candidates = %d\n", stats.ACandidates))
	b.WriteString(fmt.Sprintf("b_candidates = %d\n", stats.BCandidates))
	b.WriteString(fmt.Sprintf("triples_tested = %d\n", stats.TriplesTested))
	if stats.ExtensionGap {
		b.WriteString("warning = rational-field search only; irreducible Q-factors or non-rational z-roots indicate possible algebraic-extension solutions are not enumerated\n")
	}
	if len(solutions) == 0 {
		b.WriteString("result = no hypergeometric solution over Q(" + rec.IndexVariable + ") found\n")
		if stats.BoundIndeterminate {
			b.WriteString("proof_scope = inconclusive because Algorithm Poly degree bound was indeterminate for at least one auxiliary recurrence\n")
		} else {
			b.WriteString("proof_scope = exhaustive rational-field Algorithm Hyper search over monic Q-divisors and rational z-roots\n")
		}
		return b.String(), nil
	}
	for i, sol := range solutions {
		b.WriteString(fmt.Sprintf("solution_%d_ratio = %s\n", i+1, sol.Ratio.String()))
		b.WriteString(fmt.Sprintf("solution_%d_term = %s\n", i+1, sol.Term))
		b.WriteString(fmt.Sprintf("solution_%d_a = %s\n", i+1, sol.A.String()))
		b.WriteString(fmt.Sprintf("solution_%d_b = %s\n", i+1, sol.B.String()))
		b.WriteString(fmt.Sprintf("solution_%d_c = %s\n", i+1, sol.C.String()))
		b.WriteString(fmt.Sprintf("solution_%d_verified = %t\n", i+1, sol.Verified))
	}
	return b.String(), nil
}

type algorithmHyperSolution struct {
	Ratio    *RationalFunc
	Term     string
	A        *PolyOverField
	B        *PolyOverField
	C        *PolyOverField
	Verified bool
}

type algorithmHyperStats struct {
	ACandidates        int
	BCandidates        int
	TriplesTested      int
	ExtensionGap       bool
	BoundIndeterminate bool
}

func parseAlgorithmHyperRecurrence(coeffsRaw, index string) (*PRecursiveOperator, error) {
	parts, err := parseBracketCSVList(strings.TrimSpace(coeffsRaw))
	if err != nil {
		return nil, fmt.Errorf("algorithm_hyper coefficients must be a bracketed list [p0, p1, ...]: %w", err)
	}
	if len(parts) < 2 {
		return nil, fmt.Errorf("algorithm_hyper requires at least two recurrence coefficients")
	}
	coeffs := make([]*PolyOverField, len(parts))
	for i, part := range parts {
		p, err := parseStandalonePoly(part, index)
		if err != nil {
			return nil, fmt.Errorf("p_%d is not a polynomial in %s: %w", i, index, err)
		}
		coeffs[i] = normalizePolyOverFieldInput(p)
	}
	rec := &PRecursiveOperator{
		IndexVariable: index,
		Coefficients:  coeffs,
		Source:        "A=B Algorithm Hyper",
	}
	if rec.leadingZero() {
		return nil, fmt.Errorf("algorithm_hyper: highest recurrence coefficient must be nonzero")
	}
	if coeffs[0] == nil || coeffs[0].IsZero() {
		return nil, fmt.Errorf("algorithm_hyper: trailing recurrence coefficient p_0 must be nonzero")
	}
	return rec, nil
}

func (rec *PRecursiveOperator) Order() int {
	if rec == nil || len(rec.Coefficients) == 0 {
		return 0
	}
	return len(rec.Coefficients) - 1
}

func (rec *PRecursiveOperator) leadingZero() bool {
	return rec == nil || len(rec.Coefficients) == 0 ||
		rec.Coefficients[len(rec.Coefficients)-1] == nil ||
		rec.Coefficients[len(rec.Coefficients)-1].IsZero()
}

func algorithmHyperSolve(rec *PRecursiveOperator, allSolutions bool) ([]algorithmHyperSolution, algorithmHyperStats, error) {
	stats := algorithmHyperStats{}
	if rec == nil || len(rec.Coefficients) < 2 {
		return nil, stats, fmt.Errorf("algorithm_hyper: empty recurrence")
	}
	d := rec.Order()
	index := rec.IndexVariable
	p0 := normalizePolyOverFieldInput(rec.Coefficients[0])
	pdShift, err := gosperShiftPolyByInt(rec.Coefficients[d], -d+1)
	if err != nil {
		return nil, stats, fmt.Errorf("algorithm_hyper: failed to shift p_d(n-d+1): %w", err)
	}

	aCandidates, aGap, err := algorithmHyperMonicDivisors(p0)
	if err != nil {
		return nil, stats, fmt.Errorf("algorithm_hyper: factorization of p_0 failed: %w", err)
	}
	bCandidates, bGap, err := algorithmHyperMonicDivisors(pdShift)
	if err != nil {
		return nil, stats, fmt.Errorf("algorithm_hyper: factorization of p_d(n-d+1) failed: %w", err)
	}
	stats.ACandidates = len(aCandidates)
	stats.BCandidates = len(bCandidates)
	stats.ExtensionGap = aGap || bGap

	seenRatios := map[string]bool{}
	var solutions []algorithmHyperSolution
	for _, a := range aCandidates {
		for _, b := range bCandidates {
			P, err := algorithmHyperPPolys(rec.Coefficients, a, b, d)
			if err != nil {
				return nil, stats, err
			}
			zRoots, zGap, err := algorithmHyperLeadingZRoots(P, index)
			if err != nil {
				return nil, stats, err
			}
			stats.ExtensionGap = stats.ExtensionGap || zGap
			for _, z := range zRoots {
				stats.TriplesTested++
				aux := make([]*PolyOverField, len(P))
				zRF := NewRationalConst(z)
				for i := range P {
					aux[i] = normalizePolyOverFieldInput(P[i].Mul(NewPolyOverFieldConst(rationalFuncPow(zRF, i))))
				}
				c, boundIndeterminate, err := algorithmPolyHomogeneousSolution(aux, index)
				if err != nil {
					return nil, stats, err
				}
				stats.BoundIndeterminate = stats.BoundIndeterminate || boundIndeterminate
				if c == nil || c.IsZero() {
					continue
				}
				ratio, err := algorithmHyperBuildRatio(z, a, b, c)
				if err != nil {
					return nil, stats, err
				}
				ratio = ratio.Simplify()
				if seenRatios[ratio.String()] {
					continue
				}
				verified, err := algorithmHyperVerifyRatio(rec.Coefficients, ratio, index)
				if err != nil {
					return nil, stats, err
				}
				if !verified {
					continue
				}
				seenRatios[ratio.String()] = true
				solutions = append(solutions, algorithmHyperSolution{
					Ratio:    ratio,
					Term:     algorithmHyperTermString(ratio, index),
					A:        normalizePolyOverFieldInput(a),
					B:        normalizePolyOverFieldInput(b),
					C:        normalizePolyOverFieldInput(c),
					Verified: true,
				})
				if !allSolutions {
					return solutions, stats, nil
				}
			}
		}
	}
	return solutions, stats, nil
}

func algorithmHyperMonicDivisors(p *PolyOverField) ([]*PolyOverField, bool, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return nil, false, fmt.Errorf("zero polynomial has infinitely many divisors")
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, false, err
	}
	monicFactors := make([]*PolyOverField, 0, len(factors))
	extensionGap := false
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f == nil || f.IsZero() || f.Degree() == 0 {
			continue
		}
		if f.Degree() > 1 {
			extensionGap = true
		}
		monic, _, err := PolyMonic(f)
		if err != nil {
			return nil, false, err
		}
		monicFactors = append(monicFactors, normalizePolyOverFieldInput(monic))
	}
	divisors := []*PolyOverField{NewPolyOverFieldConst(rationalOne)}
	for _, factor := range monicFactors {
		current := append([]*PolyOverField(nil), divisors...)
		for _, d := range current {
			divisors = append(divisors, normalizePolyOverFieldInput(d.Mul(factor)))
		}
	}
	unique := make([]*PolyOverField, 0, len(divisors))
	seen := map[string]bool{}
	for _, div := range divisors {
		div, _, err = PolyMonic(div)
		if err != nil {
			return nil, false, err
		}
		key := div.String()
		if !seen[key] {
			seen[key] = true
			unique = append(unique, normalizePolyOverFieldInput(div))
		}
	}
	sort.Slice(unique, func(i, j int) bool {
		if unique[i].Degree() != unique[j].Degree() {
			return unique[i].Degree() < unique[j].Degree()
		}
		return unique[i].String() < unique[j].String()
	})
	return unique, extensionGap, nil
}

func algorithmHyperPPolys(coeffs []*PolyOverField, a, b *PolyOverField, d int) ([]*PolyOverField, error) {
	P := make([]*PolyOverField, d+1)
	for i := 0; i <= d; i++ {
		acc := normalizePolyOverFieldInput(coeffs[i])
		for j := 0; j <= i-1; j++ {
			shifted, err := gosperShiftPolyByInt(a, j)
			if err != nil {
				return nil, fmt.Errorf("algorithm_hyper: failed shifting a(n+%d): %w", j, err)
			}
			acc = acc.Mul(shifted)
		}
		for j := i; j <= d-1; j++ {
			shifted, err := gosperShiftPolyByInt(b, j)
			if err != nil {
				return nil, fmt.Errorf("algorithm_hyper: failed shifting b(n+%d): %w", j, err)
			}
			acc = acc.Mul(shifted)
		}
		P[i] = normalizePolyOverFieldInput(acc)
	}
	return P, nil
}

func algorithmHyperLeadingZRoots(P []*PolyOverField, index string) ([]*big.Rat, bool, error) {
	m := -1
	for _, p := range P {
		if p != nil && !p.IsZero() && p.Degree() > m {
			m = p.Degree()
		}
	}
	if m < 0 {
		return nil, false, nil
	}
	zPoly := NewPolyOverFieldZero()
	for i, p := range P {
		alpha := getCoefficientForNonlinear(p, m)
		if alpha == nil || alpha.IsZero() {
			continue
		}
		if i == 0 {
			zPoly = zPoly.Add(NewPolyOverFieldConst(alpha))
		} else {
			zPoly = zPoly.Add(NewPolyOverFieldMonomial("z", alpha, i))
		}
	}
	zPoly = normalizePolyOverFieldInput(zPoly)
	if zPoly.IsZero() {
		return nil, true, nil
	}
	if zPoly.Degree() == 0 {
		return nil, false, nil
	}
	factors, err := FactorUnivariateQ(zPoly)
	if err != nil {
		return nil, false, fmt.Errorf("algorithm_hyper: failed factoring leading z-equation %s: %w", zPoly.String(), err)
	}
	var roots []*big.Rat
	seen := map[string]bool{}
	extensionGap := false
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() == 0 {
			continue
		}
		if factor.Degree() != 1 {
			extensionGap = true
			continue
		}
		root, ok := algorithmHyperLinearRoot(factor)
		if !ok || root.Sign() == 0 {
			continue
		}
		key := root.String()
		if !seen[key] {
			seen[key] = true
			roots = append(roots, root)
		}
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i].Cmp(roots[j]) < 0 })
	_ = index
	return roots, extensionGap, nil
}

func algorithmHyperLinearRoot(p *PolyOverField) (*big.Rat, bool) {
	if p == nil || p.Degree() != 1 {
		return nil, false
	}
	lc, ok := algorithmHyperConstantRat(p.LeadingCoeff())
	if !ok || lc.Sign() == 0 {
		return nil, false
	}
	c0 := big.NewRat(0, 1)
	if p.Const != nil && !p.Const.IsZero() {
		var okConst bool
		c0, okConst = algorithmHyperConstantRat(p.Const)
		if !okConst {
			return nil, false
		}
	}
	return new(big.Rat).Neg(new(big.Rat).Quo(c0, lc)), true
}

func algorithmPolyHomogeneousSolution(coeffs []*PolyOverField, index string) (*PolyOverField, bool, error) {
	bound, indeterminate, err := algorithmPolyDegreeBoundHomogeneous(coeffs, index)
	if err != nil {
		return nil, indeterminate, err
	}
	if bound < 0 {
		return nil, indeterminate, nil
	}
	solution, err := algorithmPolySolveHomogeneousBound(coeffs, index, bound)
	if err != nil {
		return nil, indeterminate, err
	}
	return solution, indeterminate, nil
}

func algorithmPolyDegreeBoundHomogeneous(coeffs []*PolyOverField, index string) (int, bool, error) {
	r := len(coeffs) - 1
	q := make([]*PolyOverField, r+1)
	for j := 0; j <= r; j++ {
		sum := NewPolyOverFieldZero()
		for i := j; i <= r; i++ {
			if coeffs[i] == nil || coeffs[i].IsZero() {
				continue
			}
			bin := new(big.Int).Binomial(int64(i), int64(j))
			sum = sum.Add(coeffs[i].Mul(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).SetInt(bin)))))
		}
		q[j] = normalizePolyOverFieldInput(sum)
	}
	b := -1 << 30
	for j, qj := range q {
		if qj == nil || qj.IsZero() {
			continue
		}
		if val := qj.Degree() - j; val > b {
			b = val
		}
	}
	if b == -1<<30 {
		return 0, true, nil
	}

	alpha := NewPolyOverFieldZero()
	for j, qj := range q {
		if qj == nil || qj.IsZero() || qj.Degree()-j != b {
			continue
		}
		lc := qj.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			continue
		}
		alpha = alpha.Add(algorithmHyperFallingPolynomial("D", j).Mul(NewPolyOverFieldConst(lc)))
	}
	alpha = normalizePolyOverFieldInput(alpha)
	if alpha.IsZero() {
		return max(0, -b-1), true, nil
	}
	d1, gap, err := algorithmHyperMaxNonnegativeIntegerRoot(alpha)
	if err != nil {
		return 0, gap, err
	}
	return max(0, max(-b-1, d1)), gap, nil
}

func algorithmHyperFallingPolynomial(variable string, order int) *PolyOverField {
	p := NewPolyOverFieldConst(rationalOne)
	for h := 0; h < order; h++ {
		p = p.Mul(holonomicLinearPolynomial(variable, -h))
	}
	return normalizePolyOverFieldInput(p)
}

func algorithmHyperMaxNonnegativeIntegerRoot(p *PolyOverField) (int, bool, error) {
	if p == nil || p.IsZero() || p.Degree() == 0 {
		return -1, p != nil && p.IsZero(), nil
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return -1, false, err
	}
	maxRoot := -1
	extensionGap := false
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() == 0 {
			continue
		}
		if factor.Degree() != 1 {
			extensionGap = true
			continue
		}
		root, ok := algorithmHyperLinearRoot(factor)
		if !ok || root.Sign() < 0 || !root.IsInt() {
			continue
		}
		if n := int(root.Num().Int64()); n > maxRoot {
			maxRoot = n
		}
	}
	return maxRoot, extensionGap, nil
}

func algorithmPolySolveHomogeneousBound(coeffs []*PolyOverField, index string, degree int) (*PolyOverField, error) {
	if degree < 0 {
		return nil, nil
	}
	nVars := degree + 1
	columns := make([]*PolyOverField, nVars)
	maxDeg := 0
	for k := 0; k <= degree; k++ {
		col := NewPolyOverFieldZero()
		basis := NewPolyOverFieldConst(rationalOne)
		if k > 0 {
			basis = NewPolyOverFieldMonomial(index, rationalOne, k)
		}
		for i, coeff := range coeffs {
			if coeff == nil || coeff.IsZero() {
				continue
			}
			shifted, err := gosperShiftPolyByInt(basis, i)
			if err != nil {
				return nil, fmt.Errorf("Algorithm Poly: failed shifting basis degree %d by %d: %w", k, i, err)
			}
			col = col.Add(coeff.Mul(shifted))
		}
		col = normalizePolyOverFieldInput(col)
		columns[k] = col
		if col != nil && !col.IsZero() && col.Degree() > maxDeg {
			maxDeg = col.Degree()
		}
	}

	rows := make([][]*big.Rat, 0, maxDeg+1)
	for exp := 0; exp <= maxDeg; exp++ {
		row := make([]*big.Rat, nVars)
		nonzero := false
		for colIdx, col := range columns {
			rf := getCoefficientForNonlinear(col, exp)
			rat, ok := algorithmHyperConstantRat(rf)
			if !ok {
				return nil, fmt.Errorf("Algorithm Poly: non-rational coefficient in auxiliary system")
			}
			row[colIdx] = rat
			if rat.Sign() != 0 {
				nonzero = true
			}
		}
		if nonzero {
			rows = append(rows, row)
		}
	}
	sol, ok := algorithmHyperNullVector(rows, nVars)
	if !ok {
		return nil, nil
	}
	result := NewPolyOverFieldZero()
	for k, coeff := range sol {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		rf := NewRationalConst(coeff)
		if k == 0 {
			result = result.Add(NewPolyOverFieldConst(rf))
		} else {
			result = result.Add(NewPolyOverFieldMonomial(index, rf, k))
		}
	}
	return normalizePolyOverFieldInput(result), nil
}

func algorithmHyperNullVector(rows [][]*big.Rat, nVars int) ([]*big.Rat, bool) {
	if nVars <= 0 {
		return nil, false
	}
	if len(rows) == 0 {
		sol := make([]*big.Rat, nVars)
		for i := range sol {
			sol[i] = big.NewRat(0, 1)
		}
		sol[0] = big.NewRat(1, 1)
		return sol, true
	}
	work := make([][]*big.Rat, len(rows))
	for i := range rows {
		if len(rows[i]) != nVars {
			return nil, false
		}
		work[i] = make([]*big.Rat, nVars)
		for j := 0; j < nVars; j++ {
			if rows[i][j] == nil {
				work[i][j] = big.NewRat(0, 1)
			} else {
				work[i][j] = new(big.Rat).Set(rows[i][j])
			}
		}
	}
	pivotRow := 0
	pivotCols := make([]int, 0, nVars)
	for col := 0; col < nVars && pivotRow < len(work); col++ {
		piv := -1
		for r := pivotRow; r < len(work); r++ {
			if work[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			continue
		}
		if piv != pivotRow {
			work[pivotRow], work[piv] = work[piv], work[pivotRow]
		}
		inv := new(big.Rat).Inv(work[pivotRow][col])
		for c := col; c < nVars; c++ {
			work[pivotRow][c].Mul(work[pivotRow][c], inv)
		}
		for r := 0; r < len(work); r++ {
			if r == pivotRow || work[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(work[r][col])
			for c := col; c < nVars; c++ {
				sub := new(big.Rat).Mul(factor, work[pivotRow][c])
				work[r][c].Sub(work[r][c], sub)
			}
		}
		pivotCols = append(pivotCols, col)
		pivotRow++
	}
	pivotSet := map[int]int{}
	for row, col := range pivotCols {
		pivotSet[col] = row
	}
	freeCol := -1
	for col := nVars - 1; col >= 0; col-- {
		if _, ok := pivotSet[col]; !ok {
			freeCol = col
			break
		}
	}
	if freeCol < 0 {
		return nil, false
	}
	sol := make([]*big.Rat, nVars)
	for i := range sol {
		sol[i] = big.NewRat(0, 1)
	}
	sol[freeCol] = big.NewRat(1, 1)
	for col, row := range pivotSet {
		sol[col] = new(big.Rat).Neg(work[row][freeCol])
	}
	return sol, true
}

func algorithmHyperBuildRatio(z *big.Rat, a, b, c *PolyOverField) (*RationalFunc, error) {
	aRF, err := PolyOverFieldToRationalFuncMultivariate(a)
	if err != nil {
		return nil, err
	}
	bRF, err := PolyOverFieldToRationalFuncMultivariate(b)
	if err != nil {
		return nil, err
	}
	cRF, err := PolyOverFieldToRationalFuncMultivariate(c)
	if err != nil {
		return nil, err
	}
	cShift, err := gosperShiftPolyByInt(c, 1)
	if err != nil {
		return nil, err
	}
	cShiftRF, err := PolyOverFieldToRationalFuncMultivariate(cShift)
	if err != nil {
		return nil, err
	}
	return NewRationalConst(z).Mul(aRF).Div(bRF).Mul(cShiftRF).Div(cRF).Simplify(), nil
}

func algorithmHyperVerifyRatio(coeffs []*PolyOverField, ratio *RationalFunc, index string) (bool, error) {
	product := rationalOne
	sum := rationalZero
	for i, coeff := range coeffs {
		coeffRF, err := PolyOverFieldToRationalFuncMultivariate(coeff)
		if err != nil {
			return false, err
		}
		sum = sum.Add(coeffRF.Mul(product)).Simplify()
		if i < len(coeffs)-1 {
			shifted, err := algorithmHyperShiftRationalFunc(ratio, index, i)
			if err != nil {
				return false, err
			}
			product = product.Mul(shifted).Simplify()
		}
	}
	return sum.Simplify().IsZero(), nil
}

func algorithmHyperShiftRationalFunc(r *RationalFunc, index string, shift int) (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return rationalZero, nil
	}
	num, err := polyMVToPolyOverFieldByVar(r.Num, index)
	if err != nil {
		return nil, err
	}
	den, err := polyMVToPolyOverFieldByVar(r.Den, index)
	if err != nil {
		return nil, err
	}
	numShift, err := gosperShiftPolyByInt(num, shift)
	if err != nil {
		return nil, err
	}
	denShift, err := gosperShiftPolyByInt(den, shift)
	if err != nil {
		return nil, err
	}
	numRF, err := PolyOverFieldToRationalFuncMultivariate(numShift)
	if err != nil {
		return nil, err
	}
	denRF, err := PolyOverFieldToRationalFuncMultivariate(denShift)
	if err != nil {
		return nil, err
	}
	return numRF.Div(denRF).Simplify(), nil
}

func algorithmHyperTermString(ratio *RationalFunc, index string) string {
	if ratio == nil {
		return "0"
	}
	ratio = ratio.Simplify()
	if ratio.IsConstant() {
		if c, ok := algorithmHyperConstantRat(ratio); ok {
			if c.Cmp(big.NewRat(1, 1)) == 0 {
				return "1"
			}
			return "(" + algorithmHyperFormatRat(c) + ")^" + index
		}
	}
	if algorithmHyperRatioIsNPlusOne(ratio, index) {
		return "factorial(" + index + ")"
	}
	return "product_{k=0}^{" + index + "-1} (" + strings.ReplaceAll(ratio.String(), index, "k") + ")"
}

func algorithmHyperRatioIsNPlusOne(ratio *RationalFunc, index string) bool {
	want := NewRationalFunc(NewPolyVar(index).Add(polyOne), polyOne)
	return ratio.Simplify().Sub(want).Simplify().IsZero()
}

func algorithmHyperConstantRat(r *RationalFunc) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), true
	}
	if !r.IsConstant() || r.Num == nil || r.Den == nil || r.Num.Const == nil || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

func algorithmHyperFormatRat(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.String()
}
