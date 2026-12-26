package polynomial

import (
	"math/big"
	"sort"
	"strings"
	"time"
)

type parallelLogTerm struct {
	Coeff *RationalFunc
	Arg   *PolyMV
}

func parallelCoeffFromRat(c *big.Rat) *RationalFunc {
	if c == nil || c.Sign() == 0 {
		return rationalZero
	}
	return NewRationalConst(new(big.Rat).Set(c))
}

func parallelCoeffIsZero(c *RationalFunc, field *DifferentialField) bool {
	if c == nil || c.IsZero() {
		return true
	}
	if field != nil {
		return IsZeroInField(c, field)
	}
	return c.Simplify().IsZero()
}

func parallelCoeffMulRat(c *RationalFunc, r *big.Rat) *RationalFunc {
	if c == nil || c.IsZero() || r == nil || r.Sign() == 0 {
		return rationalZero
	}
	return c.Mul(NewRationalConst(r)).Simplify()
}

func parallelCoeffEqualsRat(c *RationalFunc, r *big.Rat) bool {
	if c == nil {
		return r == nil || r.Sign() == 0
	}
	if r == nil {
		r = new(big.Rat)
	}
	return c.Sub(NewRationalConst(r)).Simplify().IsZero()
}

func tryParallelRischHeuristic(f *RationalFunc, field *DifferentialField, deadline time.Time) (*RationalFunc, []parallelLogTerm, bool) {
	// Every phase below accepts v when D(v) = f in field's derivation. With a hyperbolic placeholder
	// under f that derivation is not the derivative: for y^2 = cosh(x) the field has D(y) = 0, and
	// sqrt(cosh(x))*(x^2 + ... + log(x)) was integrated term by term with y held constant. The
	// phases already turned away a placeholder named in f itself; one under a generator of f is the
	// same symbol (Ferratica-ouwe9). No candidate, no verdict.
	if writtenOverHyperbolicPlaceholder(f, field) {
		return nil, nil, false
	}
	if v, logs, ok := tryParallelRischPolynomialWithLogs(f, field); ok {
		return v, logs, true
	}
	if v, logs, ok := tryParallelIntegrateHypertangentPhase2(f, field); ok {
		return v, logs, true
	}
	if v, logs, ok := tryParallelIntegrateMixedPhase3(f, field); ok {
		return v, logs, true
	}
	if v, logs, ok := tryParallelIntegratePhase4(f, field, deadline); ok {
		return v, logs, true
	}
	return nil, nil, false
}

// tryParallelRischPolynomialWithLogs extends the polynomial ansatz by optionally allowing
// a logarithmic part:
//
//	f = D(v) + Σ cᵢ·D(log(qᵢ)) = D(v) + Σ cᵢ·D(qᵢ)/qᵢ
//
// where v is a polynomial (denominator 1) in the tower variables and cᵢ are constants.
// It returns (v, logTerms, true) only if verified by exact equality.
func tryParallelRischPolynomialWithLogs(f *RationalFunc, field *DifferentialField) (*RationalFunc, []parallelLogTerm, bool) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil, false
	}
	f = f.Simplify()
	if f.IsZero() {
		return rationalZero, nil, true
	}
	// Reject unprocessed function-call symbols like "sinh(x)" / "cosh(x)".
	// These are placeholders until preprocessing rewrites them into exp/tan towers.
	for _, v := range collectPolyVariables(f.Num) {
		if strings.Contains(v, "(") {
			return nil, nil, false
		}
	}
	for _, v := range collectPolyVariables(f.Den) {
		if strings.Contains(v, "(") {
			return nil, nil, false
		}
	}

	if f.Den == nil || f.Den.IsZero() {
		return nil, nil, false
	}

	// Variables to consider in the ansatz:
	// - all variables occurring in f
	// - the base variable (often needed even if f doesn't mention it, e.g. ∫log(x)dx)
	// - and closure under variables appearing in D(v) for those variables
	varSet := make(map[string]struct{})
	for _, v := range collectPolyVariables(f.Num) {
		varSet[v] = struct{}{}
	}
	varSet[field.BaseVar] = struct{}{}
	changed := true
	for changed {
		changed = false
		for v := range varSet {
			dv := field.DerivOp.VarDeriv[v]
			if dv == nil {
				continue
			}
			for _, w := range collectPolyVariables(dv.Num) {
				if _, ok := varSet[w]; !ok {
					varSet[w] = struct{}{}
					changed = true
				}
			}
			for _, w := range collectPolyVariables(dv.Den) {
				if _, ok := varSet[w]; !ok {
					varSet[w] = struct{}{}
					changed = true
				}
			}
		}
	}

	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	if len(vars) == 0 {
		return nil, nil, false
	}
	sort.Strings(vars)

	degBounds := make(map[string]int, len(vars))
	totalTerms := 1
	const maxBasisTerms = 250
	for _, v := range vars {
		deg := rationalFuncDegree(f, v)
		if deg < 0 {
			deg = 0
		}
		if dv, ok := field.DerivOp.VarDeriv[v]; ok && dv != nil && !dv.IsZero() {
			dvDeg := rationalFuncDegree(dv, v)
			if dvDeg < 0 {
				dvDeg = 0
			}
			if dvDeg == 0 {
				deg++
			}
		}
		if deg < 0 {
			deg = 0
		}
		if maxExp, ok := fieldAlgebraicVarMaxExp(field, v); ok && deg > maxExp {
			deg = maxExp
		}
		degBounds[v] = deg
		totalTerms *= (deg + 1)
		if totalTerms > maxBasisTerms {
			return nil, nil, false
		}
	}

	type basisMonomial struct {
		key string
	}
	basis := make([]basisMonomial, 0, totalTerms)
	var buildBasis func(i int, exps map[string]int)
	buildBasis = func(i int, exps map[string]int) {
		if i == len(vars) {
			if len(exps) == 0 {
				// Skip constant term: it only contributes a free variable (D(const)=0).
				return
			}
			basis = append(basis, basisMonomial{key: encodeMonomial(exps)})
			return
		}
		v := vars[i]
		max := degBounds[v]
		for e := 0; e <= max; e++ {
			if e == 0 {
				buildBasis(i+1, exps)
				continue
			}
			next := make(map[string]int, len(exps)+1)
			for k, val := range exps {
				next[k] = val
			}
			next[v] = e
			buildBasis(i+1, next)
		}
	}
	buildBasis(0, map[string]int{})
	if len(basis) == 0 {
		return nil, nil, false
	}

	// Prepare monomial PolyMV values and derivatives.
	D := field.DerivOp
	derivs := make([]*RationalFunc, len(basis))
	dens := make([]*PolyMV, 0, len(basis)+4)
	dens = append(dens, f.Den)

	for i, bm := range basis {
		exp := decodeMonomial(bm.key)
		mono := polyOne
		for v, e := range exp {
			mono = mono.Mul(polyMVPow(NewPolyVar(v), e))
		}
		r := D.DerivPolyMV(mono)
		if r == nil {
			return nil, nil, false
		}
		r = r.Simplify()
		derivs[i] = r
		if r.Den != nil && !r.Den.IsOne() {
			dens = append(dens, r.Den)
		}
	}

	// Candidate log terms from the denominator structure.
	qCandidates := parallelLogCandidates(f.Den)
	var logTerms []parallelLogTerm
	wTerms := make([]*RationalFunc, 0, len(qCandidates))
	qUsed := make([]*PolyMV, 0, len(qCandidates))
	for _, q := range qCandidates {
		if q == nil || q.IsZero() || q.IsOne() {
			continue
		}
		Dq := D.DerivPolyMV(q)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		w := Dq.Div(NewRationalFunc(q, polyOne)).Simplify()
		if w.IsZero() {
			continue
		}
		wTerms = append(wTerms, w)
		qUsed = append(qUsed, q)
		if w.Den != nil && !w.Den.IsOne() {
			dens = append(dens, w.Den)
		}
	}

	// Compute a common denominator for coefficient matching.
	commonDen := polyOne
	for _, den := range dens {
		if den == nil || den.IsOne() {
			continue
		}
		commonDen = polyMVLCM(commonDen, den)
	}
	if commonDen == nil || commonDen.IsZero() {
		return nil, nil, false
	}

	// Build scaled polynomials P_i = num_i * (commonDen/den_i), and P_f similarly.
	scaledBasis := make([]densePoly, len(derivs))
	scaledW := make([]densePoly, len(wTerms))
	allKeys := make(map[string]int)

	pf, ok := scaleRationalToPoly(f, commonDen, field)
	if !ok {
		return nil, nil, false
	}
	for k := range pf {
		allKeys[k] = 0
	}

	for i, r := range derivs {
		p, ok := scaleRationalToPoly(r, commonDen, field)
		if !ok {
			return nil, nil, false
		}
		scaledBasis[i] = p
		for k := range p {
			allKeys[k] = 0
		}
	}
	for i, w := range wTerms {
		p, ok := scaleRationalToPoly(w, commonDen, field)
		if !ok {
			return nil, nil, false
		}
		scaledW[i] = p
		for k := range p {
			allKeys[k] = 0
		}
	}

	// Map monomial keys to row indices.
	keys := make([]string, 0, len(allKeys))
	for k := range allKeys {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for i, k := range keys {
		allKeys[k] = i
	}

	m := len(keys)
	nPoly := len(basis)
	nLog := len(wTerms)
	n := nPoly + nLog
	A := make([][]*big.Rat, m)
	bvec := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		A[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			A[i][j] = new(big.Rat)
		}
		bvec[i] = new(big.Rat)
	}

	for k, coeff := range pf {
		row := allKeys[k]
		bvec[row].Set(coeff)
	}
	for j := 0; j < n; j++ {
		if j < nPoly {
			for k, coeff := range scaledBasis[j] {
				row := allKeys[k]
				A[row][j].Set(coeff)
			}
			continue
		}
		for k, coeff := range scaledW[j-nPoly] {
			row := allKeys[k]
			A[row][j].Set(coeff)
		}
	}

	solution, ok := solveRationalMatrix(A, bvec)
	if !ok {
		return nil, nil, false
	}
	if len(solution) != n {
		return nil, nil, false
	}

	vDense := make(densePoly)
	for i := 0; i < nPoly; i++ {
		c := solution[i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		vDense = densePolyAddCoefficient(vDense, basis[i].key, c)
	}
	vPoly := densePolyToPolyMV(vDense)
	v := NewRationalFunc(vPoly, polyOne).Simplify()

	// Build log terms from the solution tail.
	if nLog > 0 {
		for i := 0; i < nLog; i++ {
			c := solution[nPoly+i]
			if c == nil || c.Sign() == 0 {
				continue
			}
			if i >= len(qUsed) {
				continue
			}
			q := qUsed[i]
			if q == nil || q.IsZero() || q.IsOne() {
				continue
			}
			logTerms = append(logTerms, parallelLogTerm{Coeff: parallelCoeffFromRat(c), Arg: q})
		}
	}

	// Verify: f == D(v) + Σ cᵢ*D(qᵢ)/qᵢ.
	sum := D.DerivRationalFunc(v).Simplify()
	for _, term := range logTerms {
		if parallelCoeffIsZero(term.Coeff, field) || term.Arg == nil {
			continue
		}
		Dq := D.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		w := Dq.Div(NewRationalFunc(term.Arg, polyOne)).Simplify()
		if w.IsZero() {
			continue
		}
		sum = sum.Add(w.Mul(term.Coeff)).Simplify()
	}
	if CertifyZeroInField(sum.Sub(f), field).Status != ZeroInFieldZero {
		return nil, nil, false
	}
	return v, logTerms, true
}

func scaleRationalToPoly(r *RationalFunc, commonDen *PolyMV, field *DifferentialField) (densePoly, bool) {
	if r == nil {
		return nil, false
	}
	if commonDen == nil || commonDen.IsZero() {
		return nil, false
	}
	den := r.Den
	if den == nil {
		den = polyOne
	}
	if den.IsOne() {
		scaled := NewRationalFunc(r.Num.Mul(commonDen), polyOne)
		if fieldHasExtensionType(field, ExtensionAlgebraic) || (field != nil && field.HasAlgebraicConstants()) {
			if reduced, err := ReduceRationalFuncModuloField(scaled, field); err == nil && reduced != nil {
				scaled = reduced
			}
		}
		if scaled.Den == nil || !scaled.Den.IsOne() {
			return nil, false
		}
		dp := polyMVToDense(scaled.Num)
		if dp == nil && scaled.Num != nil && !scaled.Num.IsZero() {
			return nil, false
		}
		return dp, true
	}
	q, err := PolyMVExactDiv(commonDen, den)
	if err != nil {
		return nil, false
	}
	scaled := NewRationalFunc(r.Num.Mul(q), polyOne)
	if fieldHasExtensionType(field, ExtensionAlgebraic) || (field != nil && field.HasAlgebraicConstants()) {
		if reduced, err := ReduceRationalFuncModuloField(scaled, field); err == nil && reduced != nil {
			scaled = reduced
		}
	}
	if scaled.Den == nil || !scaled.Den.IsOne() {
		return nil, false
	}
	dp := polyMVToDense(scaled.Num)
	if dp == nil && scaled.Num != nil && !scaled.Num.IsZero() {
		return nil, false
	}
	return dp, true
}

func parallelLogCandidates(den *PolyMV) []*PolyMV {
	if den == nil || den.IsZero() || den.IsOne() {
		return nil
	}

	seen := make(map[string]bool)
	var out []*PolyMV

	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		key := p.String()
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, p)
	}

	// Always consider the full denominator (works for patterns like exp(x)/(exp(x)+1)).
	add(den)

	// Extract a monomial common factor m = Π v^{minExp_v} across all monomials in den.
	// This catches factors like x in x*(t+1) without full multivariate factorization.
	dp := polyMVToDense(den)
	if len(dp) == 0 {
		return out
	}

	varKeys := make(map[string]struct{})
	minExp := make(map[string]int)
	first := true
	for monKey := range dp {
		exp := decodeMonomial(monKey)
		for v := range exp {
			varKeys[v] = struct{}{}
		}
	}
	for v := range varKeys {
		minExp[v] = 0
	}
	for monKey := range dp {
		exp := decodeMonomial(monKey)
		if first {
			for v := range varKeys {
				minExp[v] = exp[v]
			}
			first = false
			continue
		}
		for v := range varKeys {
			if exp[v] < minExp[v] {
				minExp[v] = exp[v]
			}
		}
	}

	monoFactor := polyOne
	hasFactor := false
	for v, e := range minExp {
		if e <= 0 {
			continue
		}
		hasFactor = true
		monoFactor = monoFactor.Mul(polyMVPow(NewPolyVar(v), e))
		// log(v) already covers log(v^e) up to a constant factor e.
		add(NewPolyVar(v))
	}

	if hasFactor && !monoFactor.IsOne() {
		rest, err := PolyMVExactDiv(den, monoFactor)
		if err == nil && rest != nil && !rest.IsZero() && !rest.IsOne() {
			add(rest)
		}
	}

	// Keep list small: we only use a few candidate logs in Phase 1.
	const maxCandidates = 6
	if len(out) > maxCandidates {
		out = out[:maxCandidates]
	}
	return out
}

// solveRationalMatrix solves A*x = b over ℚ using Gauss-Jordan elimination.
// It returns a particular solution with free variables set to 0.
func solveRationalMatrix(A [][]*big.Rat, b []*big.Rat) ([]*big.Rat, bool) {
	if len(A) == 0 || len(A[0]) == 0 || len(b) != len(A) {
		return nil, false
	}
	m := len(A)
	n := len(A[0])

	aug := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		if len(A[i]) != n {
			return nil, false
		}
		aug[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			aug[i][j] = new(big.Rat).Set(A[i][j])
		}
		aug[i][n] = new(big.Rat).Set(b[i])
	}

	pivotRowForCol := make([]int, n)
	for i := range pivotRowForCol {
		pivotRowForCol[i] = -1
	}

	pivotRow := 0
	for col := 0; col < n && pivotRow < m; col++ {
		pivotIdx := -1
		for i := pivotRow; i < m; i++ {
			if aug[i][col].Sign() != 0 {
				pivotIdx = i
				break
			}
		}
		if pivotIdx == -1 {
			continue
		}
		if pivotIdx != pivotRow {
			aug[pivotRow], aug[pivotIdx] = aug[pivotIdx], aug[pivotRow]
		}

		pivotVal := new(big.Rat).Set(aug[pivotRow][col])
		pivotInv := new(big.Rat).Inv(pivotVal)
		for j := 0; j <= n; j++ {
			aug[pivotRow][j].Mul(aug[pivotRow][j], pivotInv)
		}

		for i := 0; i < m; i++ {
			if i == pivotRow || aug[i][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Neg(aug[i][col])
			for j := 0; j <= n; j++ {
				tmp := new(big.Rat).Mul(aug[pivotRow][j], factor)
				aug[i][j].Add(aug[i][j], tmp)
			}
		}

		pivotRowForCol[col] = pivotRow
		pivotRow++
	}

	// Check for inconsistency: [0 ... 0 | c] with c != 0.
	for i := 0; i < m; i++ {
		allZero := true
		for j := 0; j < n; j++ {
			if aug[i][j].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && aug[i][n].Sign() != 0 {
			return nil, false
		}
	}

	sol := make([]*big.Rat, n)
	for j := 0; j < n; j++ {
		sol[j] = new(big.Rat)
		if piv := pivotRowForCol[j]; piv >= 0 {
			sol[j].Set(aug[piv][n])
		}
	}
	return sol, true
}
