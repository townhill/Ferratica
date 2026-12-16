package polynomial

import (
	"math/big"
	"sort"
	"strings"
)

type monomialTowerInfo struct {
	vars          []string
	specialPolys  []*PolyMV
	denClear      *PolyMV
	activeCount   int
	containsHyper bool
	containsTan   bool
}

func monomialTowerPhase3Info(field *DifferentialField) (*monomialTowerInfo, bool) {
	if field == nil || field.DerivOp == nil {
		return nil, false
	}
	info := &monomialTowerInfo{
		vars:         orderedTowerVars(field),
		specialPolys: nil,
		denClear:     denDK(field),
	}
	if info.denClear == nil || info.denClear.IsZero() {
		return nil, false
	}

	// Collect special polynomials per Theorem 10.2.2:
	// - hyperexponential t
	// - hypertangent (1 ± t^2)
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		mi, err := AnalyzeMonomial(field.DerivOp, ext.Var)
		if err != nil {
			return nil, false
		}
		switch mi.Type {
		case MonomialTypePrimitive:
			// Primitive monomials only count as "active" if Dt != 0. This allows
			// algebraic constants like i = sqrt(-1) (Dt = 0) to appear without
			// forcing Phase 3 on otherwise single-monomial fields.
			dt := field.DerivOp.VarDeriv[ext.Var]
			if dt != nil && !dt.IsZero() {
				info.activeCount++
			}
		case MonomialTypeHyperexponential:
			info.containsHyper = true
			info.activeCount++
			info.specialPolys = append(info.specialPolys, NewPolyVar(ext.Var))
		case MonomialTypeHypertangent:
			info.containsTan = true
			info.activeCount++
			t := NewPolyVar(ext.Var)
			tt := t.Mul(t)
			if mi.IsHyperbolic {
				info.specialPolys = append(info.specialPolys, NewPolyConst(big.NewRat(1, 1)).Sub(tt))
			} else {
				info.specialPolys = append(info.specialPolys, tt.Add(NewPolyConst(big.NewRat(1, 1))))
			}
		default:
			return nil, false
		}
	}

	// Phase 3 targets mixed monomial towers. If there's only one "active" monomial
	// (e.g., just exp(x) or just tan(x/2)), Phase 1/2 are the intended fast paths.
	if info.activeCount < 2 {
		return nil, false
	}
	// This Phase 3 subset relies on Bronstein's known special polynomials for
	// hyperexponential and hypertangent monomials. Pure primitive/logarithmic
	// towers have no such special part here; route them to the primitive tower or
	// Step C candidate solver instead of building a large artificial LCM system.
	if !info.containsHyper && !info.containsTan {
		return nil, false
	}
	return info, true
}

func extractSpecialPowerFactor(d *PolyMV, s *PolyMV, maxPow int) (*PolyMV, *PolyMV) {
	if d == nil || d.IsZero() || s == nil || s.IsZero() || s.IsOne() {
		return d, polyOne
	}
	dn := d
	ds := polyOne
	for i := 0; i < maxPow; i++ {
		q, err := PolyMVExactDiv(dn, s)
		if err != nil || q == nil || q.IsZero() {
			break
		}
		dn = q
		ds = ds.Mul(s)
	}
	return dn, ds
}

// tryParallelIntegrateMixedPhase3 implements a safe subset of Bronstein Ch.10 ParallelIntegrate for
// mixed monomial towers (hyperexponential/primitive with hypertangent). It intentionally avoids
// full multivariate splitting-factorization by extracting a conservative special part d_s from the
// known special polynomials (Theorem 10.2.2) and den_D(K).
//
// Returns (v, logTerms, true) only if verified by exact equality.
func tryParallelIntegrateMixedPhase3(f *RationalFunc, field *DifferentialField) (*RationalFunc, []parallelLogTerm, bool) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil, false
	}
	f = f.Simplify()
	if f.IsZero() {
		return rationalZero, nil, true
	}
	if f.Den == nil || f.Den.IsZero() {
		return nil, nil, false
	}

	// Reject unprocessed function-call symbols like "sinh(x)" / "cosh(x)".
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

	// Guardrails: avoid slowing down hard cases.
	const maxDenTerms = 120
	if countPolyMVTerms(f.Den) > maxDenTerms {
		return nil, nil, false
	}

	mi, ok := monomialTowerPhase3Info(field)
	if !ok {
		return nil, nil, false
	}
	if len(mi.vars) > 5 { // x + up to 4 extensions
		return nil, nil, false
	}

	// Build a conservative splitting d = d_n * d_s by extracting powers of known specials.
	dn := f.Den
	ds := polyOne

	// Include irreducible factors from den_D(K) cheaply via candidates.
	hCandidates := factorCandidatesMV(mi.denClear, field)
	const maxPow = 6
	for _, s := range mi.specialPolys {
		dn2, ds2 := extractSpecialPowerFactor(dn, s, maxPow)
		dn, ds = dn2, ds.Mul(ds2)
	}
	for _, s := range hCandidates {
		dn2, ds2 := extractSpecialPowerFactor(dn, s, maxPow)
		dn, ds = dn2, ds.Mul(ds2)
	}
	if ds.IsOne() && countPolyMVTerms(f.Den) > 40 {
		// In mixed towers, we primarily target cases with an identifiable special denominator.
		return nil, nil, false
	}

	// Build degree bounds b_i for a polynomial numerator b in v = b/d_s.
	perVarBounds := make(map[string]int, len(mi.vars))
	for _, v := range mi.vars {
		da := polyMVDegreeInVar(f.Num, v)
		if da < 0 {
			da = 0
		}
		dd := polyMVDegreeInVar(f.Den, v)
		if dd < 0 {
			dd = 0
		}
		bi := da
		if dd > bi {
			bi = dd
		}
		dv := field.DerivOp.VarDeriv[v]
		if dv != nil {
			dvDeg := rationalFuncDegree(dv, v)
			if dvDeg < 0 {
				dvDeg = 0
			}
			if dvDeg == 0 {
				bi++
			}
		}
		if bi < 0 {
			bi = 0
		}
		if maxExp, ok := fieldAlgebraicVarMaxExp(field, v); ok && bi > maxExp {
			bi = maxExp
		}
		perVarBounds[v] = bi
	}

	const maxBasisTerms = 350
	basis, ok := buildMonomialBasis(mi.vars, perVarBounds, -1, maxBasisTerms)
	if !ok || len(basis) == 0 {
		return nil, nil, false
	}

	D := field.DerivOp

	derivs := make([]*RationalFunc, len(basis))
	dens := make([]*PolyMV, 0, len(basis)+16)
	dens = append(dens, f.Den)
	for i, key := range basis {
		m := polyMVFromMonomialKey(key)
		di := D.DerivRationalFunc(NewRationalFunc(m, ds)).Simplify()
		derivs[i] = di
		if di.Den != nil && !di.Den.IsOne() {
			dens = append(dens, di.Den)
		}
	}

	// Log candidates: specials + dn factor candidates + den_D(K) candidates.
	seenLog := map[string]bool{}
	var logArgs []*PolyMV
	addLog := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		k := p.String()
		if seenLog[k] {
			return
		}
		seenLog[k] = true
		logArgs = append(logArgs, p)
	}
	for _, s := range mi.specialPolys {
		addLog(s)
	}
	for _, s := range hCandidates {
		addLog(s)
	}
	for _, p := range factorCandidatesMV(dn, field) {
		addLog(p)
	}
	if !dn.IsOne() {
		addLog(dn)
	}

	// Keep candidate list small.
	const maxLogCandidates = 10
	if len(logArgs) > maxLogCandidates {
		logArgs = logArgs[:maxLogCandidates]
	}

	wTerms := make([]*RationalFunc, 0, len(logArgs))
	qUsed := make([]*PolyMV, 0, len(logArgs))
	for _, q := range logArgs {
		Dq := D.DerivPolyMV(q).Simplify()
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

	// Common denominator with guardrails.
	commonDen := polyOne
	for _, den := range dens {
		if den == nil || den.IsOne() {
			continue
		}
		if countPolyMVTerms(den) > 200 {
			return nil, nil, false
		}
		commonDen = polyMVLCM(commonDen, den)
		if countPolyMVTerms(commonDen) > 600 {
			return nil, nil, false
		}
	}
	if commonDen == nil || commonDen.IsZero() {
		return nil, nil, false
	}
	scaledBasis := make([]densePoly, len(derivs))
	scaledW := make([]densePoly, len(wTerms))
	allKeys := make(map[string]int)

	// Scale (multiply by commonDen) and reduce modulo algebraic extensions so that
	// relations like i^2 = -1 are respected during coefficient matching.
	scaleToDense := func(r *RationalFunc) (densePoly, bool) {
		if r == nil {
			return nil, false
		}
		den := r.Den
		if den == nil {
			den = polyOne
		}

		// Do not rely on RationalFunc.Simplify() for cancellation here. We need a
		// guaranteed denominator clearing step, even when multivariate GCD bails out.
		var scaledNum *PolyMV
		if den.IsOne() {
			scaledNum = r.Num.Mul(commonDen)
		} else {
			q, err := PolyMVExactDiv(commonDen, den)
			if err != nil || q == nil || q.IsZero() {
				return nil, false
			}
			scaledNum = r.Num.Mul(q)
		}

		// Reduce modulo algebraic minimal polynomials (e.g. i^2 = -1).
		scaled := NewRationalFunc(scaledNum, polyOne)
		if field != nil && len(field.Extensions) > 0 {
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

	pf, ok := scaleToDense(f)
	if !ok {
		return nil, nil, false
	}
	for k := range pf {
		allKeys[k] = 0
	}
	for i, r := range derivs {
		p, ok := scaleToDense(r)
		if !ok {
			return nil, nil, false
		}
		scaledBasis[i] = p
		for k := range p {
			allKeys[k] = 0
		}
	}
	for i, w := range wTerms {
		p, ok := scaleToDense(w)
		if !ok {
			return nil, nil, false
		}
		scaledW[i] = p
		for k := range p {
			allKeys[k] = 0
		}
	}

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
	if n == 0 || m == 0 {
		return nil, nil, false
	}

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
	if !ok || len(solution) != n {
		return nil, nil, false
	}

	bDense := make(densePoly)
	for i := 0; i < nPoly; i++ {
		c := solution[i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		bDense = densePolyAddCoefficient(bDense, basis[i], c)
	}
	bPoly := densePolyToPolyMV(bDense)
	v := NewRationalFunc(bPoly, ds).Simplify()

	var logTerms []parallelLogTerm
	for i := 0; i < nLog; i++ {
		c := solution[nPoly+i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		if i >= len(qUsed) {
			return nil, nil, false
		}
		logTerms = append(logTerms, parallelLogTerm{Coeff: parallelCoeffFromRat(c), Arg: qUsed[i]})
	}

	// Verify.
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
