package polynomial

import (
	"math/big"
	"sort"
)

func isSingleHypertangentTower(field *DifferentialField) (string, bool) {
	if field == nil || field.DerivOp == nil {
		return "", false
	}
	if len(field.Extensions) != 1 {
		return "", false
	}
	ext := field.Extensions[0]
	if ext == nil || ext.Var == "" {
		return "", false
	}
	info, err := AnalyzeMonomial(field.DerivOp, ext.Var)
	if err != nil {
		return "", false
	}
	if info.Type != MonomialTypeHypertangent || info.IsHyperbolic {
		return "", false
	}
	return ext.Var, true
}

// tryParallelIntegrateHypertangentPhase2 is a safe, limited Phase 2 heuristic intended for
// trig towers represented via Weierstrass substitution (t = tan(x/2)).
//
// It avoids the expensive multivariate splitting-factor machinery by using a simple
// denominator prediction: if a power of (1+t^2) divides the denominator, treat that as
// the special part d_s. This is sufficient for many small trig rational cases.
//
// Returns (v, logTerms, true) only if verified by exact equality.
func tryParallelIntegrateHypertangentPhase2(f *RationalFunc, field *DifferentialField) (*RationalFunc, []parallelLogTerm, bool) {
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

	// Scope: single tan(x/2) hypertangent tower only.
	tVar, ok := isSingleHypertangentTower(field)
	if !ok {
		return nil, nil, false
	}

	// Guardrails: keep this heuristic cheap; fall back to full Integrate() otherwise.
	const maxDenTerms = 80
	if countPolyMVTerms(f.Den) > maxDenTerms {
		return nil, nil, false
	}

	// Detect ds = (1+t^2)^k factor in the integrand denominator (if any).
	t := NewPolyVar(tVar)
	t2p1 := t.Mul(t).Add(NewPolyConst(big.NewRat(1, 1)))       // 1 + t^2
	oneMinusT2 := NewPolyConst(big.NewRat(1, 1)).Sub(t.Mul(t)) // 1 - t^2

	dn := f.Den
	ds := polyOne
	for k := 0; k < 6; k++ { // cap multiplicity guess
		q, err := PolyMVExactDiv(dn, t2p1)
		if err != nil || q == nil || q.IsZero() {
			break
		}
		dn = q
		ds = ds.Mul(t2p1)
	}
	if ds.IsOne() {
		// Still allow a log-derivative-only solution for small trig rationals like tan(x),
		// which can be expressed as a combination of D(log(1±t^2)) terms.
		if countPolyMVTerms(f.Den) > 40 {
			return nil, nil, false
		}
	}

	// v = b/ds, where b is a bounded polynomial in {x, t}.
	ordered := []string{field.BaseVar, tVar}
	perVarBounds := map[string]int{
		field.BaseVar: 0,
		tVar:          0,
	}
	for _, v := range ordered {
		da := polyMVDegreeInVar(f.Num, v)
		dd := polyMVDegreeInVar(f.Den, v)
		bi := da
		if dd > bi {
			bi = dd
		}
		if bi < 0 {
			bi = 0
		}
		perVarBounds[v] = bi
	}
	// Slightly widen the base-var bound when x doesn't appear explicitly.
	if polyMVDegreeInVar(f.Num, field.BaseVar) == 0 && polyMVDegreeInVar(f.Den, field.BaseVar) == 0 {
		perVarBounds[field.BaseVar] = 1
	}

	const maxBasisTerms = 200
	basis, ok := buildMonomialBasis(ordered, perVarBounds, -1, maxBasisTerms)
	if !ok || len(basis) == 0 {
		return nil, nil, false
	}

	D := field.DerivOp
	vDenRF := NewRationalFunc(ds, polyOne)
	vDenSq := vDenRF.Mul(vDenRF).Simplify()
	DvDen := D.DerivPolyMV(ds).Simplify()

	derivs := make([]*RationalFunc, len(basis))
	dens := make([]*PolyMV, 0, len(basis)+8)
	dens = append(dens, f.Den)
	for i, key := range basis {
		m := polyMVFromMonomialKey(key)
		Dm := D.DerivPolyMV(m).Simplify()
		term1 := Dm.Div(vDenRF).Simplify()
		term2 := NewRationalFunc(m, polyOne).Mul(DvDen).Div(vDenSq).Simplify()
		di := term1.Sub(term2).Simplify()
		derivs[i] = di
		if di.Den != nil && !di.Den.IsOne() {
			dens = append(dens, di.Den)
		}
	}

	// Log candidates: include 1±t^2 (enough to capture many trig log-derivative forms),
	// plus safe dn candidates.
	logArgs := []*PolyMV{t2p1}
	if polyMVDegreeInVar(f.Den, tVar) > 0 {
		logArgs = append(logArgs, oneMinusT2)
	}
	for _, p := range factorCandidatesMV(dn, field) {
		if p == nil || p.IsZero() || p.IsOne() {
			continue
		}
		logArgs = append(logArgs, p)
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

	// Common denominator & coefficient matching.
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

	pf, ok := scaleRationalToPoly(f, commonDen, field)
	if !ok {
		return nil, nil, false
	}
	scaledBasis := make([]densePoly, len(derivs))
	scaledW := make([]densePoly, len(wTerms))
	allKeys := make(map[string]int)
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
