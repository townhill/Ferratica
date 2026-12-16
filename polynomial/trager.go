package polynomial

import (
	"fmt"
	"math/big"
)

// radicalResidueReduceGeneral implements the generalized Rothstein-Trager algorithm
// for radical extensions t^n = f.
//
// It handles two cases:
// 1. Den depends on t: We compute Res_t(Num - z*D(Den), Den).
// 2. Den is in k(x): We compute Res_t(Num - z*D(Den), t^n - f).
func radicalResidueReduceGeneral(h *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, []LogPart, bool, error) {
	finitePart, logParts, isElementary, err := radicalResidueReduceGeneralFinite(h, D, ext)
	if err != nil {
		return nil, nil, false, err
	}
	// Keep the finite-place result authoritative whenever it produced candidates.
	// The infinity path is only used as a fallback to surface poles that only
	// appear at infinity after reciprocal transform.
	if len(logParts) > 0 || !isElementary {
		return finitePart, logParts, isElementary, nil
	}
	if hasPotentialNonZeroBranchResidue(h, ext, baseVar) {
		// Branch places with possible simple poles require a branch-safe model
		// normalization before divisor/log construction (Trager Ch.5.4).
		// Returning non-elementary here avoids silently producing incomplete
		// logarithmic parts from assumptions that may not hold.
		return finitePart, nil, false, nil
	}

	infinityParts, infErr := radicalResidueReduceInfinityByReciprocal(h, D, ext, baseVar)
	if infErr != nil {
		// Do not fail the core residue reduction if the optional infinity path
		// cannot be constructed in the current representation.
		return finitePart, logParts, isElementary, nil
	}
	if len(infinityParts) == 0 {
		return finitePart, logParts, isElementary, nil
	}
	return finitePart, dedupeLogParts(append(logParts, infinityParts...)), isElementary, nil
}

func radicalResidueReduceGeneralFinite(h *RationalFunc, D *DiffOperator, ext *RadicalExtension) (*RationalFunc, []LogPart, bool, error) {
	t := ext.Var
	f := ext.Radicand
	n := ext.Degree

	// 1. Convert Num and Den to PolyOverField in t
	numPoly, err := polyMVToPolyOverFieldByVar(h.Num, t)
	if err != nil {
		return nil, nil, false, fmt.Errorf("general radical reduce: num conversion failed: %w", err)
	}
	denPoly, err := polyMVToPolyOverFieldByVar(h.Den, t)
	if err != nil {
		return nil, nil, false, fmt.Errorf("general radical reduce: den conversion failed: %w", err)
	}

	// 2. Compute D(Den) in the extension
	// Note: We need D(Den) to be compatible with numPoly (coeffs in k(x)).
	DdenPoly, err := computeRadicalDerivative(denPoly, D, f, n)
	if err != nil {
		return nil, nil, false, fmt.Errorf("general radical reduce: derivative failed: %w", err)
	}

	// 3. Construct P(z) = Num - z * D(Den)
	// We need a unique variable z for the residue
	zVar := generateUniqueVarName(nil, nil, "z")

	// Create z as a polynomial in the coefficient domain
	zPolyMV := NewPolyVar(zVar)
	zRat := NewRationalFunc(zPolyMV, polyOne)
	zConst := NewPolyOverFieldConst(zRat)

	// P = Num - z * Dden
	// DdenPoly coeffs are in k(x). zConst promotes them to k(x, z).
	term := DdenPoly.Mul(zConst)
	P := numPoly.Sub(term)

	// 4. Determine Q(t) for Resultant(P, Q)
	var Q *PolyOverField

	if denPoly.Degree() > 0 {
		// Case A: Den depends on t.
		// Use Trager's reduction on the function itself: Res(A - zB', B)
		Q = denPoly
	} else {
		// Case B: Den is in k(x).
		// Use Norm-based reduction: Res(A - zB', t^n - f)
		// M(t) = t^n - f
		M := NewPolyOverFieldMonomial(t, NewRationalOne(), n)
		M = M.Sub(NewPolyOverFieldConst(f))
		Q = M
	}

	// 5. Compute Subresultant PRS
	// This sequence contains the Resultant (last non-zero term usually)
	// and the candidates for log arguments (Rioboo).
	prs, err := SubresultantPRS(P, Q)
	if err != nil {
		return nil, nil, false, fmt.Errorf("general radical reduce: PRS failed: %w", err)
	}

	if len(prs) == 0 {
		return rationalZero, nil, true, nil
	}

	// The resultant R(z) is the last element in the PRS (degree 0 in t).
	var RzPoly *PolyOverField

	// Scan backwards for the first non-zero constant in t
	for i := len(prs) - 1; i >= 0; i-- {
		if prs[i].Degree() == 0 && !prs[i].IsZero() {
			RzPoly = prs[i]
			break
		}
	}

	if RzPoly == nil {
		return rationalZero, nil, true, nil
	}

	// Extract R(z) as a polynomial in z
	Rz, err := convertToZPoly(RzPoly, zVar)
	if err != nil {
		return nil, nil, false, fmt.Errorf("general radical reduce: R(z) conversion failed: %w", err)
	}

	// 6. Factor R(z) to find residues
	sqFactors, err := Squarefree(Rz)
	if err != nil {
		return nil, nil, false, fmt.Errorf("general radical reduce: squarefree failed: %w", err)
	}

	var logParts []LogPart

	// 7. Build LogParts using Lazard-Rioboo-Trager
	//
	// The correct algorithm from Trager's thesis:
	// For each irreducible factor of R(z) with multiplicity m, the log argument
	// is the degree-m subresultant S_m(z, t) from the PRS.
	//
	// This is because: if c is a root of a factor with multiplicity m in R(z),
	// then gcd(den, a - c*D(den)) has degree m in t, and S_m evaluated at z=c
	// gives exactly this gcd.

	// Helper to find PRS entry with given degree in t
	choosePRSSubresultant := func(targetDeg int) *PolyOverField {
		if targetDeg > 0 {
			for i := len(prs) - 1; i >= 0; i-- {
				if prs[i] == nil || prs[i].IsZero() {
					continue
				}
				if prs[i].Degree() == targetDeg {
					return prs[i]
				}
			}
		}
		// Fallback: last non-constant PRS entry
		for i := len(prs) - 1; i >= 0; i-- {
			if prs[i] == nil || prs[i].IsZero() {
				continue
			}
			if prs[i].Degree() > 0 {
				return prs[i]
			}
		}
		return nil
	}

	// Process each squarefree factor - sqFactors[m] has multiplicity m
	for mult := 1; mult < len(sqFactors); mult++ {
		factor := sqFactors[mult]
		if factor.Degree() < 1 {
			continue
		}

		// Select the degree-mult subresultant as log argument
		symbolicS := choosePRSSubresultant(mult)
		if symbolicS == nil {
			// Fallback to denominator if no suitable subresultant
			symbolicS = denPoly
		}

		logParts = append(logParts, LogPart{
			CoeffPoly: factor,    // C(z) defining residues
			ArgPoly:   symbolicS, // S_m(z, t) from PRS
		})
	}

	return rationalZero, logParts, true, nil
}

func radicalResidueReduceInfinityByReciprocal(h *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) ([]LogPart, error) {
	if h == nil || h.IsZero() || D == nil || ext == nil || ext.Radicand == nil || ext.Radicand.IsZero() {
		return nil, nil
	}
	if baseVar == "" {
		baseVar = findBaseVar(D)
	}
	if baseVar == "" || baseVar == ext.Var {
		return nil, nil
	}

	uVar := generateUniqueVarName(nil, nil, "uinf")
	u := NewRationalFunc(NewPolyVar(uVar), polyOne)
	invU := rationalOne.Div(u).Simplify()

	hAtInv := substituteVarInRationalFunc(h, baseVar, invU).Simplify()
	negOne := NewRationalConst(big.NewRat(-1, 1))
	jac := negOne.Div(u.Mul(u)).Simplify() // dx = -(1/u^2) du
	hReciprocal := hAtInv.Mul(jac).Simplify()
	if hReciprocal == nil || hReciprocal.IsZero() {
		return nil, nil
	}

	fAtInv := substituteVarInRationalFunc(ext.Radicand, baseVar, invU).Simplify()
	if fAtInv == nil || fAtInv.IsZero() {
		return nil, nil
	}

	recipExt := &RadicalExtension{
		Var:      ext.Var,
		Degree:   ext.Degree,
		Radicand: fAtInv,
	}

	recipD := &DiffOperator{VarDeriv: map[string]*RationalFunc{uVar: rationalOne}}
	if D.VarDeriv != nil {
		for v, dv := range D.VarDeriv {
			if v == baseVar || v == ext.Var || v == uVar {
				continue
			}
			recipD.VarDeriv[v] = substituteVarInRationalFunc(dv, baseVar, invU).Simplify()
		}
	}

	_, reciprocalLogParts, _, err := radicalResidueReduceGeneralFinite(hReciprocal, recipD, recipExt)
	if err != nil {
		return nil, err
	}
	if len(reciprocalLogParts) == 0 {
		return nil, nil
	}

	var infinityParts []LogPart
	invX := rationalOne.Div(NewRationalFunc(NewPolyVar(baseVar), polyOne)).Simplify()
	for _, lp := range reciprocalLogParts {
		if !logPartCanVanishAtVarZero(lp, uVar) {
			continue
		}
		coeffBack := substituteVarInPolyOverField(lp.CoeffPoly, uVar, invX)
		argBack := substituteVarInPolyOverField(lp.ArgPoly, uVar, invX)
		if coeffBack == nil || coeffBack.IsZero() || argBack == nil || argBack.IsZero() {
			continue
		}
		infinityParts = append(infinityParts, LogPart{
			CoeffPoly: normalizePolyOverFieldInput(coeffBack),
			ArgPoly:   normalizePolyOverFieldInput(argBack),
		})
	}

	return dedupeLogParts(infinityParts), nil
}

func logPartCanVanishAtVarZero(lp LogPart, varName string) bool {
	if lp.ArgPoly == nil || lp.ArgPoly.IsZero() {
		return false
	}
	if !polyOverFieldCoeffDependsOnVar(lp.ArgPoly, varName) {
		return false
	}
	evalAtZero := NewRationalConst(big.NewRat(0, 1))
	atZero, ok := safeSubstituteVarInPolyOverField(lp.ArgPoly, varName, evalAtZero)
	if !ok {
		// Substitution hit a singular coefficient at var=0, which is a valid
		// signal that this candidate can be tied to infinity behavior.
		return true
	}
	atZero = normalizePolyOverFieldInput(atZero)
	if atZero == nil || atZero.IsZero() {
		return true
	}
	return !(atZero.Degree() == 0 && atZero.Const != nil && !atZero.Const.IsZero())
}

func safeSubstituteVarInPolyOverField(p *PolyOverField, varName string, newRat *RationalFunc) (_ *PolyOverField, ok bool) {
	ok = false
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	return substituteVarInPolyOverField(p, varName, newRat), true
}

func polyOverFieldCoeffDependsOnVar(p *PolyOverField, varName string) bool {
	if p == nil || p.IsZero() || varName == "" {
		return false
	}
	if p.Const != nil && rationalFuncDependsOnVar(p.Const, varName) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && rationalFuncDependsOnVar(t.Coeff, varName) {
			return true
		}
	}
	return false
}

func dedupeLogParts(parts []LogPart) []LogPart {
	if len(parts) <= 1 {
		return parts
	}
	seen := make(map[string]struct{}, len(parts))
	out := make([]LogPart, 0, len(parts))
	for _, lp := range parts {
		if lp.CoeffPoly == nil || lp.ArgPoly == nil {
			continue
		}
		key := lp.CoeffPoly.String() + "||" + lp.ArgPoly.String()
		if _, ok := seen[key]; ok {
			continue
		}
		seen[key] = struct{}{}
		out = append(out, lp)
	}
	return out
}

func hasPotentialNonZeroBranchResidue(h *RationalFunc, ext *RadicalExtension, baseVar string) bool {
	if h == nil || h.IsZero() || ext == nil || ext.Degree <= 1 || ext.Radicand == nil || ext.Radicand.IsZero() {
		return false
	}
	if baseVar == "" {
		baseVar = "x"
	}

	fPoly, err := rationalFuncToPolynomialInVar(ext.Radicand, baseVar, ext.Var)
	if err != nil || fPoly == nil || fPoly.IsZero() {
		return false
	}
	fPoly = normalizePolyOverFieldInput(fPoly)
	fSq, err := Squarefree(fPoly)
	if err != nil {
		return false
	}

	numInY, err := polyMVToPolyOverFieldByVar(h.Num, ext.Var)
	if err != nil || numInY == nil || numInY.IsZero() {
		return false
	}
	denInY, err := polyMVToPolyOverFieldByVar(h.Den, ext.Var)
	if err != nil || denInY == nil || denInY.IsZero() {
		return false
	}

	n := ext.Degree
	for m := 1; m < len(fSq); m++ {
		q := normalizePolyOverFieldInput(fSq[m])
		if q == nil || q.IsZero() || q.Degree() <= 0 {
			continue
		}

		g := branchGCD(n, m)
		r := n / g
		ordY := m / g
		vNum, okNum := valuationAtFactorInRadicalPoly(numInY, q, r, ordY, baseVar)
		vDen, okDen := valuationAtFactorInRadicalPoly(denInY, q, r, ordY, baseVar)
		if !okNum || !okDen {
			continue
		}
		// ord_p(dx) = r-1 for a place of ramification index r over x.
		if vNum-vDen+(r-1) == -1 {
			return true
		}
	}
	return false
}

func valuationAtFactorInRadicalPoly(p *PolyOverField, q *PolyOverField, r, ordY int, baseVar string) (int, bool) {
	if p == nil || p.IsZero() || q == nil || q.IsZero() {
		return 0, false
	}
	minVal := 0
	hasTerm := false

	visit := func(coeff *RationalFunc, exp int) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		cv, ok := valuationAtFactorInRational(coeff, q, baseVar)
		if !ok {
			return false
		}
		termVal := r*cv + exp*ordY
		if !hasTerm || termVal < minVal {
			minVal = termVal
			hasTerm = true
		}
		return true
	}

	if p.Const != nil && !visit(p.Const, 0) {
		return 0, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !visit(t.Coeff, t.Exp) {
			return 0, false
		}
	}

	if !hasTerm {
		return 0, false
	}
	return minVal, true
}

func valuationAtFactorInRational(rf *RationalFunc, q *PolyOverField, baseVar string) (int, bool) {
	if rf == nil || rf.IsZero() {
		return 0, true
	}
	numPOF, err := polyMVToPolyOverFieldByVar(rf.Num, baseVar)
	if err != nil {
		return 0, false
	}
	denPOF, err := polyMVToPolyOverFieldByVar(rf.Den, baseVar)
	if err != nil {
		return 0, false
	}
	vNum, ok := polyFactorValuation(normalizePolyOverFieldInput(numPOF), q)
	if !ok {
		return 0, false
	}
	vDen, ok := polyFactorValuation(normalizePolyOverFieldInput(denPOF), q)
	if !ok {
		return 0, false
	}
	return vNum - vDen, true
}

func polyFactorValuation(p *PolyOverField, q *PolyOverField) (int, bool) {
	if p == nil {
		return 0, false
	}
	if p.IsZero() {
		// Treat valuation of 0 as unknown in this guard (skip path).
		return 0, false
	}
	if q == nil || q.IsZero() || q.Degree() <= 0 {
		return 0, false
	}

	v := 0
	cur := normalizePolyOverFieldInput(p)
	for {
		quo, rem, err := PolyDivide(cur, q)
		if err != nil {
			return 0, false
		}
		rem = normalizePolyOverFieldInput(rem)
		if rem != nil && !rem.IsZero() {
			break
		}
		v++
		cur = normalizePolyOverFieldInput(quo)
		if cur == nil || cur.IsZero() {
			break
		}
	}
	return v, true
}

func branchGCD(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	if a == 0 {
		return 1
	}
	return a
}

// computeRadicalDerivative computes D(P) in k(x)[t]/<t^n - f>
// P(t) = sum b_i t^i
// D(P) = sum (D(b_i) t^i + b_i * i * t^{i-1} * D(t))
// D(t) = D(f) / (n * t^{n-1}) -> t * D(f) / (n*f)
func computeRadicalDerivative(P *PolyOverField, D *DiffOperator, f *RationalFunc, n int) (*PolyOverField, error) {
	if P.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Precompute G = D(f) / (n * f)
	Df := D.DerivRationalFunc(f)

	// FIXED: Remove .ToPolyMV() call
	nRat := NewRationalConst(big.NewRat(int64(n), 1))
	nf := f.Mul(nRat)

	if nf.IsZero() {
		return nil, fmt.Errorf("radical derivative: n*f is zero (n=%d)", n)
	}

	G := Df.Div(nf)

	res := NewPolyOverFieldZero()

	// Iterate over terms of P
	for term := P.Head; term != nil; term = term.Next {
		i := term.Exp
		b := term.Coeff // b_i

		// Part 1: D(b_i) * t^i
		Db := D.DerivRationalFunc(b)
		part1 := NewPolyOverFieldMonomial(P.Var, Db, i)

		// Part 2: b_i * i * t^{i-1} * D(t)
		// D(t) = t * G
		// term -> b_i * i * t^i * G

		// FIXED: Remove .ToPolyMV() call
		iRat := NewRationalConst(big.NewRat(int64(i), 1))
		correction := b.Mul(iRat).Mul(G)
		part2 := NewPolyOverFieldMonomial(P.Var, correction, i)

		res = res.Add(part1).Add(part2)
	}

	// Handle constant term
	if P.Const != nil && !P.Const.IsZero() {
		dConst := D.DerivRationalFunc(P.Const)
		res = res.Add(NewPolyOverFieldConst(dConst))
	}

	return res, nil
}

// convertToZPoly extracts the polynomial in z from a PolyOverField in t
// where the coefficients are RationalFuncs in (x, z).
// The input poly must be constant in t (degree 0), and its constant must be a polynomial in z:
// a denominator that depends on z is cancelled exactly when it divides the numerator, and is an
// error (a decline) otherwise. A z-free denominator is ignored.
func convertToZPoly(p *PolyOverField, zVar string) (*PolyOverField, error) {
	if p.Degree() > 0 {
		return nil, fmt.Errorf("resultant R(z) has degree %d in t, expected 0", p.Degree())
	}

	r := p.Const
	if r == nil {
		return NewPolyOverFieldZero(), nil
	}

	// A denominator that depends on z means fractions were introduced and not cleared. The
	// numerator alone is then R(z)*d(z), whose extra roots (those of d) are not residues, and a
	// caller that classifies the roots of R could turn them into a wrong non-elementary verdict
	// (Ferratica-aj4tp). Cancel exactly first; if a z-dependent denominator survives, R is
	// not a polynomial in z and this is a decline, never a silently different polynomial.
	if polyHasVariable(r.Den, zVar) {
		r = simplifyExactRationalFunc(r)
		if r == nil {
			return NewPolyOverFieldZero(), nil
		}
		if polyHasVariable(r.Den, zVar) {
			return nil, fmt.Errorf("resultant R(%s) is not a polynomial in %s: its denominator depends on %s after exact cancellation", zVar, zVar, zVar)
		}
	}

	// Convert Num (PolyMV in x, z) to PolyOverField in z. A z-free denominator is a unit of the
	// coefficient field and is dropped, as before.
	return polyMVToPolyOverFieldByVar(r.Num, zVar)
}

// polyMVToPolyOverFieldByVar converts a PolyMV (multivariate) into a PolyOverField
// with respect to a specific main variable `varName`.
// All other variables are treated as coefficients (RationalFunc).
func polyMVToPolyOverFieldByVar(p *PolyMV, varName string) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Base case: Constant polynomial
	if p.Var == "" { // IsConstant check equivalent
		rat := NewRationalFunc(p, polyOne)
		return NewPolyOverFieldConst(rat), nil
	}

	// Case 1: The main variable matches varName
	if p.Var == varName {
		res := NewPolyOverFieldZero()
		for t := p.Head; t != nil; t = t.Next {
			if t.Coeff == nil {
				return nil, fmt.Errorf("polyMVToPolyOverFieldByVar: nil coefficient for %s^%d", varName, t.Exp)
			}
			// In canonical PolyMV form, coefficients of varName powers must be free of varName.
			// If not, conversion to PolyOverField(varName) is structurally invalid.
			if polyHasVariable(t.Coeff, varName) {
				return nil, fmt.Errorf("polyMVToPolyOverFieldByVar: coefficient of %s^%d depends on main variable %s", varName, t.Exp, varName)
			}
			// t.Coeff is PolyMV, convert to RationalFunc constant
			rat := NewRationalFunc(t.Coeff, polyOne)
			term := NewPolyOverFieldMonomial(varName, rat, t.Exp)
			res = res.Add(term)
		}
		return res, nil
	}

	// Case 2: The main variable is different (p.Var != varName)
	// We must recurse. p = sum (coeff_i * x^i)
	// If p does not contain varName deeply, it's a constant.
	if !polyHasVariable(p, varName) {
		rat := NewRationalFunc(p, polyOne)
		return NewPolyOverFieldConst(rat), nil
	}

	res := NewPolyOverFieldZero()
	xVar := p.Var

	for t := p.Head; t != nil; t = t.Next {
		// Recurse to convert coefficient to PolyOverField in varName
		coeffPolyT, err := polyMVToPolyOverFieldByVar(t.Coeff, varName)
		if err != nil {
			return nil, err
		}

		// Create x^Exp as a constant in T
		// x^Exp is just a PolyMV monomial
		xTerm := NewPolyVar(xVar)
		xPow := NewPolyConst(big.NewRat(1, 1))
		for k := 0; k < t.Exp; k++ {
			xPow = xPow.Mul(xTerm)
		}

		xPowRat := NewRationalFunc(xPow, polyOne)
		xPowPolyT := NewPolyOverFieldConst(xPowRat)

		// Term = coeffPolyT * (x^Exp)
		termPart := coeffPolyT.Mul(xPowPolyT)
		res = res.Add(termPart)
	}

	return res, nil
}

// polyHasVariable checks if the polynomial depends on the given variable.
func polyHasVariable(p *PolyMV, v string) bool {
	if p == nil || p.IsZero() || p.Var == "" {
		return false
	}
	if p.Var == v {
		return true
	}
	// Recursively check coefficients
	for t := p.Head; t != nil; t = t.Next {
		if polyHasVariable(t.Coeff, v) {
			return true
		}
	}
	return false
}
