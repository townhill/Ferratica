package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// FactorBivariateQ factors a polynomial in exactly two variables over Q.
//
// Implementation strategy:
//  1. Clear denominators to get an integer-coefficient bivariate polynomial.
//  2. Apply Kronecker substitution x -> t, y -> t^M (M > deg_x).
//  3. Factor the resulting univariate polynomial over Q.
//  4. Decode factors back to bivariate form and verify exact product recovery.
//
// If decoding does not yield a valid exact product, the function safely returns
// the input polynomial as an irreducible fallback.
func FactorBivariateQ(f *PolyMV) ([]*PolyMV, error) {
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("FactorBivariateQ: zero polynomial")
	}

	dense := polyMVToDense(f)
	vars := densePolyVars(dense)
	if len(vars) != 2 {
		return nil, fmt.Errorf("FactorBivariateQ: expected exactly 2 variables, got %d", len(vars))
	}
	xVar, yVar := vars[0], vars[1]

	intDense, scalar, err := denseToIntegralPrimitive(dense)
	if err != nil {
		return nil, err
	}

	// First try MCA 15.24/15.22 (general + prime-power specialization/lift).
	// If it cannot conclude, fall back to the older Kronecker path.
	factorDense, extraConst, ok, err := factorDenseBivariateGeneralMCA1524(intDense, xVar, yVar)
	if err != nil {
		return nil, err
	}
	if !ok {
		factorDense, extraConst, ok, err = factorDenseBivariateKronecker(intDense, xVar, yVar)
		if err != nil {
			return nil, err
		}
		if !ok {
			return []*PolyMV{f}, nil
		}
	}

	scalar = new(big.Rat).Mul(scalar, extraConst)

	result := make([]*PolyMV, 0, len(factorDense)+1)
	if scalar.Cmp(big.NewRat(1, 1)) != 0 {
		result = append(result, NewPolyConst(scalar))
	}
	for _, df := range factorDense {
		result = append(result, densePolyToPolyMV(df))
	}

	prod := NewPolyConst(big.NewRat(1, 1))
	for _, fac := range result {
		prod = prod.Mul(fac)
	}
	if !densePolyEqualRat(polyMVToDense(prod), dense) {
		// Keep correctness absolute: if reconstruction mismatches, do not return
		// a partial/incorrect factorization.
		return []*PolyMV{f}, nil
	}

	return result, nil
}

// factorDenseBivariateGeneralMCA1524 implements the characteristic-zero core of
// MCA Algorithm 15.24 by reducing to primitive squarefree components and calling
// the prime-power bivariate routine (Algorithm 15.22).
func factorDenseBivariateGeneralMCA1524(dense densePoly, xVar, yVar string) ([]densePoly, *big.Rat, bool, error) {
	if len(dense) == 0 {
		return nil, big.NewRat(1, 1), true, nil
	}
	f := densePolyToPolyMV(dense)
	if f == nil || f.IsZero() {
		return nil, big.NewRat(1, 1), true, nil
	}

	one := NewPolyConst(big.NewRat(1, 1))
	g := f
	factors := make([]densePoly, 0)
	constScale := big.NewRat(1, 1)

	contX := polyMVContentInVar(f, xVar)
	if contX != nil && !contX.IsZero() && !contX.IsOne() {
		cxFactors, cxScale, err := factorUnivariateContentPolyMV(contX, yVar)
		if err != nil {
			return nil, nil, false, err
		}
		constScale.Mul(constScale, cxScale)
		factors = append(factors, cxFactors...)
		if q, err := PolyMVExactDiv(g, contX); err == nil && q != nil && !q.IsZero() {
			g = q
		}
	}

	contY := polyMVContentInVar(g, yVar)
	if contY != nil && !contY.IsZero() && !contY.IsOne() {
		cyFactors, cyScale, err := factorUnivariateContentPolyMV(contY, xVar)
		if err != nil {
			return nil, nil, false, err
		}
		constScale.Mul(constScale, cyScale)
		factors = append(factors, cyFactors...)
		if q, err := PolyMVExactDiv(g, contY); err == nil && q != nil && !q.IsZero() {
			g = q
		}
	}

	if g == nil || g.IsZero() {
		return factors, constScale, len(factors) > 0, nil
	}
	if g.IsConstant() {
		if g.Const != nil && g.Const.Cmp(big.NewRat(1, 1)) != 0 {
			constScale.Mul(constScale, g.Const)
		}
		return factors, constScale, len(factors) > 0, nil
	}

	gx := partialDerivative(g, xVar)
	gy := partialDerivative(g, yVar)
	if gx == nil {
		gx = NewPolyZero()
	}
	if gy == nil {
		gy = NewPolyZero()
	}

	u := one
	if gcdGX := PolyMVGCD(g, gx); gcdGX != nil && !gcdGX.IsZero() {
		if q, err := PolyMVExactDiv(g, gcdGX); err == nil && q != nil && !q.IsZero() {
			u = q
		}
	}
	v := g
	if gcdGY := PolyMVGCD(g, gy); gcdGY != nil && !gcdGY.IsZero() {
		if q, err := PolyMVExactDiv(g, gcdGY); err == nil && q != nil && !q.IsZero() {
			v = q
		}
	}
	w := u
	if gcdUV := PolyMVGCD(u, v); gcdUV != nil && !gcdUV.IsZero() {
		if q, err := PolyMVExactDiv(u, gcdUV); err == nil && q != nil && !q.IsZero() {
			w = q
		}
	}

	candidates := make([]densePoly, 0)
	addSquarefreeFactors := func(p *PolyMV, mainVar, auxVar string) error {
		if p == nil || p.IsZero() || p.IsConstant() || p.IsOne() {
			return nil
		}
		ds := polyMVToDense(p)
		ff, _, ok, err := factorDenseBivariatePrimePowerMCA1522(ds, mainVar, auxVar)
		if err != nil {
			return err
		}
		if !ok || len(ff) == 0 {
			candidates = append(candidates, ds)
			return nil
		}
		candidates = append(candidates, ff...)
		return nil
	}

	if err := addSquarefreeFactors(v, yVar, xVar); err != nil {
		return nil, nil, false, err
	}
	if err := addSquarefreeFactors(w, xVar, yVar); err != nil {
		return nil, nil, false, err
	}
	if len(candidates) == 0 {
		candidates = append(candidates, polyMVToDense(g))
	}

	// Deduplicate candidates up to associates by normalized dense string key.
	unique := make([]densePoly, 0, len(candidates))
	seen := make(map[string]bool)
	for _, c := range candidates {
		key := denseAssociateKey(c)
		if key == "" || seen[key] {
			continue
		}
		seen[key] = true
		unique = append(unique, c)
	}

	remaining := g
	for _, candDense := range unique {
		cand := densePolyToPolyMV(candDense)
		if cand == nil || cand.IsZero() || cand.IsOne() || cand.IsConstant() {
			continue
		}
		for {
			q, err := PolyMVExactDiv(remaining, cand)
			if err != nil || q == nil || q.IsZero() {
				break
			}
			factors = append(factors, candDense)
			remaining = q
			if remaining.IsOne() || remaining.IsConstant() {
				break
			}
		}
		if remaining.IsOne() || remaining.IsConstant() {
			break
		}
	}

	if remaining != nil && !remaining.IsOne() && !remaining.IsConstant() {
		factors = append(factors, polyMVToDense(remaining))
	} else if remaining != nil && remaining.IsConstant() && remaining.Const != nil && remaining.Const.Cmp(big.NewRat(1, 1)) != 0 {
		constScale.Mul(constScale, remaining.Const)
	}

	if len(factors) == 0 {
		return nil, nil, false, nil
	}
	return factors, constScale, true, nil
}

// factorDenseBivariatePrimePowerMCA1522 implements a characteristic-zero
// prime-power specialization/lifting variant following MCA Algorithm 15.22.
func factorDenseBivariatePrimePowerMCA1522(dense densePoly, xVar, yVar string) ([]densePoly, *big.Rat, bool, error) {
	if len(dense) == 0 {
		return nil, big.NewRat(1, 1), true, nil
	}
	n := denseDegreeInVar(dense, xVar)
	if n <= 1 {
		return []densePoly{densePolyClone(dense)}, big.NewRat(1, 1), true, nil
	}

	bDense := denseLeadingCoeffInVar(dense, xVar)
	if len(bDense) == 0 {
		return nil, nil, false, nil
	}

	u, bAtU, hFactors, ok, err := chooseSpecializationPointBivariateMCA1522(dense, bDense, xVar, yVar)
	if err != nil {
		return nil, nil, false, err
	}
	if !ok || len(hFactors) <= 1 {
		return nil, nil, false, nil
	}

	l := denseDegreeInVar(dense, yVar) + 1 + denseDegreeInVar(bDense, yVar)
	if l < 2 {
		l = 2
	}
	zVar := freshAuxVar(xVar, yVar)

	fShift, err := affineSubstituteDenseVar(dense, yVar, zVar, u)
	if err != nil {
		return nil, nil, false, err
	}
	fShift = denseTruncateInVar(fShift, zVar, l)

	bShift, err := affineSubstituteDenseVar(bDense, yVar, zVar, u)
	if err != nil {
		return nil, nil, false, err
	}
	bShift = denseTruncateInVar(bShift, zVar, l)

	lifted, invUI, err := initializeLiftedFactorsForMCA1522(hFactors, bAtU)
	if err != nil {
		return nil, nil, false, err
	}
	if err := liftBivariateFactorsModPowerMCA1522(fShift, bShift, hFactors, lifted, invUI, xVar, zVar, l); err != nil {
		return nil, nil, false, err
	}

	factors, err := combineBivariateLiftedFactorsMCA1522(dense, lifted, u, xVar, yVar, zVar, l)
	if err != nil {
		return nil, nil, false, err
	}
	if len(factors) == 0 {
		return nil, nil, false, nil
	}

	return factors, big.NewRat(1, 1), true, nil
}

func chooseSpecializationPointBivariateMCA1522(
	fDense, bDense densePoly,
	xVar, yVar string,
) (*big.Rat, *big.Rat, []*PolyOverField, bool, error) {
	fMV := densePolyToPolyMV(fDense)
	n := denseDegreeInVar(fDense, xVar)
	d := denseDegreeInVar(fDense, yVar)
	searchBound := 4*n*d + 7
	if searchBound < 7 {
		searchBound = 7
	}

	for cand := -searchBound; cand <= searchBound; cand++ {
		u := big.NewRat(int64(cand), 1)
		bVal := denseEvalAtVar(bDense, yVar, u)
		bAtU, ok := densePolyAsRat(bVal)
		if !ok || bAtU == nil || bAtU.Sign() == 0 {
			continue
		}

		fBar, err := evaluatePolyMVAtVarAsPolyOverField(fMV, yVar, u, xVar)
		if err != nil || fBar == nil || fBar.IsZero() {
			continue
		}
		dfBar, err := fBar.Differentiate()
		if err != nil {
			continue
		}
		gcd, err := PolyGCD(fBar, dfBar)
		if err != nil {
			continue
		}
		if gcd != nil && gcd.Degree() > 0 {
			continue
		}

		rawFactors, err := FactorUnivariateQ(fBar)
		if err != nil || len(rawFactors) == 0 {
			continue
		}
		factors := make([]*PolyOverField, 0, len(rawFactors))
		for _, rf := range rawFactors {
			rf = normalizePolyOverFieldInput(rf)
			if rf == nil || rf.IsZero() || rf.Degree() == 0 {
				continue
			}
			lc := rf.LeadingCoeff()
			if lc != nil && !lc.IsOne() {
				norm, err := rf.DivByCoeff(lc)
				if err == nil && norm != nil {
					rf = normalizePolyOverFieldInput(norm)
				}
			}
			factors = append(factors, rf)
		}
		if len(factors) == 0 {
			continue
		}
		return u, bAtU, factors, true, nil
	}
	return nil, nil, nil, false, nil
}

func initializeLiftedFactorsForMCA1522(hFactors []*PolyOverField, bAtU *big.Rat) ([]densePoly, []*PolyOverField, error) {
	lifted := make([]densePoly, len(hFactors))
	for i, h := range hFactors {
		dh, err := polyOverFieldToDenseExact(h)
		if err != nil {
			return nil, nil, err
		}
		lifted[i] = dh
	}

	bConst := NewPolyOverFieldConst(NewRationalConst(bAtU))
	inverses := make([]*PolyOverField, len(hFactors))
	for i := range hFactors {
		ui := bConst
		for j := range hFactors {
			if i == j {
				continue
			}
			ui = ui.Mul(hFactors[j])
		}
		_, uiMod, err := PolyDivide(ui, hFactors[i])
		if err != nil {
			return nil, nil, err
		}
		inv, err := modularInversePoly(uiMod, hFactors[i])
		if err != nil {
			return nil, nil, err
		}
		inverses[i] = inv
	}
	return lifted, inverses, nil
}

func liftBivariateFactorsModPowerMCA1522(
	fShift, bShift densePoly,
	hFactors []*PolyOverField,
	lifted []densePoly,
	invUI []*PolyOverField,
	xVar, zVar string,
	l int,
) error {
	for m := 1; m < l; m++ {
		limit := m + 1
		prod := denseTruncateInVar(bShift, zVar, limit)
		for i := range lifted {
			prod = denseMulTruncInVar(prod, lifted[i], zVar, limit)
		}
		diff := densePolySub(denseTruncateInVar(fShift, zVar, limit), denseTruncateInVar(prod, zVar, limit))
		ePoly, err := denseCoeffAtDegreeAsPolyOverField(diff, xVar, zVar, m)
		if err != nil {
			return err
		}
		if ePoly.IsZero() {
			continue
		}
		for i := range lifted {
			tmp := ePoly.Mul(invUI[i])
			_, ci, err := PolyDivide(tmp, hFactors[i])
			if err != nil {
				return err
			}
			if ci == nil || ci.IsZero() {
				continue
			}
			ciDense, err := polyOverFieldToDenseExact(ci)
			if err != nil {
				return err
			}
			for key, c := range ciDense {
				if c == nil || c.Sign() == 0 {
					continue
				}
				exp := decodeMonomial(key)
				exp[zVar] += m
				if exp[zVar] >= l {
					continue
				}
				lifted[i] = densePolyAddCoefficient(lifted[i], encodeMonomial(exp), c)
			}
			lifted[i] = denseTruncateInVar(lifted[i], zVar, l)
		}
	}
	return nil
}

func combineBivariateLiftedFactorsMCA1522(
	orig densePoly,
	lifted []densePoly,
	u *big.Rat,
	xVar, yVar, zVar string,
	l int,
) ([]densePoly, error) {
	if len(lifted) == 0 {
		return nil, nil
	}
	remaining := densePolyClone(orig)
	T := make(map[int]bool, len(lifted))
	for i := range lifted {
		T[i] = true
	}

	found := make([]densePoly, 0, len(lifted))
	s := 1
	for 2*s <= len(T) {
		active := make([]int, 0, len(T))
		for idx := range T {
			active = append(active, idx)
		}
		sort.Ints(active)
		subsets := combinationsOfSize(active, s)

		bRem := denseLeadingCoeffInVar(remaining, xVar)
		bRemShift, err := affineSubstituteDenseVar(bRem, yVar, zVar, u)
		if err != nil {
			return nil, err
		}
		bRemShift = denseTruncateInVar(bRemShift, zVar, l)

		split := false
		for _, S := range subsets {
			gStar := denseTruncateInVar(bRemShift, zVar, l)
			for _, idx := range S {
				gStar = denseMulTruncInVar(gStar, lifted[idx], zVar, l)
			}
			gStarY, err := affineSubstituteDenseVar(gStar, zVar, yVar, new(big.Rat).Neg(u))
			if err != nil {
				return nil, err
			}
			gPoly, err := denseToPolyOverFieldByVar(gStarY, xVar)
			if err != nil {
				continue
			}
			gPP, err := gPoly.PrimitivePart()
			if err != nil || gPP == nil || gPP.IsZero() || gPP.Degree() <= 0 {
				continue
			}
			candDense, err := polyOverFieldToDenseExact(gPP)
			if err != nil || len(candDense) == 0 {
				continue
			}
			if denseIsAssociate(candDense, remaining) || densePolyIsOne(candDense) {
				continue
			}
			qDense, ok := exactDivideDense(remaining, candDense)
			if !ok || len(qDense) == 0 {
				continue
			}
			found = append(found, candDense)
			remaining = qDense
			for _, idx := range S {
				delete(T, idx)
			}
			s = 1
			split = true
			break
		}
		if !split {
			s++
		}
	}

	if len(remaining) != 0 && !densePolyIsOne(remaining) {
		found = append(found, remaining)
	}
	return found, nil
}

func factorUnivariateContentPolyMV(content *PolyMV, mainVar string) ([]densePoly, *big.Rat, error) {
	if content == nil || content.IsZero() {
		return nil, big.NewRat(1, 1), nil
	}
	if content.IsConstant() {
		if content.Const == nil {
			return nil, big.NewRat(1, 1), nil
		}
		return nil, new(big.Rat).Set(content.Const), nil
	}

	p, err := polyMVToPolyOverFieldByVar(content, mainVar)
	if err != nil {
		return nil, nil, err
	}
	raw, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, nil, err
	}

	out := make([]densePoly, 0, len(raw))
	scale := big.NewRat(1, 1)
	for _, fac := range raw {
		fac = normalizePolyOverFieldInput(fac)
		if fac == nil || fac.IsZero() {
			continue
		}
		if fac.Degree() == 0 {
			if fac.Const != nil {
				if r, ok := rationalFuncAsRat(fac.Const); ok && r != nil {
					scale.Mul(scale, r)
				}
			}
			continue
		}
		d, err := polyOverFieldToDenseExact(fac)
		if err != nil {
			return nil, nil, err
		}
		out = append(out, d)
	}
	return out, scale, nil
}

func polyMVContentInVar(p *PolyMV, mainVar string) *PolyMV {
	if p == nil || p.IsZero() || p.IsConstant() {
		return NewPolyConst(big.NewRat(1, 1))
	}
	pof, err := polyMVToPolyOverFieldByVar(p, mainVar)
	if err != nil || pof == nil {
		return NewPolyConst(big.NewRat(1, 1))
	}
	c := pof.Content()
	if c == nil || c.IsZero() || c.IsOne() || c.Num == nil {
		return NewPolyConst(big.NewRat(1, 1))
	}
	if c.Den != nil && !c.Den.IsOne() {
		return NewPolyConst(big.NewRat(1, 1))
	}
	return c.Num
}

func denseAssociateKey(p densePoly) string {
	if len(p) == 0 || densePolyIsZero(p) {
		return ""
	}
	lc := densePolyLeadCoeff(p)
	if lc == nil || lc.Sign() == 0 {
		return ""
	}
	norm := densePolyScaleRat(p, new(big.Rat).Inv(lc))
	return densePolyToPolyMV(norm).String()
}

func denseIsAssociate(a, b densePoly) bool {
	return denseAssociateKey(a) != "" && denseAssociateKey(a) == denseAssociateKey(b)
}

func exactDivideDense(a, b densePoly) (densePoly, bool) {
	if len(a) == 0 || len(b) == 0 {
		return nil, false
	}
	q, err := PolyMVExactDiv(densePolyToPolyMV(a), densePolyToPolyMV(b))
	if err != nil || q == nil || q.IsZero() {
		return nil, false
	}
	return polyMVToDense(q), true
}

func denseDegreeInVar(p densePoly, varName string) int {
	maxDeg := 0
	for key := range p {
		exp := decodeMonomial(key)
		if e := exp[varName]; e > maxDeg {
			maxDeg = e
		}
	}
	return maxDeg
}

func denseLeadingCoeffInVar(p densePoly, varName string) densePoly {
	maxDeg := denseDegreeInVar(p, varName)
	out := make(densePoly)
	for key, c := range p {
		exp := decodeMonomial(key)
		if exp[varName] != maxDeg {
			continue
		}
		delete(exp, varName)
		out = densePolyAddCoefficient(out, encodeMonomial(exp), c)
	}
	return out
}

func denseEvalAtVar(p densePoly, varName string, value *big.Rat) densePoly {
	out := make(densePoly)
	for key, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		e := exp[varName]
		delete(exp, varName)
		scale := bivariateRatPow(value, e)
		termCoeff := new(big.Rat).Mul(c, scale)
		out = densePolyAddCoefficient(out, encodeMonomial(exp), termCoeff)
	}
	return out
}

func bivariateRatPow(a *big.Rat, e int) *big.Rat {
	if e <= 0 {
		return big.NewRat(1, 1)
	}
	res := big.NewRat(1, 1)
	base := new(big.Rat).Set(a)
	n := e
	for n > 0 {
		if n&1 == 1 {
			res.Mul(res, base)
		}
		n >>= 1
		if n > 0 {
			base.Mul(base, base)
		}
	}
	return res
}

func affineSubstituteDenseVar(p densePoly, oldVar, newVar string, shift *big.Rat) (densePoly, error) {
	mv := densePolyToPolyMV(p)
	repl := NewPolyVar(newVar)
	if shift != nil && shift.Sign() != 0 {
		repl = repl.Add(NewPolyConst(shift))
	}
	rf := substituteVarInPolyMV(mv, oldVar, NewRationalFunc(repl, polyOne))
	if rf == nil || rf.IsZero() {
		return densePoly{}, nil
	}
	if rf.Den != nil && !rf.Den.IsOne() {
		return nil, fmt.Errorf("affineSubstituteDenseVar: non-polynomial denominator")
	}
	return polyMVToDense(rf.Num), nil
}

func denseTruncateInVar(p densePoly, varName string, limit int) densePoly {
	if limit <= 0 {
		return densePoly{}
	}
	out := make(densePoly)
	for key, c := range p {
		exp := decodeMonomial(key)
		if exp[varName] >= limit {
			continue
		}
		out = densePolyAddCoefficient(out, key, c)
	}
	return out
}

func denseMulTruncInVar(a, b densePoly, varName string, limit int) densePoly {
	if limit <= 0 || len(a) == 0 || len(b) == 0 {
		return densePoly{}
	}
	res := make(densePoly)
	for keyA, cA := range a {
		if cA == nil || cA.Sign() == 0 {
			continue
		}
		expA := decodeMonomial(keyA)
		for keyB, cB := range b {
			if cB == nil || cB.Sign() == 0 {
				continue
			}
			expB := decodeMonomial(keyB)
			zDeg := expA[varName] + expB[varName]
			if zDeg >= limit {
				continue
			}
			exp := make(map[string]int)
			for v, e := range expA {
				if e != 0 {
					exp[v] = e
				}
			}
			for v, e := range expB {
				if e == 0 {
					continue
				}
				exp[v] += e
			}
			coeff := new(big.Rat).Mul(cA, cB)
			res = densePolyAddCoefficient(res, encodeMonomial(exp), coeff)
		}
	}
	return res
}

func denseCoeffAtDegreeAsPolyOverField(p densePoly, mainVar, coeffVar string, deg int) (*PolyOverField, error) {
	coeffDense := make(densePoly)
	for key, c := range p {
		exp := decodeMonomial(key)
		if exp[coeffVar] != deg {
			continue
		}
		delete(exp, coeffVar)
		coeffDense = densePolyAddCoefficient(coeffDense, encodeMonomial(exp), c)
	}
	if len(coeffDense) == 0 {
		return NewPolyOverFieldZero(), nil
	}
	return denseToPolyOverFieldByVar(coeffDense, mainVar)
}

func denseToPolyOverFieldByVar(p densePoly, mainVar string) (*PolyOverField, error) {
	return polyMVToPolyOverFieldByVar(densePolyToPolyMV(p), mainVar)
}

func polyOverFieldToDenseExact(p *PolyOverField) (densePoly, error) {
	rf, err := PolyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		return nil, err
	}
	if rf == nil || rf.IsZero() {
		return densePoly{}, nil
	}
	if rf.Den != nil && !rf.Den.IsOne() {
		return nil, fmt.Errorf("polyOverFieldToDenseExact: non-polynomial coefficients")
	}
	return polyMVToDense(rf.Num), nil
}

func combinationsOfSize(sorted []int, k int) [][]int {
	if k < 0 || k > len(sorted) {
		return nil
	}
	if k == 0 {
		return [][]int{{}}
	}
	out := make([][]int, 0)
	curr := make([]int, 0, k)
	var rec func(start int)
	rec = func(start int) {
		if len(curr) == k {
			tmp := make([]int, k)
			copy(tmp, curr)
			out = append(out, tmp)
			return
		}
		need := k - len(curr)
		for i := start; i <= len(sorted)-need; i++ {
			curr = append(curr, sorted[i])
			rec(i + 1)
			curr = curr[:len(curr)-1]
		}
	}
	rec(0)
	return out
}

func freshAuxVar(disallow ...string) string {
	used := make(map[string]bool, len(disallow))
	for _, d := range disallow {
		used[d] = true
	}
	for i := 0; i < 64; i++ {
		v := fmt.Sprintf("z_aux_%d", i)
		if !used[v] {
			return v
		}
	}
	return "z_aux"
}

func factorDenseBivariateKronecker(dense densePoly, xVar, yVar string) ([]densePoly, *big.Rat, bool, error) {
	if len(dense) == 0 {
		return nil, big.NewRat(1, 1), true, nil
	}

	degX := 0
	for key := range dense {
		exp := decodeMonomial(key)
		if ex := exp[xVar]; ex > degX {
			degX = ex
		}
	}
	M := degX + 1
	if M <= 0 {
		M = 1
	}

	polyInt, err := encodeKroneckerToPolyInt(dense, xVar, yVar, M)
	if err != nil {
		return nil, nil, false, err
	}
	if polyInt == nil || len(polyInt.Coeffs) == 0 {
		return nil, big.NewRat(1, 1), true, nil
	}

	univar := intPolyToRational(polyInt, "t")
	factorsU, err := FactorUnivariateQ(univar)
	if err != nil {
		return nil, nil, false, err
	}

	decoded := make([]densePoly, 0, len(factorsU))
	constScale := big.NewRat(1, 1)
	for _, fu := range factorsU {
		if fu == nil || fu.IsZero() {
			continue
		}
		if fu.Degree() == 0 {
			c0 := coeffAtPolyOverField(fu, 0)
			cRat, ok := rationalFuncAsRat(c0.Simplify())
			if !ok {
				return nil, nil, false, nil
			}
			constScale.Mul(constScale, cRat)
			continue
		}
		df, err := decodeKroneckerFactor(fu, "t", xVar, yVar, M)
		if err != nil {
			return nil, nil, false, nil
		}
		decoded = append(decoded, df)
	}
	if len(decoded) == 0 {
		return nil, nil, false, nil
	}

	return decoded, constScale, true, nil
}

func encodeKroneckerToPolyInt(dense densePoly, xVar, yVar string, M int) (*PolyInt, error) {
	if M <= 0 {
		return nil, fmt.Errorf("encodeKroneckerToPolyInt: invalid M")
	}
	coeffByExp := make(map[int]*big.Int)
	maxExp := 0

	for key, coeffRat := range dense {
		if coeffRat == nil || coeffRat.Sign() == 0 {
			continue
		}
		if coeffRat.Denom().Cmp(big.NewInt(1)) != 0 {
			return nil, fmt.Errorf("encodeKroneckerToPolyInt: non-integer coefficient encountered")
		}
		exp := decodeMonomial(key)
		xExp := exp[xVar]
		yExp := exp[yVar]
		e := xExp + M*yExp
		if e < 0 {
			return nil, fmt.Errorf("encodeKroneckerToPolyInt: negative encoded exponent")
		}
		if e > maxExp {
			maxExp = e
		}
		if _, ok := coeffByExp[e]; !ok {
			coeffByExp[e] = big.NewInt(0)
		}
		coeffByExp[e].Add(coeffByExp[e], coeffRat.Num())
	}

	coeffs := make([]*big.Int, maxExp+1)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
		if c, ok := coeffByExp[i]; ok {
			coeffs[i].Set(c)
		}
	}
	return &PolyInt{Coeffs: coeffs}, nil
}

func decodeKroneckerFactor(fu *PolyOverField, tVar, xVar, yVar string, M int) (densePoly, error) {
	if fu == nil || fu.IsZero() {
		return nil, nil
	}
	if fu.Var != "" && fu.Var != tVar {
		return nil, fmt.Errorf("decodeKroneckerFactor: expected var %q, got %q", tVar, fu.Var)
	}

	out := make(densePoly)

	addTerm := func(expT int, coeffRF *RationalFunc) error {
		if coeffRF == nil || coeffRF.IsZero() {
			return nil
		}
		coeffRat, ok := rationalFuncAsRat(coeffRF.Simplify())
		if !ok {
			return fmt.Errorf("decodeKroneckerFactor: non-rational coefficient")
		}
		if expT < 0 {
			return fmt.Errorf("decodeKroneckerFactor: negative exponent")
		}
		xExp := expT % M
		yExp := expT / M
		mono := map[string]int{}
		if xExp > 0 {
			mono[xVar] = xExp
		}
		if yExp > 0 {
			mono[yVar] = yExp
		}
		key := encodeMonomial(mono)
		out = densePolyAddCoefficient(out, key, coeffRat)
		return nil
	}

	if fu.Const != nil {
		if err := addTerm(0, fu.Const); err != nil {
			return nil, err
		}
	}
	for t := fu.Head; t != nil; t = t.Next {
		if err := addTerm(t.Exp, t.Coeff); err != nil {
			return nil, err
		}
	}

	return out, nil
}

func denseToIntegralPrimitive(dense densePoly) (densePoly, *big.Rat, error) {
	if len(dense) == 0 {
		return densePoly{}, big.NewRat(1, 1), nil
	}

	lcmDen := big.NewInt(1)
	for _, c := range dense {
		if c == nil {
			continue
		}
		den := c.Denom()
		g := new(big.Int).GCD(nil, nil, lcmDen, den)
		lcmDen.Div(lcmDen, g)
		lcmDen.Mul(lcmDen, den)
	}

	intDense := make(densePoly)
	for key, c := range dense {
		if c == nil || c.Sign() == 0 {
			continue
		}
		scaled := new(big.Rat).Mul(c, new(big.Rat).SetInt(lcmDen))
		if !scaled.IsInt() {
			return nil, nil, fmt.Errorf("denseToIntegralPrimitive: failed to clear denominators")
		}
		intDense[key] = new(big.Rat).SetInt(scaled.Num())
	}

	content := big.NewInt(0)
	for _, c := range intDense {
		if c == nil || c.Sign() == 0 {
			continue
		}
		abs := new(big.Int).Abs(c.Num())
		if content.Sign() == 0 {
			content.Set(abs)
		} else {
			content.GCD(nil, nil, content, abs)
		}
	}
	if content.Sign() == 0 {
		content.SetInt64(1)
	}

	if content.Cmp(big.NewInt(1)) != 0 {
		for key, c := range intDense {
			if c == nil || c.Sign() == 0 {
				continue
			}
			v := new(big.Int).Quo(c.Num(), content)
			intDense[key] = new(big.Rat).SetInt(v)
		}
	}

	scale := new(big.Rat).SetFrac(content, lcmDen)
	return intDense, scale, nil
}

func densePolyEqualRat(a, b densePoly) bool {
	if len(a) != len(b) {
		return false
	}
	for key, av := range a {
		bv, ok := b[key]
		if !ok {
			return false
		}
		if av == nil && bv == nil {
			continue
		}
		if av == nil || bv == nil {
			return false
		}
		if av.Cmp(bv) != 0 {
			return false
		}
	}
	return true
}
