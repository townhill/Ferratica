package polynomial

import (
	"math/big"
	"sort"
)

// findSpecialsMV implements the "FindSpecials(hD)" step from Bronstein Ch.10 (Parallel Integration),
// as a conservative finite search with a source-backed low-degree exact layer:
//   - factor each cleared generator derivative D̄(v); every irreducible factor in Q[v]
//     is special because p(v) | D̄(v) implies p(v) | D̄(p(v)) = p'(v)D̄(v),
//   - enumerate a bounded family of low-total-degree candidate polynomials p in the tower variables,
//   - test specialness via p | (D̄ p), where D̄ = clearDen * D (cleared derivation),
//   - return those p that satisfy the divisibility test.
//
// This is intended for use when the tower is not a pure primitive/hyperexponential/hypertangent
// monomial tower, where Theorem 10.2.2 does not provide an explicit S^irr_{K:F}.
//
// Guardrails are deliberate: this is a heuristic precomputation and must remain fast.
//
// The Groebner and the extactic search each run on a section of meter (darbouxSearchBudget). When one is
// abandoned its missing specials only make S smaller.
func findSpecialsMV(field *DifferentialField, clearDen *PolyMV, meter *fieldWorkMeter) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() {
		return nil
	}

	ordered := orderedTowerVars(field)
	if len(ordered) == 0 {
		return nil
	}

	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	isUnitQuotient := func(q *PolyMV) bool {
		if q == nil || q.IsZero() {
			return false
		}
		if q.IsConstant() {
			return true
		}
		return false
	}

	dividesUpToUnit := func(a, b *PolyMV) bool {
		// a | b ?
		if a == nil || a.IsZero() || b == nil {
			return false
		}
		if a.IsOne() {
			return true
		}
		if q, err := PolyMVExactDiv(b, a); err == nil && q != nil {
			return true
		}
		// Fallback: gcd(a,b) == a up to unit.
		g := PolyMVGCD(a, b)
		if g == nil || g.IsZero() {
			return false
		}
		q, err := PolyMVExactDiv(a, g)
		if err != nil || q == nil {
			return false
		}
		return isUnitQuotient(q)
	}

	isSpecial := func(p *PolyMV) bool {
		DpBar, ok := derivClearedPolyMV(field, clearDen, p)
		if !ok || DpBar == nil {
			return false
		}
		if DpBar.IsZero() {
			return true
		}
		return dividesUpToUnit(p, DpBar)
	}

	for _, p := range linearDarbouxSpecialsMV(field, clearDen, ordered) {
		// The solver constructs eigenforms of the cleared derivation. For rational
		// forms, the generic divisibility check should certify them. For algebraic
		// eigenforms, the quotient may require constant-field reduction during
		// division, so we still add them; Phase 4 only accepts final antiderivatives
		// after exact field verification.
		if isSpecial(p) || field.HasAlgebraicConstants() {
			add(p)
		}
	}

	for _, p := range quadraticDarbouxSpecialsMV(field, clearDen, ordered) {
		if isSpecial(p) {
			add(p)
		}
	}

	for _, p := range degreeTwoFiniteSubspaceDarbouxSpecialsMV(field, clearDen, ordered) {
		if isSpecial(p) {
			add(p)
		}
	}

	for _, p := range degreeTwoGlobalFiniteSubspaceDarbouxSpecialsMV(field, clearDen, ordered) {
		if isSpecial(p) {
			add(p)
		}
	}

	for _, p := range degreeTwoSharedCofactorDarbouxSpecialsMV(field, clearDen, ordered) {
		if isSpecial(p) {
			add(p)
		}
	}

	for _, p := range degreeTwoGroebnerDarbouxSpecialsMV(field, clearDen, ordered, meter.section(darbouxSearchBudget())) {
		// Groebner coefficient-system candidates are verified before return.
		// When their coefficients live in an algebraic constant field, plain
		// polynomial division need not see p | Dbar(p) without quotient-field
		// reduction, so accept the already verified field candidate here.
		if isSpecial(p) || field.HasAlgebraicConstants() {
			add(p)
		}
	}

	for _, p := range degreeTwoExtacticDarbouxSpecialsMV(field, clearDen, ordered, meter.section(darbouxSearchBudget())) {
		if isSpecial(p) {
			add(p)
		}
	}

	for _, v := range ordered {
		Dv := field.DerivOp.VarDeriv[v]
		if Dv == nil || Dv.IsZero() {
			continue
		}
		DvBar := Dv.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
		if DvBar == nil || DvBar.IsZero() || DvBar.Den == nil || !DvBar.Den.IsOne() {
			continue
		}
		vars := collectPolyVariables(DvBar.Num)
		if len(vars) != 1 || vars[0] != v {
			continue
		}
		up, err := polyMVToPolyOverFieldByVar(DvBar.Num, v)
		if err != nil || up == nil || up.Degree() <= 0 || !polyOverFieldCoeffsArePureRationals(up) {
			continue
		}
		factors, err := FactorUnivariateQ(up)
		if err != nil {
			continue
		}
		for _, f := range factors {
			if f == nil || f.IsZero() || f.Degree() <= 0 || f.Degree() > 2 {
				continue
			}
			p := f.ToPolyMV().PrimitivePart()
			if isSpecial(p) {
				add(p)
			}
		}
	}

	// Candidate enumeration:
	// - linear and quadratic polynomials in single variables,
	// - simple binomials in pairs of variables.
	for _, v := range ordered {
		x := NewPolyVar(v)
		if isSpecial(x) {
			add(x)
		}
		addIf := func(p *PolyMV) {
			if isSpecial(p) {
				add(p)
			}
		}
		addIf(x.Add(polyOne))                      // v+1
		addIf(x.Sub(polyOne))                      // v-1
		addIf(polyMVPow(x, 2).Add(polyOne))        // v^2+1
		addIf(polyOne.Sub(polyMVPow(x, 2)))        // 1-v^2
		addIf(polyMVPow(x, 2).Add(x).Add(polyOne)) // v^2+v+1
		addIf(polyMVPow(x, 2).Sub(x).Add(polyOne)) // v^2-v+1
	}

	// Pairwise binomials (total degree ≤ 2).
	if len(ordered) <= 6 { // guardrail
		for i := 0; i < len(ordered); i++ {
			for j := i + 1; j < len(ordered); j++ {
				vi := NewPolyVar(ordered[i])
				vj := NewPolyVar(ordered[j])
				cands := []*PolyMV{
					vi.Add(vj),
					vi.Sub(vj),
					vi.Mul(vj).Add(polyOne),
					vi.Mul(vj).Sub(polyOne),
				}
				for _, p := range cands {
					if isSpecial(p) {
						add(p)
					}
				}
			}
		}
	}

	// Prefer smaller polynomials first (stable order).
	// Bubble-sort is fine for small lists.
	for i := 0; i < len(out); i++ {
		for j := i + 1; j < len(out); j++ {
			di := polyMVTotalDegree(out[i])
			dj := polyMVTotalDegree(out[j])
			if di < 0 {
				di = 1 << 30
			}
			if dj < 0 {
				dj = 1 << 30
			}
			if dj < di || (dj == di && out[j].String() < out[i].String()) {
				out[i], out[j] = out[j], out[i]
			}
		}
	}

	// Deduplicate by removing constant factors from any candidate that is just a unit multiple.
	// (e.g. -p). Keep the primitive part.
	normalized := make([]*PolyMV, 0, len(out))
	seen = map[string]bool{}
	for _, p := range out {
		if p == nil || p.IsZero() || p.IsOne() {
			continue
		}
		pp := p.PrimitivePart()
		// Normalize sign for constant-leading cases.
		if pp.IsConstant() {
			if pp.Const != nil && pp.Const.Sign() < 0 {
				pp = pp.Neg()
			}
		} else {
			if pp.Sign() < 0 {
				pp = pp.Neg()
			}
		}
		k := pp.String()
		if seen[k] {
			continue
		}
		seen[k] = true
		normalized = append(normalized, pp)
	}

	// Avoid returning too many specials.
	const maxSpecials = 32
	if len(normalized) > maxSpecials {
		normalized = normalized[:maxSpecials]
	}
	return normalized
}

func linearDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 2 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for i := 0; i < len(ordered); i++ {
		for j := i + 1; j < len(ordered); j++ {
			pair := []string{ordered[i], ordered[j]}
			M, ok := clearedLinearPairMatrix(field, clearDen, pair)
			if !ok {
				continue
			}
			addLinearDarbouxEigenforms(field, pair, M, add)
		}
	}
	return out
}

func quadraticDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 2 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for i := 0; i < len(ordered); i++ {
		for j := i + 1; j < len(ordered); j++ {
			pair := []string{ordered[i], ordered[j]}
			M, ok := clearedLinearPairMatrix(field, clearDen, pair)
			if !ok {
				continue
			}
			B := symmetricSquareClearedMatrix(M)
			for _, lambda := range rationalEigenvalues3(B) {
				vec, ok := rationalRightEigenvector3(B, lambda)
				if !ok {
					continue
				}
				add(quadraticForm2(pair, vec))
			}
		}
	}
	return out
}

func degreeTwoFiniteSubspaceDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 2 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() || polyMVTotalDegree(p) > 2 {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for i := 0; i < len(ordered); i++ {
		for j := i + 1; j < len(ordered); j++ {
			pair := []string{ordered[i], ordered[j]}
			basis := monomialBasisTotalDegree(pair, 2)
			if len(basis) == 0 || len(basis) > 6 {
				continue
			}
			basisKeys := make([]string, len(basis))
			basisKeySet := make(map[string]int, len(basis))
			for idx, monomial := range basis {
				key := encodeMonomial(polyMVLeadingExponentMap(monomial))
				basisKeys[idx] = key
				basisKeySet[key] = idx
			}

			derivatives := make([]densePoly, len(basis))
			outsideSeen := map[string]bool{}
			var outsideKeys []string
			ok := true
			for col, monomial := range basis {
				derived, derivedOK := derivClearedPolyMV(field, clearDen, monomial)
				if !derivedOK || derived == nil {
					ok = false
					break
				}
				derivatives[col] = polyMVToDense(derived)
				for key := range derivatives[col] {
					if _, inBasis := basisKeySet[key]; inBasis || outsideSeen[key] {
						continue
					}
					outsideSeen[key] = true
					outsideKeys = append(outsideKeys, key)
				}
			}
			if !ok {
				continue
			}

			outsideMatrix := zeroRatRows(len(outsideKeys), len(basis))
			for row, key := range outsideKeys {
				for col := range basis {
					if coeff := derivatives[col][key]; coeff != nil {
						outsideMatrix[row][col] = new(big.Rat).Set(coeff)
					}
				}
			}
			wBasis := rationalNullspaceBasis(outsideMatrix)
			if len(wBasis) == 0 {
				continue
			}
			if len(wBasis) == 1 {
				add(polyFromRationalCoeffVector(basis, wBasis[0]))
				continue
			}
			if len(wBasis) > 6 {
				continue
			}

			wMatrix := make([][]*big.Rat, len(basis))
			for row := range wMatrix {
				wMatrix[row] = make([]*big.Rat, len(wBasis))
				for col := range wBasis {
					wMatrix[row][col] = new(big.Rat).Set(wBasis[col][row])
				}
			}
			action := zeroRatRows(len(wBasis), len(wBasis))
			for col, w := range wBasis {
				derivedVec := make([]*big.Rat, len(basis))
				for idx := range derivedVec {
					derivedVec[idx] = new(big.Rat)
				}
				for basisCol, coeff := range w {
					if coeff == nil || coeff.Sign() == 0 {
						continue
					}
					for key, dCoeff := range derivatives[basisCol] {
						row, inBasis := basisKeySet[key]
						if !inBasis {
							continue
						}
						derivedVec[row].Add(derivedVec[row], new(big.Rat).Mul(coeff, dCoeff))
					}
				}
				coords, solved := solveRationalMatrix(wMatrix, derivedVec)
				if !solved {
					ok = false
					break
				}
				for row := range coords {
					action[row][col] = coords[row]
				}
			}
			if !ok {
				continue
			}
			char := characteristicPolyRatMatrix(action)
			if char == nil || char.IsZero() {
				continue
			}
			factors, err := FactorUnivariateQ(char)
			if err != nil {
				continue
			}
			seenLambda := map[string]bool{}
			for _, factor := range factors {
				if factor == nil || factor.Degree() != 1 {
					continue
				}
				c1, ok := ratValueIfConstant(getCoeffAtDegree(factor, 1))
				if !ok || c1 == nil || c1.Sign() == 0 {
					continue
				}
				c0, ok := ratValueIfConstant(getCoeffAtDegree(factor, 0))
				if !ok || c0 == nil {
					continue
				}
				lambda := new(big.Rat).Neg(c0)
				lambda.Quo(lambda, c1)
				if seenLambda[lambda.RatString()] {
					continue
				}
				seenLambda[lambda.RatString()] = true
				eigenMatrix := subtractScalarIdentityRatMatrix(action, lambda)
				for _, eig := range rationalNullspaceBasis(eigenMatrix) {
					coeffs := make([]*big.Rat, len(basis))
					for idx := range coeffs {
						coeffs[idx] = new(big.Rat)
					}
					for wIdx, eigCoeff := range eig {
						if eigCoeff == nil || eigCoeff.Sign() == 0 {
							continue
						}
						for basisIdx, wCoeff := range wBasis[wIdx] {
							coeffs[basisIdx].Add(coeffs[basisIdx], new(big.Rat).Mul(eigCoeff, wCoeff))
						}
					}
					add(polyFromRationalCoeffVector(basis, coeffs))
				}
			}
		}
	}
	return out
}

func degreeTwoGlobalFiniteSubspaceDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 3 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() || polyMVTotalDegree(p) > 2 {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for _, group := range clearedLinearDerivativeComponents(field, clearDen, ordered) {
		if len(group) < 3 {
			continue
		}
		for degree := 1; degree <= 2; degree++ {
			for _, p := range finiteHomogeneousSubspaceDarbouxSpecialsForVars(field, clearDen, group, degree) {
				add(p)
			}
		}
	}
	return out
}

func degreeTwoSharedCofactorDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 2 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() || polyMVTotalDegree(p) > 2 {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for _, group := range sharedPositiveCofactorVariableGroups(field, clearDen, ordered) {
		if len(group) < 2 {
			continue
		}
		for degree := 1; degree <= 2; degree++ {
			for _, p := range sharedCofactorHomogeneousDarbouxSpecialsForVars(field, clearDen, group, degree) {
				add(p)
			}
		}
	}
	return out
}

func finiteHomogeneousSubspaceDarbouxSpecialsForVars(field *DifferentialField, clearDen *PolyMV, vars []string, degree int) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(vars) == 0 || degree <= 0 || degree > 2 {
		return nil
	}
	basis := monomialBasisExactDegree(vars, degree)
	if len(basis) == 0 || len(basis) > 21 {
		return nil
	}
	_, basisKeySet := darbouxBasisKeys(basis)

	derivatives := make([]densePoly, len(basis))
	outsideSeen := map[string]bool{}
	var outsideKeys []string
	for col, monomial := range basis {
		derived, ok := derivClearedPolyMV(field, clearDen, monomial)
		if !ok || derived == nil {
			return nil
		}
		derivatives[col] = polyMVToDense(derived)
		for key := range derivatives[col] {
			if _, inBasis := basisKeySet[key]; inBasis || outsideSeen[key] {
				continue
			}
			outsideSeen[key] = true
			outsideKeys = append(outsideKeys, key)
		}
	}

	var wBasis [][]*big.Rat
	if len(outsideKeys) == 0 {
		wBasis = identityRatBasis(len(basis))
	} else {
		outsideMatrix := zeroRatRows(len(outsideKeys), len(basis))
		for row, key := range outsideKeys {
			for col := range basis {
				if coeff := derivatives[col][key]; coeff != nil {
					outsideMatrix[row][col] = new(big.Rat).Set(coeff)
				}
			}
		}
		wBasis = rationalNullspaceBasis(outsideMatrix)
	}
	if len(wBasis) == 0 {
		return nil
	}

	action, ok := inducedRationalActionOnSubspace(basis, basisKeySet, derivatives, wBasis)
	if !ok {
		return nil
	}

	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		out = append(out, p)
	}
	addRationalActionEigenpolys(action, wBasis, basis, add)
	return out
}

func sharedCofactorHomogeneousDarbouxSpecialsForVars(field *DifferentialField, clearDen *PolyMV, vars []string, degree int) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(vars) == 0 || degree <= 0 || degree > 2 {
		return nil
	}
	basis := monomialBasisExactDegree(vars, degree)
	if len(basis) == 0 || len(basis) > 21 {
		return nil
	}
	_, basisKeySet := darbouxBasisKeys(basis)

	var commonQ densePoly
	action := zeroRatRows(len(basis), len(basis))
	for col, monomial := range basis {
		derived, ok := derivClearedPolyMV(field, clearDen, monomial)
		if !ok || derived == nil {
			return nil
		}
		monExp := polyMVLeadingExponentMap(monomial)
		qPart := densePoly(nil)
		for key, coeff := range polyMVToDense(derived) {
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			if row, inBasis := basisKeySet[key]; inBasis {
				action[row][col] = new(big.Rat).Add(action[row][col], coeff)
				continue
			}
			termExp := decodeMonomial(key)
			if !expMapDivides(monExp, termExp) {
				return nil
			}
			qKey := encodeMonomial(expMapQuotient(termExp, monExp))
			if qKey == "" {
				action[col][col] = new(big.Rat).Add(action[col][col], coeff)
				continue
			}
			qPart = densePolyAddCoefficient(qPart, qKey, coeff)
		}
		if !densePolyHasPositiveDegree(qPart) {
			return nil
		}
		if commonQ == nil {
			commonQ = densePolyClone(qPart)
		} else if !densePolyEqualRat(commonQ, qPart) {
			return nil
		}
	}

	wBasis := identityRatBasis(len(basis))
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		out = append(out, p)
	}
	addHomogeneousAggregateCandidates(vars, degree, add)
	addRationalActionEigenpolys(action, wBasis, basis, add)
	return out
}

func clearedLinearDerivativeComponents(field *DifferentialField, clearDen *PolyMV, ordered []string) [][]string {
	linearVars := map[string]bool{}
	neighbors := map[string]map[string]bool{}
	for _, v := range ordered {
		support, ok := clearedLinearDerivativeSupport(field, clearDen, v)
		if !ok {
			continue
		}
		linearVars[v] = true
		if neighbors[v] == nil {
			neighbors[v] = map[string]bool{}
		}
		for _, s := range support {
			neighbors[v][s] = true
			if neighbors[s] == nil {
				neighbors[s] = map[string]bool{}
			}
			neighbors[s][v] = true
		}
	}
	seen := map[string]bool{}
	var out [][]string
	for _, start := range ordered {
		if !linearVars[start] || seen[start] {
			continue
		}
		var group []string
		queue := []string{start}
		seen[start] = true
		for len(queue) > 0 {
			v := queue[0]
			queue = queue[1:]
			group = append(group, v)
			for _, next := range ordered {
				if !linearVars[next] || seen[next] || !neighbors[v][next] {
					continue
				}
				seen[next] = true
				queue = append(queue, next)
			}
		}
		if len(group) > 0 {
			out = append(out, group)
		}
	}
	return out
}

func clearedLinearDerivativeSupport(field *DifferentialField, clearDen *PolyMV, v string) ([]string, bool) {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || v == "" {
		return nil, false
	}
	Dv := field.DerivOp.VarDeriv[v]
	if Dv == nil {
		return nil, false
	}
	DvBar := Dv.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
	if DvBar == nil || DvBar.Den == nil || !DvBar.Den.IsOne() {
		return nil, false
	}
	supportSeen := map[string]bool{}
	var support []string
	for key, coeff := range polyMVToDense(DvBar.Num) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		if len(exp) != 1 {
			return nil, false
		}
		for name, power := range exp {
			if power != 1 {
				return nil, false
			}
			if !supportSeen[name] {
				supportSeen[name] = true
				support = append(support, name)
			}
		}
	}
	return support, true
}

func sharedPositiveCofactorVariableGroups(field *DifferentialField, clearDen *PolyMV, ordered []string) [][]string {
	groups := map[string][]string{}
	var keys []string
	for _, v := range ordered {
		q, ok := clearedDerivativeNonConstantQuotient(field, clearDen, v)
		if !ok || !densePolyHasPositiveDegree(q) {
			continue
		}
		key := densePolyToPolyMV(q).String()
		if _, exists := groups[key]; !exists {
			keys = append(keys, key)
		}
		groups[key] = append(groups[key], v)
	}
	out := make([][]string, 0, len(keys))
	for _, key := range keys {
		out = append(out, groups[key])
	}
	return out
}

func clearedDerivativeNonConstantQuotient(field *DifferentialField, clearDen *PolyMV, v string) (densePoly, bool) {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || v == "" {
		return nil, false
	}
	Dv := field.DerivOp.VarDeriv[v]
	if Dv == nil || Dv.IsZero() {
		return nil, false
	}
	DvBar := Dv.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
	if DvBar == nil || DvBar.Den == nil || !DvBar.Den.IsOne() {
		return nil, false
	}
	divisorExp := map[string]int{v: 1}
	q := densePoly(nil)
	for key, coeff := range polyMVToDense(DvBar.Num) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		if !expMapDivides(divisorExp, exp) {
			continue
		}
		quotientExp := expMapQuotient(exp, divisorExp)
		quotientKey := encodeMonomial(quotientExp)
		if quotientKey == "" {
			continue
		}
		q = densePolyAddCoefficient(q, quotientKey, coeff)
	}
	if len(q) == 0 {
		return nil, false
	}
	return q, true
}

func inducedRationalActionOnSubspace(basis []*PolyMV, basisKeySet map[string]int, derivatives []densePoly, wBasis [][]*big.Rat) ([][]*big.Rat, bool) {
	if len(basis) == 0 || len(wBasis) == 0 {
		return nil, false
	}
	wMatrix := make([][]*big.Rat, len(basis))
	for row := range wMatrix {
		wMatrix[row] = make([]*big.Rat, len(wBasis))
		for col := range wBasis {
			if row >= len(wBasis[col]) || wBasis[col][row] == nil {
				wMatrix[row][col] = new(big.Rat)
			} else {
				wMatrix[row][col] = new(big.Rat).Set(wBasis[col][row])
			}
		}
	}
	action := zeroRatRows(len(wBasis), len(wBasis))
	for col, w := range wBasis {
		derivedVec := make([]*big.Rat, len(basis))
		for idx := range derivedVec {
			derivedVec[idx] = new(big.Rat)
		}
		for basisCol, coeff := range w {
			if coeff == nil || coeff.Sign() == 0 || basisCol >= len(derivatives) {
				continue
			}
			for key, dCoeff := range derivatives[basisCol] {
				row, inBasis := basisKeySet[key]
				if !inBasis {
					continue
				}
				derivedVec[row].Add(derivedVec[row], new(big.Rat).Mul(coeff, dCoeff))
			}
		}
		coords, solved := solveRationalMatrix(wMatrix, derivedVec)
		if !solved {
			return nil, false
		}
		for row := range coords {
			action[row][col] = coords[row]
		}
	}
	return action, true
}

func addRationalActionEigenpolys(action [][]*big.Rat, wBasis [][]*big.Rat, basis []*PolyMV, add func(*PolyMV)) {
	if add == nil || len(wBasis) == 0 || len(basis) == 0 {
		return
	}
	if len(wBasis) == 1 {
		add(polyFromRationalCoeffVector(basis, wBasis[0]))
		return
	}
	if sum := sumRationalVectors(wBasis, len(basis)); sum != nil {
		add(polyFromRationalCoeffVector(basis, sum))
	}
	if len(wBasis) > 6 {
		return
	}
	char := characteristicPolyRatMatrix(action)
	if char == nil || char.IsZero() {
		return
	}
	factors, err := FactorUnivariateQ(char)
	if err != nil {
		return
	}
	seenLambda := map[string]bool{}
	for _, factor := range factors {
		if factor == nil || factor.Degree() != 1 {
			continue
		}
		c1, ok := ratValueIfConstant(getCoeffAtDegree(factor, 1))
		if !ok || c1 == nil || c1.Sign() == 0 {
			continue
		}
		c0, ok := ratValueIfConstant(getCoeffAtDegree(factor, 0))
		if !ok || c0 == nil {
			continue
		}
		lambda := new(big.Rat).Neg(c0)
		lambda.Quo(lambda, c1)
		if seenLambda[lambda.RatString()] {
			continue
		}
		seenLambda[lambda.RatString()] = true
		eigenMatrix := subtractScalarIdentityRatMatrix(action, lambda)
		eigenBasis := rationalNullspaceBasis(eigenMatrix)
		var eigPolys [][]*big.Rat
		for _, eig := range eigenBasis {
			coeffs := combineSubspaceEigenvector(eig, wBasis, len(basis))
			if coeffs == nil {
				continue
			}
			eigPolys = append(eigPolys, coeffs)
			add(polyFromRationalCoeffVector(basis, coeffs))
		}
		if len(eigPolys) > 1 {
			if sum := sumRationalVectors(eigPolys, len(basis)); sum != nil {
				add(polyFromRationalCoeffVector(basis, sum))
			}
		}
	}
}

func combineSubspaceEigenvector(eig []*big.Rat, wBasis [][]*big.Rat, width int) []*big.Rat {
	if len(eig) == 0 || len(wBasis) == 0 || width <= 0 {
		return nil
	}
	coeffs := make([]*big.Rat, width)
	for idx := range coeffs {
		coeffs[idx] = new(big.Rat)
	}
	nonZero := false
	for wIdx, eigCoeff := range eig {
		if eigCoeff == nil || eigCoeff.Sign() == 0 || wIdx >= len(wBasis) {
			continue
		}
		nonZero = true
		for basisIdx, wCoeff := range wBasis[wIdx] {
			if basisIdx >= width || wCoeff == nil || wCoeff.Sign() == 0 {
				continue
			}
			coeffs[basisIdx].Add(coeffs[basisIdx], new(big.Rat).Mul(eigCoeff, wCoeff))
		}
	}
	if !nonZero {
		return nil
	}
	return coeffs
}

func sumRationalVectors(vectors [][]*big.Rat, width int) []*big.Rat {
	if len(vectors) == 0 || width <= 0 {
		return nil
	}
	out := make([]*big.Rat, width)
	for i := range out {
		out[i] = new(big.Rat)
	}
	nonZero := false
	for _, vec := range vectors {
		for i := 0; i < width && i < len(vec); i++ {
			if vec[i] == nil || vec[i].Sign() == 0 {
				continue
			}
			nonZero = true
			out[i].Add(out[i], vec[i])
		}
	}
	if !nonZero {
		return nil
	}
	return out
}

func addHomogeneousAggregateCandidates(vars []string, degree int, add func(*PolyMV)) {
	if add == nil || len(vars) == 0 {
		return
	}
	switch degree {
	case 1:
		sum := polyZero
		for _, v := range vars {
			sum = sum.Add(NewPolyVar(v))
		}
		add(sum)
	case 2:
		sumSquares := polyZero
		for _, v := range vars {
			sumSquares = sumSquares.Add(polyMVPow(NewPolyVar(v), 2))
		}
		add(sumSquares)
	}
}

func identityRatBasis(n int) [][]*big.Rat {
	if n <= 0 {
		return nil
	}
	out := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			out[i][j] = new(big.Rat)
		}
		out[i][i].SetInt64(1)
	}
	return out
}

func monomialBasisExactDegree(vars []string, degree int) []*PolyMV {
	if len(vars) == 0 || degree < 0 {
		return nil
	}
	candidates := monomialBasisTotalDegree(vars, degree)
	out := make([]*PolyMV, 0, len(candidates))
	for _, p := range candidates {
		if p == nil || polyMVTotalDegree(p) != degree {
			continue
		}
		out = append(out, p)
	}
	return out
}

func darbouxBasisKeys(basis []*PolyMV) ([]string, map[string]int) {
	keys := make([]string, len(basis))
	keySet := make(map[string]int, len(basis))
	for idx, monomial := range basis {
		key := encodeMonomial(polyMVLeadingExponentMap(monomial))
		keys[idx] = key
		keySet[key] = idx
	}
	return keys, keySet
}

func densePolyHasPositiveDegree(p densePoly) bool {
	for key, coeff := range p {
		if coeff == nil || coeff.Sign() == 0 || key == "" {
			continue
		}
		return true
	}
	return false
}

// degreeTwoGroebnerDarbouxSpecialsMV solves for the specials of degree at most 2 in a group of two or
// three coupled generators by the coefficient system of Bronstein p.308. Its work is charged to meter;
// once that has tripped the specials found so far are returned (darbouxSearchBudget).
func degreeTwoGroebnerDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string, meter *fieldWorkMeter) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 2 {
		return nil
	}
	constVars := algebraicConstantVarSet(field)
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() || polyMVTotalDegreeExcludingVars(p, constVars) > 2 {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for _, group := range nonlinearDarbouxVariableGroups(field, clearDen, ordered) {
		if len(group) < 2 || len(group) > 3 {
			continue
		}
		if !groupHasNonlinearClearedDerivative(field, clearDen, group) {
			continue
		}
		for _, p := range groebnerDarbouxSpecialsForVars(field, clearDen, group, 2, meter) {
			add(p)
		}
		if meter.err() != nil {
			return out
		}
	}
	return out
}

func groebnerDarbouxSpecialsForVars(field *DifferentialField, clearDen *PolyMV, vars []string, degree int, meter *fieldWorkMeter) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(vars) == 0 || degree <= 0 || degree > 2 {
		return nil
	}
	basis := monomialBasisTotalDegree(vars, degree)
	if len(basis) == 0 || len(basis) > 10 {
		return nil
	}
	derivatives := make([]*PolyMV, len(basis))
	maxDerivDegree := 0
	for i, monomial := range basis {
		derived, ok := derivClearedPolyMV(field, clearDen, monomial)
		if !ok || derived == nil {
			return nil
		}
		derivatives[i] = derived
		if d := polyMVTotalDegree(derived); d > maxDerivDegree {
			maxDerivDegree = d
		}
	}
	qDegree := maxDerivDegree - degree
	if qDegree < 0 {
		qDegree = 0
	}
	if qDegree > 2 {
		qDegree = 2
	}

	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() || polyMVTotalDegree(p) > 2 {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	constVars := algebraicConstantVarSet(field)
	for leadIdx, lead := range basis {
		if lead == nil || lead.IsOne() {
			continue
		}
		if polyMVTotalDegree(lead) != 1 || derivatives[leadIdx] == nil || polyMVTotalDegree(derivatives[leadIdx]) <= degree {
			continue
		}
		qBasis := cofactorBasisFromBasisDerivatives(basis, derivatives, leadIdx, qDegree)
		if len(qBasis) == 0 || len(qBasis) > 8 {
			continue
		}
		for _, p := range solveMonicDarbouxCoefficientSystem(field, basis, derivatives, qBasis, leadIdx, degree, meter) {
			if p == nil || polyMVTotalDegreeExcludingVars(p, constVars) > degree {
				continue
			}
			add(p)
		}
		if meter.err() != nil {
			return out
		}
	}
	return out
}

func solveMonicDarbouxCoefficientSystem(field *DifferentialField, basis, derivatives, qBasis []*PolyMV, leadIdx, degree int, meter *fieldWorkMeter) []*PolyMV {
	if leadIdx < 0 || leadIdx >= len(basis) || len(basis) != len(derivatives) || len(qBasis) == 0 {
		return nil
	}
	const prefix = "_darboux"
	pUnknowns := make([]string, len(basis))
	var unknowns []string
	p := basis[leadIdx]
	for i, monomial := range basis {
		if i == leadIdx || monomial == nil {
			continue
		}
		name := coefficientUnknownName(prefix, "c", i)
		pUnknowns[i] = name
		unknowns = append(unknowns, name)
		p = p.Add(NewPolyVar(name).Mul(monomial))
	}
	q := polyZero
	qUnknowns := make([]string, len(qBasis))
	for i, monomial := range qBasis {
		if monomial == nil {
			continue
		}
		name := coefficientUnknownName(prefix, "q", i)
		qUnknowns[i] = name
		unknowns = append(unknowns, name)
		q = q.Add(NewPolyVar(name).Mul(monomial))
	}
	if len(unknowns) == 0 || len(unknowns) > 18 {
		return nil
	}

	Dp := derivatives[leadIdx]
	for i, dMonomial := range derivatives {
		if i == leadIdx || dMonomial == nil || pUnknowns[i] == "" {
			continue
		}
		Dp = Dp.Add(NewPolyVar(pUnknowns[i]).Mul(dMonomial))
	}
	residual := Dp.Sub(q.Mul(p))
	equations := coefficientEquationsByBaseMonomial(residual, unknowns)
	if len(equations) == 0 || len(equations) > 48 {
		return nil
	}

	seen := map[string]bool{}
	constVars := algebraicConstantVarSet(field)
	addCandidate := func(candidate *PolyMV, assignment map[string]*PolyMV) []*PolyMV {
		if candidate == nil || candidate.IsZero() || polyMVTotalDegreeExcludingVars(candidate, constVars) > degree {
			return nil
		}
		if field != nil && field.HasAlgebraicConstants() {
			if reduced := reducePolyMVModuloAlgebraicConstants(candidate, field); reduced != nil {
				candidate = reduced
			}
			if !verifyMonicDarbouxAssignmentOverField(basis, derivatives, qBasis, pUnknowns, qUnknowns, leadIdx, candidate, assignment, field) {
				return nil
			}
		}
		candidate = candidate.PrimitivePart()
		if candidate.Sign() < 0 {
			candidate = candidate.Neg()
		}
		key := candidate.String()
		if seen[key] {
			return nil
		}
		seen[key] = true
		return []*PolyMV{candidate}
	}

	assignments := solveRationalPolynomialSystemByGroebner(equations, unknowns, 16, meter)
	var out []*PolyMV
	for _, assignment := range assignments {
		candidate := basis[leadIdx]
		polyAssignment := make(map[string]*PolyMV, len(assignment))
		for name, value := range assignment {
			if value == nil {
				polyAssignment[name] = polyZero
			} else {
				polyAssignment[name] = NewPolyConst(value)
			}
		}
		for i, monomial := range basis {
			if i == leadIdx || monomial == nil || pUnknowns[i] == "" {
				continue
			}
			coeff := assignment[pUnknowns[i]]
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			candidate = candidate.Add(monomial.Mul(NewPolyConst(coeff)))
		}
		out = append(out, addCandidate(candidate, polyAssignment)...)
	}

	if field != nil && field.HasAlgebraicConstants() {
		fieldEquations := coefficientEquationsByBaseMonomialOverField(residual, unknowns, field)
		if len(fieldEquations) > 0 && len(fieldEquations) <= 64 {
			for _, assignment := range solveAlgebraicPolynomialSystemByGroebner(fieldEquations, unknowns, field, 16, meter) {
				candidate := basis[leadIdx]
				for i, monomial := range basis {
					if i == leadIdx || monomial == nil || pUnknowns[i] == "" {
						continue
					}
					coeff := assignment[pUnknowns[i]]
					if coeff == nil || coeff.IsZero() {
						continue
					}
					candidate = candidate.Add(monomial.Mul(coeff))
				}
				out = append(out, addCandidate(candidate, assignment)...)
			}
		}
	}
	return out
}

func coefficientUnknownName(prefix, kind string, idx int) string {
	return prefix + "_" + kind + "_" + big.NewInt(int64(idx)).String()
}

// sortedDensePolyKeys lists the monomial keys of p in a fixed order.
func sortedDensePolyKeys(p densePoly) []string {
	keys := make([]string, 0, len(p))
	for key := range p {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// cofactorBasisFromBasisDerivatives lists the monomials a cofactor can have. The order of the list names
// the unknowns of the coefficient system and so fixes the lex order of its Groebner basis: it must
// not follow the map order of a densePoly, or the work of the same search, and whether it stays within
// its budget, would differ from run to run (Ferratica-vwik0).
func cofactorBasisFromBasisDerivatives(basis, derivatives []*PolyMV, leadIdx, maxDegree int) []*PolyMV {
	if len(basis) == 0 || len(basis) != len(derivatives) || maxDegree < 0 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	addExp := func(exp map[string]int) {
		sum := 0
		for _, e := range exp {
			sum += e
		}
		if sum > maxDegree {
			return
		}
		key := encodeMonomial(exp)
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, polyMVFromExponentMap(exp))
	}
	addExp(map[string]int{})
	for i, monomial := range basis {
		if monomial == nil || derivatives[i] == nil {
			continue
		}
		monExp := polyMVLeadingExponentMap(monomial)
		for _, key := range sortedDensePolyKeys(polyMVToDense(derivatives[i])) {
			termExp := decodeMonomial(key)
			if !expMapDivides(monExp, termExp) {
				continue
			}
			addExp(expMapQuotient(termExp, monExp))
		}
	}
	if leadIdx >= 0 && leadIdx < len(basis) {
		leadExp := polyMVLeadingExponentMap(basis[leadIdx])
		for _, key := range sortedDensePolyKeys(polyMVToDense(derivatives[leadIdx])) {
			termExp := decodeMonomial(key)
			if !expMapDivides(leadExp, termExp) {
				continue
			}
			addExp(expMapQuotient(termExp, leadExp))
		}
	}
	return out
}

func coefficientEquationsByBaseMonomial(residual *PolyMV, unknowns []string) []*PolyMV {
	if residual == nil || residual.IsZero() || len(unknowns) == 0 {
		return nil
	}
	unknownSet := map[string]bool{}
	for _, u := range unknowns {
		unknownSet[u] = true
	}
	grouped := map[string]densePoly{}
	for key, coeff := range polyMVToDense(residual) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		baseExp := map[string]int{}
		unknownExp := map[string]int{}
		for v, e := range exp {
			if unknownSet[v] {
				unknownExp[v] = e
			} else {
				baseExp[v] = e
			}
		}
		baseKey := encodeMonomial(baseExp)
		unknownKey := encodeMonomial(unknownExp)
		grouped[baseKey] = densePolyAddCoefficient(grouped[baseKey], unknownKey, coeff)
	}
	out := make([]*PolyMV, 0, len(grouped))
	for _, eq := range grouped {
		if len(eq) == 0 {
			continue
		}
		out = append(out, densePolyToPolyMV(eq))
	}
	return out
}

func coefficientEquationsByBaseMonomialOverField(residual *PolyMV, unknowns []string, field *DifferentialField) []*PolyMV {
	if residual == nil || residual.IsZero() || len(unknowns) == 0 {
		return nil
	}
	unknownSet := stringSet(unknowns)
	constSet := algebraicConstantVarSet(field)
	grouped := map[string]densePoly{}
	for key, coeff := range polyMVToDense(residual) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		baseExp := map[string]int{}
		eqExp := map[string]int{}
		for v, e := range exp {
			if e == 0 {
				continue
			}
			if unknownSet[v] || constSet[v] {
				eqExp[v] = e
			} else {
				baseExp[v] = e
			}
		}
		baseKey := encodeMonomial(baseExp)
		eqKey := encodeMonomial(eqExp)
		grouped[baseKey] = densePolyAddCoefficient(grouped[baseKey], eqKey, coeff)
	}
	out := make([]*PolyMV, 0, len(grouped))
	for _, eq := range grouped {
		p := densePolyToPolyMV(eq)
		p = reducePolyMVModuloAlgebraicConstants(p, field)
		if p == nil || p.IsZero() {
			continue
		}
		out = append(out, p)
	}
	return out
}

func algebraicConstantVarSet(field *DifferentialField) map[string]bool {
	out := map[string]bool{}
	if field == nil || field.ConstField == nil {
		return out
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.Rep == nil {
			continue
		}
		if ac.Rep.Var != "" {
			out[ac.Rep.Var] = true
			continue
		}
		vars := collectPolyVariables(ac.Rep)
		if len(vars) == 1 {
			out[vars[0]] = true
		}
	}
	return out
}

func algebraicConstantVars(field *DifferentialField) []string {
	set := algebraicConstantVarSet(field)
	out := make([]string, 0, len(set))
	for v := range set {
		out = append(out, v)
	}
	return out
}

func polyMVTotalDegreeExcludingVars(p *PolyMV, excluded map[string]bool) int {
	if p == nil || p.IsZero() {
		return 0
	}
	dense := polyMVToDense(p)
	if dense == nil {
		return -1
	}
	maxDegree := 0
	for key := range dense {
		exp := decodeMonomial(key)
		total := 0
		for v, e := range exp {
			if excluded[v] {
				continue
			}
			total += e
		}
		if total > maxDegree {
			maxDegree = total
		}
	}
	return maxDegree
}

func nonlinearDarbouxVariableGroups(field *DifferentialField, clearDen *PolyMV, ordered []string) [][]string {
	orderedSet := map[string]bool{}
	for _, v := range ordered {
		orderedSet[v] = true
	}
	neighbors := map[string]map[string]bool{}
	active := map[string]bool{}
	for _, v := range ordered {
		Dv := field.DerivOp.VarDeriv[v]
		if Dv == nil || Dv.IsZero() {
			continue
		}
		DvBar := Dv.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
		if DvBar == nil || DvBar.Den == nil || !DvBar.Den.IsOne() {
			continue
		}
		support := collectPolyVariables(DvBar.Num)
		if neighbors[v] == nil {
			neighbors[v] = map[string]bool{}
		}
		active[v] = true
		for _, s := range support {
			if !orderedSet[s] {
				continue
			}
			active[s] = true
			neighbors[v][s] = true
			if neighbors[s] == nil {
				neighbors[s] = map[string]bool{}
			}
			neighbors[s][v] = true
		}
	}
	seen := map[string]bool{}
	var out [][]string
	for _, start := range ordered {
		if !active[start] || seen[start] {
			continue
		}
		var group []string
		queue := []string{start}
		seen[start] = true
		for len(queue) > 0 {
			v := queue[0]
			queue = queue[1:]
			group = append(group, v)
			for _, next := range ordered {
				if !active[next] || seen[next] || !neighbors[v][next] {
					continue
				}
				seen[next] = true
				queue = append(queue, next)
			}
		}
		if len(group) > 1 {
			out = append(out, group)
		}
	}
	return out
}

func groupHasNonlinearClearedDerivative(field *DifferentialField, clearDen *PolyMV, group []string) bool {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() {
		return false
	}
	for _, v := range group {
		Dv := field.DerivOp.VarDeriv[v]
		if Dv == nil || Dv.IsZero() {
			continue
		}
		DvBar := Dv.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
		if DvBar == nil || DvBar.Den == nil || !DvBar.Den.IsOne() {
			continue
		}
		if polyMVTotalDegree(DvBar.Num) > 1 {
			return true
		}
	}
	return false
}

func solveRationalPolynomialSystemByGroebner(equations []*PolyMV, unknowns []string, maxSolutions int, meter *fieldWorkMeter) []map[string]*big.Rat {
	// This branch extracts rational coefficient solutions from the exact
	// Groebner system. Algebraic-constant coefficient branches are tracked
	// separately because they need field-aware root extraction.
	if len(equations) == 0 || len(unknowns) == 0 || maxSolutions <= 0 {
		return nil
	}
	cleaned := make([]*PolyMV, 0, len(equations))
	for _, eq := range equations {
		if eq == nil || eq.IsZero() {
			continue
		}
		cleaned = append(cleaned, eq)
	}
	if len(cleaned) == 0 {
		return []map[string]*big.Rat{{}}
	}
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: unknowns}
	gb, err := reducedGroebnerBasisMetered(cleaned, order, meter)
	if err != nil || len(gb) == 0 {
		return nil
	}
	return solveRationalGroebnerRecursive(gb, unknowns, map[string]*big.Rat{}, maxSolutions)
}

func solveAlgebraicPolynomialSystemByGroebner(equations []*PolyMV, unknowns []string, field *DifferentialField, maxSolutions int, meter *fieldWorkMeter) []map[string]*PolyMV {
	if field == nil || !field.HasAlgebraicConstants() || len(equations) == 0 || len(unknowns) == 0 || maxSolutions <= 0 {
		return nil
	}
	cleaned := make([]*PolyMV, 0, len(equations))
	for _, eq := range equations {
		eq = reducePolyMVModuloAlgebraicConstants(eq, field)
		if eq == nil || eq.IsZero() {
			continue
		}
		cleaned = append(cleaned, eq)
	}
	if len(cleaned) == 0 {
		return []map[string]*PolyMV{{}}
	}

	constVars := algebraicConstantVars(field)
	sort.Strings(constVars)
	orderVars := append(append([]string{}, unknowns...), constVars...)
	gbInput := append([]*PolyMV{}, cleaned...)
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() {
			continue
		}
		gbInput = append(gbInput, ac.MinimalPoly)
	}

	gb, err := reducedGroebnerBasisMetered(gbInput, MonomialOrder{Kind: MonomialOrderLex, Vars: orderVars}, meter)
	if meter.err() != nil {
		// Out of work: decline. The raw equations below are a fallback for a failed basis, not
		// for an abandoned one.
		return nil
	}
	if err != nil || len(gb) == 0 {
		gb = cleaned
	}
	return solveAlgebraicGroebnerRecursive(gb, unknowns, field, map[string]*PolyMV{}, maxSolutions)
}

func solveAlgebraicGroebnerRecursive(equations []*PolyMV, unknowns []string, field *DifferentialField, assignment map[string]*PolyMV, maxSolutions int) []map[string]*PolyMV {
	if maxSolutions <= 0 {
		return nil
	}
	eqs, inconsistent := substituteAlgebraicGroebnerEquations(equations, assignment, field, unknowns)
	if inconsistent {
		return nil
	}
	unassigned := remainingUnknownsPoly(unknowns, assignment)
	if len(eqs) == 0 {
		return []map[string]*PolyMV{completeAlgebraicAssignmentWithZeros(assignment, unassigned)}
	}
	if len(unassigned) == 0 {
		if algebraicEquationsVanishUnderAssignment(equations, assignment, field, unknowns) {
			return []map[string]*PolyMV{clonePolyAssignment(assignment)}
		}
		return nil
	}
	if linearAssignment, ok := algebraicLinearSubsystemAssignment(eqs, unassigned, field); ok && len(linearAssignment) > 0 {
		next := clonePolyAssignment(assignment)
		for k, v := range linearAssignment {
			next[k] = v
		}
		return solveAlgebraicGroebnerRecursive(equations, unknowns, field, next, maxSolutions)
	}
	if v, roots, ok := algebraicUnivariateBranch(eqs, unassigned, field); ok {
		var out []map[string]*PolyMV
		for _, root := range roots {
			next := clonePolyAssignment(assignment)
			next[v] = root
			out = append(out, solveAlgebraicGroebnerRecursive(equations, unknowns, field, next, maxSolutions-len(out))...)
			if len(out) >= maxSolutions {
				return out[:maxSolutions]
			}
		}
		return out
	}
	zeroAssignment := completeAlgebraicAssignmentWithZeros(assignment, unassigned)
	if algebraicEquationsVanishUnderAssignment(equations, zeroAssignment, field, unknowns) {
		return []map[string]*PolyMV{zeroAssignment}
	}
	return nil
}

func substituteAlgebraicGroebnerEquations(equations []*PolyMV, assignment map[string]*PolyMV, field *DifferentialField, unknowns []string) ([]*PolyMV, bool) {
	out := make([]*PolyMV, 0, len(equations))
	unknownSet := stringSet(unknowns)
	for _, eq := range equations {
		sub := substitutePolyAssignmentPolyMV(eq, assignment, field)
		sub = reducePolyMVModuloAlgebraicConstants(sub, field)
		if sub == nil || sub.IsZero() {
			continue
		}
		if !polyMVHasAnyVarInSet(sub, unknownSet) {
			if isZeroPolyMVModuloAlgebraicConstants(sub, field) {
				continue
			}
			return nil, true
		}
		out = append(out, sub)
	}
	return out, false
}

func algebraicLinearSubsystemAssignment(equations []*PolyMV, unassigned []string, field *DifferentialField) (map[string]*PolyMV, bool) {
	if len(equations) == 0 || len(unassigned) == 0 || field == nil {
		return nil, false
	}
	index := make(map[string]int, len(unassigned))
	for i, v := range unassigned {
		index[v] = i
	}
	constSet := algebraicConstantVarSet(field)
	rows := make([][]*RationalFunc, 0, len(equations))
	for _, eq := range equations {
		row := make([]*RationalFunc, len(unassigned)+1)
		for i := range row {
			row[i] = rationalZero
		}
		linear := true
		nonzero := false
		for key, coeff := range polyMVToDense(eq) {
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			exp := decodeMonomial(key)
			unknownDeg := 0
			unknownName := ""
			coeffExp := map[string]int{}
			for v, e := range exp {
				if e == 0 {
					continue
				}
				if _, ok := index[v]; ok {
					unknownDeg += e
					if e != 1 || unknownDeg > 1 {
						linear = false
						break
					}
					unknownName = v
					continue
				}
				if !constSet[v] {
					linear = false
					break
				}
				coeffExp[v] = e
			}
			if !linear || unknownDeg > 1 {
				linear = false
				break
			}
			coeffPoly := polyMVFromExponentMap(coeffExp).Mul(NewPolyConst(coeff))
			coeffPoly = reducePolyMVModuloAlgebraicConstants(coeffPoly, field)
			if coeffPoly == nil || coeffPoly.IsZero() {
				continue
			}
			nonzero = true
			rf := NewRationalFunc(coeffPoly, polyOne).Simplify()
			if unknownDeg == 0 {
				row[len(unassigned)] = row[len(unassigned)].Add(rf).Simplify()
			} else {
				row[index[unknownName]] = row[index[unknownName]].Add(rf).Simplify()
			}
		}
		if linear && nonzero {
			rows = append(rows, row)
		}
	}
	if len(rows) == 0 {
		return nil, false
	}
	aug := NewRFMatrix(len(rows), len(unassigned)+1)
	for r := range rows {
		for c := 0; c < len(unassigned); c++ {
			aug.Set(r, c, rows[r][c])
		}
		aug.Set(r, len(unassigned), rows[r][len(unassigned)].Neg())
	}
	solution, err := SolveLinearSystemAugmentedWithField(aug, field)
	if err != nil || len(solution) != len(unassigned) {
		return nil, false
	}
	out := make(map[string]*PolyMV, len(unassigned))
	for i, rf := range solution {
		p, ok := rationalFuncConstantFieldValueToPolyMV(rf, field)
		if !ok {
			return nil, false
		}
		out[unassigned[i]] = p
	}
	return out, true
}

func algebraicUnivariateBranch(equations []*PolyMV, unassigned []string, field *DifferentialField) (string, []*PolyMV, bool) {
	if field == nil || !field.HasAlgebraicConstants() {
		return "", nil, false
	}
	unassignedSet := stringSet(unassigned)
	for _, eq := range equations {
		vars := polyMVVarsInSet(eq, unassignedSet)
		if len(vars) != 1 {
			continue
		}
		v := vars[0]
		seen := map[string]bool{}
		var roots []*PolyMV
		for _, root := range rationalRootsOfUnivariatePolyMV(eq, v) {
			p := NewPolyConst(root)
			key := p.String()
			if !seen[key] {
				seen[key] = true
				roots = append(roots, p)
			}
		}
		for _, candidate := range algebraicConstantRootCandidates(field) {
			if candidate == nil {
				continue
			}
			test := substitutePolyAssignmentPolyMV(eq, map[string]*PolyMV{v: candidate}, field)
			if !isZeroPolyMVModuloAlgebraicConstants(test, field) {
				continue
			}
			key := candidate.String()
			if seen[key] {
				continue
			}
			seen[key] = true
			roots = append(roots, candidate)
		}
		if len(roots) > 0 {
			return v, roots, true
		}
		return "", nil, false
	}
	return "", nil, false
}

func verifyMonicDarbouxAssignmentOverField(
	basis, derivatives, qBasis []*PolyMV,
	pUnknowns, qUnknowns []string,
	leadIdx int,
	candidate *PolyMV,
	assignment map[string]*PolyMV,
	field *DifferentialField,
) bool {
	if field == nil || candidate == nil || candidate.IsZero() || leadIdx < 0 || leadIdx >= len(derivatives) {
		return false
	}
	Dp := derivatives[leadIdx]
	for i, dMonomial := range derivatives {
		if i == leadIdx || dMonomial == nil || i >= len(pUnknowns) || pUnknowns[i] == "" {
			continue
		}
		coeff := assignment[pUnknowns[i]]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		Dp = Dp.Add(coeff.Mul(dMonomial))
	}
	q := polyZero
	for i, monomial := range qBasis {
		if monomial == nil || i >= len(qUnknowns) || qUnknowns[i] == "" {
			continue
		}
		coeff := assignment[qUnknowns[i]]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		q = q.Add(coeff.Mul(monomial))
	}
	residual := Dp.Sub(q.Mul(candidate))
	return isZeroPolyMVModuloAlgebraicConstants(residual, field)
}

func reducePolyMVModuloAlgebraicConstants(p *PolyMV, field *DifferentialField) *PolyMV {
	if p == nil || p.IsZero() || field == nil || !field.HasAlgebraicConstants() {
		return p
	}
	rf := NewRationalFunc(p, polyOne).Simplify()
	reduced, err := ReduceRationalFuncModuloField(rf, field)
	if err != nil || reduced == nil {
		return p
	}
	reduced = reduced.Simplify()
	if reduced.Den != nil && reduced.Den.IsOne() {
		return reduced.Num
	}
	if asPoly, ok := rationalFuncConstantFieldValueToPolyMV(reduced, field); ok {
		return asPoly
	}
	return p
}

func isZeroPolyMVModuloAlgebraicConstants(p *PolyMV, field *DifferentialField) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if field == nil || !field.HasAlgebraicConstants() {
		return p.IsZero()
	}
	rf := NewRationalFunc(p, polyOne).Simplify()
	return IsZeroInField(rf, field)
}

func rationalFuncConstantFieldValueToPolyMV(rf *RationalFunc, field *DifferentialField) (*PolyMV, bool) {
	if rf == nil || rf.IsZero() {
		return polyZero, true
	}
	if field == nil || !field.HasAlgebraicConstants() {
		rf = rf.Simplify()
		if rf.Den != nil && rf.Den.IsOne() {
			return rf.Num, true
		}
		return nil, false
	}
	reduced, err := ReduceRationalFuncModuloField(rf.Simplify(), field)
	if err == nil && reduced != nil {
		rf = reduced.Simplify()
	}
	if rf.Den != nil && rf.Den.IsOne() {
		return rf.Num, true
	}
	if len(field.ConstField.AlgebraicConstants) != 1 {
		return nil, false
	}
	ac := field.ConstField.AlgebraicConstants[0]
	if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() {
		return nil, false
	}
	inv, ok := inversePolynomialModuloAlgebraicConstant(rf.Den, ac)
	if !ok {
		return nil, false
	}
	value := rf.Num.Mul(inv)
	value = reducePolyMVModuloAlgebraicConstants(value, field)
	if value == nil {
		return nil, false
	}
	return value, true
}

func inversePolynomialModuloAlgebraicConstant(p *PolyMV, ac *AlgebraicNumber) (*PolyMV, bool) {
	if p == nil || p.IsZero() || ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() {
		return nil, false
	}
	g, s, _ := polyMVExtendedGCD(p, ac.MinimalPoly)
	if g == nil || g.IsZero() || s == nil {
		return nil, false
	}
	if !g.IsOne() {
		if !g.IsConstant() || g.Const == nil || g.Const.Sign() == 0 {
			return nil, false
		}
		s = s.Mul(NewPolyConst(new(big.Rat).Inv(g.Const)))
	}
	_, rem := polyMVDivRem(s, ac.MinimalPoly)
	if rem == nil {
		rem = s
	}
	return rem, true
}

func substitutePolyAssignmentPolyMV(p *PolyMV, assignment map[string]*PolyMV, field *DifferentialField) *PolyMV {
	if p == nil || p.IsZero() || len(assignment) == 0 {
		return reducePolyMVModuloAlgebraicConstants(p, field)
	}
	out := densePoly(nil)
	for key, coeff := range polyMVToDense(p) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		term := NewPolyConst(coeff)
		for v, e := range exp {
			value, assigned := assignment[v]
			if assigned {
				if value == nil {
					term = polyZero
					break
				}
				term = term.Mul(polyMVPow(value, e))
				continue
			}
			term = term.Mul(polyMVPow(NewPolyVar(v), e))
		}
		if term == nil || term.IsZero() {
			continue
		}
		out = densePolyAdd(out, polyMVToDense(term))
	}
	return reducePolyMVModuloAlgebraicConstants(densePolyToPolyMV(out), field)
}

func algebraicConstantRootCandidates(field *DifferentialField) []*PolyMV {
	if field == nil || field.ConstField == nil {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() {
			return
		}
		key := p.String()
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, p)
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.Rep == nil {
			continue
		}
		add(ac.Rep)
		add(ac.Rep.Neg())
	}
	return out
}

func polyMVHasAnyVarInSet(p *PolyMV, vars map[string]bool) bool {
	if p == nil || p.IsZero() || len(vars) == 0 {
		return false
	}
	for key := range polyMVToDense(p) {
		exp := decodeMonomial(key)
		for v, e := range exp {
			if e != 0 && vars[v] {
				return true
			}
		}
	}
	return false
}

func remainingUnknownsPoly(unknowns []string, assignment map[string]*PolyMV) []string {
	var out []string
	for _, u := range unknowns {
		if _, ok := assignment[u]; !ok {
			out = append(out, u)
		}
	}
	return out
}

func completeAlgebraicAssignmentWithZeros(assignment map[string]*PolyMV, unassigned []string) map[string]*PolyMV {
	out := clonePolyAssignment(assignment)
	for _, u := range unassigned {
		if _, ok := out[u]; !ok {
			out[u] = polyZero
		}
	}
	return out
}

func clonePolyAssignment(in map[string]*PolyMV) map[string]*PolyMV {
	out := make(map[string]*PolyMV, len(in))
	for k, v := range in {
		if v == nil {
			out[k] = nil
		} else {
			out[k] = v
		}
	}
	return out
}

func algebraicEquationsVanishUnderAssignment(equations []*PolyMV, assignment map[string]*PolyMV, field *DifferentialField, unknowns []string) bool {
	for _, eq := range equations {
		sub := substitutePolyAssignmentPolyMV(eq, assignment, field)
		if sub == nil || sub.IsZero() {
			continue
		}
		if !isZeroPolyMVModuloAlgebraicConstants(sub, field) {
			return false
		}
	}
	return true
}

func solveRationalGroebnerRecursive(equations []*PolyMV, unknowns []string, assignment map[string]*big.Rat, maxSolutions int) []map[string]*big.Rat {
	if maxSolutions <= 0 {
		return nil
	}
	eqs, inconsistent := substituteGroebnerEquations(equations, assignment)
	if inconsistent {
		return nil
	}
	unassigned := remainingUnknowns(unknowns, assignment)
	if len(eqs) == 0 {
		return []map[string]*big.Rat{completeAssignmentWithZeros(assignment, unassigned)}
	}
	if len(unassigned) == 0 {
		return nil
	}
	if v, roots, ok := rationalUnivariateBranch(eqs, unassigned); ok {
		var out []map[string]*big.Rat
		for _, root := range roots {
			next := cloneRatAssignment(assignment)
			next[v] = root
			out = append(out, solveRationalGroebnerRecursive(equations, unknowns, next, maxSolutions-len(out))...)
			if len(out) >= maxSolutions {
				return out[:maxSolutions]
			}
		}
		return out
	}
	if linearAssignment, ok := rationalLinearSubsystemAssignment(eqs, unassigned); ok && len(linearAssignment) > 0 {
		next := cloneRatAssignment(assignment)
		for k, v := range linearAssignment {
			next[k] = v
		}
		return solveRationalGroebnerRecursive(equations, unknowns, next, maxSolutions)
	}
	if v, value, forced, ok := rationalLinearBranch(eqs, unassigned); ok {
		next := cloneRatAssignment(assignment)
		for _, name := range forced {
			if _, exists := next[name]; !exists {
				next[name] = new(big.Rat)
			}
		}
		next[v] = value
		return solveRationalGroebnerRecursive(equations, unknowns, next, maxSolutions)
	}
	zeroAssignment := completeAssignmentWithZeros(assignment, unassigned)
	if equationsVanishUnderAssignment(equations, zeroAssignment) {
		return []map[string]*big.Rat{zeroAssignment}
	}
	return nil
}

func substituteGroebnerEquations(equations []*PolyMV, assignment map[string]*big.Rat) ([]*PolyMV, bool) {
	out := make([]*PolyMV, 0, len(equations))
	for _, eq := range equations {
		sub := substituteRatAssignmentPolyMV(eq, assignment)
		if sub == nil || sub.IsZero() {
			continue
		}
		if polyMVIsNonzeroConstant(sub) {
			return nil, true
		}
		out = append(out, sub)
	}
	return out, false
}

func rationalLinearSubsystemAssignment(equations []*PolyMV, unassigned []string) (map[string]*big.Rat, bool) {
	if len(equations) == 0 || len(unassigned) == 0 {
		return nil, false
	}
	index := make(map[string]int, len(unassigned))
	for i, v := range unassigned {
		index[v] = i
	}
	var rows [][]*big.Rat
	for _, eq := range equations {
		row := make([]*big.Rat, len(unassigned)+1)
		for i := range row {
			row[i] = new(big.Rat)
		}
		linear := true
		nonzero := false
		for key, coeff := range polyMVToDense(eq) {
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			exp := decodeMonomial(key)
			deg := 0
			varName := ""
			for v, e := range exp {
				pos, ok := index[v]
				if !ok {
					linear = false
					break
				}
				deg += e
				if e != 0 {
					varName = unassigned[pos]
				}
			}
			if !linear || deg > 1 {
				linear = false
				break
			}
			nonzero = true
			if deg == 0 {
				row[len(unassigned)].Add(row[len(unassigned)], coeff)
			} else {
				row[index[varName]].Add(row[index[varName]], coeff)
			}
		}
		if linear && nonzero {
			rows = append(rows, row)
		}
	}
	if len(rows) == 0 {
		return nil, false
	}
	rref, pivots, inconsistent := rationalRREFAugmented(rows, len(unassigned))
	if inconsistent || len(pivots) == 0 {
		return nil, false
	}
	out := make(map[string]*big.Rat, len(unassigned))
	for _, v := range unassigned {
		out[v] = new(big.Rat)
	}
	for row, pivotCol := range pivots {
		if pivotCol < 0 || pivotCol >= len(unassigned) || row >= len(rref) {
			continue
		}
		out[unassigned[pivotCol]] = new(big.Rat).Neg(rref[row][len(unassigned)])
	}
	return out, true
}

func rationalRREFAugmented(rows [][]*big.Rat, vars int) ([][]*big.Rat, []int, bool) {
	if len(rows) == 0 || vars <= 0 {
		return nil, nil, false
	}
	M := make([][]*big.Rat, len(rows))
	for i := range rows {
		if len(rows[i]) != vars+1 {
			return nil, nil, true
		}
		M[i] = make([]*big.Rat, vars+1)
		for j := range rows[i] {
			if rows[i][j] == nil {
				M[i][j] = new(big.Rat)
			} else {
				M[i][j] = new(big.Rat).Set(rows[i][j])
			}
		}
	}
	var pivots []int
	pivotRow := 0
	for col := 0; col < vars && pivotRow < len(M); col++ {
		pivot := -1
		for r := pivotRow; r < len(M); r++ {
			if M[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		if pivot != pivotRow {
			M[pivot], M[pivotRow] = M[pivotRow], M[pivot]
		}
		pv := new(big.Rat).Set(M[pivotRow][col])
		for c := col; c <= vars; c++ {
			M[pivotRow][c].Quo(M[pivotRow][c], pv)
		}
		for r := 0; r < len(M); r++ {
			if r == pivotRow || M[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(M[r][col])
			for c := col; c <= vars; c++ {
				M[r][c].Sub(M[r][c], new(big.Rat).Mul(factor, M[pivotRow][c]))
			}
		}
		pivots = append(pivots, col)
		pivotRow++
	}
	for _, row := range M {
		allZero := true
		for c := 0; c < vars; c++ {
			if row[c].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && row[vars].Sign() != 0 {
			return nil, nil, true
		}
	}
	return M, pivots, false
}

func rationalUnivariateBranch(equations []*PolyMV, unassigned []string) (string, []*big.Rat, bool) {
	unassignedSet := stringSet(unassigned)
	for _, eq := range equations {
		vars := polyMVVarsInSet(eq, unassignedSet)
		if len(vars) != 1 {
			continue
		}
		roots := rationalRootsOfUnivariatePolyMV(eq, vars[0])
		if len(roots) == 0 {
			return "", nil, false
		}
		return vars[0], roots, true
	}
	return "", nil, false
}

func rationalLinearBranch(equations []*PolyMV, unassigned []string) (string, *big.Rat, []string, bool) {
	unassignedSet := stringSet(unassigned)
	for _, eq := range equations {
		constant := new(big.Rat)
		coeffs := map[string]*big.Rat{}
		linear := true
		for key, coeff := range polyMVToDense(eq) {
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			exp := decodeMonomial(key)
			deg := 0
			varName := ""
			for v, e := range exp {
				if !unassignedSet[v] {
					linear = false
					break
				}
				deg += e
				if e != 0 {
					varName = v
				}
			}
			if !linear || deg > 1 {
				linear = false
				break
			}
			if deg == 0 {
				constant.Add(constant, coeff)
			} else {
				if coeffs[varName] == nil {
					coeffs[varName] = new(big.Rat)
				}
				coeffs[varName].Add(coeffs[varName], coeff)
			}
		}
		if !linear || len(coeffs) == 0 {
			continue
		}
		for _, v := range unassigned {
			coeff := coeffs[v]
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			value := new(big.Rat).Neg(constant)
			value.Quo(value, coeff)
			var forced []string
			for name := range coeffs {
				if name != v {
					forced = append(forced, name)
				}
			}
			return v, value, forced, true
		}
	}
	return "", nil, nil, false
}

func rationalRootsOfUnivariatePolyMV(p *PolyMV, variable string) []*big.Rat {
	up, err := polyMVToPolyOverFieldByVar(p, variable)
	if err != nil || up == nil || up.IsZero() || up.Degree() <= 0 || !polyOverFieldCoeffsArePureRationals(up) {
		return nil
	}
	factors, err := FactorUnivariateQ(up)
	if err != nil {
		return nil
	}
	seen := map[string]bool{}
	var roots []*big.Rat
	for _, factor := range factors {
		if factor == nil || factor.Degree() != 1 {
			continue
		}
		c1, ok := ratValueIfConstant(getCoeffAtDegree(factor, 1))
		if !ok || c1 == nil || c1.Sign() == 0 {
			continue
		}
		c0, ok := ratValueIfConstant(getCoeffAtDegree(factor, 0))
		if !ok || c0 == nil {
			continue
		}
		root := new(big.Rat).Neg(c0)
		root.Quo(root, c1)
		key := root.RatString()
		if seen[key] {
			continue
		}
		seen[key] = true
		roots = append(roots, root)
	}
	return roots
}

func substituteRatAssignmentPolyMV(p *PolyMV, assignment map[string]*big.Rat) *PolyMV {
	if p == nil || p.IsZero() || len(assignment) == 0 {
		return p
	}
	out := densePoly(nil)
	for key, coeff := range polyMVToDense(p) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		newExp := map[string]int{}
		newCoeff := new(big.Rat).Set(coeff)
		termZero := false
		for v, e := range exp {
			value, assigned := assignment[v]
			if !assigned {
				newExp[v] = e
				continue
			}
			if value == nil {
				termZero = true
				break
			}
			pow := darbouxRatPowNonNegative(value, e)
			if pow.Sign() == 0 {
				termZero = true
				break
			}
			newCoeff.Mul(newCoeff, pow)
		}
		if termZero || newCoeff.Sign() == 0 {
			continue
		}
		out = densePolyAddCoefficient(out, encodeMonomial(newExp), newCoeff)
	}
	return densePolyToPolyMV(out)
}

// darbouxRatPowNonNegative returns value^exponent, and 1 for exponent <= 0. The numerator and the
// denominator are raised separately by repeated squaring (big.Int.Exp) and the quotient is normalized
// once. Multiplying by value exponent times instead ran big.Rat.Mul's gcd of the growing numbers at
// every step, quadratic in the exponent: evaluating x^30000 at a rational point took 15-31 s and
// 0.7-1.3 GiB in the point proofs of algebraic_tower_point_proof.go (review of PR #417,
// Ferratica-90ddx).
func darbouxRatPowNonNegative(value *big.Rat, exponent int) *big.Rat {
	if exponent <= 0 {
		return big.NewRat(1, 1)
	}
	e := big.NewInt(int64(exponent))
	num := new(big.Int).Exp(value.Num(), e, nil)
	den := new(big.Int).Exp(value.Denom(), e, nil)
	return new(big.Rat).SetFrac(num, den)
}

func equationsVanishUnderAssignment(equations []*PolyMV, assignment map[string]*big.Rat) bool {
	for _, eq := range equations {
		if sub := substituteRatAssignmentPolyMV(eq, assignment); sub != nil && !sub.IsZero() {
			return false
		}
	}
	return true
}

func remainingUnknowns(unknowns []string, assignment map[string]*big.Rat) []string {
	var out []string
	for _, u := range unknowns {
		if _, ok := assignment[u]; !ok {
			out = append(out, u)
		}
	}
	return out
}

func completeAssignmentWithZeros(assignment map[string]*big.Rat, unassigned []string) map[string]*big.Rat {
	out := cloneRatAssignment(assignment)
	for _, u := range unassigned {
		if _, ok := out[u]; !ok {
			out[u] = new(big.Rat)
		}
	}
	return out
}

func cloneRatAssignment(in map[string]*big.Rat) map[string]*big.Rat {
	out := make(map[string]*big.Rat, len(in))
	for k, v := range in {
		if v == nil {
			out[k] = nil
		} else {
			out[k] = new(big.Rat).Set(v)
		}
	}
	return out
}

func polyMVIsNonzeroConstant(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return false
	}
	dense := polyMVToDense(p)
	if len(dense) != 1 {
		return false
	}
	coeff := dense[""]
	return coeff != nil && coeff.Sign() != 0
}

func polyMVVarsInSet(p *PolyMV, allowed map[string]bool) []string {
	seen := map[string]bool{}
	var out []string
	for key := range polyMVToDense(p) {
		exp := decodeMonomial(key)
		for v, e := range exp {
			if e == 0 || !allowed[v] || seen[v] {
				continue
			}
			seen[v] = true
			out = append(out, v)
		}
	}
	return out
}

func stringSet(values []string) map[string]bool {
	out := make(map[string]bool, len(values))
	for _, v := range values {
		out[v] = true
	}
	return out
}

// degreeTwoExtacticDarbouxSpecialsMV reads the specials of degree at most 2 in a pair of generators off
// the factors of the pair's extactic determinant. Its work is charged to meter; once that has tripped
// the specials found so far are returned (darbouxSearchBudget).
func degreeTwoExtacticDarbouxSpecialsMV(field *DifferentialField, clearDen *PolyMV, ordered []string, meter *fieldWorkMeter) []*PolyMV {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() || len(ordered) < 2 {
		return nil
	}
	derivation := newClearedDerivation(field, clearDen, meter)
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() || polyMVTotalDegree(p) > 2 {
			return
		}
		p = p.PrimitivePart()
		if p.Sign() < 0 {
			p = p.Neg()
		}
		k := p.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, p)
	}

	for i := 0; i < len(ordered); i++ {
		for j := i + 1; j < len(ordered); j++ {
			pair := []string{ordered[i], ordered[j]}
			basis := monomialBasisTotalDegree(pair, 2)
			if len(basis) == 0 || len(basis) > 6 {
				continue
			}
			// The rows are iterated derivatives; clearedDerivation computes them by polynomial
			// arithmetic on the generator images instead of one multivariate gcd per term
			// (Ferratica-jcaur).
			matrix := make([][]*PolyMV, len(basis))
			row := append([]*PolyMV(nil), basis...)
			for r := range matrix {
				matrix[r] = make([]*PolyMV, len(basis))
				copy(matrix[r], row)
				next := make([]*PolyMV, len(row))
				ok := true
				for c, entry := range row {
					derived, derivedOK := derivation.apply(entry)
					if !derivedOK || derived == nil {
						ok = false
						break
					}
					next[c] = derived
				}
				if !ok {
					matrix = nil
					break
				}
				row = next
			}
			if meter.err() != nil {
				return out
			}
			if matrix == nil {
				continue
			}
			extactic := polyMVMatrixDeterminant(matrix, meter)
			if meter.err() != nil {
				return out
			}
			if extactic == nil || extactic.IsZero() {
				continue
			}
			for _, factor := range factorPolyMVOverQForDarboux(extactic) {
				add(factor)
			}
		}
	}
	return out
}

func polyMVLeadingExponentMap(p *PolyMV) map[string]int {
	dense := polyMVToDense(p)
	for key := range dense {
		return decodeMonomial(key)
	}
	return map[string]int{}
}

func zeroRatRows(rows, cols int) [][]*big.Rat {
	M := make([][]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		M[i] = make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			M[i][j] = new(big.Rat)
		}
	}
	return M
}

func rationalNullspaceBasis(A [][]*big.Rat) [][]*big.Rat {
	if len(A) == 0 {
		return nil
	}
	rows := len(A)
	cols := len(A[0])
	if cols == 0 {
		return nil
	}
	M := zeroRatRows(rows, cols)
	for i := range A {
		if len(A[i]) != cols {
			return nil
		}
		for j := range A[i] {
			if A[i][j] != nil {
				M[i][j] = new(big.Rat).Set(A[i][j])
			}
		}
	}
	pivotForRow := make([]int, 0, cols)
	pivotCols := make(map[int]int)
	pivotRow := 0
	for col := 0; col < cols && pivotRow < rows; col++ {
		pivot := -1
		for r := pivotRow; r < rows; r++ {
			if M[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		if pivot != pivotRow {
			M[pivot], M[pivotRow] = M[pivotRow], M[pivot]
		}
		pv := new(big.Rat).Set(M[pivotRow][col])
		for c := col; c < cols; c++ {
			M[pivotRow][c].Quo(M[pivotRow][c], pv)
		}
		for r := 0; r < rows; r++ {
			if r == pivotRow || M[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(M[r][col])
			for c := col; c < cols; c++ {
				M[r][c].Sub(M[r][c], new(big.Rat).Mul(factor, M[pivotRow][c]))
			}
		}
		pivotCols[col] = pivotRow
		pivotForRow = append(pivotForRow, col)
		pivotRow++
	}

	var basis [][]*big.Rat
	for free := 0; free < cols; free++ {
		if _, isPivot := pivotCols[free]; isPivot {
			continue
		}
		vec := make([]*big.Rat, cols)
		for i := range vec {
			vec[i] = new(big.Rat)
		}
		vec[free].SetInt64(1)
		for _, pivotCol := range pivotForRow {
			row := pivotCols[pivotCol]
			vec[pivotCol].Neg(M[row][free])
		}
		basis = append(basis, vec)
	}
	return basis
}

func polyFromRationalCoeffVector(basis []*PolyMV, coeffs []*big.Rat) *PolyMV {
	out := polyZero
	for i, coeff := range coeffs {
		if i >= len(basis) || coeff == nil || coeff.Sign() == 0 {
			continue
		}
		out = out.Add(basis[i].Mul(NewPolyConst(coeff)))
	}
	return out.PrimitivePart()
}

func characteristicPolyRatMatrix(A [][]*big.Rat) *PolyOverField {
	n := len(A)
	if n == 0 {
		return NewPolyOverFieldConst(rationalOne)
	}
	lambda := NewPolyOverFieldVar("lambda")
	M := make([][]*PolyOverField, n)
	for i := range M {
		if len(A[i]) != n {
			return nil
		}
		M[i] = make([]*PolyOverField, n)
		for j := range M[i] {
			coeff := rationalZero
			if A[i][j] != nil {
				coeff = NewRationalConst(new(big.Rat).Set(A[i][j]))
			}
			M[i][j] = NewPolyOverFieldConst(coeff)
			if i == j {
				M[i][j] = M[i][j].Sub(lambda)
			}
		}
	}
	return detPolyOverFieldMatrix(M)
}

func detPolyOverFieldMatrix(M [][]*PolyOverField) *PolyOverField {
	n := len(M)
	if n == 0 {
		return NewPolyOverFieldConst(rationalOne)
	}
	if n == 1 {
		return M[0][0]
	}
	out := NewPolyOverFieldZero()
	for col := 0; col < n; col++ {
		if M[0][col] == nil || M[0][col].IsZero() {
			continue
		}
		minor := make([][]*PolyOverField, n-1)
		for r := 1; r < n; r++ {
			minor[r-1] = make([]*PolyOverField, 0, n-1)
			for c := 0; c < n; c++ {
				if c == col {
					continue
				}
				minor[r-1] = append(minor[r-1], M[r][c])
			}
		}
		term := M[0][col].Mul(detPolyOverFieldMatrix(minor))
		if col%2 == 1 {
			term = term.Neg()
		}
		out = out.Add(term)
	}
	return out
}

func subtractScalarIdentityRatMatrix(A [][]*big.Rat, lambda *big.Rat) [][]*big.Rat {
	out := zeroRatRows(len(A), len(A))
	for i := range A {
		for j := range A[i] {
			out[i][j] = new(big.Rat).Set(A[i][j])
			if i == j {
				out[i][j].Sub(out[i][j], lambda)
			}
		}
	}
	return out
}

func monomialBasisTotalDegree(vars []string, maxDegree int) []*PolyMV {
	if len(vars) == 0 || maxDegree < 0 {
		return nil
	}
	var out []*PolyMV
	var rec func(int, int, map[string]int)
	rec = func(idx, remaining int, exp map[string]int) {
		if idx == len(vars) {
			out = append(out, polyMVFromExponentMap(exp))
			return
		}
		for e := 0; e <= remaining; e++ {
			if e == 0 {
				delete(exp, vars[idx])
			} else {
				exp[vars[idx]] = e
			}
			rec(idx+1, remaining-e, exp)
		}
		delete(exp, vars[idx])
	}
	rec(0, maxDegree, map[string]int{})
	return out
}

// polyMVMatrixDeterminant returns the determinant of a square matrix, or nil once meter has tripped:
// every product is charged to it before it is formed.
func polyMVMatrixDeterminant(matrix [][]*PolyMV, meter *fieldWorkMeter) *PolyMV {
	n := len(matrix)
	if n == 0 {
		return polyOne
	}
	for i := range matrix {
		if len(matrix[i]) != n {
			return polyZero
		}
	}
	if n == 1 {
		if matrix[0][0] == nil {
			return polyZero
		}
		return matrix[0][0]
	}
	if n <= polyMVMatrixDeterminantMaxMemoSize {
		return polyMVMatrixDeterminantMemoized(matrix, meter)
	}
	out := polyZero
	for col := 0; col < n; col++ {
		entry := matrix[0][col]
		if entry == nil || entry.IsZero() {
			continue
		}
		minor := make([][]*PolyMV, n-1)
		for r := 1; r < n; r++ {
			minor[r-1] = make([]*PolyMV, 0, n-1)
			for c := 0; c < n; c++ {
				if c == col {
					continue
				}
				minor[r-1] = append(minor[r-1], matrix[r][c])
			}
		}
		sub := polyMVMatrixDeterminant(minor, meter)
		if sub == nil || meter.chargePolyMVProduct(entry, sub) != nil {
			return nil
		}
		term := entry.Mul(sub)
		if col%2 == 1 {
			term = term.Neg()
		}
		out = out.Add(term)
	}
	return out
}

func factorPolyMVOverQForDarboux(p *PolyMV) []*PolyMV {
	if p == nil || p.IsZero() {
		return nil
	}
	vars := collectPolyVariables(p)
	switch len(vars) {
	case 0:
		return nil
	case 1:
		up, err := polyMVToPolyOverFieldByVar(p, vars[0])
		if err != nil || up == nil {
			return nil
		}
		factors, err := FactorUnivariateQ(up)
		if err != nil {
			return nil
		}
		out := make([]*PolyMV, 0, len(factors))
		for _, factor := range factors {
			if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
				continue
			}
			out = append(out, factor.ToPolyMV().PrimitivePart())
		}
		return out
	case 2:
		// The extactic/Groebner candidate layers are bounded precomputations for
		// low-degree Darboux specials. Dense bivariate factorization of large
		// extactic determinants can dominate Phase 4 even when no low-degree
		// special exists (e.g. Airy/Riccati source fields). Under-detect here
		// rather than hanging; final Phase 4 candidates are still accepted only
		// after exact field verification.
		if countPolyMVTerms(p) > 80 || polyMVTotalDegree(p) > 8 {
			return nil
		}
		factors, err := FactorBivariateQ(p)
		if err != nil {
			return nil
		}
		out := make([]*PolyMV, 0, len(factors))
		for _, factor := range factors {
			if factor == nil || factor.IsZero() || factor.IsConstant() {
				continue
			}
			out = append(out, factor.PrimitivePart())
		}
		return out
	default:
		return nil
	}
}

func symmetricSquareClearedMatrix(M [2][2]*big.Rat) [3][3]*big.Rat {
	a := M[0][0]
	b := M[0][1]
	c := M[1][0]
	d := M[1][1]
	var B [3][3]*big.Rat
	for i := range B {
		for j := range B[i] {
			B[i][j] = new(big.Rat)
		}
	}
	// Basis: u^2, uv, v^2. Columns are derivatives of basis elements.
	B[0][0] = new(big.Rat).Mul(big.NewRat(2, 1), a)
	B[1][0] = new(big.Rat).Mul(big.NewRat(2, 1), b)

	B[0][1] = new(big.Rat).Set(c)
	B[1][1] = new(big.Rat).Add(a, d)
	B[2][1] = new(big.Rat).Set(b)

	B[1][2] = new(big.Rat).Mul(big.NewRat(2, 1), c)
	B[2][2] = new(big.Rat).Mul(big.NewRat(2, 1), d)
	return B
}

func rationalEigenvalues3(B [3][3]*big.Rat) []*big.Rat {
	char := characteristicPoly3(B)
	if char == nil || char.IsZero() {
		return nil
	}
	factors, err := FactorUnivariateQ(char)
	if err != nil {
		return nil
	}
	seen := map[string]bool{}
	var out []*big.Rat
	for _, f := range factors {
		if f == nil || f.Degree() != 1 {
			continue
		}
		c1, ok := ratValueIfConstant(getCoeffAtDegree(f, 1))
		if !ok || c1 == nil || c1.Sign() == 0 {
			continue
		}
		c0, ok := ratValueIfConstant(getCoeffAtDegree(f, 0))
		if !ok || c0 == nil {
			continue
		}
		root := new(big.Rat).Neg(c0)
		root.Quo(root, c1)
		k := root.RatString()
		if seen[k] {
			continue
		}
		seen[k] = true
		out = append(out, root)
	}
	return out
}

func characteristicPoly3(B [3][3]*big.Rat) *PolyOverField {
	lambda := NewPolyOverFieldVar("lambda")
	var M [3][3]*PolyOverField
	for i := range M {
		for j := range M[i] {
			M[i][j] = NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Set(B[i][j])))
			if i == j {
				M[i][j] = M[i][j].Sub(lambda)
			}
		}
	}
	return det3PolyOverField(M)
}

func det3PolyOverField(M [3][3]*PolyOverField) *PolyOverField {
	pos1 := M[0][0].Mul(M[1][1]).Mul(M[2][2])
	pos2 := M[0][1].Mul(M[1][2]).Mul(M[2][0])
	pos3 := M[0][2].Mul(M[1][0]).Mul(M[2][1])
	neg1 := M[0][2].Mul(M[1][1]).Mul(M[2][0])
	neg2 := M[0][1].Mul(M[1][0]).Mul(M[2][2])
	neg3 := M[0][0].Mul(M[1][2]).Mul(M[2][1])
	return pos1.Add(pos2).Add(pos3).Sub(neg1).Sub(neg2).Sub(neg3)
}

func rationalRightEigenvector3(B [3][3]*big.Rat, lambda *big.Rat) ([]*big.Rat, bool) {
	if lambda == nil {
		return nil, false
	}
	rows := make([][]*big.Rat, 3)
	for i := range rows {
		rows[i] = make([]*big.Rat, 3)
		for j := range rows[i] {
			rows[i][j] = new(big.Rat).Set(B[i][j])
			if i == j {
				rows[i][j].Sub(rows[i][j], lambda)
			}
		}
	}
	for i := 0; i < 3; i++ {
		for j := i + 1; j < 3; j++ {
			vec := crossRat3(rows[i], rows[j])
			if ratVector3IsZero(vec) {
				continue
			}
			if ratMatrix3MulVectorIsZero(rows, vec) {
				return vec, true
			}
		}
	}
	for i := 0; i < 3; i++ {
		if !ratRow3IsZero(rows[i]) {
			vec := ratOrthogonalVector3(rows[i])
			if !ratVector3IsZero(vec) && ratMatrix3MulVectorIsZero(rows, vec) {
				return vec, true
			}
			continue
		}
		for _, vec := range [][]*big.Rat{
			{big.NewRat(1, 1), big.NewRat(0, 1), big.NewRat(0, 1)},
			{big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(0, 1)},
			{big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(1, 1)},
		} {
			if ratMatrix3MulVectorIsZero(rows, vec) {
				return vec, true
			}
		}
	}
	return nil, false
}

func ratOrthogonalVector3(row []*big.Rat) []*big.Rat {
	if len(row) != 3 || ratRow3IsZero(row) {
		return []*big.Rat{new(big.Rat), new(big.Rat), new(big.Rat)}
	}
	if row[0].Sign() != 0 || row[1].Sign() != 0 {
		return []*big.Rat{
			new(big.Rat).Set(row[1]),
			new(big.Rat).Neg(row[0]),
			new(big.Rat),
		}
	}
	return []*big.Rat{
		new(big.Rat).Set(row[2]),
		new(big.Rat),
		new(big.Rat).Neg(row[0]),
	}
}

func crossRat3(a, b []*big.Rat) []*big.Rat {
	return []*big.Rat{
		new(big.Rat).Sub(new(big.Rat).Mul(a[1], b[2]), new(big.Rat).Mul(a[2], b[1])),
		new(big.Rat).Sub(new(big.Rat).Mul(a[2], b[0]), new(big.Rat).Mul(a[0], b[2])),
		new(big.Rat).Sub(new(big.Rat).Mul(a[0], b[1]), new(big.Rat).Mul(a[1], b[0])),
	}
}

func ratVector3IsZero(v []*big.Rat) bool {
	if len(v) != 3 {
		return true
	}
	return v[0].Sign() == 0 && v[1].Sign() == 0 && v[2].Sign() == 0
}

func ratRow3IsZero(row []*big.Rat) bool {
	return ratVector3IsZero(row)
}

func ratMatrix3MulVectorIsZero(rows [][]*big.Rat, vec []*big.Rat) bool {
	if len(rows) != 3 || len(vec) != 3 {
		return false
	}
	for i := 0; i < 3; i++ {
		sum := new(big.Rat)
		for j := 0; j < 3; j++ {
			sum.Add(sum, new(big.Rat).Mul(rows[i][j], vec[j]))
		}
		if sum.Sign() != 0 {
			return false
		}
	}
	return true
}

func quadraticForm2(vars []string, coeffs []*big.Rat) *PolyMV {
	if len(vars) != 2 || len(coeffs) != 3 {
		return polyZero
	}
	u := NewPolyVar(vars[0])
	v := NewPolyVar(vars[1])
	out := polyZero
	if coeffs[0] != nil && coeffs[0].Sign() != 0 {
		out = out.Add(polyMVPow(u, 2).Mul(NewPolyConst(coeffs[0])))
	}
	if coeffs[1] != nil && coeffs[1].Sign() != 0 {
		out = out.Add(u.Mul(v).Mul(NewPolyConst(coeffs[1])))
	}
	if coeffs[2] != nil && coeffs[2].Sign() != 0 {
		out = out.Add(polyMVPow(v, 2).Mul(NewPolyConst(coeffs[2])))
	}
	return out
}

func clearedLinearPairMatrix(field *DifferentialField, clearDen *PolyMV, pair []string) ([2][2]*big.Rat, bool) {
	var M [2][2]*big.Rat
	for i := range M {
		for j := range M[i] {
			M[i][j] = new(big.Rat)
		}
	}
	for row, v := range pair {
		Dv := field.DerivOp.VarDeriv[v]
		if Dv == nil || Dv.IsZero() {
			return M, false
		}
		DvBar := Dv.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
		if DvBar == nil || DvBar.IsZero() || DvBar.Den == nil || !DvBar.Den.IsOne() {
			return M, false
		}
		coeffs, constant, ok := linearCoeffsForVars(DvBar.Num, pair)
		if !ok || constant.Sign() != 0 {
			return M, false
		}
		for col := 0; col < 2; col++ {
			M[row][col] = coeffs[col]
		}
	}
	return M, true
}

func linearCoeffsForVars(p *PolyMV, vars []string) ([]*big.Rat, *big.Rat, bool) {
	coeffs := make([]*big.Rat, len(vars))
	for i := range coeffs {
		coeffs[i] = new(big.Rat)
	}
	constant := new(big.Rat)
	allowed := make(map[string]int, len(vars))
	for i, v := range vars {
		allowed[v] = i
	}
	dp := polyMVToDense(p)
	for key, coeff := range dp {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		if len(exp) == 0 {
			constant.Add(constant, coeff)
			continue
		}
		if len(exp) != 1 {
			return nil, nil, false
		}
		for v, e := range exp {
			idx, ok := allowed[v]
			if !ok || e != 1 {
				return nil, nil, false
			}
			coeffs[idx].Add(coeffs[idx], coeff)
		}
	}
	return coeffs, constant, true
}

func addLinearDarbouxEigenforms(field *DifferentialField, vars []string, M [2][2]*big.Rat, add func(*PolyMV)) {
	a := M[0][0]
	b := M[0][1]
	c := M[1][0]
	d := M[1][1]
	trace := new(big.Rat).Add(a, d)
	det := new(big.Rat).Sub(new(big.Rat).Mul(a, d), new(big.Rat).Mul(b, c))
	disc := new(big.Rat).Mul(trace, trace)
	disc.Sub(disc, new(big.Rat).Mul(big.NewRat(4, 1), det))
	if sqrtDisc, ok := rationalSquareRoot(disc); ok {
		add(rationalLeftEigenform2(vars, M, new(big.Rat).Add(trace, sqrtDisc)))
		if sqrtDisc.Sign() != 0 {
			add(rationalLeftEigenform2(vars, M, new(big.Rat).Sub(trace, sqrtDisc)))
		}
		return
	}

	alpha := ensureSqrtAlgebraicConstant(field, disc)
	if alpha == "" {
		return
	}
	add(algebraicLeftEigenform2(vars, M, trace, alpha, 1))
	add(algebraicLeftEigenform2(vars, M, trace, alpha, -1))
}

func rationalLeftEigenform2(vars []string, M [2][2]*big.Rat, twoLambda *big.Rat) *PolyMV {
	a := M[0][0]
	b := M[0][1]
	c := M[1][0]
	d := M[1][1]
	if c.Sign() != 0 {
		return linearForm2(vars[0], new(big.Rat).Mul(big.NewRat(2, 1), c), vars[1], new(big.Rat).Sub(twoLambda, new(big.Rat).Mul(big.NewRat(2, 1), a)))
	}
	if b.Sign() != 0 {
		return linearForm2(vars[0], new(big.Rat).Sub(twoLambda, new(big.Rat).Mul(big.NewRat(2, 1), d)), vars[1], new(big.Rat).Mul(big.NewRat(2, 1), b))
	}
	// Diagonal case: the coordinate variables are eigenforms.
	return NewPolyVar(vars[0])
}

func algebraicLeftEigenform2(vars []string, M [2][2]*big.Rat, trace *big.Rat, alpha string, sign int) *PolyMV {
	a := M[0][0]
	b := M[0][1]
	c := M[1][0]
	d := M[1][1]
	alphaPoly := NewPolyVar(alpha)
	if sign < 0 {
		alphaPoly = alphaPoly.Neg()
	}
	if c.Sign() != 0 {
		coeff0 := NewPolyConst(new(big.Rat).Mul(big.NewRat(2, 1), c))
		coeff1 := NewPolyConst(new(big.Rat).Sub(trace, new(big.Rat).Mul(big.NewRat(2, 1), a))).Add(alphaPoly)
		return NewPolyVar(vars[0]).Mul(coeff0).Add(NewPolyVar(vars[1]).Mul(coeff1))
	}
	if b.Sign() != 0 {
		coeff0 := NewPolyConst(new(big.Rat).Sub(trace, new(big.Rat).Mul(big.NewRat(2, 1), d))).Add(alphaPoly)
		coeff1 := NewPolyConst(new(big.Rat).Mul(big.NewRat(2, 1), b))
		return NewPolyVar(vars[0]).Mul(coeff0).Add(NewPolyVar(vars[1]).Mul(coeff1))
	}
	return NewPolyVar(vars[0])
}

func linearForm2(v0 string, c0 *big.Rat, v1 string, c1 *big.Rat) *PolyMV {
	p := polyZero
	if c0 != nil && c0.Sign() != 0 {
		p = p.Add(NewPolyVar(v0).Mul(NewPolyConst(c0)))
	}
	if c1 != nil && c1.Sign() != 0 {
		p = p.Add(NewPolyVar(v1).Mul(NewPolyConst(c1)))
	}
	return p
}
