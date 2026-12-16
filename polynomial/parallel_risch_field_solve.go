package polynomial

import "sort"

func densePolyCoeffMapOverVars(p densePoly, polyVars map[string]bool, field *DifferentialField) (map[string]*RationalFunc, bool) {
	out := make(map[string]*RationalFunc)
	for key, coeff := range p {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		rowExp := make(map[string]int)
		coeffExp := make(map[string]int)
		for v, e := range exp {
			if e == 0 {
				continue
			}
			if polyVars[v] {
				rowExp[v] = e
			} else {
				coeffExp[v] = e
			}
		}
		coeffPoly := NewPolyConst(coeff)
		for v, e := range coeffExp {
			coeffPoly = coeffPoly.Mul(polyMVPow(NewPolyVar(v), e))
		}
		rf := NewRationalFunc(coeffPoly, polyOne).Simplify()
		if field != nil {
			if reduced, err := ReduceRationalFuncModuloField(rf, field); err == nil && reduced != nil {
				rf = reduced.Simplify()
			}
		}
		rowKey := encodeMonomial(rowExp)
		if existing, ok := out[rowKey]; ok {
			rf = existing.Add(rf).Simplify()
			if field != nil {
				if reduced, err := ReduceRationalFuncModuloField(rf, field); err == nil && reduced != nil {
					rf = reduced.Simplify()
				}
			}
		}
		if rf == nil || rf.IsZero() {
			delete(out, rowKey)
			continue
		}
		out[rowKey] = rf
	}
	return out, true
}

// solveDenseLinearSystemOverField solves phase 4's ansatz system over the constant field of a
// tower with algebraic constants, the elimination charged to meter
// (solveLinearSystemAugmentedWithFieldReduced). ok = false is "no solution found here": an
// inconsistent system, a failed reduction or a meter overrun alike, and phase 4 declines on each.
func solveDenseLinearSystemOverField(pf densePoly, scaledBasis, scaledW []densePoly, ordered []string, field *DifferentialField, meter *fieldWorkMeter) ([]*RationalFunc, bool) {
	polyVars := make(map[string]bool, len(ordered))
	for _, v := range ordered {
		if v != "" {
			polyVars[v] = true
		}
	}

	target, ok := densePolyCoeffMapOverVars(pf, polyVars, field)
	if !ok {
		return nil, false
	}
	n := len(scaledBasis) + len(scaledW)
	colMaps := make([]map[string]*RationalFunc, n)
	allKeys := make(map[string]bool)
	for k := range target {
		allKeys[k] = true
	}
	for i, p := range scaledBasis {
		m, ok := densePolyCoeffMapOverVars(p, polyVars, field)
		if !ok {
			return nil, false
		}
		colMaps[i] = m
		for k := range m {
			allKeys[k] = true
		}
	}
	for i, p := range scaledW {
		m, ok := densePolyCoeffMapOverVars(p, polyVars, field)
		if !ok {
			return nil, false
		}
		colMaps[len(scaledBasis)+i] = m
		for k := range m {
			allKeys[k] = true
		}
	}

	keys := make([]string, 0, len(allKeys))
	for k := range allKeys {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	if len(keys) == 0 || n == 0 {
		return nil, false
	}

	aug := NewRFMatrix(len(keys), n+1)
	rowOf := make(map[string]int, len(keys))
	for i, k := range keys {
		rowOf[k] = i
		if rhs := target[k]; rhs != nil && !rhs.IsZero() {
			aug.Set(i, n, rhs)
		}
	}
	for j, m := range colMaps {
		for k, coeff := range m {
			row, ok := rowOf[k]
			if !ok || coeff == nil || coeff.IsZero() {
				continue
			}
			aug.Set(row, j, coeff)
		}
	}

	sol, err := solveLinearSystemAugmentedWithFieldReduced(aug, field, meter)
	if err != nil || len(sol) != n {
		return nil, false
	}
	return sol, true
}

func buildRationalAnsatzFromFieldSolution(solution []*RationalFunc, basis []string, vDen *PolyMV, field *DifferentialField) *RationalFunc {
	v := rationalZero
	if vDen == nil || vDen.IsZero() {
		vDen = polyOne
	}
	for i, key := range basis {
		if i >= len(solution) {
			break
		}
		c := solution[i]
		if c == nil || c.IsZero() {
			continue
		}
		mono := polyMVFromMonomialKey(key)
		term := c.Mul(NewRationalFunc(mono, vDen)).Simplify()
		v = v.Add(term).Simplify()
	}
	if field != nil {
		if reduced, err := ReduceRationalFuncModuloField(v, field); err == nil && reduced != nil {
			v = reduced.Simplify()
		}
	}
	return v
}
