package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// Beyond the forcing bound at zero or infinity, a leading term y t^m
// satisfies L(D+m Dt/t)y=0 (Bronstein 1990, Prop.3.4 and pp.166–168).
// Descend through the rational tower. Every lower exponential can add
// a further unknown order, as in Symbolic Integration I (7.40).
// The tuple of shifts w represents D + sum n_i w_i. The original
// exponent is offset + sum n_i target_i.
func (cv *mrCurve) towerExpBound(a mxPoly, zero bool, bound int) (int, bool) {
	shifts, ok := mrShiftOrders(cv.baseField, a, mxPoly{cv.etaPrime}, hzInt(1), new(big.Rat))
	if !ok {
		return 0, false
	}
	for _, m := range shifts {
		if !m.IsInt() {
			continue
		}
		if !m.Num().IsInt64() || m.Num().Int64() < -mrMaxExceptionalOrder || m.Num().Int64() > mrMaxExceptionalOrder {
			return 0, false
		}
		e := int(m.Num().Int64())
		if zero {
			e = -e
		}
		bound = max(bound, e)
	}
	return bound, true
}

func mrShiftOrders(k *polynomial.DifferentialField, a, w mxPoly, target hzPoly, offset *big.Rat) ([]*big.Rat, bool) {
	if hzIsZero(target) {
		return []*big.Rat{offset}, true
	}
	if mxDeg(a) == 0 {
		return nil, true
	}
	t := k.GetTopVariable()
	ext := k.GetTopExtension()
	exp := ext != nil && ext.Type == polynomial.ExtensionExp
	op, ok := mrClearTheta(a, t)
	if !ok {
		return nil, false
	}
	fr := make([]mxFrac, len(w))
	for i, v := range w {
		n, d, err := mxFromRF(v, t)
		if err != nil {
			return nil, false
		}
		fr[i] = mxFrac{n, d}
	}
	common := mxRationals.elemFromFracs(fr)
	H := common.den
	// At infinity Dlog(y) is regular, and vanishes when t=x.
	pole := -mxDeg(H) - 1
	for _, num := range common.A {
		pole = max(pole, mxDeg(num)-mxDeg(H))
	}
	var forms, ind []mxPoly
	var mod mxPoly
	if pole > 0 || ext == nil && pole == 0 {
		high := 0
		for j, c := range op {
			if !mxIsZero(c) {
				high = max(high, mxDeg(c)+j*pole)
			}
		}
		for j, c := range op {
			ind = append(ind, mxConst(mxAt(c, high-j*pole)))
		}
		for _, num := range common.A {
			forms = append(forms, mxConst(mxAt(num, pole+mxDeg(H))))
		}
	} else {
		// At a normal pole of order >1, or any pole at a special
		// place, W dominates Dy/y. Modulo P, H^j (D+W)^j y/y has
		// leading term (H W)^j. Divide out the common content before
		// reducing so the indicial polynomial survives on every sheet.
		rep := mxGCD(H, mxDerivative(H))
		mod, _ = mxExactDiv(rep, mxGCD(rep, mxDerivative(rep)))
		if exp && mxAt(H, 0).IsZero() {
			mod = mxLCM(mod, mxMonomial(polynomial.NewRationalOne(), 1))
		}
		if mxDeg(mod) == 0 {
			if ext == nil {
				return nil, false
			}
			// The shift is regular at infinity. Take the leading
			// coefficient of the operator and of the unknown.
			_, top, _ := (mrOperator{a: op}).edge(false)
			var next mxPoly
			for _, num := range common.A {
				next = append(next, mxAt(num, mxDeg(H)))
			}
			if exp {
				next = append(next, k.DerivOp.VarDeriv[t].Div(mxVarRF(t)).Simplify())
				target = append(target, new(big.Rat))
			}
			return mrShiftOrders(k.GetSubField(), top, next, target, offset)
		}
		var content mxPoly
		for j, c := range op {
			p := mxMul(c, mxPow(H, len(op)-1-j))
			content = mxGCD(content, p)
			ind = append(ind, p)
		}
		for j, c := range ind {
			q, ok := mxExactDiv(c, content)
			if !ok {
				return nil, false
			}
			ind[j] = mxMod(q, mod)
		}
		for _, num := range common.A {
			forms = append(forms, mxMod(num, mod))
		}
	}
	// Express HW on a Q-basis of its possible values. Project onto
	// one coordinate, then absorb it into L. Each branch removes one
	// parameter. Each regular descent removes one monomial.
	pivot, relation, roots, ok := mrShiftProjection(forms, ind, mod, k)
	if !ok {
		return nil, false
	}
	var next mxPoly
	var weights hzPoly
	for i, v := range w {
		if i == pivot {
			continue
		}
		next = append(next, v.Sub(w[pivot].Mul(polynomial.NewRationalConst(relation[i]))).Simplify())
		weights = append(weights, new(big.Rat).Sub(target[i], new(big.Rat).Mul(target[pivot], relation[i])))
	}
	var out []*big.Rat
	for _, r := range roots {
		shift := w[pivot].Mul(polynomial.NewRationalConst(r))
		op := mrShiftOperator(k.DerivOp, a, shift)
		c := new(big.Rat).Add(offset, new(big.Rat).Mul(target[pivot], r))
		values, ok := mrShiftOrders(k, op, next, weights, c)
		if !ok {
			return nil, false
		}
		out = append(out, values...)
	}
	return out, true
}

// No root of the indicial polynomial can be discarded by this
// projection. The squarefree quotient embeds in the product of its
// geometric sheets. Each sheet allows finitely many HW values, so
// the independent coordinates have a zero-dimensional system. Lex
// elimination is needed only for several independent directions.
func mrShiftProjection(forms, ind []mxPoly, mod mxPoly, k *polynomial.DifferentialField) (int, hzPoly, []*big.Rat, bool) {
	var basis []mxPoly
	pivot := -1
	relation := make(hzPoly, len(forms))
	for i, f := range forms {
		relation[i] = new(big.Rat)
		if mxIsZero(f) {
			continue
		}
		trial := append(basis, f)
		dep := rationalNullspaceBasis(mixedCoefficientRows(trial), len(trial))
		if len(dep) == 0 {
			if pivot < 0 {
				pivot = i
				relation[i].SetInt64(1)
			}
			basis = trial
		} else {
			v := dep[0]
			relation[i].Quo(new(big.Rat).Neg(v[0]), v[len(v)-1])
		}
	}
	if pivot < 0 {
		return 0, nil, nil, false
	}
	vars := make([]string, len(basis))
	var value mxPoly
	for i, v := range basis {
		name := fmt.Sprintf("__mr_order_%d", i)
		for k.Contains(name) {
			name += "_"
		}
		vars[len(vars)-1-i] = name
		value = mxAdd(value, mxScale(v, mxVarRF(name)))
	}
	var result mxPoly
	for j := len(ind) - 1; j >= 0; j-- {
		result = mxAdd(mxMul(result, value), ind[j])
		if mxDeg(mod) > 0 {
			result = mxMod(result, mod)
		}
	}
	// Equate the coefficients of every lower generator after
	// clearing denominators, leaving polynomials over Q in vars.
	var eqs []*polynomial.PolyMV
	for _, c := range result {
		if !mxRFZero(c) {
			eqs = append(eqs, c.Num)
		}
	}
	for field := k; field != nil; field = field.GetSubField() {
		var next []*polynomial.PolyMV
		for _, p := range eqs {
			coeffs, err := mxFromPolyMV(p, field.GetTopVariable())
			if err != nil {
				return 0, nil, nil, false
			}
			for _, c := range coeffs {
				if !mxRFZero(c) {
					next = append(next, c.Num)
				}
			}
		}
		eqs = next
	}
	if len(vars) > 1 {
		var err error
		eqs, err = polynomial.ReducedGroebnerBasis(eqs, polynomial.MonomialOrder{Kind: polynomial.MonomialOrderLex, Vars: vars})
		if err != nil {
			return 0, nil, nil, false
		}
	}
	var g hzPoly
	for _, eq := range eqs {
		f, err := mxFromPolyMV(eq, vars[len(vars)-1])
		if err != nil {
			return 0, nil, nil, false
		}
		q := make(hzPoly, len(f))
		rational := true
		for i, c := range f {
			if q[i], rational = mxRFRat(c); !rational {
				break
			}
		}
		if rational {
			g = hzGCD(g, q)
		}
	}
	roots, ok := mrTowerRoots(g)
	return pivot, relation, roots, ok
}
