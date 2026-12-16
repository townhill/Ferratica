package polynomial

import (
	"math/big"
)

// tryIntegrateTrigPolyMultiplier detects integrands of the form P(x)*sin(c*x) or P(x)*cos(c*x)
// represented in Weierstrass form, and returns an elementary integral when P is a polynomial.
func tryIntegrateTrigPolyMultiplier(fNum, fDen *PolyOverField, field *DifferentialField, topVar string) (*IntegrationResult, bool, error) {
	if field == nil || fNum == nil || fDen == nil {
		return nil, false, nil
	}

	ext := field.GetExtension(topVar)
	if ext == nil || ext.Type != ExtensionTan {
		return nil, false, nil
	}

	alpha, ok := tangentConstantAlpha(ext)
	if !ok {
		return nil, false, nil
	}
	alphaRat, ok := rationalFuncAsRat(alpha)
	if !ok || alphaRat == nil || alphaRat.Sign() == 0 {
		return nil, false, nil
	}
	c := new(big.Rat).Mul(alphaRat, big.NewRat(2, 1))
	if c.Sign() == 0 {
		return nil, false, nil
	}

	pCoeffs, isSin, ok := matchTrigPolyWeierstrass(fNum, fDen, topVar, field.BaseVar)
	if !ok {
		return nil, false, nil
	}

	var aCoeffs, bCoeffs []*big.Rat
	if isSin {
		aCoeffs, bCoeffs, ok = solveTrigPolySinCoeffs(pCoeffs, c)
	} else {
		aCoeffs, bCoeffs, ok = solveTrigPolyCosCoeffs(pCoeffs, c)
	}
	if !ok {
		return nil, false, nil
	}

	aRF, err := ratSliceToRationalFunc(aCoeffs, field.BaseVar)
	if err != nil {
		return nil, false, err
	}
	bRF, err := ratSliceToRationalFunc(bCoeffs, field.BaseVar)
	if err != nil {
		return nil, false, err
	}

	num, den := buildTrigPolyIntegral(aRF, bRF, topVar)
	return &IntegrationResult{
		RationalPartNum: num,
		RationalPartDen: den,
		IsElementary:    true,
	}, true, nil
}

// matchTrigPolyWeierstrass detects P(x)*sin(c*x) or P(x)*cos(c*x) in Weierstrass form.
// It returns P's coefficients and whether the integrand is a sine.
func matchTrigPolyWeierstrass(fNum, fDen *PolyOverField, topVar, baseVar string) ([]*big.Rat, bool, bool) {
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)
	if fNum == nil || fDen == nil {
		return nil, false, false
	}

	tSquaredPlusOne := createTSquaredPlusOne(topVar)
	qDen, rDen, err := PolyDivide(fDen, tSquaredPlusOne)
	if err != nil || rDen == nil || !rDen.IsZero() {
		return nil, false, false
	}
	if qDen == nil || qDen.Head != nil || qDen.Const == nil || qDen.Const.IsZero() {
		return nil, false, false
	}

	numScaled := fNum.Mul(NewPolyOverFieldConst(qDen.Const.Inv()))

	// sin case: 2*P*t/(1+t^2)
	if numScaled.Degree() == 1 && numScaled.Head != nil && numScaled.Head.Exp == 1 &&
		numScaled.Head.Next == nil && (numScaled.Const == nil || numScaled.Const.IsZero()) {
		coeff := numScaled.Head.Coeff
		if coeff == nil || coeff.IsZero() {
			return []*big.Rat{big.NewRat(0, 1)}, true, true
		}
		pRF := coeff.Mul(NewRationalConst(big.NewRat(1, 2)))
		if rationalFuncDependsOnVar(pRF, topVar) {
			return nil, false, false
		}
		pCoeffs, ok := ratFuncToPolyCoeffs(pRF, baseVar)
		return pCoeffs, true, ok
	}

	// cos case: P*(1-t^2)/(1+t^2)
	if !polyOverFieldHasOnlyExps(numScaled, map[int]bool{0: true, 2: true}) {
		return nil, false, false
	}
	if coeff := coeffForExp(numScaled, 1); coeff != nil && !coeff.IsZero() {
		return nil, false, false
	}

	coeffConst := coeffForExp(numScaled, 0)
	coeffT2 := coeffForExp(numScaled, 2)
	if coeffConst == nil {
		coeffConst = rationalZero
	}
	if coeffT2 == nil {
		coeffT2 = rationalZero
	}
	if coeffConst.Add(coeffT2).Simplify().IsZero() {
		if coeffConst.IsZero() {
			return []*big.Rat{big.NewRat(0, 1)}, false, true
		}
		if rationalFuncDependsOnVar(coeffConst, topVar) {
			return nil, false, false
		}
		pCoeffs, ok := ratFuncToPolyCoeffs(coeffConst, baseVar)
		return pCoeffs, false, ok
	}

	return nil, false, false
}

func polyOverFieldHasOnlyExps(p *PolyOverField, allowed map[int]bool) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil && !p.Const.IsZero() && !allowed[0] {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if !allowed[t.Exp] {
			return false
		}
	}
	return true
}

func ratFuncToPolyCoeffs(r *RationalFunc, baseVar string) ([]*big.Rat, bool) {
	if r == nil {
		return nil, false
	}
	if r.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, true
	}
	if !polyMVIsUnivariateConstCoeff(r.Num, baseVar) {
		return nil, false
	}
	if r.Den == nil || !r.Den.IsConstant() || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		return nil, false
	}
	coeffs, err := polyMVToRatSlice(r.Num, baseVar)
	if err != nil {
		return nil, false
	}
	denom := new(big.Rat).Set(r.Den.Const)
	for i := range coeffs {
		coeffs[i] = new(big.Rat).Quo(coeffs[i], denom)
	}
	return trimRatSlice(coeffs), true
}

func ratSliceToRationalFunc(coeffs []*big.Rat, baseVar string) (*RationalFunc, error) {
	p, err := ratSliceToPolyMV(coeffs, baseVar)
	if err != nil {
		return nil, err
	}
	return NewRationalFunc(p, polyOne), nil
}

func solveTrigPolySinCoeffs(p []*big.Rat, c *big.Rat) ([]*big.Rat, []*big.Rat, bool) {
	if c == nil || c.Sign() == 0 {
		return nil, nil, false
	}
	p = trimRatSlice(p)
	pPrime := derivRatSlice(p)
	a, ok := solvePolySecondOrder(pPrime, c)
	if !ok {
		return nil, nil, false
	}
	aPrime := derivRatSlice(a)
	cInv := new(big.Rat).Inv(c)
	b := ratSliceScale(ratSliceSub(aPrime, p), cInv)
	return a, b, true
}

func solveTrigPolyCosCoeffs(p []*big.Rat, c *big.Rat) ([]*big.Rat, []*big.Rat, bool) {
	if c == nil || c.Sign() == 0 {
		return nil, nil, false
	}
	p = trimRatSlice(p)
	pPrime := derivRatSlice(p)
	b, ok := solvePolySecondOrder(pPrime, c)
	if !ok {
		return nil, nil, false
	}
	bPrime := derivRatSlice(b)
	cInv := new(big.Rat).Inv(c)
	a := ratSliceScale(ratSliceSub(p, bPrime), cInv)
	return a, b, true
}

func solvePolySecondOrder(q []*big.Rat, c *big.Rat) ([]*big.Rat, bool) {
	if c == nil || c.Sign() == 0 {
		return nil, false
	}
	q = trimRatSlice(q)
	if len(q) == 0 {
		return []*big.Rat{big.NewRat(0, 1)}, true
	}
	c2 := new(big.Rat).Mul(c, c)
	n := len(q) - 1
	a := make([]*big.Rat, n+1)
	for k := n; k >= 0; k-- {
		term := cloneRat(q[k])
		if k+2 <= n {
			factor := new(big.Rat).Mul(cloneRat(a[k+2]), big.NewRat(int64((k+2)*(k+1)), 1))
			term.Sub(term, factor)
		}
		term.Quo(term, c2)
		a[k] = term
	}
	return trimRatSlice(a), true
}

func ratSliceSub(a, b []*big.Rat) []*big.Rat {
	n := maxInt(len(a), len(b))
	out := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Sub(ratSliceAt(a, i), ratSliceAt(b, i))
	}
	return trimRatSlice(out)
}

func ratSliceScale(a []*big.Rat, s *big.Rat) []*big.Rat {
	if s == nil {
		return nil
	}
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = new(big.Rat).Mul(cloneRat(a[i]), s)
	}
	return trimRatSlice(out)
}

func ratSliceAt(a []*big.Rat, idx int) *big.Rat {
	if idx < 0 || idx >= len(a) || a[idx] == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(a[idx])
}

func cloneRat(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(r)
}

func buildTrigPolyIntegral(a, b *RationalFunc, topVar string) (*PolyOverField, *PolyOverField) {
	t := NewPolyOverFieldVar(topVar)
	tSq := t.Mul(t)
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	aConst := NewPolyOverFieldConst(a)
	bConst := NewPolyOverFieldConst(b)

	num := aConst.Mul(t).Mul(two).Add(bConst.Mul(one.Sub(tSq)))
	den := one.Add(tSq)
	return num, den
}
