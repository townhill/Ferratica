package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

func factorCandidatesAlgebraicClosureMV(p *PolyMV, field *DifferentialField) []*PolyMV {
	if p == nil || p.IsZero() || p.IsOne() || field == nil || field.DerivOp == nil {
		return nil
	}
	if out := factorRationalSubfactorsOverAlgebraicClosureMV(p, field); len(out) > 0 {
		return out
	}
	ordered := orderedTowerVars(field)
	main, ok := polyMVUnivariateVar(p, ordered)
	if !ok || main == "" {
		if out := factorBinaryHomogeneousFormOverAlgebraicClosure(p, field); len(out) > 0 {
			return out
		}
		if out := factorBinaryPowerFormOverAlgebraicClosure(p, field); len(out) > 0 {
			return out
		}
		return factorBinaryQuadraticFormOverAlgebraicClosure(p, field)
	}
	up, err := polyMVToPolyOverFieldByVar(p, main)
	if err != nil || up == nil || !polyOverFieldCoeffsArePureRationals(up) {
		if out := factorBinaryHomogeneousFormOverAlgebraicClosure(p, field); len(out) > 0 {
			return out
		}
		if out := factorBinaryPowerFormOverAlgebraicClosure(p, field); len(out) > 0 {
			return out
		}
		if out := factorQuadraticInVarOverAlgebraicClosure(p, field, main); len(out) > 0 {
			return out
		}
		if out := factorPowerQuadraticInVarOverAlgebraicClosure(p, field, main); len(out) > 0 {
			return out
		}
		return factorBinaryQuadraticFormOverAlgebraicClosure(p, field)
	}
	return factorUnivariateOverAlgebraicClosureCandidates(up, main, field)
}

func factorRationalSubfactorsOverAlgebraicClosureMV(p *PolyMV, field *DifferentialField) []*PolyMV {
	factors := rationalFactorizationCandidatesMV(p)
	if len(factors) <= 1 {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(q *PolyMV) {
		if q == nil || q.IsZero() || q.IsOne() || q.IsConstant() {
			return
		}
		if q.Sign() < 0 {
			q = q.Neg()
		}
		k := q.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, q)
	}
	for _, factor := range factors {
		if factor == nil || factor.IsZero() || factor.IsOne() || factor.IsConstant() {
			continue
		}
		if polyMVExactAssociate(factor, p) {
			continue
		}
		splitCount := len(out)
		for _, split := range factorCandidatesAlgebraicClosureMV(factor, field) {
			add(split)
		}
		if len(out) == splitCount {
			add(factor)
		}
	}
	return out
}

func rationalFactorizationCandidatesMV(p *PolyMV) []*PolyMV {
	if p == nil || p.IsZero() || p.IsOne() || p.IsConstant() {
		return nil
	}
	vars := collectPolyVariables(p)
	sort.Strings(vars)
	for _, v := range vars {
		content := polyMVContentInVar(p, v)
		if content == nil || content.IsZero() || content.IsOne() || content.IsConstant() {
			continue
		}
		if polyMVExactAssociate(content, p) {
			continue
		}
		rest, err := PolyMVExactDiv(p, content)
		if err == nil && rest != nil && !rest.IsZero() && !rest.IsOne() {
			return []*PolyMV{content, rest}
		}
	}
	switch len(vars) {
	case 1:
		up, err := polyMVToPolyOverFieldByVar(p, vars[0])
		if err != nil || up == nil || !polyOverFieldCoeffsArePureRationals(up) {
			return nil
		}
		raw, err := FactorUnivariateQ(up)
		if err != nil || len(raw) == 0 {
			return nil
		}
		out := make([]*PolyMV, 0, len(raw))
		for _, factor := range raw {
			if factor == nil || factor.IsZero() {
				continue
			}
			mv := factor.ToPolyMV()
			if mv != nil && !mv.IsZero() && !mv.IsConstant() {
				out = append(out, mv)
			}
		}
		return out
	case 2:
		if countPolyMVTerms(p) > 300 {
			return nil
		}
		raw, err := FactorBivariateQ(p)
		if err != nil || len(raw) == 0 {
			return nil
		}
		out := make([]*PolyMV, 0, len(raw))
		for _, factor := range raw {
			if factor != nil && !factor.IsZero() && !factor.IsConstant() {
				out = append(out, factor)
			}
		}
		return out
	default:
		return nil
	}
}

func polyMVExactAssociate(a, b *PolyMV) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	return a.Sub(b).IsZero() || a.Add(b).IsZero()
}

func factorUnivariateOverAlgebraicClosureCandidates(up *PolyOverField, main string, field *DifferentialField) []*PolyMV {
	if up == nil || up.IsZero() || main == "" || field == nil {
		return nil
	}
	factors, err := FactorUnivariateQ(up)
	if err != nil || len(factors) == 0 {
		return nil
	}
	var out []*PolyMV
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
			continue
		}
		switch factor.Degree() {
		case 1:
			out = append(out, factor.ToPolyMV().PrimitivePart())
		case 2:
			out = append(out, factorIrreducibleQuadraticOverAlgebraicClosure(factor, main, field)...)
		default:
			if factor.Degree() == 3 || factor.Degree() == 4 {
				if split := factorBinomialOverAlgebraicClosure(factor, main, field); len(split) > 0 {
					out = append(out, split...)
					continue
				}
			}
			out = append(out, factorArbitraryUnivariateOverAlgebraicClosure(factor, main, field)...)
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func factorIrreducibleQuadraticOverAlgebraicClosure(up *PolyOverField, main string, field *DifferentialField) []*PolyMV {
	if up == nil || up.Degree() != 2 || main == "" || field == nil {
		return nil
	}
	factors, err := FactorUnivariateQ(up)
	if err == nil {
		nonconstant := 0
		for _, factor := range factors {
			if factor != nil && !factor.IsZero() && factor.Degree() > 0 {
				nonconstant++
			}
		}
		if nonconstant > 1 {
			return nil
		}
	}

	a, ok := ratValueIfConstant(getCoeffAtDegree(up, 2))
	if !ok || a == nil || a.Sign() == 0 {
		return nil
	}
	b, ok := ratValueIfConstant(getCoeffAtDegree(up, 1))
	if !ok || b == nil {
		return nil
	}
	c, ok := ratValueIfConstant(getCoeffAtDegree(up, 0))
	if !ok || c == nil {
		return nil
	}

	disc := new(big.Rat).Mul(b, b)
	fourAC := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c))
	disc.Sub(disc, fourAC)
	if disc.Sign() == 0 {
		return nil
	}
	if _, ok := rationalSquareRoot(disc); ok {
		return nil
	}

	alpha := ensureSqrtAlgebraicConstant(field, disc)
	if alpha == "" {
		return nil
	}

	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	base := NewPolyVar(main).Mul(NewPolyConst(twoA)).Add(NewPolyConst(b))
	return []*PolyMV{
		base.Sub(NewPolyVar(alpha)).PrimitivePart(),
		base.Add(NewPolyVar(alpha)).PrimitivePart(),
	}
}

func factorBinaryHomogeneousFormOverAlgebraicClosure(p *PolyMV, field *DifferentialField) []*PolyMV {
	if p == nil || p.IsZero() || field == nil {
		return nil
	}
	dense := polyMVToDense(p)
	vars := densePolyVars(dense)
	if len(vars) != 2 {
		return nil
	}
	totalDegree := -1
	for key, coeff := range dense {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		if len(exp) > 2 {
			return nil
		}
		deg := exp[vars[0]] + exp[vars[1]]
		if totalDegree < 0 {
			totalDegree = deg
			continue
		}
		if deg != totalDegree {
			return nil
		}
	}
	if totalDegree <= 1 {
		return nil
	}

	aux := freshAuxVar(append(vars, "z_abs")...)
	z := NewPolyVar(aux)
	dehom := polyZero
	for key, coeff := range dense {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		dehom = dehom.Add(NewPolyConst(coeff).Mul(polyMVPow(z, exp[vars[0]])))
	}
	up, err := polyMVToPolyOverFieldByVar(dehom, aux)
	if err != nil || up == nil {
		return nil
	}
	auxFactors := factorUnivariateOverAlgebraicClosureCandidates(up, aux, field)
	if len(auxFactors) < 2 {
		return nil
	}

	u := NewPolyVar(vars[0])
	v := NewPolyVar(vars[1])
	out := make([]*PolyMV, 0, len(auxFactors))
	for _, factor := range auxFactors {
		factorPOF, err := polyMVToPolyOverFieldByVar(factor.PrimitivePart(), aux)
		if err != nil || factorPOF == nil || factorPOF.Degree() <= 0 {
			return nil
		}
		deg := factorPOF.Degree()
		lifted := polyZero
		for k := 0; k <= deg; k++ {
			coeff, ok := polyOverFieldCoeffAsPolyMV(factorPOF, k)
			if !ok || coeff == nil {
				return nil
			}
			if coeff.IsZero() {
				continue
			}
			lifted = lifted.Add(coeff.Mul(polyMVPow(u, k)).Mul(polyMVPow(v, deg-k)))
		}
		if lifted.IsZero() {
			return nil
		}
		out = append(out, lifted.PrimitivePart())
	}
	product := polyOne
	for _, factor := range out {
		product = product.Mul(factor)
	}
	scale, ok := rationalScaleBetweenPolysModuloField(product, p, field)
	if !ok || scale == nil || scale.Sign() == 0 {
		return nil
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p.Mul(NewPolyConst(scale))), polyOne), field) {
		return nil
	}
	return out
}

func factorBinaryPowerFormOverAlgebraicClosure(p *PolyMV, field *DifferentialField) []*PolyMV {
	if p == nil || p.IsZero() || field == nil {
		return nil
	}
	dense := polyMVToDense(p)
	if len(dense) != 2 {
		return nil
	}

	type powerTerm struct {
		exp   map[string]int
		coeff *big.Rat
	}
	terms := make([]powerTerm, 0, 2)
	for key, coeff := range dense {
		if coeff == nil || coeff.Sign() == 0 {
			return nil
		}
		terms = append(terms, powerTerm{
			exp:   decodeMonomial(key),
			coeff: new(big.Rat).Set(coeff),
		})
	}
	n := commonExponentGCD(terms[0].exp, terms[1].exp)
	if n < 3 {
		return nil
	}
	uExp, ok := divideExponentMapExact(terms[0].exp, n)
	if !ok {
		return nil
	}
	vExp, ok := divideExponentMapExact(terms[1].exp, n)
	if !ok || expMapsEqual(uExp, vExp) {
		return nil
	}

	aux := freshAuxVar(append(collectPolyVariables(p), "z_abs")...)
	z := NewPolyVar(aux)
	compressed := NewPolyConst(terms[0].coeff).Mul(polyMVPow(z, n)).Add(NewPolyConst(terms[1].coeff))
	up, err := polyMVToPolyOverFieldByVar(compressed, aux)
	if err != nil || up == nil {
		return nil
	}
	auxFactors := factorUnivariateOverAlgebraicClosureCandidates(up, aux, field)
	if len(auxFactors) < 2 {
		return nil
	}

	u := polyMVFromExponentMap(uExp)
	v := polyMVFromExponentMap(vExp)
	out := make([]*PolyMV, 0, len(auxFactors))
	for _, factor := range auxFactors {
		factor = factor.PrimitivePart()
		if factor == nil || factor.IsZero() {
			return nil
		}
		factorPOF, err := polyMVToPolyOverFieldByVar(factor, aux)
		if err != nil || factorPOF == nil || factorPOF.Degree() != 1 {
			return nil
		}
		lc, ok := polyOverFieldCoeffAsPolyMV(factorPOF, 1)
		if !ok || lc == nil || lc.IsZero() {
			return nil
		}
		constant, ok := polyOverFieldCoeffAsPolyMV(factorPOF, 0)
		if !ok || constant == nil {
			constant = polyZero
		}
		out = append(out, lc.Mul(u).Add(constant.Mul(v)).PrimitivePart())
	}
	product := polyOne
	for _, factor := range out {
		product = product.Mul(factor)
	}
	scale, ok := rationalScaleBetweenPolysModuloField(product, p, field)
	if !ok || scale == nil || scale.Sign() == 0 {
		return nil
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p.Mul(NewPolyConst(scale))), polyOne), field) {
		return nil
	}
	return out
}

func commonExponentGCD(a, b map[string]int) int {
	g := 0
	for _, e := range a {
		if e > 0 {
			g = gcdIntAI(g, e)
		}
	}
	for _, e := range b {
		if e > 0 {
			g = gcdIntAI(g, e)
		}
	}
	return g
}

func divideExponentMapExact(exp map[string]int, divisor int) (map[string]int, bool) {
	if divisor <= 0 {
		return nil, false
	}
	out := make(map[string]int, len(exp))
	for v, e := range exp {
		if e < 0 || e%divisor != 0 {
			return nil, false
		}
		if e != 0 {
			out[v] = e / divisor
		}
	}
	return out, true
}

func rationalScaleBetweenPolysModuloField(product, target *PolyMV, field *DifferentialField) (*big.Rat, bool) {
	if product == nil || target == nil || target.IsZero() {
		return nil, false
	}
	productRF := NewRationalFunc(product, polyOne)
	if field != nil {
		if reduced, err := ReduceRationalFuncModuloField(productRF, field); err == nil && reduced != nil {
			productRF = reduced.Simplify()
		}
	}
	if productRF == nil || productRF.Den == nil || !productRF.Den.IsOne() || productRF.Num == nil {
		return nil, false
	}
	productDense := polyMVToDense(productRF.Num)
	targetDense := polyMVToDense(target)
	if len(productDense) != len(targetDense) || len(targetDense) == 0 {
		return nil, false
	}
	var scale *big.Rat
	for key, targetCoeff := range targetDense {
		if targetCoeff == nil || targetCoeff.Sign() == 0 {
			continue
		}
		productCoeff, ok := productDense[key]
		if !ok || productCoeff == nil {
			return nil, false
		}
		ratio := new(big.Rat).Quo(productCoeff, targetCoeff)
		if scale == nil {
			scale = ratio
			continue
		}
		if scale.Cmp(ratio) != 0 {
			return nil, false
		}
	}
	if scale == nil {
		return nil, false
	}
	for key, productCoeff := range productDense {
		if productCoeff == nil || productCoeff.Sign() == 0 {
			continue
		}
		if _, ok := targetDense[key]; !ok {
			return nil, false
		}
	}
	return scale, true
}

func factorPowerQuadraticInVarOverAlgebraicClosure(p *PolyMV, field *DifferentialField, main string) []*PolyMV {
	if p == nil || p.IsZero() || field == nil || main == "" {
		return nil
	}
	dense := polyMVToDense(p)
	if len(dense) == 0 {
		return nil
	}
	maxExp := 0
	for key := range dense {
		exp := decodeMonomial(key)
		if e := exp[main]; e > maxExp {
			maxExp = e
		}
	}
	if maxExp < 4 || maxExp%2 != 0 {
		return nil
	}
	step := maxExp / 2
	if step <= 1 {
		return nil
	}

	aux := freshAuxVar(append(collectPolyVariables(p), main)...)
	compressed := make(densePoly)
	for key, coeff := range dense {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		e := exp[main]
		if e%step != 0 {
			return nil
		}
		delete(exp, main)
		if e != 0 {
			exp[aux] = e / step
		}
		compressed = densePolyAddCoefficient(compressed, encodeMonomial(exp), coeff)
	}
	compressedPoly := densePolyToPolyMV(compressed)
	if compressedPoly == nil || compressedPoly.IsZero() || polyMVDegreeInVar(compressedPoly, aux) != 2 {
		return nil
	}

	auxFactors := factorQuadraticInVarOverAlgebraicClosure(compressedPoly, field, aux)
	if len(auxFactors) == 0 {
		return nil
	}
	replacement := NewRationalFunc(polyMVPow(NewPolyVar(main), step), polyOne)
	out := make([]*PolyMV, 0, len(auxFactors))
	for _, factor := range auxFactors {
		if factor == nil || factor.IsZero() {
			return nil
		}
		subbed := substituteVarInPolyMV(factor, aux, replacement)
		if subbed == nil || subbed.IsZero() || subbed.Den == nil || !subbed.Den.IsOne() {
			return nil
		}
		out = append(out, subbed.Num.PrimitivePart())
	}
	if len(out) < 2 {
		return nil
	}
	product := polyOne
	for _, factor := range out {
		product = product.Mul(factor)
	}
	if IsZeroInField(NewRationalFunc(product.Sub(p), polyOne), field) {
		return out
	}
	// The quadratic formula factors multiply to 4*a*p. The leading coefficient a
	// may be nonconstant after the compression, so verify that exact scaled identity.
	up, err := polyMVToPolyOverFieldByVar(compressedPoly, aux)
	if err != nil || up == nil {
		return nil
	}
	a, ok := polyOverFieldCoeffAsPolyMV(up, 2)
	if !ok || a == nil || a.IsZero() {
		return nil
	}
	aSub := substituteVarInPolyMV(a, aux, replacement)
	if aSub == nil || aSub.IsZero() || aSub.Den == nil || !aSub.Den.IsOne() {
		return nil
	}
	target := p.Mul(NewPolyConst(big.NewRat(4, 1))).Mul(aSub.Num)
	if !IsZeroInField(NewRationalFunc(product.Sub(target), polyOne), field) {
		return nil
	}
	return out
}

func factorQuadraticInVarOverAlgebraicClosure(p *PolyMV, field *DifferentialField, main string) []*PolyMV {
	if p == nil || p.IsZero() || field == nil || main == "" {
		return nil
	}
	up, err := polyMVToPolyOverFieldByVar(p, main)
	if err != nil || up == nil || up.Degree() != 2 {
		return nil
	}
	a, ok := polyOverFieldCoeffAsPolyMV(up, 2)
	if !ok || a == nil || a.IsZero() {
		return nil
	}
	b, ok := polyOverFieldCoeffAsPolyMV(up, 1)
	if !ok || b == nil {
		b = polyZero
	}
	c, ok := polyOverFieldCoeffAsPolyMV(up, 0)
	if !ok || c == nil {
		c = polyZero
	}

	disc := b.Mul(b).Sub(NewPolyConst(big.NewRat(4, 1)).Mul(a).Mul(c))
	if disc == nil || disc.IsZero() {
		return nil
	}
	radicand, sqrtPoly, ok := polySquareRootUpToRational(disc)
	if !ok || radicand == nil || sqrtPoly == nil || radicand.Sign() == 0 {
		return nil
	}
	if _, ok := rationalSquareRoot(radicand); ok {
		// Rational splitting is handled by the ordinary factorization paths.
		return nil
	}

	alpha := ensureSqrtAlgebraicConstant(field, radicand)
	if alpha == "" {
		return nil
	}
	twoA := NewPolyConst(big.NewRat(2, 1)).Mul(a)
	base := twoA.Mul(NewPolyVar(main)).Add(b)
	sqrtDisc := NewPolyVar(alpha).Mul(sqrtPoly)
	factorMinus := base.Sub(sqrtDisc)
	factorPlus := base.Add(sqrtDisc)

	product := factorMinus.Mul(factorPlus)
	target := p.Mul(NewPolyConst(big.NewRat(4, 1))).Mul(a)
	if !IsZeroInField(NewRationalFunc(product.Sub(target), polyOne), field) {
		return nil
	}
	return []*PolyMV{
		factorMinus.PrimitivePart(),
		factorPlus.PrimitivePart(),
	}
}

func polyOverFieldCoeffAsPolyMV(p *PolyOverField, degree int) (*PolyMV, bool) {
	rf := coeffAtPolyOverField(p, degree)
	if rf == nil || rf.IsZero() {
		return polyZero, true
	}
	rf = rf.Simplify()
	if rf.Den == nil || !rf.Den.IsOne() || rf.Num == nil {
		return nil, false
	}
	return rf.Num, true
}

func polySquareRootUpToRational(p *PolyMV) (*big.Rat, *PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	if p.IsConstant() {
		if p.Const == nil || p.Const.Sign() == 0 {
			return nil, nil, false
		}
		return new(big.Rat).Set(p.Const), polyOne, true
	}

	factors, ok := factorPolyMVOverQForSquareRoot(p)
	if !ok || len(factors) == 0 {
		return nil, nil, false
	}
	scalar := big.NewRat(1, 1)
	counts := make(map[string]int)
	reps := make(map[string]*PolyMV)
	for _, factor := range factors {
		if factor == nil || factor.IsZero() {
			return nil, nil, false
		}
		unit, normalized, ok := normalizePolyMVAssociateForSquareRoot(factor)
		if !ok || unit == nil || normalized == nil {
			return nil, nil, false
		}
		scalar.Mul(scalar, unit)
		if normalized.IsOne() {
			continue
		}
		key := normalized.String()
		counts[key]++
		reps[key] = normalized
	}
	root := polyOne
	keys := make([]string, 0, len(counts))
	for key := range counts {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	for _, key := range keys {
		count := counts[key]
		if count%2 != 0 {
			return nil, nil, false
		}
		for i := 0; i < count/2; i++ {
			root = root.Mul(reps[key])
		}
	}
	if scalar.Sign() == 0 {
		return nil, nil, false
	}
	if product := NewPolyConst(scalar).Mul(root).Mul(root); !product.Sub(p).IsZero() {
		return nil, nil, false
	}
	// The returned pair must satisfy p == scalar * root^2 exactly (Ferratica-wk3x3). That
	// was verified for root. The primitive part differs from root by a rational factor c, which
	// changes scalar * root^2 by c^2, so it is kept only when the identity still holds for it.
	if pp := root.PrimitivePart(); pp != nil && NewPolyConst(scalar).Mul(pp).Mul(pp).Sub(p).IsZero() {
		return scalar, pp, true
	}
	return scalar, root, true
}

func factorPolyMVOverQForSquareRoot(p *PolyMV) ([]*PolyMV, bool) {
	vars := collectPolyVariables(p)
	sort.Strings(vars)
	switch len(vars) {
	case 0:
		return []*PolyMV{p}, true
	case 1:
		up, err := polyMVToPolyOverFieldByVar(p, vars[0])
		if err != nil || up == nil {
			return nil, false
		}
		factors, err := FactorUnivariateQ(up)
		if err != nil {
			return nil, false
		}
		out := make([]*PolyMV, 0, len(factors))
		for _, factor := range factors {
			if factor == nil || factor.IsZero() {
				return nil, false
			}
			out = append(out, factor.ToPolyMV())
		}
		return out, true
	case 2:
		factors, err := FactorBivariateQ(p)
		if err != nil {
			return nil, false
		}
		return factors, true
	default:
		return nil, false
	}
}

func normalizePolyMVAssociateForSquareRoot(p *PolyMV) (*big.Rat, *PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	if p.IsConstant() {
		if p.Const == nil {
			return nil, nil, false
		}
		return new(big.Rat).Set(p.Const), polyOne, true
	}
	dense := polyMVToDense(p)
	if len(dense) == 0 {
		return nil, nil, false
	}
	lc := densePolyLeadCoeff(dense)
	if lc == nil || lc.Sign() == 0 {
		return nil, nil, false
	}
	normalized := densePolyToPolyMV(densePolyScaleRat(dense, new(big.Rat).Inv(lc)))
	return new(big.Rat).Set(lc), normalized, true
}

func factorBinaryQuadraticFormOverAlgebraicClosure(p *PolyMV, field *DifferentialField) []*PolyMV {
	if p == nil || p.IsZero() || field == nil {
		return nil
	}
	if len(collectPolyVariables(p)) < 2 {
		return nil
	}
	dense := polyMVToDense(p)
	if len(dense) < 2 || len(dense) > 3 {
		return nil
	}

	type quadraticTerm struct {
		key   string
		exp   map[string]int
		half  map[string]int
		coeff *big.Rat
	}
	terms := make([]quadraticTerm, 0, len(dense))
	squareTerms := make([]quadraticTerm, 0, len(dense))
	for key, coeff := range dense {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := decodeMonomial(key)
		half, ok := halfEvenExponents(exp)
		term := quadraticTerm{
			key:   key,
			exp:   exp,
			half:  half,
			coeff: new(big.Rat).Set(coeff),
		}
		terms = append(terms, term)
		if ok {
			squareTerms = append(squareTerms, term)
		}
	}
	if len(squareTerms) < 2 {
		return nil
	}

	for i := 0; i < len(squareTerms); i++ {
		for j := i + 1; j < len(squareTerms); j++ {
			uExp := squareTerms[i].half
			vExp := squareTerms[j].half
			if expMapsEqual(uExp, vExp) {
				continue
			}
			u2Key := encodeMonomial(doubleExponents(uExp))
			v2Key := encodeMonomial(doubleExponents(vExp))
			uvKey := encodeMonomial(addExponents(uExp, vExp))

			a := dense[u2Key]
			c := dense[v2Key]
			if a == nil || c == nil || a.Sign() == 0 || c.Sign() == 0 {
				continue
			}
			b := big.NewRat(0, 1)
			if cross := dense[uvKey]; cross != nil {
				b = new(big.Rat).Set(cross)
			}

			recognized := true
			for _, term := range terms {
				if term.key != u2Key && term.key != v2Key && term.key != uvKey {
					recognized = false
					break
				}
			}
			if !recognized {
				continue
			}

			disc := new(big.Rat).Mul(b, b)
			fourAC := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c))
			disc.Sub(disc, fourAC)
			if disc.Sign() == 0 {
				continue
			}
			if _, ok := rationalSquareRoot(disc); ok {
				// Rational splitting is handled by the ordinary multivariate factor path.
				continue
			}

			alpha := ensureSqrtAlgebraicConstant(field, disc)
			if alpha == "" {
				continue
			}
			twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
			u := polyMVFromExponentMap(uExp)
			v := polyMVFromExponentMap(vExp)
			sqrtDisc := NewPolyVar(alpha)
			base := u.Mul(NewPolyConst(twoA))
			factorMinus := base.Add(v.Mul(NewPolyConst(b).Sub(sqrtDisc)))
			factorPlus := base.Add(v.Mul(NewPolyConst(b).Add(sqrtDisc)))

			product := factorMinus.Mul(factorPlus)
			targetScale := new(big.Rat).Mul(big.NewRat(4, 1), a)
			target := p.Mul(NewPolyConst(targetScale))
			if !IsZeroInField(NewRationalFunc(product.Sub(target), polyOne), field) {
				continue
			}
			return []*PolyMV{
				factorMinus.PrimitivePart(),
				factorPlus.PrimitivePart(),
			}
		}
	}
	return nil
}

func halfEvenExponents(exp map[string]int) (map[string]int, bool) {
	half := make(map[string]int, len(exp))
	for v, e := range exp {
		if e < 0 || e%2 != 0 {
			return nil, false
		}
		if e != 0 {
			half[v] = e / 2
		}
	}
	return half, true
}

func doubleExponents(exp map[string]int) map[string]int {
	out := make(map[string]int, len(exp))
	for v, e := range exp {
		if e != 0 {
			out[v] = 2 * e
		}
	}
	return out
}

func addExponents(a, b map[string]int) map[string]int {
	out := make(map[string]int, len(a)+len(b))
	for v, e := range a {
		if e != 0 {
			out[v] = e
		}
	}
	for v, e := range b {
		if e == 0 {
			continue
		}
		out[v] += e
		if out[v] == 0 {
			delete(out, v)
		}
	}
	return out
}

func expMapsEqual(a, b map[string]int) bool {
	if len(a) != len(b) {
		return false
	}
	for v, e := range a {
		if b[v] != e {
			return false
		}
	}
	return true
}

func polyMVFromExponentMap(exp map[string]int) *PolyMV {
	out := polyOne
	for v, e := range exp {
		if e <= 0 {
			continue
		}
		out = out.Mul(polyMVPow(NewPolyVar(v), e))
	}
	return out
}

func factorBinomialOverAlgebraicClosure(up *PolyOverField, main string, field *DifferentialField) []*PolyMV {
	deg, radicand, ok := univariateBinomialRadicand(up)
	if !ok || (deg != 3 && deg != 4) || radicand == nil || radicand.Sign() == 0 {
		return nil
	}

	alpha := ensureRootAlgebraicConstant(field, deg, radicand)
	if alpha == "" {
		return nil
	}
	x := NewPolyVar(main)
	a := NewPolyVar(alpha)
	switch deg {
	case 3:
		zeta := ensurePrimitiveCubeRootConstant(field)
		if zeta == "" {
			return nil
		}
		z := NewPolyVar(zeta)
		z2 := polyMVPow(z, 2)
		return []*PolyMV{
			x.Sub(a).PrimitivePart(),
			x.Sub(a.Mul(z)).PrimitivePart(),
			x.Sub(a.Mul(z2)).PrimitivePart(),
		}
	case 4:
		iVar := ensureImaginaryUnitConstant(field)
		if iVar == "" {
			return nil
		}
		iv := NewPolyVar(iVar)
		ia := a.Mul(iv)
		return []*PolyMV{
			x.Sub(a).PrimitivePart(),
			x.Add(a).PrimitivePart(),
			x.Sub(ia).PrimitivePart(),
			x.Add(ia).PrimitivePart(),
		}
	default:
		return nil
	}
}

func univariateBinomialRadicand(up *PolyOverField) (int, *big.Rat, bool) {
	if up == nil || up.Degree() < 2 {
		return 0, nil, false
	}
	deg := up.Degree()
	lc, ok := ratValueIfConstant(getCoeffAtDegree(up, deg))
	if !ok || lc == nil || lc.Sign() == 0 {
		return 0, nil, false
	}
	c0, ok := ratValueIfConstant(getCoeffAtDegree(up, 0))
	if !ok || c0 == nil {
		return 0, nil, false
	}
	for i := 1; i < deg; i++ {
		ci, ok := ratValueIfConstant(getCoeffAtDegree(up, i))
		if !ok || ci == nil || ci.Sign() != 0 {
			return 0, nil, false
		}
	}
	radicand := new(big.Rat).Neg(c0)
	radicand.Quo(radicand, lc)
	return deg, radicand, true
}

func ensureSqrtAlgebraicConstant(field *DifferentialField, radicand *big.Rat) string {
	if field == nil || radicand == nil {
		return ""
	}
	name := algebraicSqrtConstVar(radicand)
	minPoly := polyMVPow(NewPolyVar(name), 2).Sub(NewPolyConst(radicand))
	return ensureAlgebraicConstant(field, name, minPoly)
}

func ensureRootAlgebraicConstant(field *DifferentialField, degree int, radicand *big.Rat) string {
	if field == nil || degree < 2 || radicand == nil {
		return ""
	}
	name := algebraicRootConstVar(degree, radicand)
	minPoly := polyMVPow(NewPolyVar(name), degree).Sub(NewPolyConst(radicand))
	return ensureAlgebraicConstant(field, name, minPoly)
}

func ensurePrimitiveCubeRootConstant(field *DifferentialField) string {
	if field == nil {
		return ""
	}
	name := "zeta3"
	z := NewPolyVar(name)
	minPoly := polyMVPow(z, 2).Add(z).Add(polyOne)
	return ensureAlgebraicConstant(field, name, minPoly)
}

func ensureImaginaryUnitConstant(field *DifferentialField) string {
	if field == nil {
		return ""
	}
	name := "i_const"
	minPoly := polyMVPow(NewPolyVar(name), 2).Add(polyOne)
	return ensureAlgebraicConstant(field, name, minPoly)
}

func ensureAlgebraicConstant(field *DifferentialField, name string, minPoly *PolyMV) string {
	if field == nil || name == "" || minPoly == nil || minPoly.IsZero() {
		return ""
	}
	if field.GetAlgebraicConstant(name) == nil {
		if err := field.AddAlgebraicConstant(minPoly, name, 0); err != nil {
			return ""
		}
	}
	return name
}

func rationalSquareRoot(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())
	sn := new(big.Int).Sqrt(num)
	sd := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sn, sn).Cmp(num) != 0 || new(big.Int).Mul(sd, sd).Cmp(den) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sn, sd), true
}

func algebraicSqrtConstVar(r *big.Rat) string {
	if r == nil {
		return "alpha_sqrt_0"
	}
	raw := r.RatString()
	raw = strings.ReplaceAll(raw, "-", "m")
	raw = strings.ReplaceAll(raw, "/", "_over_")
	raw = strings.ReplaceAll(raw, " ", "")
	return fmt.Sprintf("alpha_sqrt_%s", raw)
}

func algebraicRootConstVar(degree int, r *big.Rat) string {
	if r == nil {
		return fmt.Sprintf("alpha_root_%d_0", degree)
	}
	raw := r.RatString()
	raw = strings.ReplaceAll(raw, "-", "m")
	raw = strings.ReplaceAll(raw, "/", "_over_")
	raw = strings.ReplaceAll(raw, " ", "")
	return fmt.Sprintf("alpha_root_%d_%s", degree, raw)
}

func factorArbitraryUnivariateOverAlgebraicClosure(up *PolyOverField, main string, field *DifferentialField) []*PolyMV {
	if up == nil || main == "" || field == nil || up.Degree() <= 2 {
		return nil
	}
	q, ok := monicPolyOverFieldForSplitting(up)
	if !ok || q == nil || q.Degree() <= 2 {
		return nil
	}

	var out []*PolyMV
	for q.Degree() > 1 {
		rootName := nextSplitRootName(field)
		if rootName == "" {
			return nil
		}
		minPoly, ok := polyOverFieldToPolyMVWithMainVar(q, rootName)
		if !ok || minPoly == nil || minPoly.IsZero() {
			return nil
		}
		if ensureAlgebraicConstant(field, rootName, minPoly.PrimitivePart()) == "" {
			return nil
		}
		factor := NewPolyVar(main).Sub(NewPolyVar(rootName)).PrimitivePart()
		quotient, ok := syntheticDivideByAlgebraicRoot(q, rootName, field)
		if !ok || quotient == nil {
			return nil
		}
		out = append(out, factor)
		q, ok = monicPolyOverFieldForSplitting(quotient)
		if !ok || q == nil {
			return nil
		}
	}
	if q.Degree() == 1 {
		factor, ok := polyOverFieldToPolyMVWithMainVar(q, main)
		if !ok || factor == nil || factor.IsZero() {
			return nil
		}
		out = append(out, factor.PrimitivePart())
	}
	if len(out) < up.Degree() {
		return nil
	}
	return out
}

func monicPolyOverFieldForSplitting(p *PolyOverField) (*PolyOverField, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() < 1 {
		return nil, false
	}
	lc := p.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, false
	}
	monic, err := p.DivByCoeff(lc)
	if err != nil || monic == nil || monic.IsZero() {
		return nil, false
	}
	return normalizePolyOverFieldInput(monic), true
}

func nextSplitRootName(field *DifferentialField) string {
	if field == nil {
		return ""
	}
	base := "alpha_split"
	for i := 1; i < 10000; i++ {
		name := fmt.Sprintf("%s_%d", base, i)
		if field.GetAlgebraicConstant(name) == nil && !field.Contains(name) {
			return name
		}
	}
	return ""
}

func polyOverFieldToPolyMVWithMainVar(p *PolyOverField, main string) (*PolyMV, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || main == "" {
		return nil, false
	}
	if p.IsZero() {
		return polyZero, true
	}
	out := polyZero
	addTerm := func(coeff *RationalFunc, exp int) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		coeff = coeff.Simplify()
		cp, ok := rationalFuncAsPolyMVForToPolyMV(coeff)
		if !ok || cp == nil {
			return false
		}
		term := cp
		if exp > 0 {
			term = term.Mul(polyMVPow(NewPolyVar(main), exp))
		}
		out = out.Add(term)
		return true
	}
	if !addTerm(p.Const, 0) {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !addTerm(t.Coeff, t.Exp) {
			return nil, false
		}
	}
	return out, true
}

func syntheticDivideByAlgebraicRoot(p *PolyOverField, rootName string, field *DifferentialField) (*PolyOverField, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() < 1 || rootName == "" {
		return nil, false
	}
	main := p.Var
	deg := p.Degree()
	rootRF := NewRationalFunc(NewPolyVar(rootName), polyOne)

	coeffs := make([]*RationalFunc, deg)
	coeffs[deg-1] = getCoeffAtDegree(p, deg)
	if coeffs[deg-1] == nil || coeffs[deg-1].IsZero() {
		return nil, false
	}
	for i := deg - 1; i >= 1; i-- {
		next := getCoeffAtDegree(p, i).Add(rootRF.Mul(coeffs[i])).Simplify()
		reduced, err := ReduceRationalFuncModuloField(next, field)
		if err != nil {
			return nil, false
		}
		coeffs[i-1] = reduced.Simplify()
	}
	remainder := getCoeffAtDegree(p, 0).Add(rootRF.Mul(coeffs[0])).Simplify()
	reducedRem, err := ReduceRationalFuncModuloField(remainder, field)
	if err != nil || CertifyZeroInField(reducedRem, field).Status != ZeroInFieldZero {
		return nil, false
	}

	out := NewPolyOverFieldZero()
	for exp, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		reduced, err := ReduceRationalFuncModuloField(coeff, field)
		if err != nil {
			return nil, false
		}
		out = out.Add(NewPolyOverFieldMonomial(main, reduced.Simplify(), exp))
	}
	return normalizePolyOverFieldInput(out), true
}
