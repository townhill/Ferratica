package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

// Add adds two tower elements.
func (e *GeneralTowerElem) Add(f *GeneralTowerElem) (*GeneralTowerElem, error) {
	if e == nil {
		return f.Copy(), nil
	}
	if f == nil {
		return e.Copy(), nil
	}
	if e.Tower != f.Tower {
		return nil, fmt.Errorf("GeneralTowerElem.Add: towers must match")
	}

	result := NewGeneralTowerElemZero(e.Tower)
	for i := range e.coeffs {
		a := e.coeffs[i]
		b := f.coeffs[i]
		if a == nil {
			a = polynomial.NewRationalZero()
		}
		if b == nil {
			b = polynomial.NewRationalZero()
		}
		result.coeffs[i] = a.Add(b).Simplify()
	}
	return result, nil
}

// Sub subtracts f from e.
func (e *GeneralTowerElem) Sub(f *GeneralTowerElem) (*GeneralTowerElem, error) {
	if f == nil {
		return e.Copy(), nil
	}
	return e.Add(f.Neg())
}

// Neg returns the negation of e.
func (e *GeneralTowerElem) Neg() *GeneralTowerElem {
	if e == nil {
		return nil
	}
	result := NewGeneralTowerElemZero(e.Tower)
	for i, c := range e.coeffs {
		if c != nil {
			result.coeffs[i] = c.Neg()
		}
	}
	return result
}

// Mul multiplies two tower elements.
// This involves multiplying basis monomials and reducing modulo minimal polynomials.
func (e *GeneralTowerElem) Mul(f *GeneralTowerElem) (*GeneralTowerElem, error) {
	if e == nil || f == nil || e.IsZero() || f.IsZero() {
		return NewGeneralTowerElemZero(e.Tower), nil
	}
	if e.Tower != f.Tower {
		return nil, fmt.Errorf("GeneralTowerElem.Mul: towers must match")
	}

	degrees := e.degrees()
	dim := len(e.coeffs)

	// For each pair of basis monomials, multiply and reduce
	// Start with an unreduced result (may have exponents >= degree)
	unreduced := make(map[string]*polynomial.RationalFunc)

	for i := 0; i < dim; i++ {
		a := e.coeffs[i]
		if a == nil || a.IsZero() {
			continue
		}
		idxA := FromLinear(i, degrees)

		for j := 0; j < dim; j++ {
			b := f.coeffs[j]
			if b == nil || b.IsZero() {
				continue
			}
			idxB := FromLinear(j, degrees)

			// Multiply coefficients
			coeff := a.Mul(b)

			// Add exponents
			newIdx := make(MultiIndex, len(degrees))
			for k := range degrees {
				newIdx[k] = idxA[k] + idxB[k]
			}

			// Key for unreduced map
			key := fmt.Sprintf("%v", newIdx)
			if existing, ok := unreduced[key]; ok {
				unreduced[key] = existing.Add(coeff)
			} else {
				unreduced[key] = coeff
			}
		}
	}

	// Reduce exponents modulo the minimal polynomials
	return reduceUnreduced(e.Tower, unreduced)
}

// reduceUnreduced takes unreduced exponents and reduces them modulo minimal polynomials.
// This is the core of tower multiplication.
func reduceUnreduced(t *GeneralTower, unreduced map[string]*polynomial.RationalFunc) (*GeneralTowerElem, error) {
	if t == nil || len(unreduced) == 0 {
		return NewGeneralTowerElemZero(t), nil
	}

	degrees := make([]int, len(t.Levels))
	for i, level := range t.Levels {
		degrees[i] = level.Degree
	}

	result := NewGeneralTowerElemZero(t)

	for keyStr, coeff := range unreduced {
		if coeff == nil || coeff.IsZero() {
			continue
		}

		// Parse the multi-index from the key
		var idx MultiIndex
		_, err := fmt.Sscanf(keyStr, "%v", &idx)
		if err != nil {
			// Parse manually
			idx = parseMultiIndex(keyStr)
		}

		// Reduce each level from top to bottom (so higher levels reduce first)
		// Actually, we need to reduce level by level
		contributions, err := reduceMultiIndexRecursive(t, idx, coeff)
		if err != nil {
			return nil, err
		}

		for _, contrib := range contributions {
			linear := contrib.idx.ToLinear(degrees)
			if linear >= 0 && linear < len(result.coeffs) {
				result.coeffs[linear] = result.coeffs[linear].Add(contrib.coeff).Simplify()
			}
		}
	}

	return result, nil
}

type indexCoeff struct {
	idx   MultiIndex
	coeff *polynomial.RationalFunc
}

// reduceMultiIndexRecursive reduces a multi-index using the minimal polynomials.
func reduceMultiIndexRecursive(t *GeneralTower, idx MultiIndex, coeff *polynomial.RationalFunc) ([]indexCoeff, error) {
	if coeff == nil || coeff.IsZero() {
		return nil, nil
	}

	// Check if already reduced
	needsReduction := false
	for i, level := range t.Levels {
		if i < len(idx) && idx[i] >= level.Degree {
			needsReduction = true
			break
		}
	}

	if !needsReduction {
		return []indexCoeff{{idx: idx, coeff: coeff}}, nil
	}

	// Find the first level that needs reduction
	for levelIdx := len(t.Levels) - 1; levelIdx >= 0; levelIdx-- {
		level := t.Levels[levelIdx]
		if levelIdx >= len(idx) || idx[levelIdx] < level.Degree {
			continue
		}

		// Need to reduce at this level
		// α^exp = α^(exp mod d) * α^((exp/d)*d)
		// For radical extensions: α^d = Δ
		// For general extensions: use minimal polynomial reduction

		exp := idx[levelIdx]
		quotient := exp / level.Degree
		remainder := exp % level.Degree

		if level.Type == ExtQuadratic || level.Type == ExtCubic {
			// Radical case: α^d = Δ
			// α^exp = α^remainder * Δ^quotient
			delta := level.Delta
			if delta == nil {
				return nil, fmt.Errorf("reduceMultiIndexRecursive: nil delta for radical level %d", levelIdx)
			}

			// Compute Δ^quotient
			deltaQ := polynomial.NewRationalOne()
			for q := 0; q < quotient; q++ {
				deltaQ = deltaQ.Mul(delta)
			}

			// New multi-index with reduced exponent
			newIdx := make(MultiIndex, len(idx))
			copy(newIdx, idx)
			newIdx[levelIdx] = remainder

			// Recurse with updated coefficient
			return reduceMultiIndexRecursive(t, newIdx, coeff.Mul(deltaQ))
		} else {
			// General case: use polynomial division modulo minimal polynomial
			// For m(α) = α^d + c_{d-1}*α^{d-1} + ... + c_0 = 0
			// We have α^d = -(c_{d-1}*α^{d-1} + ... + c_0)
			minPoly := level.MinimalPoly
			if minPoly == nil {
				return nil, fmt.Errorf("reduceMultiIndexRecursive: nil minimal polynomial for general level %d", levelIdx)
			}

			// Reduce α^exp using the relation α^d = -(lower terms)
			return reduceViaMinimalPoly(t, levelIdx, idx, coeff, minPoly)
		}
	}

	// Should not reach here if needsReduction was true
	return []indexCoeff{{idx: idx, coeff: coeff}}, nil
}

// reduceViaMinimalPoly reduces α^exp where exp >= degree(minPoly) using
// the relation derived from minPoly(α) = 0.
// For monic minPoly = α^d + c_{d-1}*α^{d-1} + ... + c_0, we have:
// α^d = -(c_{d-1}*α^{d-1} + ... + c_0)
func reduceViaMinimalPoly(
	t *GeneralTower,
	levelIdx int,
	idx MultiIndex,
	coeff *polynomial.RationalFunc,
	minPoly *polynomial.PolyOverField,
) ([]indexCoeff, error) {
	if minPoly == nil {
		return nil, fmt.Errorf("reduceViaMinimalPoly: nil minimal polynomial")
	}

	level := t.Levels[levelIdx]
	d := level.Degree
	exp := idx[levelIdx]

	// If exp < d, already reduced
	if exp < d {
		return []indexCoeff{{idx: idx, coeff: coeff}}, nil
	}

	// Get the leading coefficient (should be 1 for monic)
	leadCoeff := polyOverFieldLeadCoeff(minPoly)
	if leadCoeff == nil || leadCoeff.IsZero() {
		return nil, fmt.Errorf("reduceViaMinimalPoly: invalid minimal polynomial (zero leading coeff)")
	}

	// Extract lower-degree coefficients: α^d = -(c_{d-1}*α^{d-1} + ... + c_0) / c_d
	// For monic polynomial, c_d = 1, so α^d = -(c_{d-1}*α^{d-1} + ... + c_0)
	invLead := leadCoeff.Inv()

	// Reduce one step: α^exp = α^{exp-d} * α^d = α^{exp-d} * (-(c_{d-1}*α^{d-1} + ... + c_0)/c_d)
	// This gives a linear combination of α^{exp-d+0}, α^{exp-d+1}, ..., α^{exp-d+d-1}

	var contributions []indexCoeff

	for k := 0; k < d; k++ {
		// Coefficient c_k from minimal polynomial (at α^k term)
		ck := polyOverFieldCoeffAt(minPoly, k)
		if ck == nil || ck.IsZero() {
			continue
		}

		// New exponent: exp - d + k
		newExp := exp - d + k

		// Contribution: coeff * (-c_k / c_d) * α^{newExp}
		contribution := coeff.Mul(ck).Mul(invLead).Neg()

		// Build new multi-index
		newIdx := make(MultiIndex, len(idx))
		copy(newIdx, idx)
		newIdx[levelIdx] = newExp

		// Recursively reduce if still >= d
		subContribs, err := reduceMultiIndexRecursive(t, newIdx, contribution)
		if err != nil {
			return nil, err
		}
		contributions = append(contributions, subContribs...)
	}

	return contributions, nil
}

// polyOverFieldLeadCoeff returns the leading coefficient of a PolyOverField.
func polyOverFieldLeadCoeff(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	if p == nil || p.IsZero() {
		return nil
	}
	// The leading term is at the highest exponent in the Head list
	if p.Head != nil {
		return p.Head.Coeff
	}
	// If no non-constant terms, return the constant
	return p.Const
}

// Note: polyOverFieldCoeffAt already exists in integrate.go

// parseMultiIndex parses a multi-index from its string representation.
func parseMultiIndex(s string) MultiIndex {
	// Handle format like "[1 2 0]"
	var result []int
	var current int
	inNumber := false

	for _, ch := range s {
		if ch >= '0' && ch <= '9' {
			current = current*10 + int(ch-'0')
			inNumber = true
		} else {
			if inNumber {
				result = append(result, current)
				current = 0
				inNumber = false
			}
		}
	}
	if inNumber {
		result = append(result, current)
	}

	return MultiIndex(result)
}

// Inv computes the multiplicative inverse of e in the tower.
// Uses the extended Euclidean algorithm at each level.
func (e *GeneralTowerElem) Inv() (*GeneralTowerElem, error) {
	if e == nil || e.IsZero() {
		return nil, fmt.Errorf("GeneralTowerElem.Inv: division by zero")
	}

	// For base-only elements, just invert the base coefficient
	if e.IsBaseOnly() && len(e.coeffs) > 0 && e.coeffs[0] != nil && !e.coeffs[0].IsZero() {
		return NewGeneralTowerElemFromRF(e.Tower, e.coeffs[0].Inv()), nil
	}

	// For single-level towers, use the standard extended Euclidean algorithm
	if len(e.Tower.Levels) == 1 {
		return invSingleLevel(e)
	}

	// For multi-level towers, we need to invert recursively
	// Treat the element as a polynomial over the subtower and apply XGCD
	return invMultiLevel(e)
}

// invSingleLevel inverts an element in a single-level tower.
func invSingleLevel(e *GeneralTowerElem) (*GeneralTowerElem, error) {
	level := e.Tower.Levels[0]

	// Convert to PolyOverField representation
	// IMPORTANT: Do NOT use NewPolyOverFieldZero() and mutate .Var - that corrupts the singleton!
	elemPoly := &polynomial.PolyOverField{Var: level.ExtVar}
	for i, c := range e.coeffs {
		if c != nil && !c.IsZero() {
			term := polynomial.NewPolyOverFieldMonomial(level.ExtVar, c, i)
			elemPoly = elemPoly.Add(term)
		}
	}

	// Apply XGCD: a*elem + b*minPoly = gcd
	g, a, _, err := polynomial.PolyXGCD(elemPoly, level.MinimalPoly)
	if err != nil {
		return nil, fmt.Errorf("GeneralTowerElem.Inv: XGCD failed: %w", err)
	}

	// gcd should be a unit (degree 0)
	if g.Degree() > 0 {
		return nil, fmt.Errorf("GeneralTowerElem.Inv: element not invertible (gcd degree %d)", g.Degree())
	}

	// Normalize: inv = a / g
	gConst := g.Const
	if gConst == nil || gConst.IsZero() {
		return nil, fmt.Errorf("GeneralTowerElem.Inv: gcd is zero")
	}
	invG := gConst.Inv()
	invPoly := a.Mul(polynomial.NewPolyOverFieldConst(invG))

	// Convert back to GeneralTowerElem
	return polyToGeneralTowerElem(invPoly, e.Tower)
}

// invMultiLevel inverts an element in a multi-level tower using recursive norm reduction.
// For e = sum c_I * basis_I in a tower K(α₁,...,αₖ), we use:
//
//	e * conjugate(e) / norm(e) = 1
//
// where norm(e) = product over conjugates.
func invMultiLevel(e *GeneralTowerElem) (*GeneralTowerElem, error) {
	t := e.Tower
	if len(t.Levels) == 0 {
		if e.IsBaseOnly() && len(e.coeffs) > 0 && e.coeffs[0] != nil && !e.coeffs[0].IsZero() {
			return NewGeneralTowerElemFromRF(t, e.coeffs[0].Inv()), nil
		}
		return nil, fmt.Errorf("invMultiLevel: zero element")
	}

	// For two-level quadratic towers, use the explicit formula
	if len(t.Levels) == 2 && t.Levels[0].Type == ExtQuadratic && t.Levels[1].Type == ExtQuadratic {
		return invTwoLevelQuadratic(e)
	}

	// General case: reduce to single-level inversion by viewing as polynomial over sub-tower
	// For K(α₁,...,αₖ), view e as element of K(α₁,...,α_{k-1})[αₖ]/(αₖ^d - Δₖ)
	return invRecursive(e)
}

// invTwoLevelQuadratic inverts e = a + b*α₁ + c*α₂ + d*α₁*α₂ in K(α₁, α₂)
// where α₁² = Δ₁ and α₂² = Δ₂.
// Using: 1/e = conjugate(e) / norm(e) where conjugates flip signs of α₁, α₂
func invTwoLevelQuadratic(e *GeneralTowerElem) (*GeneralTowerElem, error) {
	if e == nil || e.Tower == nil || len(e.Tower.Levels) != 2 {
		return nil, fmt.Errorf("invTwoLevelQuadratic: requires two-level tower")
	}

	t := e.Tower
	d1 := t.Levels[0].Delta
	d2 := t.Levels[1].Delta
	if d1 == nil || d2 == nil {
		return nil, fmt.Errorf("invTwoLevelQuadratic: nil deltas")
	}

	// Coefficients: e = c00 + c10*α₁ + c01*α₂ + c11*α₁*α₂
	c00 := valueOrZeroRF(e.coeffs[0])
	c10 := valueOrZeroRF(e.coeffs[1])
	c01 := valueOrZeroRF(e.coeffs[2])
	c11 := valueOrZeroRF(e.coeffs[3])

	// Norm computation for two-level quadratic:
	// N(e) = (c00² - c10²Δ₁ - c01²Δ₂ + c11²Δ₁Δ₂)² - 4(c00*c11 - c01*c10)²Δ₁Δ₂
	// This is complex - use a simpler iterative approach

	// Step 1: Conjugate over α₂ first: e₂* = c00 + c10*α₁ - c01*α₂ - c11*α₁*α₂
	// e * e₂* = (c00 + c10*α₁)² - (c01 + c11*α₁)²Δ₂ (in K(α₁))

	// a = c00 + c10*α₁
	// b = c01 + c11*α₁
	// e * e₂* = a² - b²*Δ₂

	a0 := c00
	a1 := c10
	b0 := c01
	b1 := c11

	// a² = a0² + 2*a0*a1*α₁ + a1²*Δ₁
	// b² = b0² + 2*b0*b1*α₁ + b1²*Δ₁
	// a² - b²*Δ₂ = (a0² + a1²*Δ₁ - (b0² + b1²*Δ₁)*Δ₂) + (2*a0*a1 - 2*b0*b1*Δ₂)*α₁

	a0sq := a0.Mul(a0)
	a1sq := a1.Mul(a1).Mul(d1)
	b0sq := b0.Mul(b0).Mul(d2)
	b1sq := b1.Mul(b1).Mul(d1).Mul(d2)

	// Constant part of e*e₂*
	p0 := a0sq.Add(a1sq).Sub(b0sq).Sub(b1sq).Simplify()

	// α₁ coefficient of e*e₂*
	two := polynomial.NewRationalFuncFromInt(2)
	p1 := two.Mul(a0.Mul(a1).Sub(b0.Mul(b1).Mul(d2))).Simplify()

	// Now we have e*e₂* = p0 + p1*α₁ in K(α₁)
	// To get 1/e, compute 1/(p0 + p1*α₁) * e₂*

	// 1/(p0 + p1*α₁) = (p0 - p1*α₁) / (p0² - p1²*Δ₁)
	normInK := p0.Mul(p0).Sub(p1.Mul(p1).Mul(d1)).Simplify()
	if normInK.IsZero() {
		return nil, fmt.Errorf("invTwoLevelQuadratic: norm is zero")
	}
	normInv := normInK.Inv()

	// (p0 - p1*α₁) / norm
	q0 := p0.Mul(normInv).Simplify()
	q1 := p1.Neg().Mul(normInv).Simplify()

	// Now 1/(e*e₂*) = q0 + q1*α₁
	// So 1/e = e₂* * (q0 + q1*α₁)
	// e₂* = c00 + c10*α₁ - c01*α₂ - c11*α₁*α₂

	// (c00 + c10*α₁ - c01*α₂ - c11*α₁*α₂) * (q0 + q1*α₁)
	// = c00*q0 + c00*q1*α₁ + c10*q0*α₁ + c10*q1*Δ₁
	//   - c01*q0*α₂ - c01*q1*α₁*α₂ - c11*q0*α₁*α₂ - c11*q1*Δ₁*α₂

	r00 := c00.Mul(q0).Add(c10.Mul(q1).Mul(d1)).Simplify()
	r10 := c00.Mul(q1).Add(c10.Mul(q0)).Simplify()
	r01 := c01.Neg().Mul(q0).Sub(c11.Mul(q1).Mul(d1)).Simplify()
	r11 := c01.Neg().Mul(q1).Sub(c11.Mul(q0)).Simplify()

	result := NewGeneralTowerElemZero(t)
	result.coeffs[0] = r00
	result.coeffs[1] = r10
	result.coeffs[2] = r01
	result.coeffs[3] = r11

	return result, nil
}

// invRecursive inverts using recursive tower structure
func invRecursive(e *GeneralTowerElem) (*GeneralTowerElem, error) {
	t := e.Tower
	if len(t.Levels) <= 1 {
		return invSingleLevel(e)
	}

	// View as polynomial in αₖ over K(α₁,...,α_{k-1})
	// Use extended Euclidean algorithm over the sub-tower

	topLevel := t.Levels[len(t.Levels)-1]
	d := topLevel.Degree

	// Create sub-tower
	subTower := &GeneralTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Levels:  t.Levels[:len(t.Levels)-1],
	}
	subDim := subTower.Dim()

	// Extract coefficients as sub-tower elements
	coeffs := make([]*GeneralTowerElem, d)
	for i := 0; i < d; i++ {
		coeffs[i] = NewGeneralTowerElemZero(subTower)
		for j := 0; j < subDim; j++ {
			srcIdx := i*subDim + j
			if srcIdx < len(e.coeffs) {
				coeffs[i].coeffs[j] = e.coeffs[srcIdx]
			}
		}
	}

	// Build polynomial representation
	// p(αₖ) = coeffs[0] + coeffs[1]*αₖ + ... + coeffs[d-1]*αₖ^{d-1}
	// Use XGCD with minimal polynomial αₖ^d - Δ

	// For radical extensions, use simplified norm formula
	if topLevel.Type == ExtQuadratic {
		// 1/(a + b*α) = (a - b*α) / (a² - b²*Δ) over sub-tower
		if d != 2 {
			return nil, fmt.Errorf("invRecursive: unexpected degree for quadratic")
		}
		a := coeffs[0]
		b := coeffs[1]

		// norm = a² - b²*Δ in subtower
		aSq, err := a.Mul(a)
		if err != nil {
			return nil, err
		}
		bSq, err := b.Mul(b)
		if err != nil {
			return nil, err
		}
		deltaElem := NewGeneralTowerElemFromRF(subTower, topLevel.Delta)
		bSqD, err := bSq.Mul(deltaElem)
		if err != nil {
			return nil, err
		}
		norm, err := aSq.Sub(bSqD)
		if err != nil {
			return nil, err
		}

		// Recursively invert norm
		normInv, err := norm.Inv()
		if err != nil {
			return nil, fmt.Errorf("invRecursive: norm inversion failed: %w", err)
		}

		// Result = (a - b*α) * normInv
		// = a*normInv - b*normInv*α
		aInv, err := a.Mul(normInv)
		if err != nil {
			return nil, err
		}
		bInv, err := b.Mul(normInv)
		if err != nil {
			return nil, err
		}
		bInvNeg := bInv.Neg()

		// Reassemble into full tower
		result := NewGeneralTowerElemZero(t)
		for j := 0; j < subDim && j < len(aInv.coeffs); j++ {
			result.coeffs[j] = aInv.coeffs[j]
		}
		for j := 0; j < subDim && j < len(bInvNeg.coeffs); j++ {
			result.coeffs[subDim+j] = bInvNeg.coeffs[j]
		}
		return result, nil
	}

	// For cubic extensions: use norm computation
	// 1/(a + b*α + c*α²) where α³ = Δ
	// norm = a³ + b³Δ + c³Δ² - 3abcΔ
	if topLevel.Type == ExtCubic {
		if d != 3 {
			return nil, fmt.Errorf("invRecursive: unexpected degree for cubic")
		}
		a := coeffs[0]
		b := coeffs[1]
		c := coeffs[2]

		deltaElem := NewGeneralTowerElemFromRF(subTower, topLevel.Delta)

		// Compute norm = a³ + b³Δ + c³Δ² - 3abcΔ
		a3, err := a.Mul(a)
		if err != nil {
			return nil, err
		}
		a3, err = a3.Mul(a)
		if err != nil {
			return nil, err
		}

		b3, err := b.Mul(b)
		if err != nil {
			return nil, err
		}
		b3, err = b3.Mul(b)
		if err != nil {
			return nil, err
		}
		b3D, err := b3.Mul(deltaElem)
		if err != nil {
			return nil, err
		}

		c3, err := c.Mul(c)
		if err != nil {
			return nil, err
		}
		c3, err = c3.Mul(c)
		if err != nil {
			return nil, err
		}
		delta2, err := deltaElem.Mul(deltaElem)
		if err != nil {
			return nil, err
		}
		c3D2, err := c3.Mul(delta2)
		if err != nil {
			return nil, err
		}

		// 3abc
		three := NewGeneralTowerElemFromRF(subTower, polynomial.NewRationalFuncFromInt(3))
		abc, err := a.Mul(b)
		if err != nil {
			return nil, err
		}
		abc, err = abc.Mul(c)
		if err != nil {
			return nil, err
		}
		abc3, err := three.Mul(abc)
		if err != nil {
			return nil, err
		}
		abc3D, err := abc3.Mul(deltaElem)
		if err != nil {
			return nil, err
		}

		// norm = a³ + b³Δ + c³Δ² - 3abcΔ
		norm, err := a3.Add(b3D)
		if err != nil {
			return nil, err
		}
		norm, err = norm.Add(c3D2)
		if err != nil {
			return nil, err
		}
		norm, err = norm.Sub(abc3D)
		if err != nil {
			return nil, err
		}

		// Invert norm in sub-tower
		normInv, err := norm.Inv()
		if err != nil {
			return nil, fmt.Errorf("invRecursive cubic: norm inversion failed: %w", err)
		}

		// Adjugate formula for cubic: e^{-1} = adjugate(e) / norm(e)
		// For e = a + bα + cα²:
		// adjugate = (a² - bcΔ) + (c²Δ - ab)α + (b² - ac)α²

		// a² - bcΔ
		a2, err := a.Mul(a)
		if err != nil {
			return nil, err
		}
		bc, err := b.Mul(c)
		if err != nil {
			return nil, err
		}
		bcD, err := bc.Mul(deltaElem)
		if err != nil {
			return nil, err
		}
		adj0, err := a2.Sub(bcD)
		if err != nil {
			return nil, err
		}

		// c²Δ - ab
		c2, err := c.Mul(c)
		if err != nil {
			return nil, err
		}
		c2D, err := c2.Mul(deltaElem)
		if err != nil {
			return nil, err
		}
		ab, err := a.Mul(b)
		if err != nil {
			return nil, err
		}
		adj1, err := c2D.Sub(ab)
		if err != nil {
			return nil, err
		}

		// b² - ac
		b2, err := b.Mul(b)
		if err != nil {
			return nil, err
		}
		ac, err := a.Mul(c)
		if err != nil {
			return nil, err
		}
		adj2, err := b2.Sub(ac)
		if err != nil {
			return nil, err
		}

		// Multiply by normInv
		r0, err := adj0.Mul(normInv)
		if err != nil {
			return nil, err
		}
		r1, err := adj1.Mul(normInv)
		if err != nil {
			return nil, err
		}
		r2, err := adj2.Mul(normInv)
		if err != nil {
			return nil, err
		}

		// Reassemble into full tower
		result := NewGeneralTowerElemZero(t)
		for j := 0; j < subDim && j < len(r0.coeffs); j++ {
			result.coeffs[j] = r0.coeffs[j]
		}
		for j := 0; j < subDim && j < len(r1.coeffs); j++ {
			result.coeffs[subDim+j] = r1.coeffs[j]
		}
		for j := 0; j < subDim && j < len(r2.coeffs); j++ {
			result.coeffs[2*subDim+j] = r2.coeffs[j]
		}
		return result, nil
	}

	// For general extensions: use XGCD via single-level approach
	// Convert to polynomial over sub-tower and use polynomial XGCD
	if topLevel.Type == ExtGeneral {
		// For single-level ExtGeneral, use invSingleLevel
		if len(t.Levels) == 1 {
			return invSingleLevel(e)
		}

		// For multi-level with general top: use norm-based approach
		// Compute N(e) = resultant(e, minPoly) which lies in sub-tower
		// Then e^{-1} = (conjugate polynomial evaluated at α) / N(e)
		//
		// For e = c_0 + c_1*α + ... + c_{d-1}*α^{d-1}
		// We compute via: e * adj(e) = N(e) where adj is the adjugate
		// For degree d, adj(e) = sum of conjugate products

		// For small degrees, use explicit formulas
		// For degree 2 (quadratic), already handled above
		// For degree 3 (cubic), already handled above
		// For degree 4+, use iterative approach

		if d == 4 {
			// Quartic case: use iterative norm reduction
			// N(e) = resultant(e(α), m(α)) where m is minimal poly
			// This is complex - fall back to linearization approach

			// Linearize: view e as a 4×4 matrix over subDim×subDim sub-tower blocks
			// and compute determinant + adjugate via cofactor expansion
			return invGeneralViaLinearization(e, coeffs, subTower, topLevel, d, subDim)
		}

		// For degree 5+, use linearization
		if d >= 5 {
			return invGeneralViaLinearization(e, coeffs, subTower, topLevel, d, subDim)
		}

		return nil, fmt.Errorf("invRecursive: unexpected degree %d for general extension", d)
	}

	return nil, fmt.Errorf("invRecursive: unknown extension type at top level")
}

// invGeneralViaLinearization inverts an element in a general extension by
// treating it as a linear map and computing the inverse matrix.
// For e in K(α) where α^d + c_{d-1}*α^{d-1} + ... + c_0 = 0,
// multiplication by e is a d×d matrix M over K, and e^{-1} = adj(M)/det(M).
func invGeneralViaLinearization(
	e *GeneralTowerElem,
	coeffs []*GeneralTowerElem,
	subTower *GeneralTower,
	level *TowerLevel,
	d int,
	subDim int,
) (*GeneralTowerElem, error) {
	// Build the multiplication matrix M where M[i][j] = coefficient of α^i in (α^j * e)
	// Then e^{-1} = adj(M) * (1, 0, ..., 0)^T / det(M)

	// For simplicity, use Gaussian elimination with sub-tower arithmetic
	// Build augmented matrix [M | I]

	// This is expensive for large d but works for any degree
	matrix := make([][]*GeneralTowerElem, d)
	identity := make([][]*GeneralTowerElem, d)

	for i := 0; i < d; i++ {
		matrix[i] = make([]*GeneralTowerElem, d)
		identity[i] = make([]*GeneralTowerElem, d)

		for j := 0; j < d; j++ {
			// Matrix[i][j] is coefficient of α^i in (α^j * e) mod minPoly
			// α^j * e = α^j * (c_0 + c_1*α + ... + c_{d-1}*α^{d-1})
			//         = c_0*α^j + c_1*α^{j+1} + ... (reduced mod minPoly)

			// For column j (power α^j), we compute α^j * e_coeff[k] * α^k
			// and extract the coefficient of α^i

			matrix[i][j] = NewGeneralTowerElemZero(subTower)

			// Compute contributions from each coefficient
			for k := 0; k < d; k++ {
				if coeffs[k] == nil || coeffs[k].IsZero() {
					continue
				}
				// α^j * c_k * α^k = c_k * α^{j+k}
				power := j + k
				// Reduce power mod d using minimal polynomial
				if power < d {
					// Direct contribution to α^power
					if power == i {
						contrib, err := matrix[i][j].Add(coeffs[k])
						if err != nil {
							return nil, err
						}
						matrix[i][j] = contrib
					}
				} else {
					// Need to reduce using minimal polynomial
					// α^d = -(c_{d-1}*α^{d-1} + ... + c_0)
					reducedContribs, err := getReducedContributions(level, power, coeffs[k], subTower, d, subDim)
					if err != nil {
						return nil, err
					}
					if i < len(reducedContribs) && reducedContribs[i] != nil {
						contrib, err := matrix[i][j].Add(reducedContribs[i])
						if err != nil {
							return nil, err
						}
						matrix[i][j] = contrib
					}
				}
			}

			// Identity matrix
			if i == j {
				identity[i][j] = NewGeneralTowerElemFromRF(subTower, polynomial.NewRationalOne())
			} else {
				identity[i][j] = NewGeneralTowerElemZero(subTower)
			}
		}
	}

	// Gaussian elimination with partial pivoting
	for col := 0; col < d; col++ {
		// Find pivot
		pivotRow := -1
		for row := col; row < d; row++ {
			if matrix[row][col] != nil && !matrix[row][col].IsZero() {
				pivotRow = row
				break
			}
		}
		if pivotRow == -1 {
			return nil, fmt.Errorf("invGeneralViaLinearization: matrix is singular (no pivot in column %d)", col)
		}

		// Swap rows if needed
		if pivotRow != col {
			matrix[col], matrix[pivotRow] = matrix[pivotRow], matrix[col]
			identity[col], identity[pivotRow] = identity[pivotRow], identity[col]
		}

		// Scale pivot row
		pivotInv, err := matrix[col][col].Inv()
		if err != nil {
			return nil, fmt.Errorf("invGeneralViaLinearization: pivot inversion failed: %w", err)
		}
		for j := 0; j < d; j++ {
			matrix[col][j], err = matrix[col][j].Mul(pivotInv)
			if err != nil {
				return nil, err
			}
			identity[col][j], err = identity[col][j].Mul(pivotInv)
			if err != nil {
				return nil, err
			}
		}

		// Eliminate in other rows
		for row := 0; row < d; row++ {
			if row == col {
				continue
			}
			factor := matrix[row][col]
			if factor == nil || factor.IsZero() {
				continue
			}
			for j := 0; j < d; j++ {
				prod, err := factor.Mul(matrix[col][j])
				if err != nil {
					return nil, err
				}
				matrix[row][j], err = matrix[row][j].Sub(prod)
				if err != nil {
					return nil, err
				}

				prod, err = factor.Mul(identity[col][j])
				if err != nil {
					return nil, err
				}
				identity[row][j], err = identity[row][j].Sub(prod)
				if err != nil {
					return nil, err
				}
			}
		}
	}

	// The inverse is now in the identity matrix
	// Extract first column (corresponding to 1 = α^0)
	result := NewGeneralTowerElemZero(e.Tower)
	for i := 0; i < d; i++ {
		invCoeff := identity[i][0]
		if invCoeff != nil && !invCoeff.IsZero() {
			for j := 0; j < subDim && j < len(invCoeff.coeffs); j++ {
				result.coeffs[i*subDim+j] = invCoeff.coeffs[j]
			}
		}
	}

	return result, nil
}

// getReducedContributions computes the contributions to each α^i when α^power is reduced
// using the minimal polynomial.
func getReducedContributions(
	level *TowerLevel,
	power int,
	coeff *GeneralTowerElem,
	subTower *GeneralTower,
	d int,
	subDim int,
) ([]*GeneralTowerElem, error) {
	// α^power where power >= d
	// Use α^d = -(c_{d-1}*α^{d-1} + ... + c_0) from minimal polynomial
	result := make([]*GeneralTowerElem, d)
	for i := 0; i < d; i++ {
		result[i] = NewGeneralTowerElemZero(subTower)
	}

	// Start with 1 * α^power and reduce iteratively
	current := make([]*GeneralTowerElem, power+1)
	for i := 0; i <= power; i++ {
		current[i] = NewGeneralTowerElemZero(subTower)
	}
	current[power] = coeff.Copy()

	// Reduce until all exponents < d
	for maxExp := power; maxExp >= d; {
		if current[maxExp] == nil || current[maxExp].IsZero() {
			maxExp--
			continue
		}

		// α^maxExp = α^{maxExp-d} * α^d = α^{maxExp-d} * (-(c_{d-1}*α^{d-1} + ... + c_0))
		highCoeff := current[maxExp]
		current[maxExp] = NewGeneralTowerElemZero(subTower)

		for k := 0; k < d; k++ {
			ck := polyOverFieldCoeffAt(level.MinimalPoly, k)
			if ck == nil || ck.IsZero() {
				continue
			}
			// Contribution: highCoeff * (-c_k / c_d) to exponent maxExp - d + k
			leadCoeff := polyOverFieldLeadCoeff(level.MinimalPoly)
			invLead := leadCoeff.Inv()
			contribution := NewGeneralTowerElemFromRF(subTower, ck.Mul(invLead).Neg())
			contrib, err := highCoeff.Mul(contribution)
			if err != nil {
				return nil, err
			}
			newExp := maxExp - d + k
			if newExp >= len(current) {
				// Extend current if needed
				for len(current) <= newExp {
					current = append(current, NewGeneralTowerElemZero(subTower))
				}
			}
			current[newExp], err = current[newExp].Add(contrib)
			if err != nil {
				return nil, err
			}
		}

		// Find new max exponent
		maxExp = -1
		for i := len(current) - 1; i >= d; i-- {
			if current[i] != nil && !current[i].IsZero() {
				maxExp = i
				break
			}
		}
		if maxExp < d {
			break
		}
	}

	// Copy reduced coefficients to result
	for i := 0; i < d && i < len(current); i++ {
		if current[i] != nil {
			result[i] = current[i]
		}
	}

	return result, nil
}

// valueOrZeroRF returns r if non-nil, else zero
func valueOrZeroRF(r *polynomial.RationalFunc) *polynomial.RationalFunc {
	if r == nil {
		return polynomial.NewRationalZero()
	}
	return r
}

// polyToGeneralTowerElem converts a PolyOverField to a GeneralTowerElem.
func polyToGeneralTowerElem(p *polynomial.PolyOverField, t *GeneralTower) (*GeneralTowerElem, error) {
	if t == nil || len(t.Levels) != 1 {
		return nil, fmt.Errorf("polyToGeneralTowerElem: requires single-level tower")
	}

	result := NewGeneralTowerElemZero(t)
	degree := t.Levels[0].Degree

	// Extract constant term
	if p.Const != nil {
		result.coeffs[0] = p.Const
	}

	// Extract higher terms
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp >= 0 && term.Exp < degree {
			result.coeffs[term.Exp] = term.Coeff
		}
	}

	return result, nil
}

// Div divides e by f.
func (e *GeneralTowerElem) Div(f *GeneralTowerElem) (*GeneralTowerElem, error) {
	fInv, err := f.Inv()
	if err != nil {
		return nil, err
	}
	return e.Mul(fInv)
}

// Deriv computes the derivative of the tower element.
// Uses the chain rule: D(sum c_i * basis_i) = sum (D(c_i)*basis_i + c_i*D(basis_i))
func (e *GeneralTowerElem) Deriv() (*GeneralTowerElem, error) {
	if e == nil {
		return nil, nil
	}

	t := e.Tower
	if t == nil || t.D == nil {
		return nil, fmt.Errorf("GeneralTowerElem.Deriv: tower or derivation operator is nil")
	}

	degrees := e.degrees()
	result := NewGeneralTowerElemZero(t)

	for i, c := range e.coeffs {
		if c == nil || c.IsZero() {
			continue
		}

		idx := FromLinear(i, degrees)

		// Term 1: D(c) * basis_i
		Dc := t.D.DerivRationalFunc(c)
		if Dc != nil && !Dc.IsZero() {
			linear := idx.ToLinear(degrees)
			result.coeffs[linear] = result.coeffs[linear].Add(Dc).Simplify()
		}

		// Term 2: c * D(basis_i)
		// D(α₁^e₁ * α₂^e₂ * ...) = sum over k of (e_k * α₁^e₁ * ... * α_k^{e_k-1} * D(α_k) * ...)
		for k := 0; k < len(t.Levels); k++ {
			if idx[k] == 0 {
				continue
			}

			// Compute D(α_k) for this level
			// For radical extensions: D(α) = D(Δ)/(n*Δ^{n-1}/α^{n-1}) = D(Δ)*α/(n*Δ)
			// For quadratic: D(α) = D(Δ)/(2α)
			// For cubic: D(α) = D(Δ)/(3α²)

			level := t.Levels[k]
			dAlpha, err := computeGeneratorDeriv(level, t.D)

			// Check if we need tower-level D(α) computation
			var dAlphaTower *GeneralTowerElem
			if err != nil {
				errStr := err.Error()
				if len(errStr) > 32 && errStr[:32] == "computeGeneratorDeriv:NEEDS_TOWE" {
					// Use tower-level computation for general extensions
					dAlphaTower, err = computeGeneratorDerivAsTowerElem(level, k, t, t.D)
					if err != nil {
						return nil, fmt.Errorf("Deriv: tower D(α) computation failed: %w", err)
					}
				} else {
					return nil, err
				}
			}

			// If both are nil/zero, skip
			if (dAlpha == nil || dAlpha.IsZero()) && (dAlphaTower == nil || dAlphaTower.IsZero()) {
				continue
			}

			// e_k * c * α₁^e₁ * ... * α_k^{e_k-1} * D(α_k) * ...
			// = e_k * c * (basis_i / α_k) * D(α_k)
			// = e_k * c * D(α_k) * basis_i / α_k

			// New index with e_k decremented
			newIdx := make(MultiIndex, len(idx))
			copy(newIdx, idx)
			newIdx[k] = idx[k] - 1

			if dAlphaTower != nil && !dAlphaTower.IsZero() {
				// Tower-level D(α): use tower element multiplication
				// Term: e_k * c * D(α_k) * basis_i where basis_i has e_k decremented at level k
				eK := polynomial.NewRationalFuncFromInt(idx[k])
				coeffElem := NewGeneralTowerElemFromRF(t, c.Mul(eK))

				// Multiply coefficient by D(α) as tower element
				termElem, err := coeffElem.Mul(dAlphaTower)
				if err != nil {
					return nil, fmt.Errorf("Deriv: tower D(α) multiplication failed: %w", err)
				}

				// The result needs to be multiplied by (basis_i / α_k)
				// For single-level tower, this is handled by the newIdx having e_k-1
				// For multi-level, we need to shift the coefficients
				// termElem already has levels, we need to combine with newIdx

				// Build the combined element
				for j, termCoeff := range termElem.coeffs {
					if termCoeff == nil || termCoeff.IsZero() {
						continue
					}
					// termCoeff is at position j in dAlphaTower
					// We need it at (newIdx combined with j)
					termIdx := FromLinear(j, degrees)

					// Combine: add newIdx powers to termIdx
					combinedIdx := make(MultiIndex, len(degrees))
					for l := 0; l < len(degrees); l++ {
						combinedIdx[l] = termIdx[l] + newIdx[l]
					}

					// Reduce if needed
					contrib, err := reduceMultiIndexRecursive(t, combinedIdx, termCoeff)
					if err != nil {
						return nil, err
					}
					for _, ic := range contrib {
						linear := ic.idx.ToLinear(degrees)
						if linear >= 0 && linear < len(result.coeffs) {
							result.coeffs[linear] = result.coeffs[linear].Add(ic.coeff).Simplify()
						}
					}
				}
			} else {
				// RationalFunc D(α): original path
				eK := polynomial.NewRationalFuncFromInt(idx[k])
				termCoeff := c.Mul(eK).Mul(dAlpha)

				contrib, err := reduceMultiIndexRecursive(t, newIdx, termCoeff)
				if err != nil {
					return nil, err
				}

				for _, ic := range contrib {
					linear := ic.idx.ToLinear(degrees)
					if linear >= 0 && linear < len(result.coeffs) {
						result.coeffs[linear] = result.coeffs[linear].Add(ic.coeff).Simplify()
					}
				}
			}
		}
	}

	return result, nil
}

// computeGeneratorDeriv computes D(α) for a tower level's generator.
// For radical extensions: D(α^n) = D(Δ) => n*α^{n-1}*D(α) = D(Δ) => D(α) = D(Δ)/(n*α^{n-1})
func computeGeneratorDeriv(level *TowerLevel, D *polynomial.DiffOperator) (*polynomial.RationalFunc, error) {
	if level == nil || D == nil {
		return nil, nil
	}

	if level.Type == ExtQuadratic {
		// D(α) = D(Δ)/(2α) where α² = Δ
		// Since we return a RationalFunc, we need to express this symbolically
		// Actually, we need to return the coefficient that gets multiplied by α
		// D(α) = D(Δ)/(2Δ) * α (since α = Δ/α)
		// No wait: D(α) = D(Δ)/(2α) directly
		// We can't express 1/α as a RationalFunc without the tower
		// So we return D(Δ)/(2*Δ) and the caller multiplies by α

		if level.Delta == nil {
			return nil, nil
		}
		dDelta := D.DerivRationalFunc(level.Delta)
		if dDelta == nil || dDelta.IsZero() {
			return polynomial.NewRationalZero(), nil
		}

		two := polynomial.NewRationalFuncFromInt(2)
		// D(α)/α = D(Δ)/(2Δ)
		return dDelta.Div(two.Mul(level.Delta)).Simplify(), nil
	}

	if level.Type == ExtCubic {
		// D(α) = D(Δ)/(3α²) where α³ = Δ
		// D(α)/α² = D(Δ)/(3Δ)
		if level.Delta == nil {
			return nil, nil
		}
		dDelta := D.DerivRationalFunc(level.Delta)
		if dDelta == nil || dDelta.IsZero() {
			return polynomial.NewRationalZero(), nil
		}

		three := polynomial.NewRationalFuncFromInt(3)
		return dDelta.Div(three.Mul(level.Delta)).Simplify(), nil
	}

	if level.Type == ExtGeneral {
		// For general algebraic extension m(α) = α^d + c_{d-1}*α^{d-1} + ... + c_0 = 0
		// Differentiating implicitly: m'(α)*D(α) + m_c(α) = 0
		// where m_c(α) = D(c_{d-1})*α^{d-1} + ... + D(c_0)
		// So D(α) = -m_c(α) / m'(α)
		//
		// For constant coefficients, D(c_i) = 0, so m_c(α) = 0 and D(α) = 0
		minPoly := level.MinimalPoly
		if minPoly == nil {
			return nil, fmt.Errorf("computeGeneratorDeriv: nil minimal polynomial for ExtGeneral")
		}

		// Compute m_c(α) = sum of D(c_k) * α^k
		// If all D(c_k) = 0, then D(α) = 0
		hasVariableCoeff := false
		for k := 0; k < level.Degree; k++ {
			ck := polyOverFieldCoeffAt(minPoly, k)
			if ck != nil && !ck.IsZero() {
				dCk := D.DerivRationalFunc(ck)
				if dCk != nil && !dCk.IsZero() {
					hasVariableCoeff = true
					break
				}
			}
		}

		if !hasVariableCoeff {
			// D(α) = 0 for algebraic constants
			return polynomial.NewRationalZero(), nil
		}

		// For variable coefficients, compute D(α) = -m_c(α) / m'(α)
		// m'(α) = d*α^{d-1} + (d-1)*c_{d-1}*α^{d-2} + ... + c_1
		// m_c(α) = D(c_{d-1})*α^{d-1} + ... + D(c_0)
		//
		// The result D(α)/α^{d-1} is what we return for consistency with the calling convention
		// in Deriv(), where we multiply by the power of α being differentiated.
		//
		// For ExtGeneral, we use a different approach:
		// Return D(α)/α = -(D(c_0)/α + D(c_1) + D(c_2)*α + ...) / m'(α)
		// This is complicated because D(α) itself is a tower element.
		//
		// For simplicity, handle the common case: degree-2 and degree-3 extensions
		// where we can compute D(α) explicitly.

		d := level.Degree
		if d == 2 {
			// m(α) = α² + c_1*α + c_0 = 0
			// m'(α) = 2α + c_1
			// m_c(α) = D(c_1)*α + D(c_0)
			// D(α) = -(D(c_1)*α + D(c_0)) / (2α + c_1)
			//
			// For the calling convention, we return D(α)/α = D(α)/α
			c0 := polyOverFieldCoeffAt(minPoly, 0)
			c1 := polyOverFieldCoeffAt(minPoly, 1)

			dC0 := polynomial.NewRationalZero()
			dC1 := polynomial.NewRationalZero()
			if c0 != nil {
				dC0 = D.DerivRationalFunc(c0)
			}
			if c1 != nil {
				dC1 = D.DerivRationalFunc(c1)
			}
			_ = dC1 // dC1 will be used when we implement the general quadratic case

			// We need: D(α)/α = -(D(c_1) + D(c_0)/α) / (2 + c_1/α)
			// But we can't express 1/α in RationalFunc.
			// Instead, return a coefficient that gets multiplied by α appropriately.
			//
			// Actually, for quadratic with variable coefficients:
			// From α² + c_1*α + c_0 = 0, we get α = (-c_1 ± √(c_1² - 4c_0))/2
			// D(α) = -D(c_0)/(2α + c_1) - c_1'*α/(2α + c_1)
			//      = -(D(c_0) + D(c_1)*α) / (2α + c_1)
			//
			// Denominator: 2α + c_1 (a tower element)
			// We can express this and compute the result, but it's complex.
			// For now, use a simpler approximation for the common case where c_1 = 0:
			// (This is the case α² + c_0 = 0, i.e., α = √(-c_0))

			if c1 == nil || c1.IsZero() {
				// m(α) = α² + c_0, so D(α) = -D(c_0)/(2α)
				// Return D(α)/α = -D(c_0)/(2*c_0) where we used α² = -c_0
				// Actually: D(α)/α = D(α)/α = -D(c_0)/(2α²) = -D(c_0)/(2*(-c_0)) = D(c_0)/(2c_0)
				if c0 != nil && !c0.IsZero() {
					two := polynomial.NewRationalFuncFromInt(2)
					// D(α)/α = D(c_0) / (2*c_0)
					// This is wrong - correct formula is D(α) = -D(c_0)/(2α) = D(c_0)/(2√(-c_0))...
					// For α² = -c_0, D(α) = -D(c_0)/(2α), so D(α)*α = -D(c_0)/2
					// The calling convention expects D(α)/α^{d-1} = D(α)/α for d=2
					// D(α)/α = -D(c_0)/(2α²) = D(c_0)/(2c_0)
					return dC0.Div(two.Mul(c0)).Simplify(), nil
				}
			}

			// General quadratic with c_1 ≠ 0:
			// D(α) = -(D(c_1)*α + D(c_0)) / (2α + c_1)
			// We need to return D(α)/α for the calling convention
			// D(α)/α = -(D(c_1) + D(c_0)/α) / (2 + c_1/α)
			//
			// Use the identity α² = -c_1*α - c_0 to eliminate high powers
			// D(α) = -(D(c_1)*α + D(c_0)) / (2α + c_1)
			//
			// Multiply numerator and denominator by (2α - c_1) to rationalize:
			// Denominator becomes (2α + c_1)(2α - c_1) = 4α² - c_1² = 4(-c_1*α - c_0) - c_1² = -4c_1*α - 4c_0 - c_1²
			// This is still complicated. Instead, compute as tower element.
			//
			// For the calling convention, we need D(α)/α^{d-1} = D(α)/α
			// Since we can't express this as RationalFunc, we'll handle it in Deriv directly
			// by checking for this case and using tower arithmetic.

			// For now, return a special error that Deriv can catch and handle specially
			return nil, fmt.Errorf("computeGeneratorDeriv:NEEDS_TOWER_ARITHMETIC:quadratic")
		}

		if d == 3 {
			// Similar complexity - for now, only handle the binomial case α³ + c_0 = 0
			c0 := polyOverFieldCoeffAt(minPoly, 0)
			c1 := polyOverFieldCoeffAt(minPoly, 1)
			c2 := polyOverFieldCoeffAt(minPoly, 2)

			if (c1 == nil || c1.IsZero()) && (c2 == nil || c2.IsZero()) {
				// m(α) = α³ + c_0, so D(α) = -D(c_0)/(3α²)
				// Same as radical case with Δ = -c_0
				if c0 != nil && !c0.IsZero() {
					dC0 := D.DerivRationalFunc(c0)
					if dC0 == nil || dC0.IsZero() {
						return polynomial.NewRationalZero(), nil
					}
					three := polynomial.NewRationalFuncFromInt(3)
					return dC0.Neg().Div(three.Mul(c0.Neg())).Simplify(), nil
				}
			}

			// General cubic needs tower arithmetic
			return nil, fmt.Errorf("computeGeneratorDeriv:NEEDS_TOWER_ARITHMETIC:cubic")
		}

		// For degree 4+, need tower arithmetic
		return nil, fmt.Errorf("computeGeneratorDeriv:NEEDS_TOWER_ARITHMETIC:degree%d", d)
	}

	return nil, fmt.Errorf("computeGeneratorDeriv: unknown extension type")
}

// computeGeneratorDerivAsTowerElem computes D(α) as a full tower element for ExtGeneral.
// This is used when the simple RationalFunc-based computation isn't sufficient.
// For m(α) = α^d + c_{d-1}*α^{d-1} + ... + c_0 = 0:
// D(α) = -m_c(α) / m'(α)
// where m_c(α) = D(c_{d-1})*α^{d-1} + ... + D(c_0) and m'(α) = d*α^{d-1} + ...
func computeGeneratorDerivAsTowerElem(
	level *TowerLevel,
	levelIdx int,
	t *GeneralTower,
	D *polynomial.DiffOperator,
) (*GeneralTowerElem, error) {
	if level == nil || D == nil {
		return nil, nil
	}

	if level.Type != ExtGeneral {
		return nil, fmt.Errorf("computeGeneratorDerivAsTowerElem: only for ExtGeneral")
	}

	minPoly := level.MinimalPoly
	if minPoly == nil {
		return nil, fmt.Errorf("computeGeneratorDerivAsTowerElem: nil minimal polynomial")
	}

	d := level.Degree

	// Build m_c(α) = D(c_{d-1})*α^{d-1} + ... + D(c_0)
	mC := NewGeneralTowerElemZero(t)
	for k := 0; k < d; k++ {
		ck := polyOverFieldCoeffAt(minPoly, k)
		if ck == nil || ck.IsZero() {
			continue
		}
		dCk := D.DerivRationalFunc(ck)
		if dCk == nil || dCk.IsZero() {
			continue
		}
		// Add D(c_k) * α^k contribution
		// Build multi-index with k at position levelIdx
		idx := make(MultiIndex, len(t.Levels))
		idx[levelIdx] = k
		linear := idx.ToLinear(t.degreesSlice())
		if linear >= 0 && linear < len(mC.coeffs) {
			mC.coeffs[linear] = mC.coeffs[linear].Add(dCk).Simplify()
		}
	}

	// If m_c = 0, then D(α) = 0
	if mC.IsZero() {
		return NewGeneralTowerElemZero(t), nil
	}

	// Build m'(α) = d*α^{d-1} + (d-1)*c_{d-1}*α^{d-2} + ... + c_1
	mPrime := NewGeneralTowerElemZero(t)

	// Leading term: d*α^{d-1}
	idx := make(MultiIndex, len(t.Levels))
	idx[levelIdx] = d - 1
	linear := idx.ToLinear(t.degreesSlice())
	if linear >= 0 && linear < len(mPrime.coeffs) {
		mPrime.coeffs[linear] = polynomial.NewRationalFuncFromInt(d)
	}

	// Lower terms: (k)*c_k*α^{k-1} for k = 1, ..., d-1
	for k := 1; k < d; k++ {
		ck := polyOverFieldCoeffAt(minPoly, k)
		if ck == nil || ck.IsZero() {
			continue
		}
		kRF := polynomial.NewRationalFuncFromInt(k)
		coeff := kRF.Mul(ck).Simplify()

		idx := make(MultiIndex, len(t.Levels))
		idx[levelIdx] = k - 1
		linear := idx.ToLinear(t.degreesSlice())
		if linear >= 0 && linear < len(mPrime.coeffs) {
			mPrime.coeffs[linear] = mPrime.coeffs[linear].Add(coeff).Simplify()
		}
	}

	// D(α) = -m_c(α) / m'(α)
	mCNeg := mC.Neg()
	dAlpha, err := mCNeg.Div(mPrime)
	if err != nil {
		return nil, fmt.Errorf("computeGeneratorDerivAsTowerElem: division failed: %w", err)
	}

	return dAlpha, nil
}

// degreesSlice returns the degrees of all levels in the tower.
func (t *GeneralTower) degreesSlice() []int {
	degrees := make([]int, len(t.Levels))
	for i, level := range t.Levels {
		degrees[i] = level.Degree
	}
	return degrees
}
