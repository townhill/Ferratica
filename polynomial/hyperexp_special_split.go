package polynomial

// Normal/special denominator splitting for hyperexponential integration.
//
// Bronstein Definition 3.4.2: p is special w.r.t. D when gcd(p, Dp) = p and normal when
// gcd(p, Dp) = 1. For a hyperexponential monomial t, Dt = a*t gives gcd(t, Dt) = t, so t is
// special, and Theorem 5.1.2 (Ch. 5, printed p.130) gives S^irr = {t}. Hermite reduction is
// defined on the normal part only.

// splitProperFractionOverCoprimeDenominators writes A/(pn*ps) = C/pn + B/ps for coprime pn, ps.
//
// From the Bezout identity U*pn + V*ps = g with g a nonzero constant, A/(pn*ps) equals
// (A*U)/(g*ps) + (A*V)/(g*pn). C is A*V/g reduced mod pn and B is A*U/g reduced mod ps, the canonical
// representation (Bronstein p.103); for a proper A/(pn*ps) the two quotients cancel. Left unreduced, an
// element of k moves from one piece to the other, and both can be non-elementary although the sum is
// an exact derivative: log(x)*log(x+1)*exp(-x^2) + log(3+exp(x^2)). ok=false whenever the identity
// or the arithmetic is unavailable, so the caller simply keeps its previous behaviour.
func splitProperFractionOverCoprimeDenominators(A, pn, ps *PolyOverField) (C, B *PolyOverField, ok bool) {
	A = normalizePolyOverFieldInput(A)
	pn = normalizePolyOverFieldInput(pn)
	ps = normalizePolyOverFieldInput(ps)
	if A == nil || pn == nil || ps == nil || A.IsZero() || pn.Degree() <= 0 || ps.Degree() <= 0 {
		return nil, nil, false
	}
	U, V, g, err := PolyExtendedGCD(pn, ps)
	if err != nil || U == nil || V == nil || g == nil || g.IsZero() || g.Degree() != 0 {
		return nil, nil, false // not coprime, or no usable Bezout certificate
	}
	gc := g.Const
	if gc == nil || gc.IsZero() {
		return nil, nil, false
	}
	inv := NewRationalOne().Div(gc)
	if inv == nil {
		return nil, nil, false
	}
	invPoly := NewPolyOverFieldConst(inv)
	C = A.Mul(V).Mul(invPoly)
	B = A.Mul(U).Mul(invPoly)
	if C == nil || B == nil {
		return nil, nil, false
	}
	qC, C, err := PolyDivide(C, pn)
	if err != nil {
		return nil, nil, false
	}
	qB, B, err := PolyDivide(B, ps)
	if err != nil || !normalizePolyOverFieldInput(qC.Add(qB)).IsZero() {
		return nil, nil, false // A/(pn*ps) was not proper
	}
	return C, B, true
}

// combineHyperexponentialResults adds the normal-part and special-part results back together.
// It declines (ok=false) whenever either piece carries structure this simple combination would
// misrepresent, so the caller falls back to its original single-denominator route rather than
// returning an unsound assembly.
func combineHyperexponentialResults(
	polyPart *PolyOverField,
	polyLogParts []LogPart,
	polyExpLogParts []ExpLogPart,
	polyRemainderElementary bool,
	normalRes, specialRes *IntegrateHyperexponentialResult,
) (*IntegrateHyperexponentialResult, bool) {
	if normalRes == nil || specialRes == nil {
		return nil, false
	}
	if !normalRes.IsElementary || !specialRes.IsElementary || !polyRemainderElementary {
		return nil, false
	}

	sumPoly := normalizePolyOverFieldInput(polyPart)
	for _, r := range []*IntegrateHyperexponentialResult{normalRes, specialRes} {
		if r.PolyPart != nil && !r.PolyPart.IsZero() {
			sumPoly = sumPoly.Add(r.PolyPart)
		}
	}

	// g = gNum/gDen from each piece, added as fractions.
	gNum := NewPolyOverFieldZero()
	gDen := NewPolyOverFieldConst(NewRationalOne())
	for _, r := range []*IntegrateHyperexponentialResult{normalRes, specialRes} {
		rn := normalizePolyOverFieldInput(r.GNum)
		rd := normalizePolyOverFieldInput(r.GDen)
		if rn == nil || rn.IsZero() {
			continue
		}
		if rd == nil || rd.IsZero() {
			return nil, false
		}
		gNum = gNum.Mul(rd).Add(rn.Mul(gDen))
		gDen = gDen.Mul(rd)
	}

	logParts := append([]LogPart{}, polyLogParts...)
	logParts = append(logParts, normalRes.LogParts...)
	logParts = append(logParts, specialRes.LogParts...)

	expLogParts := append([]ExpLogPart{}, polyExpLogParts...)
	expLogParts = append(expLogParts, normalRes.ExpLogParts...)
	expLogParts = append(expLogParts, specialRes.ExpLogParts...)

	return &IntegrateHyperexponentialResult{
		PolyPart:     sumPoly,
		GNum:         gNum,
		GDen:         gDen,
		LogParts:     logParts,
		ExpLogParts:  expLogParts,
		IsElementary: true,
	}, true
}
