package polynomial

import "fmt"

// ParamRdeNormalDenominatorResult holds the reduced polynomial form of
// Dy + f*y = g + sum(c_i*w_i) after normal-denominator reduction.
//
// For any solution y of the original equation, q = y*H satisfies
// A*Dq + B*q = G + sum(c_i*W_i).
type ParamRdeNormalDenominatorResult struct {
	A *PolyOverField
	B *PolyOverField
	G *PolyOverField
	W []*PolyOverField
	H *PolyOverField
}

// ParamRdeNormalDenominator implements the normal denominator step from
// Bronstein (Section 7.1, ParamRdeNormalDenominator).
//
// Inputs are rational functions in k(t):
//
//	Dy + f*y = g + sum(c_i*w_i)
//
// Output is a reduced equation:
//
//	A*Dq + B*q = G + sum(c_i*W_i), with q = y*H
//
// This routine assumes f has already been weakly normalized with respect to t.
func ParamRdeNormalDenominator(
	f, g *RationalFunc,
	wList []*RationalFunc,
	D *DiffOperator,
	fieldVar string,
) (*ParamRdeNormalDenominatorResult, error) {
	if D == nil {
		return nil, fmt.Errorf("ParamRdeNormalDenominator: DiffOperator must not be nil")
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("ParamRdeNormalDenominator: fieldVar must not be empty")
	}

	if f == nil {
		f = rationalZero
	}
	if g == nil {
		g = rationalZero
	}

	dN, h, err := paramRdeNormalDenominatorFactors(f, g, wList, D, fieldVar)
	if err != nil {
		return nil, err
	}

	// return (d_n h, d_n h f - d_n D h, d_n h^2 g, d_n h^2 w_i..., h)
	dNh := dN.Mul(h)
	Dh, err := D.DerivPolyOverField(h)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeNormalDenominator: D(h) failed: %w", err)
	}

	dNhF, err := multiplyPolyByRationalExact(dNh, f, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeNormalDenominator: d_n*h*f not polynomial-exact: %w", err)
	}
	b := dNhF.Sub(dN.Mul(Dh))

	scale := dNh.Mul(h) // d_n * h^2
	gScaled, err := multiplyPolyByRationalExact(scale, g, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeNormalDenominator: d_n*h^2*g not polynomial-exact: %w", err)
	}

	wScaled := make([]*PolyOverField, len(wList))
	for i, wi := range wList {
		var e error
		wScaled[i], e = multiplyPolyByRationalExact(scale, wi, fieldVar)
		if e != nil {
			return nil, fmt.Errorf("ParamRdeNormalDenominator: d_n*h^2*w_%d not polynomial-exact: %w", i+1, e)
		}
	}

	return &ParamRdeNormalDenominatorResult{
		A: dNh,
		B: b,
		G: gScaled,
		W: wScaled,
		H: h,
	}, nil
}

func multiplyPolyByRationalExact(scale *PolyOverField, r *RationalFunc, fieldVar string) (*PolyOverField, error) {
	scale = normalizePolyOverFieldInput(scale)
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	num := convertPolyMVToPolyOverField(r.Num, fieldVar)
	den := convertPolyMVToPolyOverField(r.Den, fieldVar)
	if den == nil || den.IsZero() {
		return nil, fmt.Errorf("zero denominator")
	}

	numScaled := scale.Mul(num)
	q, rem, err := PolyDivide(numScaled, den)
	if err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("exact division failed")
	}
	return q, nil
}

// paramRdeNormalDenominatorFactors computes the d_n and h of Bronstein's ParamRdeNormalDenominator
// (Symbolic Integration I, p. 219): d_n is the normal part of the denominator of f, e_n the normal
// part of the lcm of the right-hand-side denominators, p = gcd(d_n, e_n) and
// h = gcd(e_n, de_n/dt) / gcd(p, dp/dt).
//
// Split out so that ParamRdeNormalDenominator, which requires its outputs to be polynomials, and
// paramRdeNormalDenominatorBronstein, which returns them with the types the book states, share one
// implementation of the factor computation rather than two that can drift.
func paramRdeNormalDenominatorFactors(
	f, g *RationalFunc,
	wList []*RationalFunc,
	D *DiffOperator,
	fieldVar string,
) (*PolyOverField, *PolyOverField, error) {
	var err error
	// (d_n, d_s) <- SplitFactor(denominator(f), D)
	fDen := convertPolyMVToPolyOverField(f.Den, fieldVar)
	if fDen == nil || fDen.IsZero() {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: denominator(f) is zero")
	}
	dN, _, err := SplitFactor(fDen, D)
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: SplitFactor(denominator(f)) failed: %w", err)
	}

	// (e_n, e_s) <- SplitFactor(lcm(denominator(g), denominator(w_i)...), D)
	rhsLCM := NewPolyOverFieldConst(rationalOne)
	rhsDenoms := make([]*RationalFunc, 0, len(wList)+1)
	rhsDenoms = append(rhsDenoms, g)
	rhsDenoms = append(rhsDenoms, wList...)
	for _, r := range rhsDenoms {
		if r == nil || r.IsZero() {
			continue
		}
		den := convertPolyMVToPolyOverField(r.Den, fieldVar)
		if den == nil || den.IsZero() {
			return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: RHS denominator is zero")
		}
		rhsLCM, err = PolyLCM(rhsLCM, den)
		if err != nil {
			return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: RHS denominator LCM failed: %w", err)
		}
	}
	eN, _, err := SplitFactor(rhsLCM, D)
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: SplitFactor(RHS LCM) failed: %w", err)
	}

	// p <- gcd(d_n, e_n)
	p, err := PolyGCD(dN, eN)
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: gcd(d_n, e_n) failed: %w", err)
	}

	// h <- gcd(e_n, de_n/dt) / gcd(p, dp/dt)
	eNPrime, err := eN.Differentiate()
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: d(e_n)/dt failed: %w", err)
	}
	hNum, err := PolyGCD(eN, eNPrime)
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: gcd(e_n, d(e_n)/dt) failed: %w", err)
	}

	pPrime, err := p.Differentiate()
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: d(p)/dt failed: %w", err)
	}
	hDen, err := PolyGCD(p, pPrime)
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: gcd(p, d(p)/dt) failed: %w", err)
	}

	h, rem, err := PolyDivide(hNum, hDen)
	if err != nil {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: h division failed: %w", err)
	}
	if !rem.IsZero() {
		return nil, nil, fmt.Errorf("ParamRdeNormalDenominator: h division is not exact")
	}

	return dN, h, nil
}
