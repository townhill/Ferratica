package polynomial

import "fmt"

// RdeSpecialDenomResult stores the transformed polynomial equation
// produced by Bronstein's special-denominator step:
//
//	a*Dq + b*q = c   ->   A*Dr + B*r = C,  with r = q*H.
type RdeSpecialDenomResult struct {
	A *PolyOverField
	B *PolyOverField
	C *PolyOverField
	H *PolyOverField

	// The orders of the Exp and Tan boxes (pp.190, 192), kept so that steps mode can record them:
	// NB = nu_p(b), NC = nu_p(c), N = n and NCap = the box's N. Valid only when HasOrders.
	NB, NC, N, NCap int
	HasOrders       bool
}

func (r *RdeSpecialDenomResult) setOrders(nb, nc, n, bigN int) {
	r.NB, r.NC, r.N, r.NCap, r.HasOrders = nb, nc, n, bigN, true
}

// ParamRdeSpecialDenomResult stores the transformed parametric equation:
//
//	a*Dq + b*q = Σ c_i*g_i   ->   A*Dr + B*r = Σ c_i*G_i, with r = q*H.
type ParamRdeSpecialDenomResult struct {
	A *PolyOverField
	B *PolyOverField
	G []*RationalFunc
	H *PolyOverField
}

// RdeSpecialDenomExp implements Bronstein Ch.6, RdeSpecialDenomExp (p.190): for every solution
// q in k<t> of a*Dq + b*q = c, r = q*H lies in k[t] and solves A*Dr + B*r = C.
//
// The cancellation test alpha = m*Dt/t + Dz/z (z in k*, m in Z) is decided by
// rdeCoeffField.parametricLogDerivative (rde_coefficient_decisions.go). When it cannot be decided
// the bound n may be too large, so the result is an error wrapping ErrRischDEUndecided rather than
// an H that could miss solutions (Ferratica-rjcsr.3).
func RdeSpecialDenomExp(a *PolyOverField, b, c *RationalFunc, D *DiffOperator, fieldVar string) (*RdeSpecialDenomResult, error) {
	k, _, err := newRDECoeffField(D, nil, fieldVar, 0)
	if err != nil {
		return nil, fmt.Errorf("RdeSpecialDenomExp: %w", err)
	}
	res, decision, reason, err := rdeSpecialDenomExpDecide(a, b, c, D, fieldVar, k)
	if err != nil {
		return nil, err
	}
	if decision != rdeSolved {
		return nil, rdeUndecidedError("RdeSpecialDenomExp: %s", reason)
	}
	return res, nil
}

// RdeSpecialDenomTan implements Bronstein Ch.6, RdeSpecialDenomTan (p.192).
//
// The cancellation test is Lemma 6.2.4's: 2*beta = Dv/v for v in k*, and
// alpha*sqrt(-1) + beta = 2*m*eta*sqrt(-1) + Dz/z for z in k(sqrt(-1))*, where
// alpha*sqrt(-1) + beta = Remainder(-b/a, t^2+1). It is decided over k(sqrt(-1)) by
// rdeCoeffField.tanSpecialIndex. Before Ferratica-rjcsr.3 the second condition was
// projected onto k ("alpha = 2m*eta + Du/u in k"), which misses z with a nonreal part: for
// Dy + ((2 + 1/(x^2+1))t - x/(x^2+1))y = (x^2+2)/(x^2+1) over Dt = 1 + t^2, z = x + sqrt(-1) and
// the solution (x + t)/(t^2+1) has a pole at t^2+1 (finding D7). An undecided test is an error
// wrapping ErrRischDEUndecided.
func RdeSpecialDenomTan(a *PolyOverField, b, c *RationalFunc, D *DiffOperator, fieldVar string) (*RdeSpecialDenomResult, error) {
	k, _, err := newRDECoeffField(D, nil, fieldVar, 0)
	if err != nil {
		return nil, fmt.Errorf("RdeSpecialDenomTan: %w", err)
	}
	res, decision, reason, err := rdeSpecialDenomTanDecide(a, b, c, D, fieldVar, k)
	if err != nil {
		return nil, err
	}
	if decision != rdeSolved {
		return nil, rdeUndecidedError("RdeSpecialDenomTan: %s", reason)
	}
	return res, nil
}

// ParamRdeSpecialDenomExp implements Bronstein Ch.7, ParamRdeSpecialDenomExp.
func ParamRdeSpecialDenomExp(a *PolyOverField, b *RationalFunc, gList []*RationalFunc, D *DiffOperator, fieldVar string) (*ParamRdeSpecialDenomResult, error) {
	a = normalizePolyOverFieldInput(a)
	if a == nil || a.IsZero() {
		return nil, fmt.Errorf("ParamRdeSpecialDenomExp: a must be non-zero")
	}
	if b == nil {
		b = rationalZero
	}
	aRF, err := polyOverFieldToRF(a)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeSpecialDenomExp: exact embedding of a failed: %w", err)
	}

	p := NewPolyOverFieldVar(fieldVar)
	if !specialDenomCoprime(a, p) {
		return specialParamDenomNoopResult(a, b, gList, fieldVar)
	}

	nb, nc, err := specialDenomValuationsParam(b, gList, p, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeSpecialDenomExp: valuation failed: %w", err)
	}
	n := specMinInt(0, nc-specMinInt(0, nb))

	if nb == 0 {
		alpha, err := specialDenomRemainderConstant(b.Neg().Div(aRF), p, fieldVar)
		if err == nil {
			eta, lErr := LambdaT(D, fieldVar)
			if lErr == nil && eta != nil && !eta.IsZero() {
				if m, ok := specialDenomIntegerShift(alpha, eta, D); ok {
					n = specMinInt(n, m)
				}
			}
		}
	}

	N := specMaxInt(0, -nb)
	return specialParamDenomFinalize(a, b, gList, D, p, n, N, fieldVar)
}

// ParamRdeSpecialDenomTan implements Bronstein Ch.7, ParamRdeSpecialDenomTan.
func ParamRdeSpecialDenomTan(a *PolyOverField, b *RationalFunc, gList []*RationalFunc, D *DiffOperator, fieldVar string) (*ParamRdeSpecialDenomResult, error) {
	a = normalizePolyOverFieldInput(a)
	if a == nil || a.IsZero() {
		return nil, fmt.Errorf("ParamRdeSpecialDenomTan: a must be non-zero")
	}
	if b == nil {
		b = rationalZero
	}
	aRF, err := polyOverFieldToRF(a)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeSpecialDenomTan: exact embedding of a failed: %w", err)
	}

	t := NewPolyOverFieldVar(fieldVar)
	p := t.Mul(t).Add(NewPolyOverFieldConst(rationalOne))
	if !specialDenomCoprime(a, p) {
		return specialParamDenomNoopResult(a, b, gList, fieldVar)
	}

	nb, nc, err := specialDenomValuationsParam(b, gList, p, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("ParamRdeSpecialDenomTan: valuation failed: %w", err)
	}
	n := specMinInt(0, nc-specMinInt(0, nb))

	if nb == 0 {
		alpha, beta, err := specialDenomRemainderLinearParts(b.Neg().Div(aRF), p, fieldVar)
		if err == nil {
			eta, lErr := LambdaT(D, fieldVar)
			if lErr == nil && eta != nil && !eta.IsZero() {
				// Lemma 6.2.4's test over k(sqrt(-1)) where it is decided (Ferratica-rjcsr.3);
				// otherwise the historic projection onto k, which can only miss the index.
				if k, _, kErr := newRDECoeffField(D, nil, fieldVar, 0); kErr == nil {
					if m, dec, iErr := k.tanSpecialIndex(alpha, beta, eta); iErr == nil && dec == rdeSolved {
						n = specMinInt(n, m)
					}
				}
				two := NewRationalFuncFromInt(2)
				if _, ok := IsDerivativeOfLog(beta.Mul(two), D); ok {
					if m, shiftOK := specialDenomIntegerShift(alpha, eta.Mul(two), D); shiftOK {
						n = specMinInt(n, m)
					}
				}
			}
		}
	}

	N := specMaxInt(0, -nb)
	return specialParamDenomFinalize(a, b, gList, D, p, n, N, fieldVar)
}

func specialDenomDispatch(a *PolyOverField, b, c *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RdeSpecialDenomResult, bool, error) {
	info, err := AnalyzeMonomialWithField(D, fieldVar, field)
	if err != nil {
		return nil, false, nil
	}
	switch info.Type {
	case MonomialTypeHyperexponential:
		res, err := RdeSpecialDenomExp(a, b, c, D, fieldVar)
		return res, true, err
	case MonomialTypeHypertangent:
		res, err := RdeSpecialDenomTan(a, b, c, D, fieldVar)
		return res, true, err
	default:
		return nil, false, nil
	}
}

func specialParamDenomDispatch(a *PolyOverField, b *RationalFunc, gList []*RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*ParamRdeSpecialDenomResult, bool, error) {
	info, err := AnalyzeMonomialWithField(D, fieldVar, field)
	if err != nil {
		return nil, false, nil
	}
	switch info.Type {
	case MonomialTypeHyperexponential:
		res, err := ParamRdeSpecialDenomExp(a, b, gList, D, fieldVar)
		return res, true, err
	case MonomialTypeHypertangent:
		res, err := ParamRdeSpecialDenomTan(a, b, gList, D, fieldVar)
		return res, true, err
	default:
		return nil, false, nil
	}
}

func trySolveRischDEGeneralViaSpecialDenominator(
	f, g *RationalFunc,
	D *DiffOperator,
	field *DifferentialField,
	fieldVar string,
	q *PolyMV,
) (*RationalFunc, bool, error) {
	if f == nil || g == nil || q == nil {
		return nil, false, nil
	}

	transformed, ok, err := specialDenomDispatch(
		NewPolyOverFieldConst(rationalOne),
		f,
		g,
		D,
		field,
		fieldVar,
	)
	if err != nil || !ok || transformed == nil {
		return nil, false, err
	}

	bound := transformed.C.Degree()
	if bound < 0 {
		bound = 0
	}
	boundRes, bErr := RdeBoundDegree(transformed.A, transformed.B, transformed.C, D, fieldVar)
	if bErr == nil {
		if boundRes.NoSolution {
			return nil, false, nil
		}
		if !boundRes.IsInfinite && boundRes.Bound > bound {
			bound = boundRes.Bound
		}
	}

	tryBounds := make([]int, 0, 6)
	if bErr == nil && boundRes != nil && !boundRes.IsInfinite {
		tryBounds = append(tryBounds, bound)
	} else {
		n := max(1, bound)
		for i := 0; i < 6; i++ {
			tryBounds = append(tryBounds, n)
			n = 2*n + 1
		}
	}

	for _, n := range tryBounds {
		rPoly, sErr := SPDESolveWithField(transformed.A, transformed.B, transformed.C, D, fieldVar, n, field)
		if sErr != nil || rPoly == nil {
			continue
		}
		yBase, convErr := polyOverFieldFracToRationalFuncMultivariate(rPoly, transformed.H)
		if convErr != nil {
			continue
		}
		y := yBase.
			Div(NewRationalFunc(q, polyOne)).
			Simplify()
		residual := D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
		if (field != nil && IsZeroInField(residual, field)) || residual.IsZero() || IsZeroConstant(residual) {
			return y, true, nil
		}
	}

	return nil, false, nil
}

func specialDenomFinalize(a *PolyOverField, b, c *RationalFunc, D *DiffOperator, p *PolyOverField, n, N int, fieldVar string) (*RdeSpecialDenomResult, error) {
	pN, err := polyPow(p, N)
	if err != nil {
		return nil, err
	}
	pMinusN, err := polyPow(p, -n)
	if err != nil {
		return nil, err
	}
	pNMinusN, err := polyPow(p, N-n)
	if err != nil {
		return nil, err
	}

	Dp, err := D.DerivPolyOverField(p)
	if err != nil {
		return nil, err
	}

	aRF, err := polyOverFieldToRF(a)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of a failed: %w", err)
	}
	dpOverPRF, err := polyOverFieldFracToRationalFuncMultivariate(Dp, p)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of Dp/p failed: %w", err)
	}
	pNRF, err := polyOverFieldToRF(pN)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of p^N failed: %w", err)
	}
	pNMinusNRF, err := polyOverFieldToRF(pNMinusN)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of p^(N-n) failed: %w", err)
	}

	shiftTerm := aRF.Mul(NewRationalFuncFromInt(n)).Mul(dpOverPRF)
	bShifted := b.Add(shiftTerm).Mul(pNRF).Simplify()
	cShifted := c.Mul(pNMinusNRF).Simplify()

	bPoly, err := rationalToPolyOverFieldExact(bShifted, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("special denominator: transformed b not polynomial-exact: %w", err)
	}
	cPoly, err := rationalToPolyOverFieldExact(cShifted, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("special denominator: transformed c not polynomial-exact: %w", err)
	}

	return &RdeSpecialDenomResult{
		A: a.Mul(pN),
		B: bPoly,
		C: cPoly,
		H: pMinusN,
	}, nil
}

func specialParamDenomFinalize(a *PolyOverField, b *RationalFunc, gList []*RationalFunc, D *DiffOperator, p *PolyOverField, n, N int, fieldVar string) (*ParamRdeSpecialDenomResult, error) {
	pN, err := polyPow(p, N)
	if err != nil {
		return nil, err
	}
	pMinusN, err := polyPow(p, -n)
	if err != nil {
		return nil, err
	}
	pNMinusN, err := polyPow(p, N-n)
	if err != nil {
		return nil, err
	}

	Dp, err := D.DerivPolyOverField(p)
	if err != nil {
		return nil, err
	}

	aRF, err := polyOverFieldToRF(a)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of a failed: %w", err)
	}
	dpOverPRF, err := polyOverFieldFracToRationalFuncMultivariate(Dp, p)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of Dp/p failed: %w", err)
	}
	pNRF, err := polyOverFieldToRF(pN)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of p^N failed: %w", err)
	}
	pNMinusNRF, err := polyOverFieldToRF(pNMinusN)
	if err != nil {
		return nil, fmt.Errorf("special denominator: exact embedding of p^(N-n) failed: %w", err)
	}

	shiftTerm := aRF.Mul(NewRationalFuncFromInt(n)).Mul(dpOverPRF)
	bShifted := b.Add(shiftTerm).Mul(pNRF).Simplify()
	bPoly, err := rationalToPolyOverFieldExact(bShifted, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("special denominator: transformed b not polynomial-exact: %w", err)
	}

	gScaled := make([]*RationalFunc, len(gList))
	for i, g := range gList {
		if g == nil || g.IsZero() {
			gScaled[i] = rationalZero
			continue
		}
		gScaled[i] = g.Mul(pNMinusNRF).Simplify()
	}

	return &ParamRdeSpecialDenomResult{
		A: a.Mul(pN),
		B: bPoly,
		G: gScaled,
		H: pMinusN,
	}, nil
}

func specialDenomNoopResult(a *PolyOverField, b, c *RationalFunc, fieldVar string) (*RdeSpecialDenomResult, error) {
	bPoly, err := rationalToPolyOverFieldExact(b, fieldVar)
	if err != nil {
		return nil, err
	}
	cPoly, err := rationalToPolyOverFieldExact(c, fieldVar)
	if err != nil {
		return nil, err
	}
	return &RdeSpecialDenomResult{
		A: a,
		B: bPoly,
		C: cPoly,
		H: NewPolyOverFieldConst(rationalOne),
	}, nil
}

func specialParamDenomNoopResult(a *PolyOverField, b *RationalFunc, gList []*RationalFunc, fieldVar string) (*ParamRdeSpecialDenomResult, error) {
	bPoly, err := rationalToPolyOverFieldExact(b, fieldVar)
	if err != nil {
		return nil, err
	}
	out := make([]*RationalFunc, len(gList))
	for i, g := range gList {
		if g == nil {
			out[i] = rationalZero
		} else {
			out[i] = g.Simplify()
		}
	}
	return &ParamRdeSpecialDenomResult{
		A: a,
		B: bPoly,
		G: out,
		H: NewPolyOverFieldConst(rationalOne),
	}, nil
}

func specialDenomValuations(b, c *RationalFunc, p *PolyOverField, fieldVar string) (int, int, error) {
	nb, err := valuationAtSpecialPolynomial(b, p, fieldVar)
	if err != nil {
		return 0, 0, err
	}
	nc, err := valuationAtSpecialPolynomial(c, p, fieldVar)
	if err != nil {
		return 0, 0, err
	}
	return nb, nc, nil
}

func specialDenomValuationsParam(b *RationalFunc, gList []*RationalFunc, p *PolyOverField, fieldVar string) (int, int, error) {
	nb, err := valuationAtSpecialPolynomial(b, p, fieldVar)
	if err != nil {
		return 0, 0, err
	}
	nc := InfinityBound
	for _, g := range gList {
		if g == nil || g.IsZero() {
			continue
		}
		ng, err := valuationAtSpecialPolynomial(g, p, fieldVar)
		if err != nil {
			return 0, 0, err
		}
		if ng < nc {
			nc = ng
		}
	}
	if nc == InfinityBound {
		nc = 0
	}
	return nb, nc, nil
}

func valuationAtSpecialPolynomial(r *RationalFunc, p *PolyOverField, fieldVar string) (int, error) {
	if r == nil || r.IsZero() {
		return InfinityBound, nil
	}
	num := convertPolyMVToPolyOverField(r.Num, fieldVar)
	den := convertPolyMVToPolyOverField(r.Den, fieldVar)
	if den == nil || den.IsZero() {
		return 0, fmt.Errorf("valuationAtSpecialPolynomial: zero denominator")
	}
	on, err := polynomialOrderAtSpecialFactor(num, p)
	if err != nil {
		return 0, err
	}
	od, err := polynomialOrderAtSpecialFactor(den, p)
	if err != nil {
		return 0, err
	}
	return on - od, nil
}

func polynomialOrderAtSpecialFactor(poly, factor *PolyOverField) (int, error) {
	poly = normalizePolyOverFieldInput(poly)
	factor = normalizePolyOverFieldInput(factor)
	if poly == nil || poly.IsZero() {
		return InfinityBound, nil
	}
	order := 0
	cur := poly
	for {
		q, rem, err := PolyDivide(cur, factor)
		if err != nil {
			return 0, err
		}
		if !rem.IsZero() {
			break
		}
		order++
		cur = normalizePolyOverFieldInput(q)
		if cur.IsZero() {
			return InfinityBound, nil
		}
	}
	return order, nil
}

func specialDenomRemainderConstant(r *RationalFunc, p *PolyOverField, fieldVar string) (*RationalFunc, error) {
	rem, err := rationalRemainderModPolynomial(r, p, fieldVar)
	if err != nil {
		return nil, err
	}
	return getCoeffAtDegree(rem, 0).Simplify(), nil
}

func specialDenomRemainderLinearParts(r *RationalFunc, p *PolyOverField, fieldVar string) (*RationalFunc, *RationalFunc, error) {
	rem, err := rationalRemainderModPolynomial(r, p, fieldVar)
	if err != nil {
		return nil, nil, err
	}
	alpha := getCoeffAtDegree(rem, 1).Simplify()
	beta := getCoeffAtDegree(rem, 0).Simplify()
	return alpha, beta, nil
}

func rationalRemainderModPolynomial(r *RationalFunc, p *PolyOverField, fieldVar string) (*PolyOverField, error) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	num := convertPolyMVToPolyOverField(r.Num, fieldVar)
	den := convertPolyMVToPolyOverField(r.Den, fieldVar)
	if den == nil || den.IsZero() {
		return nil, fmt.Errorf("rationalRemainderModPolynomial: zero denominator")
	}
	_, numRem, err := PolyDivide(num, p)
	if err != nil {
		return nil, err
	}
	_, denRem, err := PolyDivide(den, p)
	if err != nil {
		return nil, err
	}
	if denRem.IsZero() {
		return nil, fmt.Errorf("rationalRemainderModPolynomial: denominator vanishes modulo special factor")
	}
	invDenRem, err := PolyModInverse(denRem, p)
	if err != nil {
		return nil, err
	}
	_, rem, err := PolyDivide(numRem.Mul(invDenRem), p)
	if err != nil {
		return nil, err
	}
	return normalizePolyOverFieldInput(rem), nil
}

func specialDenomIntegerShift(alpha, eta *RationalFunc, D *DiffOperator) (int, bool) {
	if alpha == nil || eta == nil || eta.IsZero() {
		return 0, false
	}
	if _, m, ok := IsDerivativeOfLogPlusMultiple(alpha, eta, D); ok {
		return m, true
	}
	ratio := alpha.Div(eta).Simplify()
	return RationalFuncIsInteger(ratio)
}

func specialDenomCoprime(a, p *PolyOverField) bool {
	g, err := PolyGCD(a, p)
	if err != nil {
		return false
	}
	return g.Degree() <= 0
}

func polyOverFieldToRF(p *PolyOverField) (*RationalFunc, error) {
	if p == nil {
		return rationalZero, nil
	}
	return polyOverFieldToRationalFuncMultivariate(p)
}

func rationalToPolyOverFieldExact(r *RationalFunc, fieldVar string) (*PolyOverField, error) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	num := convertPolyMVToPolyOverField(r.Num, fieldVar)
	den := convertPolyMVToPolyOverField(r.Den, fieldVar)
	if den == nil || den.IsZero() {
		return nil, fmt.Errorf("rationalToPolyOverFieldExact: zero denominator")
	}
	q, rem, err := PolyDivide(num, den)
	if err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("rationalToPolyOverFieldExact: non-exact division")
	}
	return normalizePolyOverFieldInput(q), nil
}

func specMinInt(a, b int) int {
	if a < b {
		return a
	}
	return b
}

func specMaxInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}
