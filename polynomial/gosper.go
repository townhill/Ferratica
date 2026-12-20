package polynomial

import (
	"fmt"
	"math/big"
)

// GosperDenominatorMultipleResult stores intermediate data from MCA Algorithm 23.20.
type GosperDenominatorMultipleResult struct {
	V         *PolyOverField // Monic multiple of any possible denominator ν.
	Resultant *PolyOverField // R(y) = res_x(a(x), b(x+y)).
	ParamVar  string         // Parameter variable used for R.
	MaxRoot   int            // d = max{k in N : k=0 or R(k)=0}
}

// GosperSummationResult stores the reduced rational solution τ = U/V from Algorithm 23.25.
type GosperSummationResult struct {
	U           *PolyOverField
	V           *PolyOverField
	HasSolution bool
}

// GosperDenominatorMultiple implements MCA Algorithm 23.20.
//
// Input:
//   - a,b in F[x], coprime, with b monic and non-zero.
//
// Output:
//   - monic V in F[x] such that any denominator ν of a rational solution
//     of a*E(u)*ν - b*u*E(ν) = b*ν*E(ν) divides V.
func GosperDenominatorMultiple(a, b *PolyOverField) (*GosperDenominatorMultipleResult, error) {
	a, b, err := gosperPrepareRatioInput(a, b)
	if err != nil {
		return nil, err
	}

	paramVar := generateUniqueVarName(a, b, "y")
	yRF := NewRationalFunc(NewPolyVar(paramVar), polyOne)
	bShift, err := gosperShiftPolyByRF(b, yRF)
	if err != nil {
		return nil, fmt.Errorf("GosperDenominatorMultiple: failed to compute b(x+y): %w", err)
	}

	rxy, err := Resultant(a, bShift)
	if err != nil {
		return nil, fmt.Errorf("GosperDenominatorMultiple: resultant failed: %w", err)
	}
	R, err := convertToZPoly(rxy, paramVar)
	if err != nil {
		return nil, fmt.Errorf("GosperDenominatorMultiple: convert resultant to parameter polynomial failed: %w", err)
	}
	R = normalizePolyOverFieldInput(R)

	roots, err := gosperPositiveIntegerRoots(R)
	if err != nil {
		return nil, fmt.Errorf("GosperDenominatorMultiple: integer root extraction failed: %w", err)
	}
	d := 0
	for _, rt := range roots {
		if rt > d {
			d = rt
		}
	}

	V := NewPolyOverFieldConst(rationalOne)
	if d == 0 {
		return &GosperDenominatorMultipleResult{
			V:         V,
			Resultant: R,
			ParamVar:  paramVar,
			MaxRoot:   0,
		}, nil
	}

	aCurr := a
	bCurr := b
	H := make([]*PolyOverField, d+1) // 1-based indexing

	for i := 1; i <= d; i++ {
		em1A, err := gosperShiftPolyByInt(aCurr, -1)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: E^{-1}a_%d failed: %w", i-1, err)
		}
		eib, err := gosperShiftPolyByInt(bCurr, i-1)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: E^{%d}b_%d failed: %w", i-1, i-1, err)
		}

		Hi, err := PolyGCD(em1A, eib)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: gcd at i=%d failed: %w", i, err)
		}
		Hi = normalizePolyOverFieldInput(Hi)
		if Hi == nil || Hi.IsZero() {
			Hi = NewPolyOverFieldConst(rationalOne)
		}
		Hi, _, err = PolyMonic(Hi)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: monic normalization of H_%d failed: %w", i, err)
		}
		H[i] = Hi

		eh, err := gosperShiftPolyByInt(Hi, 1)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: E(H_%d) failed: %w", i, err)
		}
		nextA, remA, err := PolyDivide(aCurr, eh)
		if err != nil || !remA.IsZero() {
			return nil, fmt.Errorf("GosperDenominatorMultiple: exact division a_%d / E(H_%d) failed", i-1, i)
		}

		eNeg, err := gosperShiftPolyByInt(Hi, -i+1)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: E^{%d}(H_%d) failed: %w", -i+1, i, err)
		}
		nextB, remB, err := PolyDivide(bCurr, eNeg)
		if err != nil || !remB.IsZero() {
			return nil, fmt.Errorf("GosperDenominatorMultiple: exact division b_%d / E^{%d}(H_%d) failed", i-1, -i+1, i)
		}

		aCurr = normalizePolyOverFieldInput(nextA)
		bCurr = normalizePolyOverFieldInput(nextB)

		if aCurr.IsOne() || bCurr.IsOne() {
			for j := i + 1; j <= d; j++ {
				H[j] = NewPolyOverFieldConst(rationalOne)
			}
			break
		}
	}

	for i := 1; i <= d; i++ {
		Hi := H[i]
		if Hi == nil {
			Hi = NewPolyOverFieldConst(rationalOne)
		}
		fall, err := gosperFallingShiftProduct(Hi, i)
		if err != nil {
			return nil, fmt.Errorf("GosperDenominatorMultiple: falling product for H_%d failed: %w", i, err)
		}
		V = V.Mul(fall)
	}

	V, _, err = PolyMonic(V)
	if err != nil {
		return nil, fmt.Errorf("GosperDenominatorMultiple: final monic normalization failed: %w", err)
	}

	return &GosperDenominatorMultipleResult{
		V:         normalizePolyOverFieldInput(V),
		Resultant: R,
		ParamVar:  paramVar,
		MaxRoot:   d,
	}, nil
}

// gosperPositiveIntegerRoots returns the positive integers d with R(d) = 0 in the coefficient
// field F, which is what step 2 of MCA Algorithm 23.20 asks for.
//
// For rational number coefficients that is azPositiveIntegerRoots. When F = Q(parameters), as
// for the summand k*r^k, clear the denominators and write R = sum_m m * q_m(y) over the monomials
// m in the parameters, with q_m in Q[y]. The monomials are linearly independent over Q, so
// R(d) = 0 exactly when every q_m(d) = 0: the roots are those of gcd_m q_m.
func gosperPositiveIntegerRoots(R *PolyOverField) ([]int, error) {
	R = normalizePolyOverFieldInput(R)
	if R == nil || R.IsZero() || R.Degree() <= 0 {
		return nil, nil
	}
	numeric := true
	for i := 0; i <= R.Degree(); i++ {
		if _, ok := rationalFuncAsRat(getCoefficientForNonlinear(R, i).Simplify()); !ok {
			numeric = false
			break
		}
	}
	if numeric {
		return azPositiveIntegerRoots(R)
	}
	whole, err := polyOverFieldToRationalFuncMultivariate(R)
	if err != nil {
		return nil, err
	}
	whole = whole.Simplify()
	if polyMVDependsOnVar(whole.Den, R.Var) {
		return nil, fmt.Errorf("the resultant is not a polynomial in %s", R.Var)
	}
	symbols, _, err := ExprSymbolsString(whole.Num.String())
	if err != nil {
		return nil, err
	}
	params := symbols[:0]
	for _, s := range symbols {
		if s != R.Var {
			params = append(params, s)
		}
	}
	var parts []*PolyOverField
	var split func(p *PolyMV, rest []string) error
	split = func(p *PolyMV, rest []string) error {
		if p == nil || p.IsZero() {
			return nil
		}
		if len(rest) == 0 {
			q, err := polyMVToPolyOverFieldByVar(p, R.Var)
			if err != nil {
				return err
			}
			q = normalizePolyOverFieldInput(q)
			if q.Var == "" {
				q.Var = R.Var
			}
			parts = append(parts, q)
			return nil
		}
		byParam, err := polyMVToPolyOverFieldByVar(p, rest[0])
		if err != nil {
			return err
		}
		byParam = normalizePolyOverFieldInput(byParam)
		for i := 0; i <= max(byParam.Degree(), 0); i++ {
			c := getCoefficientForNonlinear(byParam, i).Simplify()
			if c.IsZero() {
				continue
			}
			if !c.Den.IsConstant() {
				return fmt.Errorf("unexpected coefficient %s of the resultant", c.String())
			}
			if err := split(c.Num, rest[1:]); err != nil {
				return err
			}
		}
		return nil
	}
	if err := split(whole.Num, params); err != nil {
		return nil, err
	}
	var g *PolyOverField
	for _, q := range parts {
		if q.Degree() <= 0 {
			return nil, nil // a nonzero constant part: no root at all
		}
		if g == nil {
			g = q
			continue
		}
		if g, err = PolyGCD(g, q); err != nil {
			return nil, err
		}
		g = normalizePolyOverFieldInput(g)
		if g.Degree() <= 0 {
			return nil, nil
		}
	}
	if g == nil {
		return nil, nil
	}
	return azPositiveIntegerRoots(g)
}

// GosperSummationFromRatio implements MCA Algorithm 23.25.
//
// Input:
//   - non-zero coprime a,b in F[x], with b monic.
//
// Output:
//   - coprime U,V in F[x], V monic, such that τ = U/V solves
//     a*E(τ) - b*τ = b (equivalently E(τ)*(a/b) - τ = 1),
//     or HasSolution=false if unsolvable.
func GosperSummationFromRatio(a, b *PolyOverField) (*GosperSummationResult, error) {
	a, b, err := gosperPrepareRatioInput(a, b)
	if err != nil {
		return nil, err
	}

	denData, err := GosperDenominatorMultiple(a, b)
	if err != nil {
		return nil, err
	}
	V := denData.V

	EV, err := gosperShiftPolyByInt(V, 1)
	if err != nil {
		return nil, fmt.Errorf("GosperSummationFromRatio: E(V) failed: %w", err)
	}

	aV := a.Mul(V)
	bEV := b.Mul(EV)
	h, err := PolyGCD(aV, bEV)
	if err != nil {
		return nil, fmt.Errorf("GosperSummationFromRatio: gcd(aV,bEV) failed: %w", err)
	}
	h = normalizePolyOverFieldInput(h)
	if h == nil || h.IsZero() {
		return nil, fmt.Errorf("GosperSummationFromRatio: gcd(aV,bEV) is zero")
	}

	r, remR, err := PolyDivide(aV, h)
	if err != nil || !remR.IsZero() {
		return nil, fmt.Errorf("GosperSummationFromRatio: exact division r=aV/h failed")
	}
	s, remS, err := PolyDivide(bEV, h)
	if err != nil || !remS.IsZero() {
		return nil, fmt.Errorf("GosperSummationFromRatio: exact division s=bEV/h failed")
	}
	t := s.Mul(V)

	rMonic, lcR, err := PolyMonic(r)
	if err != nil {
		return nil, fmt.Errorf("GosperSummationFromRatio: monic normalization of r failed: %w", err)
	}
	if lcR != nil && !lcR.IsZero() && !lcR.IsOne() {
		scale := NewPolyOverFieldConst(lcR.Inv())
		s = s.Mul(scale)
		t = t.Mul(scale)
	}
	r = rMonic

	sMinusR := s.Sub(r)
	m := max(r.Degree()-1, sMinusR.Degree())
	delta := rationalZero
	if m >= 0 {
		delta = getCoefficientForNonlinear(sMinusR, m).Simplify()
	}

	degTMinusM := t.Degree() - m
	deltaInt, deltaIsNat := azNonNegativeInt(delta)

	e := degTMinusM
	if !(r.Degree()-1 < sMinusR.Degree() || !deltaIsNat) {
		if degTMinusM == deltaInt {
			return &GosperSummationResult{HasSolution: false}, nil
		}
		e = max(degTMinusM, deltaInt)
	}
	if e < 0 {
		return &GosperSummationResult{HasSolution: false}, nil
	}

	U, ok, err := gosperSolveLinearEquationShift(r, s, t, e)
	if err != nil {
		return nil, err
	}
	if !ok || U == nil || U.IsZero() {
		return &GosperSummationResult{HasSolution: false}, nil
	}

	g, err := PolyGCD(U, V)
	if err != nil {
		return nil, fmt.Errorf("GosperSummationFromRatio: gcd(U,V) failed: %w", err)
	}
	g = normalizePolyOverFieldInput(g)
	u, remU, err := PolyDivide(U, g)
	if err != nil || !remU.IsZero() {
		return nil, fmt.Errorf("GosperSummationFromRatio: exact division U/g failed")
	}
	v, remV, err := PolyDivide(V, g)
	if err != nil || !remV.IsZero() {
		return nil, fmt.Errorf("GosperSummationFromRatio: exact division V/g failed")
	}
	vMonic, lcV, err := PolyMonic(v)
	if err != nil {
		return nil, fmt.Errorf("GosperSummationFromRatio: monic normalization of V failed: %w", err)
	}
	if lcV != nil && !lcV.IsZero() && !lcV.IsOne() {
		u = u.Mul(NewPolyOverFieldConst(lcV.Inv()))
	}
	v = vMonic

	return &GosperSummationResult{
		U:           normalizePolyOverFieldInput(u),
		V:           normalizePolyOverFieldInput(v),
		HasSolution: true,
	}, nil
}

// GosperSummationForRationalTerm computes f such that E(f)-f = g for a rational
// term g(x), when Gosper's algorithm succeeds.
func GosperSummationForRationalTerm(g *RationalFunc, varName string) (*RationalFunc, bool, error) {
	if g == nil || g.IsZero() {
		return rationalZero, true, nil
	}
	if varName == "" {
		return nil, false, fmt.Errorf("GosperSummationForRationalTerm: empty variable name")
	}

	xRF := NewRationalFunc(NewPolyVar(varName), polyOne)
	shift := xRF.Add(rationalOne)
	Eg := substituteVarInRationalFunc(g, varName, shift).Simplify()
	if Eg == nil || Eg.IsZero() {
		return nil, false, fmt.Errorf("GosperSummationForRationalTerm: shifted term is zero")
	}

	// A term c that does not depend on the variable has the ratio 1, whose polynomials carry no
	// main variable for MCA Algorithm 23.25 to work in. Its sum is c*x: E(c*x) - c*x = c
	// (Ferratica-3cyz1).
	if Eg.Sub(g).Simplify().IsZero() {
		return g.Mul(xRF).Simplify(), true, nil
	}

	sigma := Eg.Div(g).Simplify()
	if sigma == nil || sigma.IsZero() {
		return nil, false, fmt.Errorf("GosperSummationForRationalTerm: term ratio is zero")
	}

	a := RationalFuncToPolyOverField(NewRationalFunc(sigma.Num, polyOne), varName)
	b := RationalFuncToPolyOverField(NewRationalFunc(sigma.Den, polyOne), varName)

	res, err := GosperSummationFromRatio(a, b)
	if err != nil {
		return nil, false, err
	}
	if !res.HasSolution {
		return nil, false, nil
	}

	uRF, err := polyOverFieldToRationalFuncMultivariate(res.U)
	if err != nil {
		return nil, false, fmt.Errorf("GosperSummationForRationalTerm: convert U failed: %w", err)
	}
	vRF, err := polyOverFieldToRationalFuncMultivariate(res.V)
	if err != nil {
		return nil, false, fmt.Errorf("GosperSummationForRationalTerm: convert V failed: %w", err)
	}
	tau := uRF.Div(vRF).Simplify()
	f := tau.Mul(g).Simplify()

	Ef := substituteVarInRationalFunc(f, varName, shift).Simplify()
	if !Ef.Sub(f).Sub(g).Simplify().IsZero() {
		return nil, false, fmt.Errorf("GosperSummationForRationalTerm: verification failed")
	}
	return f, true, nil
}

func gosperPrepareRatioInput(a, b *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)

	if b == nil || b.IsZero() {
		return nil, nil, fmt.Errorf("Gosper: b must be non-zero")
	}
	if a == nil || a.IsZero() {
		return nil, nil, fmt.Errorf("Gosper: a must be non-zero")
	}
	if a.Var == "" {
		a.Var = b.Var
	}
	if b.Var == "" {
		b.Var = a.Var
	}
	if a.Var == "" || b.Var == "" {
		return nil, nil, fmt.Errorf("Gosper: failed to determine main variable")
	}
	if a.Var != b.Var {
		return nil, nil, fmt.Errorf("Gosper: variable mismatch a=%q b=%q", a.Var, b.Var)
	}

	varName := a.Var
	if polyOverFieldCoeffDependsOnVar(a, varName) || polyOverFieldCoeffDependsOnVar(b, varName) {
		return nil, nil, fmt.Errorf("Gosper: coefficients must lie in F and not depend on %q", varName)
	}

	// b is made monic by dividing BOTH a and b by its leading coefficient: the algorithm works on
	// the ratio a/b, and dropping lc(b) alone doubled the ratio of 2*k+1, (2*k+3)/(2*k+1), so the
	// result failed its verification (Ferratica-3cyz1).
	a, b, err := gosperMonicDenominator(a, b)
	if err != nil {
		return nil, nil, fmt.Errorf("Gosper: monic normalization of b failed: %w", err)
	}

	g, err := PolyGCD(a, b)
	if err != nil {
		return nil, nil, fmt.Errorf("Gosper: gcd(a,b) failed: %w", err)
	}
	if g != nil && g.Degree() > 0 {
		aQ, aRem, err := PolyDivide(a, g)
		if err != nil || !aRem.IsZero() {
			return nil, nil, fmt.Errorf("Gosper: failed dividing a by gcd")
		}
		bQ, bRem, err := PolyDivide(b, g)
		if err != nil || !bRem.IsZero() {
			return nil, nil, fmt.Errorf("Gosper: failed dividing b by gcd")
		}
		a, b, err = gosperMonicDenominator(aQ, bQ)
		if err != nil {
			return nil, nil, fmt.Errorf("Gosper: monic normalization of b after gcd failed: %w", err)
		}
	}

	return normalizePolyOverFieldInput(a), normalizePolyOverFieldInput(b), nil
}

// gosperMonicDenominator divides a and b by the leading coefficient of b, which leaves a/b
// unchanged and makes b monic.
func gosperMonicDenominator(a, b *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	bMonic, lc, err := PolyMonic(b)
	if err != nil {
		return nil, nil, err
	}
	if lc != nil && !lc.IsZero() && !lc.IsOne() {
		a = a.Mul(NewPolyOverFieldConst(lc.Inv()))
	}
	return normalizePolyOverFieldInput(a), normalizePolyOverFieldInput(bMonic), nil
}

func gosperShiftPolyByInt(p *PolyOverField, k int) (*PolyOverField, error) {
	return gosperShiftPolyByRF(p, NewRationalConst(big.NewRat(int64(k), 1)))
}

func gosperShiftPolyByRF(p *PolyOverField, shift *RationalFunc) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	varName := p.Var
	if varName == "" {
		return p, nil
	}
	if shift == nil {
		shift = rationalZero
	}

	result := NewPolyOverFieldZero()
	addShiftedTerm := func(coeff *RationalFunc, exp int) {
		if coeff == nil || coeff.IsZero() {
			return
		}
		for j := 0; j <= exp; j++ {
			bin := new(big.Int).Binomial(int64(exp), int64(j))
			binRF := NewRationalConst(new(big.Rat).SetInt(bin))
			shiftPow := rationalFuncPow(shift, exp-j)
			termCoeff := coeff.Mul(binRF).Mul(shiftPow).Simplify()
			if termCoeff.IsZero() {
				continue
			}
			if j == 0 {
				result = result.Add(NewPolyOverFieldConst(termCoeff))
			} else {
				result = result.Add(NewPolyOverFieldMonomial(varName, termCoeff, j))
			}
		}
	}

	if p.Const != nil && !p.Const.IsZero() {
		addShiftedTerm(p.Const, 0)
	}
	for t := p.Head; t != nil; t = t.Next {
		addShiftedTerm(t.Coeff, t.Exp)
	}
	return normalizePolyOverFieldInput(result), nil
}

func gosperFallingShiftProduct(p *PolyOverField, n int) (*PolyOverField, error) {
	if n <= 0 {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	out := NewPolyOverFieldConst(rationalOne)
	for i := 0; i < n; i++ {
		f, err := gosperShiftPolyByInt(p, -i)
		if err != nil {
			return nil, err
		}
		out = out.Mul(f)
	}
	return normalizePolyOverFieldInput(out), nil
}

func gosperSolveLinearEquationShift(r, s, t *PolyOverField, degBound int) (*PolyOverField, bool, error) {
	if degBound < 0 {
		return nil, false, nil
	}
	baseVar := azMainVar(r, s, t)
	if baseVar == "" {
		return nil, false, fmt.Errorf("gosperSolveLinearEquationShift: failed to determine main variable")
	}

	unknowns := degBound + 1
	basis := make([]*PolyOverField, unknowns)
	maxDeg := t.Degree()
	for k := 0; k <= degBound; k++ {
		xPowK := azPowVar(baseVar, k)
		exPowK, err := gosperShiftPolyByInt(xPowK, 1)
		if err != nil {
			return nil, false, err
		}
		term := r.Mul(exPowK).Sub(s.Mul(xPowK))
		basis[k] = normalizePolyOverFieldInput(term)
		maxDeg = max(maxDeg, term.Degree())
	}

	activeDegs := make([]int, 0, maxDeg+1)
	for deg := 0; deg <= maxDeg; deg++ {
		rhs := getCoefficientForNonlinear(t, deg)
		if rhs != nil && !rhs.IsZero() {
			activeDegs = append(activeDegs, deg)
			continue
		}
		for k := 0; k <= degBound; k++ {
			c := getCoefficientForNonlinear(basis[k], deg)
			if c != nil && !c.IsZero() {
				activeDegs = append(activeDegs, deg)
				break
			}
		}
	}
	if len(activeDegs) == 0 {
		return nil, false, nil
	}

	keptCols := make([]int, 0, unknowns)
	for k := 0; k <= degBound; k++ {
		informative := false
		for _, deg := range activeDegs {
			c := getCoefficientForNonlinear(basis[k], deg)
			if c != nil && !c.IsZero() {
				informative = true
				break
			}
		}
		if informative {
			keptCols = append(keptCols, k)
		}
	}
	if len(keptCols) == 0 {
		return nil, false, nil
	}

	aug := NewRFMatrix(len(activeDegs), len(keptCols)+1)
	for row, deg := range activeDegs {
		for col, k := range keptCols {
			aug.Set(row, col, getCoefficientForNonlinear(basis[k], deg))
		}
		aug.Set(row, len(keptCols), getCoefficientForNonlinear(t, deg))
	}

	solution, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		return nil, false, nil
	}

	fullSolution := make([]*RationalFunc, unknowns)
	for i := range fullSolution {
		fullSolution[i] = rationalZero
	}
	for i, k := range keptCols {
		if i < len(solution) && solution[i] != nil {
			fullSolution[k] = solution[i]
		}
	}

	U := NewPolyOverFieldZero()
	for k, coeff := range fullSolution {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		U = U.Add(NewPolyOverFieldMonomial(baseVar, coeff, k))
	}
	U = normalizePolyOverFieldInput(U)
	if U.IsZero() {
		return nil, false, nil
	}

	EU, err := gosperShiftPolyByInt(U, 1)
	if err != nil {
		return nil, false, err
	}
	check := r.Mul(EU).Sub(s.Mul(U)).Sub(t)
	if !check.IsZero() {
		return nil, false, nil
	}
	return U, true, nil
}
