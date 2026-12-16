package polynomial

import (
	"fmt"
	"math"
)

// LimitedIntegrateSolution holds the complete solution of a limited integration problem.
type LimitedIntegrateSolution struct {
	// V is the solution polynomial such that f = DV + c_1*w_1 + ... + c_m*w_m
	V *PolyOverField

	// Coeffs are the constants c_1, ..., c_m
	Coeffs []*RationalFunc

	// HasSolution indicates whether a solution was found
	HasSolution bool
}

// LimitedIntegrate solves the limited integration problem:
// Given f, w_1, ..., w_m ∈ k(t), find v ∈ k(t) and c_1, ..., c_m ∈ Const(k)
// such that f = Dv + c_1*w_1 + ... + c_m*w_m.
//
// This combines LimitedIntegrateReduce (which sets up the polynomial problem)
// with RischDEParametric (which solves the parametric differential equation).
//
// Parameters:
//   - fNum, fDen: numerator and denominator of f ∈ k(t)
//   - wNums, wDens: numerators and denominators of w_1, ..., w_m ∈ k(t)
//   - D: the derivation operator
//   - fieldVar: the main variable name (e.g., "t")
//
// Returns the solution v and coefficients c_i. HasSolution = false is returned only when the
// parametric Risch DE proved that the reduced polynomial equation has no solution of degree <= N
// (Bronstein Theorem 7.2.1: N bounds deg(p) when S_1^irr = S^irr). Every other failure is an
// error wrapping ErrRischDEUndecided (Ferratica-vut4j): S_1^irr != S^irr leaves the
// polynomial problem without a degree bound, and a solution p not divisible by H gives a v that
// V (a polynomial) cannot represent; neither is a proof that no solution exists.
func LimitedIntegrate(
	fNum, fDen *PolyOverField,
	wNums, wDens []*PolyOverField,
	D *DiffOperator,
	fieldVar string,
) (*LimitedIntegrateSolution, error) {
	// Step 1: Reduce to polynomial form
	reduced, err := LimitedIntegrateReduce(fNum, fDen, wNums, wDens, D)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrate: reduction failed: %w", err)
	}

	// Step 2: If special factors don't match, we can't solve as a polynomial problem
	if !reduced.AllSpecialIrreduciblesMatch {
		return nil, rdeUndecidedError("LimitedIntegrate: S_1^irr != S^irr, so the polynomial reduction has no degree bound")
	}

	// Step 3: Solve the reduced equation
	//
	//	A*Dp + B*p = G + c_1*V_1 + ... + c_m*V_m
	//
	// directly with RischDEParametric(a=A, b=B, g=G, cList=V), which matches its
	// contract a*Dy + b*y = g + Σ c_i*w_i.
	//
	// Special case m=0: this is the non-parametric equation A*Dp + B*p = G.
	if len(reduced.V) == 0 {
		// Solve A*Dp + B*p = G directly using RischDEParametric with empty cList
		p, _, hasSol, err := RischDEParametric(reduced.A, reduced.B, reduced.G, nil, D, fieldVar, reduced.N, nil)
		if err != nil {
			return nil, fmt.Errorf("LimitedIntegrate: RischDEParametric failed: %w", err)
		}
		if !hasSol {
			return &LimitedIntegrateSolution{HasSolution: false}, nil
		}

		// v = p / H
		v, rem, err := PolyDivide(p, reduced.H)
		if err != nil || !rem.IsZero() {
			return nil, rdeUndecidedError("LimitedIntegrate: v = p/H is not a polynomial (p = %v, H = %v)", p, reduced.H)
		}

		return &LimitedIntegrateSolution{
			V:           v,
			Coeffs:      nil,
			HasSolution: true,
		}, nil
	}

	// For the full parametric case with m > 0:
	// Solve A*Dp + B*p = G + sum(c_i * V_i) directly using RischDEParametric
	p, coeffs, hasSol, err := RischDEParametric(reduced.A, reduced.B, reduced.G, reduced.V, D, fieldVar, reduced.N, nil)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrate: RischDEParametric failed: %w", err)
	}

	if !hasSol {
		return &LimitedIntegrateSolution{HasSolution: false}, nil
	}

	// v = p / H
	v, rem, err := PolyDivide(p, reduced.H)
	if err != nil || !rem.IsZero() {
		return nil, rdeUndecidedError("LimitedIntegrate: v = p/H is not a polynomial (p = %v, H = %v)", p, reduced.H)
	}

	return &LimitedIntegrateSolution{
		V:           v,
		Coeffs:      coeffs,
		HasSolution: true,
	}, nil
}

// LimitedIntegrateResult holds the output of LimitedIntegrateReduce.
//
// The result satisfies: for any solution v ∈ k(t), c_1, ..., c_m ∈ Const(k) of
// f = Dv + c_1*w_1 + ... + c_m*w_m, we have p = v*H ∈ k⟨t⟩ and the c_i satisfy
// A*Dp + B*p = G + c_1*V_1 + ... + c_m*V_m.
//
// If AllSpecialIrreduciblesMatch is true, then p ∈ k[t] with deg(p) ≤ N.
type LimitedIntegrateResult struct {
	// A, B are polynomials such that A*Dp + B*p = G + sum(c_i * V_i)
	A *PolyOverField
	B *PolyOverField

	// H is the "denominator" polynomial: p = v*H for any solution v
	H *PolyOverField

	// N is the degree bound on p when AllSpecialIrreduciblesMatch is true
	N int

	// G is the transformed f: G = A*H_n*f
	G *PolyOverField

	// V contains the transformed w_i: V_i = -A*H_n*w_i
	V []*PolyOverField

	// AllSpecialIrreduciblesMatch indicates whether S_1^irr = S^irr
	// (all irreducible special factors match across all denominators)
	AllSpecialIrreduciblesMatch bool
}

// LimitedIntegrateReduce reduces the limited integration problem to a polynomial problem.
//
// Given a derivation D on k(t) and f, w_1, ..., w_m ∈ k(t), this function returns
// (a, b, h, N, g, v_1, ..., v_m) such that for any solution v ∈ k(t), c_1, ..., c_m ∈ C
// of f = Dv + c_1*w_1 + ... + c_m*w_m:
//   - p = v*h ∈ k⟨t⟩
//   - p and the c_i satisfy: a*Dp + b*p = g + c_1*v_1 + ... + c_m*v_m
//
// Furthermore, if S_1^irr = S^irr (all special factors share the same irreducibles),
// then p ∈ k[t] and deg(p) ≤ N.
//
// This implements the algorithm from Bronstein Section 7.2 (page 248).
//
// Parameters:
//   - fNum, fDen: numerator and denominator of f ∈ k(t)
//   - wNums, wDens: numerators and denominators of w_1, ..., w_m ∈ k(t)
//   - D: the derivation operator
//
// For polynomials, pass the polynomial as fNum and constant 1 as fDen.
func LimitedIntegrateReduce(
	fNum, fDen *PolyOverField,
	wNums, wDens []*PolyOverField,
	D *DiffOperator,
) (*LimitedIntegrateResult, error) {
	if D == nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: DiffOperator must not be nil")
	}
	if len(wNums) != len(wDens) {
		return nil, fmt.Errorf("LimitedIntegrateReduce: wNums and wDens must have same length")
	}

	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)
	if fDen.IsZero() {
		return nil, fmt.Errorf("LimitedIntegrateReduce: denominator of f cannot be zero")
	}

	m := len(wNums)

	// Step 1: (d_n, d_s) <- SplitFactor(denominator(f), D)
	dN, dS, err := SplitFactor(fDen, D)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: SplitFactor(fDen) failed: %w", err)
	}

	// Step 2: for i <- 1 to m do (e_n,i, e_s,i) <- SplitFactor(denominator(w_i), D)
	eNs := make([]*PolyOverField, m)
	eSs := make([]*PolyOverField, m)
	for i := 0; i < m; i++ {
		wDens[i] = normalizePolyOverFieldInput(wDens[i])
		if wDens[i].IsZero() {
			return nil, fmt.Errorf("LimitedIntegrateReduce: denominator of w_%d cannot be zero", i+1)
		}
		eN, eS, err := SplitFactor(wDens[i], D)
		if err != nil {
			return nil, fmt.Errorf("LimitedIntegrateReduce: SplitFactor(wDens[%d]) failed: %w", i, err)
		}
		eNs[i] = eN
		eSs[i] = eS
	}

	// Step 3: c <- lcm(d_n, e_n,1, ..., e_n,m)
	normalParts := make([]*PolyOverField, 1+m)
	normalParts[0] = dN
	copy(normalParts[1:], eNs)
	c, err := PolyLCMList(normalParts)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: PolyLCMList failed: %w", err)
	}

	// Step 4: h_n <- gcd(c, dc/dt)
	// dc/dt is the formal derivative of c with respect to t
	dcdt, err := c.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: Differentiate(c) failed: %w", err)
	}
	hN, err := PolyGCD(c, dcdt)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: PolyGCD(c, dc/dt) failed: %w", err)
	}

	// Step 5: a <- h_n, b <- -Dh_n, N <- 0
	a := hN
	DhN, err := D.DerivPolyOverField(hN)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: D(h_n) failed: %w", err)
	}
	b := DhN.Neg()
	N := 0

	// Step 6: Check if S_1^irr = S^irr
	// For a first pass, we check if all special parts are units (degree 0).
	// This is a conservative check - if all d_s, e_s,i have degree 0,
	// then there are no special factors and the condition is trivially satisfied.
	allSpecialIrreduciblesMatch := checkAllSpecialAreUnits(dS, eSs)

	var hS *PolyOverField
	if allSpecialIrreduciblesMatch {
		// h_s <- lcm(d_s, e_s,1, ..., e_s,m)
		specialParts := make([]*PolyOverField, 1+m)
		specialParts[0] = dS
		copy(specialParts[1:], eSs)
		hS, err = PolyLCMList(specialParts)
		if err != nil {
			return nil, fmt.Errorf("LimitedIntegrateReduce: PolyLCMList(special) failed: %w", err)
		}

		// a <- h_n * h_s
		a = hN.Mul(hS)

		// b <- -Dh_n - h_n * Dh_s / h_s
		DhS, err := D.DerivPolyOverField(hS)
		if err != nil {
			return nil, fmt.Errorf("LimitedIntegrateReduce: D(h_s) failed: %w", err)
		}
		// h_n * Dh_s / h_s (exact division)
		hNDhS := hN.Mul(DhS)
		quotient, rem, err := PolyDivide(hNDhS, hS)
		if err != nil {
			return nil, fmt.Errorf("LimitedIntegrateReduce: division h_n*Dh_s/h_s failed: %w", err)
		}
		if !rem.IsZero() {
			// This shouldn't happen in theory
			return nil, fmt.Errorf("LimitedIntegrateReduce: h_n*Dh_s/h_s not exact")
		}
		b = DhN.Neg().Sub(quotient)

		// mu <- min(nu_inf(f), nu_inf(w_1), ..., nu_inf(w_m))
		// For rational functions, nu_inf(num/den) = deg(den) - deg(num)
		muF := RationalFuncValuationAtInfinity(fNum, fDen)
		mu := muF
		for i := 0; i < m; i++ {
			wNums[i] = normalizePolyOverFieldInput(wNums[i])
			muW := RationalFuncValuationAtInfinity(wNums[i], wDens[i])
			if muW < mu {
				mu = muW
			}
		}

		// delta(t) = deg(Dt)
		// We need to compute Dt where t is the main variable
		varName := getVarName(fNum, fDen, wNums, wDens)
		deltaT := 0
		if varName != "" {
			tPoly := NewPolyOverFieldVar(varName)
			Dt, err := D.DerivPolyOverField(tPoly)
			if err == nil && !Dt.IsZero() {
				deltaT = Dt.Degree()
			}
		}

		// N <- deg(h_n) + deg(h_s) + max(0, 1 - delta(t) - mu)
		degHn := hN.Degree()
		degHs := hS.Degree()
		extra := 1 - deltaT - mu
		if extra < 0 {
			extra = 0
		}
		// Guard against overflow when mu is MaxInt
		if mu == math.MaxInt {
			extra = 0
		}
		N = degHn + degHs + extra
	}

	// Step 7: Compute output values
	// g = a * h_n * f = a * h_n * (fNum / fDen)
	// Since we're working with polynomials, we compute a * h_n * fNum
	// and the implicit denominator is fDen
	aHn := a.Mul(hN)

	// For the algorithm, we want G = a * h_n * f where f = fNum/fDen
	// We multiply: G_num = a * h_n * fNum, G_den = fDen
	// But the algorithm returns polynomials, so we need to clear denominators.
	// Actually, looking at the algorithm more carefully:
	// return (a, b, a, N, a*h_n*f, -a*h_n*w_1, ..., -a*h_n*w_m)
	// The "h" returned is just "a" (which is h_n or h_n*h_s).
	// g = a * h_n * f means we scale f by a*h_n.

	// Since f = fNum/fDen, we have a*h_n*f = (a*h_n*fNum)/fDen
	// For this to be a polynomial, a*h_n must be divisible by fDen.
	// In the algorithm, a contains the lcm of all normal parts, so this should work.

	// Let's compute G = (a * h_n * fNum) / fDen
	gNumerator := aHn.Mul(fNum)
	G, rem, err := PolyDivide(gNumerator, fDen)
	if err != nil {
		return nil, fmt.Errorf("LimitedIntegrateReduce: division for G failed: %w", err)
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("LimitedIntegrateReduce: invariant violation, (a*h_n*fNum)/fDen not exact")
	}

	// V_i = -a * h_n * w_i = -(a * h_n * wNums[i]) / wDens[i]
	V := make([]*PolyOverField, m)
	for i := 0; i < m; i++ {
		wNums[i] = normalizePolyOverFieldInput(wNums[i])
		vNumerator := aHn.Mul(wNums[i]).Neg()
		vi, rem, err := PolyDivide(vNumerator, wDens[i])
		if err != nil {
			return nil, fmt.Errorf("LimitedIntegrateReduce: division for V_%d failed: %w", i+1, err)
		}
		if !rem.IsZero() {
			return nil, fmt.Errorf("LimitedIntegrateReduce: invariant violation, V_%d exact division failed", i+1)
		}
		V[i] = vi
	}

	return &LimitedIntegrateResult{
		A:                           a,
		B:                           b,
		H:                           a, // h = a in the algorithm
		N:                           N,
		G:                           G,
		V:                           V,
		AllSpecialIrreduciblesMatch: allSpecialIrreduciblesMatch,
	}, nil
}

// checkAllSpecialAreUnits returns true when all special irreducible factor sets match.
// This implements the S_1^irr = S^irr check via irreducible-set comparison.
func checkAllSpecialAreUnits(dS *PolyOverField, eSs []*PolyOverField) bool {
	dSet, ok := specialIrreducibleSet(dS)
	if !ok {
		return allSpecialAreUnitsFallback(dS, eSs)
	}
	for _, eS := range eSs {
		eSet, eOK := specialIrreducibleSet(eS)
		if !eOK {
			return allSpecialAreUnitsFallback(dS, eSs)
		}
		if !equalStringSets(dSet, eSet) {
			return false
		}
	}
	return true
}

func allSpecialAreUnitsFallback(dS *PolyOverField, eSs []*PolyOverField) bool {
	if dS != nil && dS.Degree() > 0 {
		return false
	}
	for _, eS := range eSs {
		if eS != nil && eS.Degree() > 0 {
			return false
		}
	}
	return true
}

func specialIrreducibleSet(p *PolyOverField) (map[string]struct{}, bool) {
	set := make(map[string]struct{})
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() || p.Degree() <= 0 {
		return set, true
	}

	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, false
	}
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f.IsZero() || f.Degree() <= 0 {
			continue
		}
		monic, _, err := PolyMonic(f)
		if err != nil {
			return nil, false
		}
		set[monic.String()] = struct{}{}
	}
	return set, true
}

func equalStringSets(a, b map[string]struct{}) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if _, ok := b[k]; !ok {
			return false
		}
	}
	return true
}

// getVarName extracts the main variable name from the inputs.
func getVarName(fNum, fDen *PolyOverField, wNums, wDens []*PolyOverField) string {
	if fNum != nil && fNum.Var != "" {
		return fNum.Var
	}
	if fDen != nil && fDen.Var != "" {
		return fDen.Var
	}
	for _, w := range wNums {
		if w != nil && w.Var != "" {
			return w.Var
		}
	}
	for _, w := range wDens {
		if w != nil && w.Var != "" {
			return w.Var
		}
	}
	return ""
}
