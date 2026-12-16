package polynomial

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"
)

// azDenominatorMultipleResult stores intermediate data from Algorithm 22.14.
type azDenominatorMultipleResult struct {
	V         *PolyOverField // Monic multiple of any possible denominator v.
	Resultant *PolyOverField // R(y) = res_x(b, a-y b')
	ParamVar  string         // The parameter variable name used for R.
	BPrime    *PolyOverField // Formal derivative b' with respect to x.
}

type azHyperexpSolveResult struct {
	U           *PolyOverField
	V           *PolyOverField
	HasSolution bool
}

type azDenominatorMultiplePrep struct {
	A         *PolyOverField
	B         *PolyOverField
	BPrime    *PolyOverField
	Resultant *PolyOverField
	ParamVar  string
	Roots     []int
	MaxRoot   int
}

// azComputeDenominatorMultiple implements Keith Chapter 22, Algorithm 22.14.
//
// Input: coprime a,b in F[x], b != 0 monic.
// Output: monic V such that any denominator v of a rational solution to
// buv' - bu'v + auv = bv^2 divides V.
func azComputeDenominatorMultiple(a, b *PolyOverField) (*azDenominatorMultipleResult, error) {
	prep, err := azPrepareDenominatorMultipleInputs(a, b)
	if err != nil {
		return nil, err
	}
	V := NewPolyOverFieldConst(rationalOne)
	if prep.MaxRoot == 0 {
		return &azDenominatorMultipleResult{
			V:         V,
			Resultant: prep.Resultant,
			ParamVar:  prep.ParamVar,
			BPrime:    prep.BPrime,
		}, nil
	}
	// Theorem 22.15 optimization: only positive integral roots i of R can
	// contribute nontrivial gcd factors H_i.
	for _, i := range prep.Roots {
		iRF := NewRationalConst(big.NewRat(int64(i), 1))
		aMinusIBPrime := prep.A.Sub(prep.BPrime.Mul(NewPolyOverFieldConst(iRF)))
		Hi, err := PolyGCD(prep.B, aMinusIBPrime)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultiple: gcd for i=%d failed: %w", i, err)
		}
		Hi = normalizePolyOverFieldInput(Hi)
		if Hi.IsZero() || Hi.Degree() <= 0 {
			continue
		}
		Hi, _, err = PolyMonic(Hi)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultiple: monic normalization of H_%d failed: %w", i, err)
		}
		HiPow, err := polyPow(Hi, i)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultiple: H_%d^%d failed: %w", i, i, err)
		}
		V = V.Mul(HiPow)
	}
	V, _, err = PolyMonic(V)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: final monic normalization failed: %w", err)
	}
	return &azDenominatorMultipleResult{
		V:         normalizePolyOverFieldInput(V),
		Resultant: prep.Resultant,
		ParamVar:  prep.ParamVar,
		BPrime:    prep.BPrime,
	}, nil
}

func azPrepareDenominatorMultipleInputs(a, b *PolyOverField) (*azDenominatorMultiplePrep, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if b == nil || b.IsZero() {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: b must be non-zero")
	}
	if a == nil {
		a = NewPolyOverFieldZero()
	}
	if a.Var == "" {
		a.Var = b.Var
	}
	if b.Var == "" {
		b.Var = a.Var
	}
	if a.Var != b.Var {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: variable mismatch a=%q b=%q", a.Var, b.Var)
	}

	// Normalize b to monic.
	bMonic, _, err := PolyMonic(b)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: monic normalization failed: %w", err)
	}
	b = normalizePolyOverFieldInput(bMonic)

	// Ensure coprime input by dividing out gcd(a,b) if needed.
	g, err := PolyGCD(a, b)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: gcd(a,b) failed: %w", err)
	}
	if g != nil && g.Degree() > 0 {
		aQ, aRem, err := PolyDivide(a, g)
		if err != nil || !aRem.IsZero() {
			return nil, fmt.Errorf("azComputeDenominatorMultiple: failed to divide a by gcd")
		}
		bQ, bRem, err := PolyDivide(b, g)
		if err != nil || !bRem.IsZero() {
			return nil, fmt.Errorf("azComputeDenominatorMultiple: failed to divide b by gcd")
		}
		a = aQ
		b = bQ
		b, _, err = PolyMonic(b)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultiple: monic normalization after gcd failed: %w", err)
		}
	}

	// Compute b' (formal derivative with respect to x).
	bPrime, err := b.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: derivative of b failed: %w", err)
	}

	// Build R(y) = res_x(b, a - y b').
	paramVar := generateUniqueVarName(a, b, "y")
	yRF := NewRationalFunc(NewPolyVar(paramVar), polyOne)
	aMinusYBPrime := a.Sub(bPrime.Mul(NewPolyOverFieldConst(yRF)))

	rxy, err := Resultant(b, aMinusYBPrime)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: resultant failed: %w", err)
	}
	R, err := convertToZPoly(rxy, paramVar)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: convert resultant to parameter polynomial failed: %w", err)
	}
	R = normalizePolyOverFieldInput(R)

	// d = max{i ∈ N : R(i)=0}. If d=0, return V=1.
	roots, err := azPositiveIntegerRoots(R)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultiple: integer-root extraction failed: %w", err)
	}
	maxRoot := 0
	for _, rt := range roots {
		if rt > maxRoot {
			maxRoot = rt
		}
	}
	return &azDenominatorMultiplePrep{
		A:         a,
		B:         b,
		BPrime:    bPrime,
		Resultant: R,
		ParamVar:  paramVar,
		Roots:     roots,
		MaxRoot:   maxRoot,
	}, nil
}

// azComputeDenominatorMultipleVariant2222 implements MCA/Keith Algorithm 22.22.
// It iterates H_i = gcd(b_{i-1}, a_{i-1} - b'_{i-1}) up to d=max{i>=1:R(i)=0}.
func azComputeDenominatorMultipleVariant2222(a, b *PolyOverField) (*azDenominatorMultipleResult, error) {
	prep, err := azPrepareDenominatorMultipleInputs(a, b)
	if err != nil {
		return nil, err
	}
	V := NewPolyOverFieldConst(rationalOne)
	if prep.MaxRoot == 0 {
		return &azDenominatorMultipleResult{
			V:         V,
			Resultant: prep.Resultant,
			ParamVar:  prep.ParamVar,
			BPrime:    prep.BPrime,
		}, nil
	}
	aCurr := prep.A
	bCurr := prep.B
	for i := 1; i <= prep.MaxRoot; i++ {
		bCurrPrime, err := bCurr.Differentiate()
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: b_%d derivative failed: %w", i-1, err)
		}
		aMinusBCurrPrime := aCurr.Sub(bCurrPrime)
		Hi, err := PolyGCD(bCurr, aMinusBCurrPrime)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: gcd for i=%d failed: %w", i, err)
		}
		Hi = normalizePolyOverFieldInput(Hi)
		if Hi.IsZero() {
			Hi = NewPolyOverFieldConst(rationalOne)
		}
		Hi, _, err = PolyMonic(Hi)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: monic normalization of H_%d failed: %w", i, err)
		}
		nextA, remA, err := PolyDivide(aMinusBCurrPrime, Hi)
		if err != nil || !remA.IsZero() {
			return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: exact division a_%d/H_%d failed", i, i)
		}
		nextB, remB, err := PolyDivide(bCurr, Hi)
		if err != nil || !remB.IsZero() {
			return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: exact division b_%d/H_%d failed", i, i)
		}
		nextB, _, err = PolyMonic(nextB)
		if err != nil {
			return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: monic normalization of b_%d failed: %w", i, err)
		}
		if Hi.Degree() > 0 {
			HiPow, err := polyPow(Hi, i)
			if err != nil {
				return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: H_%d^%d failed: %w", i, i, err)
			}
			V = V.Mul(HiPow)
		}
		aCurr = normalizePolyOverFieldInput(nextA)
		bCurr = normalizePolyOverFieldInput(nextB)
	}
	V, _, err = PolyMonic(V)
	if err != nil {
		return nil, fmt.Errorf("azComputeDenominatorMultipleVariant2222: final monic normalization failed: %w", err)
	}
	// Keep the same metadata shape as the 22.14 routine.
	return &azDenominatorMultipleResult{
		V:         normalizePolyOverFieldInput(V),
		Resultant: prep.Resultant,
		ParamVar:  prep.ParamVar,
		BPrime:    prep.BPrime,
	}, nil
}

func azComputeDenominatorMultipleWithMode(a, b *PolyOverField) (*azDenominatorMultipleResult, error) {
	mode := strings.ToLower(strings.TrimSpace(os.Getenv("BL_AZ_DENOMINATOR_MODE")))
	switch mode {
	case "", "22.14", "default":
		return azComputeDenominatorMultiple(a, b)
	case "22.22", "variant":
		return azComputeDenominatorMultipleVariant2222(a, b)
	case "parity", "check":
		main, err := azComputeDenominatorMultiple(a, b)
		if err != nil {
			return nil, err
		}
		variant, err := azComputeDenominatorMultipleVariant2222(a, b)
		if err != nil {
			return nil, err
		}
		if !main.V.Sub(variant.V).IsZero() {
			return nil, fmt.Errorf("azComputeDenominatorMultipleWithMode: 22.14/22.22 mismatch: V14=%s V22=%s", main.V, variant.V)
		}
		return main, nil
	default:
		return nil, fmt.Errorf("azComputeDenominatorMultipleWithMode: unknown BL_AZ_DENOMINATOR_MODE=%q", mode)
	}
}

func azPositiveIntegerRoots(p *PolyOverField) ([]int, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return nil, nil
	}

	rootSet := map[int]struct{}{}

	// First try an exact divisor-based integer-root search. When complete=true,
	// this already enumerates all positive integer roots and we can skip
	// expensive univariate factorization safely.
	if roots, complete := azPositiveIntegerRootsByDivisorSearchWithCompleteness(p); complete {
		return roots, nil
	} else {
		for _, r := range roots {
			rootSet[r] = struct{}{}
		}
	}

	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, err
	}
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f == nil || f.IsZero() {
			continue
		}

		// Fast path: exact root extraction from explicit linear factors.
		if f.Degree() == 1 {
			lc := getCoefficientForNonlinear(f, 1).Simplify()
			lcRat, ok := rationalFuncAsRat(lc)
			if !ok || lcRat == nil || lcRat.Sign() == 0 {
				continue
			}
			c := getCoefficientForNonlinear(f, 0).Simplify()
			cRat, ok := rationalFuncAsRat(c)
			if !ok || cRat == nil {
				continue
			}

			root := new(big.Rat).Neg(cRat)
			root.Quo(root, lcRat)
			if !root.IsInt() || root.Sign() <= 0 || !root.Num().IsInt64() {
				continue
			}
			rootSet[int(root.Num().Int64())] = struct{}{}
			continue
		}

		// If factoring leaves higher-degree components unsplit, recover positive
		// integer roots via Rational Root Theorem candidates.
		for _, r := range azPositiveIntegerRootsByDivisorSearch(f) {
			rootSet[r] = struct{}{}
		}
	}

	if len(rootSet) == 0 {
		return nil, nil
	}
	roots := make([]int, 0, len(rootSet))
	for r := range rootSet {
		roots = append(roots, r)
	}
	sort.Ints(roots)
	return roots, nil
}

func azPositiveIntegerRootsByDivisorSearch(p *PolyOverField) []int {
	roots, _ := azPositiveIntegerRootsByDivisorSearchWithCompleteness(p)
	return roots
}

func azPositiveIntegerRootsByDivisorSearchWithCompleteness(p *PolyOverField) ([]int, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return nil, true
	}

	deg := p.Degree()
	coeffs := make([]*big.Rat, deg+1)
	for i := range coeffs {
		coeffs[i] = big.NewRat(0, 1)
	}
	setCoeff := func(exp int, rf *RationalFunc) bool {
		if exp < 0 || exp > deg {
			return false
		}
		if rf == nil || rf.IsZero() {
			coeffs[exp] = big.NewRat(0, 1)
			return true
		}
		rat, ok := rationalFuncAsRat(rf.Simplify())
		if !ok || rat == nil {
			return false
		}
		coeffs[exp] = new(big.Rat).Set(rat)
		return true
	}
	if !setCoeff(0, p.Const) {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !setCoeff(t.Exp, t.Coeff) {
			return nil, false
		}
	}

	// Deflate x^k factors (constant coefficient 0). Root 0 is not positive, but
	// deflation lets us recover positive roots in the remaining factor.
	for len(coeffs) > 1 && coeffs[0].Sign() == 0 {
		coeffs = coeffs[1:]
	}
	if len(coeffs) <= 1 {
		return nil, true
	}

	rootSet := make(map[int]struct{})

	// Probe a bounded window of small positive integers first. This catches
	// common roots even when exact divisor enumeration is unavailable.
	const maxProbe = int64(256)
	for i := int64(1); i <= maxProbe; i++ {
		cand := big.NewRat(i, 1)
		if evalPolyAtRat(coeffs, cand).Sign() == 0 {
			rootSet[int(i)] = struct{}{}
		}
	}

	// Integer roots divide the constant term after clearing denominators.
	denLCM := big.NewInt(1)
	for _, c := range coeffs {
		if c == nil {
			continue
		}
		denLCM = lcmBigInt(denLCM, c.Denom())
	}
	scaledConst := new(big.Rat).Mul(coeffs[0], new(big.Rat).SetInt(denLCM))
	complete := false
	if scaledConst.IsInt() {
		constantAbs := new(big.Int).Abs(scaledConst.Num())
		if constantAbs.Sign() != 0 && constantAbs.IsInt64() {
			divisors := positiveDivisorsInt64(constantAbs.Int64())
			for _, d := range divisors {
				if d <= 0 {
					continue
				}
				cand := big.NewRat(d, 1)
				if evalPolyAtRat(coeffs, cand).Sign() == 0 {
					rootSet[int(d)] = struct{}{}
				}
			}
			complete = true
		}
	}
	if len(rootSet) == 0 {
		return nil, complete
	}
	roots := make([]int, 0, len(rootSet))
	for r := range rootSet {
		roots = append(roots, r)
	}
	sort.Ints(roots)
	return roots, complete
}

// azSolveHyperexponentialRationalPart implements Keith Chapter 22, Algorithm 22.19.
// It solves for coprime u,v in F[x], v monic, satisfying
// bu'v - buv' + auv = bv^2.
func azSolveHyperexponentialRationalPart(a, b *PolyOverField) (*azHyperexpSolveResult, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if b == nil || b.IsZero() {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: b must be non-zero")
	}

	denData, err := azComputeDenominatorMultipleWithMode(a, b)
	if err != nil {
		return nil, err
	}
	V := denData.V

	VPrime, err := V.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: V' failed: %w", err)
	}

	bV := b.Mul(V)
	bVPrimeMinusAV := b.Mul(VPrime).Sub(a.Mul(V))

	h, err := PolyGCD(bV, bVPrimeMinusAV)
	if err != nil {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: gcd(bV,bV'-aV) failed: %w", err)
	}
	h = normalizePolyOverFieldInput(h)

	r, remR, err := PolyDivide(bV, h)
	if err != nil || !remR.IsZero() {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: exact division r=bV/h failed")
	}
	s, remS, err := PolyDivide(bVPrimeMinusAV, h)
	if err != nil || !remS.IsZero() {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: exact division s=(bV'-aV)/h failed")
	}
	t := r.Mul(V)

	rMonic, lcR, err := PolyMonic(r)
	if err != nil {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: monic normalization of r failed: %w", err)
	}
	if lcR != nil && !lcR.IsZero() && !lcR.IsOne() {
		scale := NewPolyOverFieldConst(lcR.Inv())
		s = s.Mul(scale)
		t = t.Mul(scale)
	}
	r = rMonic

	m := max(r.Degree()-1, s.Degree())
	delta := rationalZero
	if m >= 0 {
		delta = getCoefficientForNonlinear(s, m).Simplify()
	}

	degtMinusM := t.Degree() - m
	deltaInt, deltaIsNonNegInt := azNonNegativeInt(delta)
	eps := degtMinusM
	if !(r.Degree()-1 < s.Degree() || !deltaIsNonNegInt || deltaInt > degtMinusM) {
		if degtMinusM == deltaInt {
			return &azHyperexpSolveResult{HasSolution: false}, nil
		}
		eps = max(degtMinusM, deltaInt)
	}
	if eps < 0 {
		return &azHyperexpSolveResult{HasSolution: false}, nil
	}

	U, ok, err := azSolveLinearEquationRUS(r, s, t, eps)
	if err != nil {
		return nil, err
	}
	if !ok || U == nil || U.IsZero() {
		return &azHyperexpSolveResult{HasSolution: false}, nil
	}

	g, err := PolyGCD(U, V)
	if err != nil {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: gcd(U,V) failed: %w", err)
	}
	g = normalizePolyOverFieldInput(g)
	u, remU, err := PolyDivide(U, g)
	if err != nil || !remU.IsZero() {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: exact division U/g failed")
	}
	v, remV, err := PolyDivide(V, g)
	if err != nil || !remV.IsZero() {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: exact division V/g failed")
	}
	vMonic, lcV, err := PolyMonic(v)
	if err != nil {
		return nil, fmt.Errorf("azSolveHyperexponentialRationalPart: monic normalization of v failed: %w", err)
	}
	if lcV != nil && !lcV.IsZero() && !lcV.IsOne() {
		u = u.Mul(NewPolyOverFieldConst(lcV.Inv()))
	}
	v = vMonic

	return &azHyperexpSolveResult{
		U:           normalizePolyOverFieldInput(u),
		V:           normalizePolyOverFieldInput(v),
		HasSolution: true,
	}, nil
}

func azSolveLinearEquationRUS(r, s, t *PolyOverField, degBound int) (*PolyOverField, bool, error) {
	if degBound < 0 {
		return nil, false, nil
	}
	baseVar := azMainVar(r, s, t)
	if baseVar == "" {
		return nil, false, fmt.Errorf("azSolveLinearEquationRUS: cannot determine main variable")
	}
	unknowns := degBound + 1

	basis := make([]*PolyOverField, unknowns)
	maxDeg := t.Degree()
	for k := 0; k <= degBound; k++ {
		xPowK := azPowVar(baseVar, k)
		term := s.Mul(xPowK).Neg() // -s*x^k
		if k > 0 {
			xPowKm1 := azPowVar(baseVar, k-1)
			kRF := NewRationalConst(big.NewRat(int64(k), 1))
			term = term.Add(r.Mul(xPowKm1).Mul(NewPolyOverFieldConst(kRF)))
		}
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
		// r*U' - s*U = t has no informative coefficient constraints in the
		// chosen degree window. Return unsolved and let caller fall back.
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

	fullSolution := make([]*RationalFunc, unknowns)
	for i := range fullSolution {
		fullSolution[i] = rationalZero
	}

	usedConstantRecurrence := false
	if solRat, handled, hasSolution := azSolveLinearEquationRUSConstant(r, s, t, degBound); handled {
		usedConstantRecurrence = true
		if !hasSolution {
			return nil, false, nil
		}
		for k, coeff := range solRat {
			if coeff != nil && coeff.Sign() != 0 {
				fullSolution[k] = NewRationalConst(coeff)
			}
		}
	}

	if !usedConstantRecurrence {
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
		for i, k := range keptCols {
			if i < len(solution) && solution[i] != nil {
				fullSolution[k] = solution[i]
			}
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

	UPrime, err := U.Differentiate()
	if err != nil {
		return nil, false, err
	}
	check := r.Mul(UPrime).Sub(s.Mul(U)).Sub(t)
	if !check.IsZero() {
		return nil, false, nil
	}
	return U, true, nil
}

// azSolveLinearEquationRUSConstant solves r*U' - s*U = t for polynomial U using
// coefficient recurrence when all polynomial coefficients lie in ℚ.
//
// Returns:
//   - handled=false when coefficients are not all rational constants or when a
//     free pivot appears (caller should fall back to general linear solving).
//   - handled=true, hasSolution=false when the recurrence proves inconsistency.
//   - handled=true, hasSolution=true with a concrete coefficient solution.
func azSolveLinearEquationRUSConstant(r, s, t *PolyOverField, degBound int) ([]*big.Rat, bool, bool) {
	rCoeff, ok := azPolyCoeffsAsRats(r)
	if !ok {
		return nil, false, false
	}
	sCoeff, ok := azPolyCoeffsAsRats(s)
	if !ok {
		return nil, false, false
	}
	tCoeff, ok := azPolyCoeffsAsRats(t)
	if !ok {
		return nil, false, false
	}

	dr := len(rCoeff) - 1
	ds := len(sCoeff) - 1
	m := max(dr-1, ds)
	if m < 0 {
		m = 0
	}

	u := make([]*big.Rat, degBound+1)
	for i := range u {
		u[i] = big.NewRat(0, 1)
	}

	// Descending-by-degree recurrence. At degree d = k+m, only u_j with j>=k
	// can contribute, so previously solved higher coefficients can be subtracted.
	for k := degBound; k >= 0; k-- {
		d := k + m
		rhs := azRatCoeffAt(tCoeff, d)
		for j := k + 1; j <= degBound; j++ {
			c := azRUSCoeffAtDegree(rCoeff, sCoeff, j, d)
			if c.Sign() == 0 || u[j].Sign() == 0 {
				continue
			}
			rhs.Sub(rhs, new(big.Rat).Mul(c, u[j]))
		}

		pivot := azRUSCoeffAtDegree(rCoeff, sCoeff, k, d)
		if pivot.Sign() == 0 {
			if rhs.Sign() == 0 {
				// Free variable encountered: recurrence no longer unique.
				// Defer to the generic linear-system path for completeness.
				return nil, false, false
			}
			return nil, true, false
		}
		u[k] = new(big.Rat).Quo(rhs, pivot)
	}

	// Final verification across all relevant degrees.
	maxDeg := max(t.Degree(), degBound+m)
	for d := 0; d <= maxDeg; d++ {
		lhs := big.NewRat(0, 1)
		for j := 0; j <= degBound; j++ {
			c := azRUSCoeffAtDegree(rCoeff, sCoeff, j, d)
			if c.Sign() == 0 || u[j].Sign() == 0 {
				continue
			}
			lhs.Add(lhs, new(big.Rat).Mul(c, u[j]))
		}
		if lhs.Cmp(azRatCoeffAt(tCoeff, d)) != 0 {
			return nil, true, false
		}
	}

	return u, true, true
}

func azPolyCoeffsAsRats(p *PolyOverField) ([]*big.Rat, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, true
	}
	coeffs := make([]*big.Rat, p.Degree()+1)
	for i := range coeffs {
		coeffs[i] = big.NewRat(0, 1)
	}
	for t := p.Head; t != nil; t = t.Next {
		rat, ok := rationalFuncAsRat(t.Coeff.Simplify())
		if !ok || rat == nil {
			return nil, false
		}
		coeffs[t.Exp] = new(big.Rat).Set(rat)
	}
	if p.Const != nil {
		rat, ok := rationalFuncAsRat(p.Const.Simplify())
		if !ok || rat == nil {
			return nil, false
		}
		coeffs[0] = new(big.Rat).Set(rat)
	}
	return coeffs, true
}

func azRatCoeffAt(coeffs []*big.Rat, idx int) *big.Rat {
	if idx < 0 || idx >= len(coeffs) || coeffs[idx] == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(coeffs[idx])
}

func azRUSCoeffAtDegree(rCoeff, sCoeff []*big.Rat, uExp, degree int) *big.Rat {
	out := big.NewRat(0, 1)

	// Contribution from r*U':
	// coeff(x^degree) += (uExp * r_{degree-uExp+1}) * u_{uExp}
	if uExp > 0 {
		rIdx := degree - uExp + 1
		if rIdx >= 0 && rIdx < len(rCoeff) && rCoeff[rIdx] != nil && rCoeff[rIdx].Sign() != 0 {
			out.Add(out, new(big.Rat).Mul(big.NewRat(int64(uExp), 1), rCoeff[rIdx]))
		}
	}

	// Contribution from -s*U:
	// coeff(x^degree) += (-s_{degree-uExp}) * u_{uExp}
	sIdx := degree - uExp
	if sIdx >= 0 && sIdx < len(sCoeff) && sCoeff[sIdx] != nil && sCoeff[sIdx].Sign() != 0 {
		out.Sub(out, sCoeff[sIdx])
	}

	return out
}

func azPowVar(v string, exp int) *PolyOverField {
	if exp <= 0 {
		return NewPolyOverFieldConst(rationalOne)
	}
	out := NewPolyOverFieldVar(v)
	for i := 1; i < exp; i++ {
		out = out.Mul(NewPolyOverFieldVar(v))
	}
	return out
}

func azMainVar(polys ...*PolyOverField) string {
	for _, p := range polys {
		p = normalizePolyOverFieldInput(p)
		if p != nil && p.Var != "" {
			return p.Var
		}
	}
	return ""
}

func azNonNegativeInt(r *RationalFunc) (int, bool) {
	rat, ok := rationalFuncAsRat(r.Simplify())
	if !ok || rat == nil || !rat.IsInt() || rat.Sign() < 0 || !rat.Num().IsInt64() {
		return 0, false
	}
	return int(rat.Num().Int64()), true
}
