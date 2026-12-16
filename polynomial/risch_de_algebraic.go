package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

var errCoupledRDENoSolution = errors.New("coupled RDE has no solution")

// RischDEAlgebraic solves the Risch differential equation Dy + f·y = g
// where y is in K[θ]/<m(θ)> (an algebraic extension of degree d).
//
// For an algebraic extension θ with minpoly m(θ) of degree d:
//   - y = c₀ + c₁θ + ... + c_{d-1}θ^{d-1} where cᵢ ∈ K
//   - Substituting into Dy + f·y = g gives a system of d equations in K
//
// This function reduces the algebraic RDE to a coupled system in the base field
// and solves it recursively.
//
// Parameters:
//   - f, g: coefficients in K[θ]/<m(θ)> as PolyOverField in θ
//   - minPoly: the minimal polynomial m(θ)
//   - fieldVar: the algebraic variable θ
//   - D: derivation operator
//   - field: differential field (for recursive calls)
func RischDEAlgebraic(f, g *PolyOverField, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) (*RischDEResult, error) {
	f = normalizePolyOverFieldInput(f)
	g = normalizePolyOverFieldInput(g)
	minPoly = normalizePolyOverFieldInput(minPoly)

	if minPoly == nil || minPoly.IsZero() {
		return nil, fmt.Errorf("RischDEAlgebraic: minimal polynomial must not be nil or zero")
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("RischDEAlgebraic: fieldVar must not be empty")
	}
	if D == nil {
		return nil, fmt.Errorf("RischDEAlgebraic: derivation must not be nil")
	}
	if field == nil {
		return nil, fmt.Errorf("RischDEAlgebraic: DifferentialField must not be nil")
	}

	// Handle trivial case
	if g.IsZero() {
		return &RischDEResult{
			Y:           NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// Get degree of the extension
	d := minPoly.Degree()
	if d <= 0 {
		return nil, fmt.Errorf("RischDEAlgebraic: invalid minimal polynomial degree %d", d)
	}

	// A coefficient f that involves the radical, over x, theta, y with theta one exponential or
	// logarithm: Bronstein 1990, Part 3 (risch_de_mixed_radical_hook.go). A decline falls through
	// to the searches below, whose negatives carry no certificate.
	if res, handled := rischDEMixedRadical(f, g, minPoly, fieldVar, D, field); handled {
		return res, nil
	}

	// For quadratic extensions (d=2), use the specialized solver
	if d == 2 {
		// The specialized quadratic solver assumes a depressed form θ² - Z = 0.
		// If the linear term is present, use the general algebraic solver to
		// avoid incorrect Dy formulas.
		lin, err := extractCoefficient(minPoly, fieldVar, 1)
		if err != nil {
			return nil, fmt.Errorf("RischDEAlgebraic: extracting minimal polynomial linear term failed: %w", err)
		}
		if lin != nil && !lin.IsZero() {
			return rischDEAlgebraicGeneral(f, g, minPoly, fieldVar, D, field, d)
		}
		return rischDEQuadratic(f, g, minPoly, fieldVar, D, field)
	}

	// A radical theta^n = Z with f free of theta splits on the basis 1, ..., theta^(n-1) into n
	// equations over the field below, with a certified negative (rde_radical_split_certificate.go).
	if res, handled, err := rischDERadicalSplit(f, g, minPoly, fieldVar, D, field); handled {
		return res, err
	}

	// For higher degree extensions, use the general system approach
	return rischDEAlgebraicGeneral(f, g, minPoly, fieldVar, D, field, d)
}

// rischDEQuadratic solves the RDE for a quadratic extension y² = Z.
// The equation Dy + f·y = g with y = u + v·θ becomes:
//
//	D(u) + f₀·u + f₁·Z·v = g₀
//	D(v) + (Dθ/θ + f₀)·v + f₁·u = g₁
//
// where f = f₀ + f₁·θ and g = g₀ + g₁·θ.
func rischDEQuadratic(f, g *PolyOverField, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) (*RischDEResult, error) {
	// This solver only handles depressed quadratics θ² - Z = 0.
	lin, err := extractCoefficient(minPoly, fieldVar, 1)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: extracting minimal polynomial linear term failed: %w", err)
	}
	if lin != nil && !lin.IsZero() {
		return rischDEAlgebraicGeneral(f, g, minPoly, fieldVar, D, field, 2)
	}

	// Extract Z from y² - Z = 0 (minPoly = y² + (-Z))
	// So Z = -minPoly.Const
	if minPoly.Const == nil {
		return nil, fmt.Errorf("rischDEQuadratic: invalid quadratic minimal polynomial")
	}
	Z := minPoly.Const.Neg()

	// Compute Dθ (derivative of θ)
	// For y² = Z, we have 2y·Dy = DZ, so Dy = DZ/(2y)
	DZ := D.DerivRationalFunc(Z)
	two := NewRationalConst(big.NewRat(2, 1))
	twoTimesTheta := NewPolyOverFieldMonomial(fieldVar, two, 1)
	DthetaNum := NewPolyOverFieldConst(DZ)
	DthetaDen := twoTimesTheta

	// Extract f₀, f₁ from f = f₀ + f₁·θ
	f0, err := extractCoefficient(f, fieldVar, 0)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: extracting f0 failed: %w", err)
	}
	f1, err := extractCoefficient(f, fieldVar, 1)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: extracting f1 failed: %w", err)
	}

	// Extract g₀, g₁ from g = g₀ + g₁·θ
	g0, err := extractCoefficient(g, fieldVar, 0)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: extracting g0 failed: %w", err)
	}
	g1, err := extractCoefficient(g, fieldVar, 1)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: extracting g1 failed: %w", err)
	}

	// If f₁ = 0 and g₁ = 0, the system decouples:
	// D(u) + f₀·u = g₀
	// D(v) + (Dθ/θ + f₀)·v = 0
	if f1.IsZero() && g1.IsZero() {
		// Solve for u: D(u) + f₀·u = g₀ in the base field
		subField := field.GetSubField()
		baseVar := field.BaseVar
		if subField == nil || len(subField.Extensions) == 0 {
			baseVar = field.BaseVar
		} else {
			baseVar = subField.GetTopVariable()
		}

		uResult, err := RischDEGeneral(f0, g0, D, subField, baseVar)
		if err != nil {
			return nil, fmt.Errorf("rischDEQuadratic: base field RDE failed: %w", err)
		}
		if uResult == nil || !uResult.HasSolution || uResult.Y == nil {
			// v = 0 solves the theta component, so the equation is solvable iff the 1 component
			// is; a certified negative there is a proof (rde_quadratic_split_certificate.go).
			return &RischDEResult{HasSolution: false,
				Certificate: quadraticSplitNoSolution(field, D, minPoly, fieldVar, Z, 0, f0, g0, uResult)}, nil
		}

		// v = 0 since g₁ = 0 and we seek polynomial solutions
		// Result: y = u (no θ term)
		return &RischDEResult{
			Y:           NewPolyOverFieldConst(uResult.Y),
			HasSolution: true,
		}, nil
	}

	// General case: coupled system
	// For now, try a simplified approach: assume f₁ = 0
	if !f1.IsZero() {
		// Full coupled system solver needed
		return rischDEQuadraticCoupled(f0, f1, g0, g1, Z, DthetaNum, DthetaDen, fieldVar, D, field)
	}

	// f₁ = 0: equations partially decouple
	// D(u) + f₀·u = g₀ + f₁·Z·v (but f₁=0)
	// D(v) + (something)·v = g₁
	// Solve for v first, then u

	subField := field.GetSubField()
	baseVar := field.BaseVar
	if subField != nil && len(subField.Extensions) > 0 {
		baseVar = subField.GetTopVariable()
	}

	// For v: D(v) + (Dθ/θ + f₀)·v = g₁
	// Dθ/θ = DZ/(2Z) for y² = Z
	DthetaOverTheta := DZ.Div(Z.Mul(two))
	fForV := f0.Add(DthetaOverTheta)

	vResult, err := RischDEGeneral(fForV, g1, D, subField, baseVar)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: solving for v failed: %w", err)
	}
	if vResult == nil || !vResult.HasSolution || vResult.Y == nil {
		return &RischDEResult{HasSolution: false,
			Certificate: quadraticSplitNoSolution(field, D, minPoly, fieldVar, Z, 1, fForV, g1, vResult)}, nil
	}
	vRat := vResult.Y

	// For u: D(u) + f₀·u = g₀
	uResult, err := RischDEGeneral(f0, g0, D, subField, baseVar)
	if err != nil {
		return nil, fmt.Errorf("rischDEQuadratic: solving for u failed: %w", err)
	}
	if uResult == nil || !uResult.HasSolution || uResult.Y == nil {
		return &RischDEResult{HasSolution: false,
			Certificate: quadraticSplitNoSolution(field, D, minPoly, fieldVar, Z, 0, f0, g0, uResult)}, nil
	}
	uRat := uResult.Y

	// Construct y = u + v·θ
	vTheta := NewPolyOverFieldMonomial(fieldVar, vRat, 1)
	y := NewPolyOverFieldConst(uRat).Add(vTheta)

	return &RischDEResult{
		Y:           y,
		HasSolution: true,
	}, nil
}

// rischDEQuadraticCoupled handles the fully coupled case for quadratic extensions.
// This requires solving a 2x2 system of first-order linear DEs.
func rischDEQuadraticCoupled(f0, f1, g0, g1, Z *RationalFunc, DthetaNum, DthetaDen *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) (*RischDEResult, error) {
	// Solve the coupled coefficient system for y = u + v·θ in the base field:
	//   D(u) + f0·u + f1·Z·v = g0
	//   D(v) + (f0 + Dθ/θ)·v + f1·u = g1
	//
	// In the quadratic case θ² = Z, we have Dθ/θ = DZ/(2Z) ∈ k.
	//
	// This implementation currently supports the common (and heavily used) case
	// where the coefficient field is the base rational function field Q(x),
	// i.e. all inputs live in Q(x) and D(x)=1. In that setting, we search for a
	// rational solution (u, v) by clearing denominators and solving a finite
	// linear system for polynomial numerators with a shared denominator.
	if D == nil {
		return nil, fmt.Errorf("rischDEQuadraticCoupled: nil derivation")
	}
	if f1 == nil || f1.IsZero() {
		return &RischDEResult{HasSolution: false}, nil
	}
	if Z == nil || Z.IsZero() {
		return &RischDEResult{HasSolution: false}, nil
	}

	baseVar := "x"
	if field != nil && field.BaseVar != "" {
		baseVar = field.BaseVar
	} else {
		baseVar = findBaseVar(D)
	}

	// Dθ/θ = DZ/(2Z)
	DZ := D.DerivRationalFunc(Z)
	two := NewRationalConst(big.NewRat(2, 1))
	alpha := DZ.Div(Z.Mul(two))

	u, v, ok, err := solveQuadraticCoupledRationalBaseField(f0, f1, g0, g1, Z, alpha, D, baseVar, field)
	if err != nil {
		return nil, err
	}
	if !ok {
		return &RischDEResult{HasSolution: false}, nil
	}

	// Construct y = u + v·θ
	y := NewPolyOverFieldConst(u).Add(NewPolyOverFieldMonomial(fieldVar, v, 1))
	return &RischDEResult{Y: y, HasSolution: true}, nil
}

// rischDEAlgebraicGeneral handles algebraic extensions of degree > 2.
//
// For y = c₀ + c₁θ + ... + c_{d-1}θ^{d-1}, the equation Dy + f·y = g becomes
// a d×d coupled system of first-order ODEs in the base field K:
//
//	D(c) + A·c = b
//
// where A is the coupling matrix derived from D(θⁱ) and f·θⁱ, and b = coefficients of g.
func rischDEAlgebraicGeneral(f, g *PolyOverField, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField, d int) (*RischDEResult, error) {
	if D == nil {
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: nil derivation")
	}

	baseVar := ""
	if field != nil {
		baseVar = field.BaseVar
	}
	if baseVar == "" {
		// Infer the base variable from the derivation: the variable with D(v) = 1.
		baseVar = findBaseVar(D)
	}
	if baseVar == "" {
		baseVar = "x"
	}

	// Step 1: Compute θ' = -M_x/M_y from the minimal polynomial
	thetaPrime, err := computeThetaPrimeFromMinPoly(minPoly, fieldVar, baseVar, D)
	if err != nil {
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: computing θ' failed: %w", err)
	}

	// Step 2: Build the reduction table for θ^d, θ^{d+1}, ... mod m(θ)
	reductionTable, err := buildReductionTable(minPoly, fieldVar, d)
	if err != nil {
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: building reduction table failed: %w", err)
	}

	// Step 3: Build the base coupling matrix A from D(θⁱ) = i·θ^{i-1}·θ'
	baseMatrix, err := buildDerivativeMatrix(d, thetaPrime, fieldVar, reductionTable, D)
	if err != nil {
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: building derivative matrix failed: %w", err)
	}

	// Step 4: Add f·θⁱ contribution to the matrix
	A, err := addFContribution(baseMatrix, f, fieldVar, d, reductionTable)
	if err != nil {
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: adding f contribution failed: %w", err)
	}

	// Step 5: Extract RHS coefficients from g
	G, err := extractCoefficientVector(g, fieldVar, d)
	if err != nil {
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: extracting RHS coefficients failed: %w", err)
	}

	// Step 6: Solve the coupled system D(c) + A·c = G
	solution, err := solveCoupledRDESystem(A, G, D, baseVar, field)
	if err != nil {
		if errors.Is(err, errCoupledRDENoSolution) {
			return &RischDEResult{HasSolution: false}, nil
		}
		return nil, fmt.Errorf("rischDEAlgebraicGeneral: coupled RDE solve failed: %w", err)
	}
	if solution == nil {
		return &RischDEResult{HasSolution: false}, nil
	}

	// Step 7: Reconstruct y = Σ cᵢ·θⁱ
	y := reconstructFromCoeffVector(solution, fieldVar, d)

	return &RischDEResult{
		Y:           y,
		HasSolution: true,
	}, nil
}

// computeThetaPrimeFromMinPoly computes θ' = -M_x/M_y for M(x,θ) = 0.
//
// Both M_x and M_y are polynomials in θ (with coefficients in K(x)), so the
// division must be performed in the quotient ring K(x)[θ]/⟨m(θ)⟩.
func computeThetaPrimeFromMinPoly(minPoly *PolyOverField, fieldVar, baseVar string, D *DiffOperator) (*PolyOverField, error) {
	// M_x = ∂M/∂x (derivative w.r.t. coefficients, which are in baseVar)
	// M_y = ∂M/∂θ (formal derivative in θ)
	Mx := derivativeWRTBaseVar(minPoly, baseVar, D)
	My := formalDerivativePolyOverField(minPoly, fieldVar)

	if My.IsZero() {
		return nil, fmt.Errorf("M_y is zero: separability issue")
	}

	negMx := Mx.Neg()

	// Fast path: if My is constant in θ (e.g., for linear minimal polynomials),
	// coefficient-wise division is exact.
	if My.Var != fieldVar || My.Head == nil {
		myConst, err := polyOverFieldToSingleRF(My)
		if err != nil {
			return nil, fmt.Errorf("constant M_y conversion failed: %w", err)
		}
		if myConst.IsZero() {
			return nil, fmt.Errorf("M_y evaluates to zero")
		}
		// θ' = (-M_x) / myConst
		return negMx.Mul(NewPolyOverFieldConst(myConst.Inv())), nil
	}

	// General case: compute My⁻¹ mod m(θ) via extended GCD, then
	// θ' = (-M_x) · My⁻¹  mod m(θ).
	myInv, err := invertPolyOverFieldMod(My, minPoly)
	if err != nil {
		return nil, fmt.Errorf("cannot invert M_y mod m(θ): %w", err)
	}

	product := negMx.Mul(myInv)
	_, result, err := PolyDivide(product, minPoly)
	if err != nil {
		return nil, fmt.Errorf("reduction mod m(θ) failed: %w", err)
	}
	return result, nil
}

// invertPolyOverFieldMod computes p⁻¹ mod modulus in K(x)[θ]/⟨modulus⟩
// using the extended Euclidean algorithm.  modulus must be irreducible
// (or at least coprime to p) for an inverse to exist.
func invertPolyOverFieldMod(p, modulus *PolyOverField) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return nil, fmt.Errorf("cannot invert zero polynomial")
	}

	gcd, s, _, err := extGCDPolyOverField(p, modulus)
	if err != nil {
		return nil, err
	}

	// gcd should be constant (degree 0) since modulus is irreducible.
	if gcd.Degree() > 0 {
		return nil, fmt.Errorf("polynomial not invertible mod modulus (gcd degree %d)", gcd.Degree())
	}

	gcdConst, err := polyOverFieldToSingleRF(gcd)
	if err != nil {
		return nil, fmt.Errorf("invertPolyOverFieldMod: converting gcd constant failed: %w", err)
	}
	if gcdConst.IsZero() {
		return nil, fmt.Errorf("gcd is zero: polynomial not invertible")
	}

	// p⁻¹ = s / gcd, reduced mod modulus
	result := s.Mul(NewPolyOverFieldConst(gcdConst.Inv()))
	_, result, err = PolyDivide(result, modulus)
	if err != nil {
		return nil, fmt.Errorf("reduction of inverse failed: %w", err)
	}
	return result, nil
}

// extGCDPolyOverField computes the extended GCD of a, b in K(x)[θ].
// Returns (gcd, s, t) such that s·a + t·b = gcd.
func extGCDPolyOverField(a, b *PolyOverField) (gcd, s, t *PolyOverField, err error) {
	if b == nil || b.IsZero() {
		return a, NewPolyOverFieldConst(rationalOne), NewPolyOverFieldZero(), nil
	}

	q, r, divErr := PolyDivide(a, b)
	if divErr != nil {
		return nil, nil, nil, fmt.Errorf("extGCDPolyOverField: division failed: %w", divErr)
	}

	g, s1, t1, recErr := extGCDPolyOverField(b, r)
	if recErr != nil {
		return nil, nil, nil, recErr
	}

	// s = t1, t = s1 - q·t1
	return g, t1, s1.Sub(q.Mul(t1)), nil
}

// buildReductionTable computes how θ^k reduces mod m(θ) for k >= d.
// reductionTable[i] gives coefficients [c₀, c₁, ..., c_{d-1}] such that θ^{d+i} = Σ cⱼθʲ
func buildReductionTable(minPoly *PolyOverField, fieldVar string, d int) ([][]*RationalFunc, error) {
	// From m(θ) = θ^d + m_{d-1}θ^{d-1} + ... + m₀ = 0:
	// θ^d = -(m_{d-1}θ^{d-1} + ... + m₀)
	leadingCoeff := minPoly.LeadingCoeff()
	if leadingCoeff == nil || leadingCoeff.IsZero() {
		leadingCoeff = rationalOne
	}
	invLC := leadingCoeff.Inv()

	// Extract coefficients of m(θ) normalized
	mCoeffs := make([]*RationalFunc, d)
	for i := 0; i < d; i++ {
		c, err := extractCoefficient(minPoly, fieldVar, i)
		if err != nil {
			return nil, fmt.Errorf("buildReductionTable: extracting coefficient %d failed: %w", i, err)
		}
		if c != nil {
			mCoeffs[i] = c.Mul(invLC).Neg()
		} else {
			mCoeffs[i] = rationalZero
		}
	}

	// Build table for θ^d, θ^{d+1}, ..., θ^{2d-1}
	table := make([][]*RationalFunc, d)
	table[0] = mCoeffs // θ^d = Σ mCoeffs[j]·θ^j

	for k := 1; k < d; k++ {
		// θ^{d+k} = θ · θ^{d+k-1} = Σ prev[j]·θ^{j+1}
		prev := table[k-1]
		curr := make([]*RationalFunc, d)
		for j := 0; j < d; j++ {
			curr[j] = rationalZero
		}

		for j := 0; j < d; j++ {
			if prev[j] == nil || prev[j].IsZero() {
				continue
			}
			if j+1 < d {
				curr[j+1] = curr[j+1].Add(prev[j])
			} else {
				// j+1 = d: use θ^d = Σ mCoeffs[i]·θ^i
				for i := 0; i < d; i++ {
					curr[i] = curr[i].Add(prev[j].Mul(mCoeffs[i]))
				}
			}
		}
		table[k] = curr
	}

	return table, nil
}

// buildDerivativeMatrix builds the matrix for D(c·θⁱ) contributions.
// D(cⱼ·θʲ) = D(cⱼ)·θʲ + cⱼ·j·θ^{j-1}·θ'
// The coupling matrix captures how cⱼ contributes to the coefficient of θⁱ.
func buildDerivativeMatrix(d int, thetaPrime *PolyOverField, fieldVar string, reductionTable [][]*RationalFunc, D *DiffOperator) ([][]*RationalFunc, error) {
	A := make([][]*RationalFunc, d)
	for i := 0; i < d; i++ {
		A[i] = make([]*RationalFunc, d)
		for j := 0; j < d; j++ {
			A[i][j] = rationalZero
		}
	}

	// D(cⱼ·θʲ) contributes j·θ^{j-1}·θ'·cⱼ to the equation
	// The coefficient of θⁱ in j·θ^{j-1}·θ' goes into A[i][j]
	thetaPrimeCoeffs, err := extractCoefficientVector(thetaPrime, fieldVar, d)
	if err != nil {
		return nil, fmt.Errorf("buildDerivativeMatrix: extracting theta' coefficients failed: %w", err)
	}

	for j := 1; j < d; j++ {
		jRat := NewRationalConst(big.NewRat(int64(j), 1))
		// j·θ^{j-1}·θ' — multiply θ^{j-1} by thetaPrime and reduce
		for k := 0; k < d; k++ {
			if thetaPrimeCoeffs[k] == nil || thetaPrimeCoeffs[k].IsZero() {
				continue
			}
			targetExp := (j - 1) + k
			coeff := jRat.Mul(thetaPrimeCoeffs[k])
			if targetExp < d {
				A[targetExp][j] = A[targetExp][j].Add(coeff)
			} else if targetExp-d < len(reductionTable) {
				// Reduce using table
				for i := 0; i < d; i++ {
					red := reductionTable[targetExp-d][i]
					if red != nil && !red.IsZero() {
						A[i][j] = A[i][j].Add(coeff.Mul(red))
					}
				}
			}
		}
	}

	return A, nil
}

// addFContribution adds the f·θⁱ contribution to the coupling matrix.
// f·y = f·(Σ cⱼθʲ) = Σ cⱼ·(f·θʲ)
// The coefficient of θⁱ in f·θʲ goes into A[i][j].
func addFContribution(A [][]*RationalFunc, f *PolyOverField, fieldVar string, d int, reductionTable [][]*RationalFunc) ([][]*RationalFunc, error) {
	fCoeffs, err := extractCoefficientVector(f, fieldVar, d)
	if err != nil {
		return nil, fmt.Errorf("addFContribution: extracting f coefficients failed: %w", err)
	}

	for j := 0; j < d; j++ {
		// f·θʲ = (Σ fₖθᵏ)·θʲ = Σ fₖ·θ^{k+j}
		for k := 0; k < d; k++ {
			if fCoeffs[k] == nil || fCoeffs[k].IsZero() {
				continue
			}
			targetExp := k + j
			if targetExp < d {
				A[targetExp][j] = A[targetExp][j].Add(fCoeffs[k])
			} else if targetExp-d < len(reductionTable) {
				for i := 0; i < d; i++ {
					red := reductionTable[targetExp-d][i]
					if red != nil && !red.IsZero() {
						A[i][j] = A[i][j].Add(fCoeffs[k].Mul(red))
					}
				}
			}
		}
	}

	return A, nil
}

// extractCoefficientVector extracts [c₀, c₁, ..., c_{d-1}] from a polynomial in fieldVar.
func extractCoefficientVector(p *PolyOverField, fieldVar string, d int) ([]*RationalFunc, error) {
	result := make([]*RationalFunc, d)
	for i := 0; i < d; i++ {
		c, err := extractCoefficient(p, fieldVar, i)
		if err != nil {
			return nil, fmt.Errorf("extractCoefficientVector: coefficient %d failed: %w", i, err)
		}
		result[i] = c
	}
	return result, nil
}

// reconstructFromCoeffVector builds y = Σ cᵢ·θⁱ from coefficients.
func reconstructFromCoeffVector(coeffs []*RationalFunc, fieldVar string, d int) *PolyOverField {
	result := NewPolyOverFieldZero()
	for i := 0; i < d && i < len(coeffs); i++ {
		if coeffs[i] != nil && !coeffs[i].IsZero() {
			term := NewPolyOverFieldMonomial(fieldVar, coeffs[i], i)
			result = result.Add(term)
		}
	}
	return result
}

// solveCoupledRDESystem solves D(c) + A·c = G using the RDE solver for each component.
func solveCoupledRDESystem(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string, field *DifferentialField) ([]*RationalFunc, error) {
	n := len(A)
	if n == 0 {
		if len(G) != 0 {
			return nil, fmt.Errorf("solveCoupledRDESystem: G length %d does not match A size 0", len(G))
		}
		return []*RationalFunc{}, nil
	}
	if len(G) != n {
		return nil, fmt.Errorf("solveCoupledRDESystem: G length %d does not match A size %d", len(G), n)
	}
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("solveCoupledRDESystem: row %d length %d does not match A size %d", i, len(A[i]), n)
		}
	}

	// Check if system is diagonal (simplest case)
	isDiagonal := true
	for i := 0; i < n && isDiagonal; i++ {
		for j := 0; j < n && isDiagonal; j++ {
			if i != j && A[i][j] != nil && !A[i][j].IsZero() {
				isDiagonal = false
			}
		}
	}

	if isDiagonal {
		// Solve n independent RDEs: D(cᵢ) + A[i][i]·cᵢ = G[i]
		solution := make([]*RationalFunc, n)
		for i := 0; i < n; i++ {
			solRF, ok, err := solveCoupledScalarRDE(A[i][i], G[i], D, baseVar, field)
			if err != nil {
				return nil, fmt.Errorf("diagonal RDE %d failed: %w", i, err)
			}
			if !ok {
				return nil, fmt.Errorf("%w: diagonal RDE %d has no solution", errCoupledRDENoSolution, i)
			}
			solution[i] = solRF
		}
		return solution, nil
	}

	// Check upper triangular
	isUpperTriangular := true
	for i := 0; i < n && isUpperTriangular; i++ {
		for j := 0; j < i && isUpperTriangular; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() {
				isUpperTriangular = false
			}
		}
	}

	if isUpperTriangular {
		return solveUpperTriangularRDE(A, G, D, baseVar, n, field)
	}

	// Exact 2x2 reduction for the coupled rotation form
	//   Dy1 + b0*y1 - b2*y2 = g1
	//   Dy2 + b2*y1 + b0*y2 = g2
	// This is the canonical system arising in hypertangent reduction.
	if n == 2 {
		if sol, ok := solveCoupledRotation2x2(A, G, D, baseVar); ok {
			return sol, nil
		}
		// General exact 2x2 elimination:
		// reduce to one second-order scalar ODE and reconstruct the second component.
		if sol, ok := solveCoupledGeneral2x2(A, G, D, baseVar); ok {
			return sol, nil
		}
	}

	// General case: use Gaussian elimination approach
	return solveFullCoupledRDE(A, G, D, baseVar, n, field)
}

func coupledScalarSolveContext(baseVar string, D *DiffOperator, field *DifferentialField) (*DiffOperator, *DifferentialField, string) {
	solveD := D
	solveField := field
	solveVar := baseVar
	if field != nil {
		if topVar := field.GetTopVariable(); topVar != "" && baseVar != "" && topVar != baseVar {
			if sub := field.GetSubField(); sub != nil {
				solveField = sub
			}
		}
		if solveField != nil {
			if solveField.DerivOp != nil {
				solveD = solveField.DerivOp
			}
			if topVar := solveField.GetTopVariable(); topVar != "" {
				solveVar = topVar
			} else if solveField.BaseVar != "" {
				solveVar = solveField.BaseVar
			}
		}
	}
	if solveVar == "" {
		solveVar = findBaseVar(solveD)
	}
	return solveD, solveField, solveVar
}

func solveCoupledScalarRDE(f, g *RationalFunc, D *DiffOperator, baseVar string, field *DifferentialField) (*RationalFunc, bool, error) {
	if f == nil {
		f = rationalZero
	}
	if g == nil {
		g = rationalZero
	}
	solveD, solveField, solveVar := coupledScalarSolveContext(baseVar, D, field)
	if solveD == nil {
		return nil, false, fmt.Errorf("scalar coupled RDE has nil derivation")
	}
	if solveVar == "" {
		return nil, false, fmt.Errorf("scalar coupled RDE has no field variable")
	}

	y, ok, err := RischDEGeneralFromRF(f, g, solveD, solveField, solveVar)
	if err != nil || !ok || y == nil {
		return nil, ok, err
	}
	residual := solveD.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
	if solveField != nil {
		if !IsZeroInField(residual, solveField) {
			return nil, false, nil
		}
	} else if !residual.IsZero() && !IsZeroConstant(residual) {
		return nil, false, nil
	}
	return y.Simplify(), true, nil
}

func solveCoupledRotation2x2(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string) ([]*RationalFunc, bool) {
	if D == nil || len(A) != 2 || len(A[0]) != 2 || len(A[1]) != 2 || len(G) != 2 {
		return nil, false
	}
	coeff := func(r *RationalFunc) *RationalFunc {
		if r == nil {
			return rationalZero
		}
		return r
	}

	b0 := coeff(A[0][0])
	if !coeff(A[1][1]).Sub(b0).Simplify().IsZero() {
		return nil, false
	}
	b2 := coeff(A[1][0])
	if b2.IsZero() || !coeff(A[0][1]).Add(b2).Simplify().IsZero() {
		return nil, false
	}
	g1 := coeff(G[0])
	g2 := coeff(G[1])

	Db0 := coeff(D.DerivRationalFunc(b0))
	Db2 := coeff(D.DerivRationalFunc(b2))
	gamma := Db2.Div(b2).Simplify() // Db2 / b2

	// Eliminate y2 to obtain:
	// D²y1 + (2b0 - Db2/b2)Dy1 + (Db0 + b0² + b2² - b0*Db2/b2)y1
	//   = Dg1 + (b0 - Db2/b2)g1 + b2*g2.
	a1 := b0.Mul(NewRationalConst(big.NewRat(2, 1))).Sub(gamma).Simplify()
	a0 := Db0.Add(b0.Mul(b0)).Add(b2.Mul(b2)).Sub(b0.Mul(gamma)).Simplify()
	rhs := coeff(D.DerivRationalFunc(g1)).Add(b0.Sub(gamma).Mul(g1)).Add(b2.Mul(g2)).Simplify()

	ode := &scalarODE{
		Coeffs: []*RationalFunc{a0, a1},
		RHS:    rhs,
		Order:  2,
	}
	y1, ok := solveScalarODE(ode, D, baseVar)
	if !ok || y1 == nil {
		return nil, false
	}

	Dy1 := coeff(D.DerivRationalFunc(y1))
	y2 := Dy1.Add(b0.Mul(y1)).Sub(g1).Div(b2).Simplify()

	// Exact verification in the original coupled system.
	res1 := coeff(D.DerivRationalFunc(y1)).Add(b0.Mul(y1)).Sub(b2.Mul(y2)).Sub(g1).Simplify()
	res2 := coeff(D.DerivRationalFunc(y2)).Add(b2.Mul(y1)).Add(b0.Mul(y2)).Sub(g2).Simplify()
	if !res1.IsZero() || !res2.IsZero() {
		return nil, false
	}
	return []*RationalFunc{y1, y2}, true
}

// solveCoupledGeneral2x2 solves
//
//	Dy1 + a11*y1 + a12*y2 = g1
//	Dy2 + a21*y1 + a22*y2 = g2
//
// by exact elimination to a second-order scalar ODE, with exact residual
// verification in the original coupled system.
func solveCoupledGeneral2x2(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string) ([]*RationalFunc, bool) {
	if D == nil || len(A) != 2 || len(G) != 2 || len(A[0]) != 2 || len(A[1]) != 2 {
		return nil, false
	}
	coeff := func(r *RationalFunc) *RationalFunc {
		if r == nil {
			return rationalZero
		}
		return r
	}

	a11 := coeff(A[0][0])
	a12 := coeff(A[0][1])
	a21 := coeff(A[1][0])
	a22 := coeff(A[1][1])
	g1 := coeff(G[0])
	g2 := coeff(G[1])

	// Eliminate y2 if possible.
	if !a12.IsZero() {
		Da12 := coeff(D.DerivRationalFunc(a12))
		Da11 := coeff(D.DerivRationalFunc(a11))
		gamma := Da12.Div(a12).Simplify()

		// D^2y1 + b1*Dy1 + b0*y1 = rhs
		b1 := a11.Add(a22).Sub(gamma).Simplify()
		b0 := Da11.Add(a22.Sub(gamma).Mul(a11)).Sub(a12.Mul(a21)).Simplify()
		rhs := coeff(D.DerivRationalFunc(g1)).Add(a22.Sub(gamma).Mul(g1)).Sub(a12.Mul(g2)).Simplify()

		ode := &scalarODE{
			Coeffs: []*RationalFunc{b0, b1},
			RHS:    rhs,
			Order:  2,
		}
		if y1, ok := solveScalarODE(ode, D, baseVar); ok && y1 != nil {
			y2 := g1.Sub(coeff(D.DerivRationalFunc(y1))).Sub(a11.Mul(y1)).Div(a12).Simplify()
			if verifyCoupledRDESolution2x2(a11, a12, a21, a22, g1, g2, y1, y2, D) {
				return []*RationalFunc{y1, y2}, true
			}
		}
	}

	// Eliminate y1 if possible.
	if !a21.IsZero() {
		Da21 := coeff(D.DerivRationalFunc(a21))
		Da22 := coeff(D.DerivRationalFunc(a22))
		delta := Da21.Div(a21).Simplify()

		// D^2y2 + c1*Dy2 + c0*y2 = rhs
		c1 := a11.Add(a22).Sub(delta).Simplify()
		c0 := Da22.Add(a11.Sub(delta).Mul(a22)).Sub(a12.Mul(a21)).Simplify()
		rhs := coeff(D.DerivRationalFunc(g2)).Add(a11.Sub(delta).Mul(g2)).Sub(a21.Mul(g1)).Simplify()

		ode := &scalarODE{
			Coeffs: []*RationalFunc{c0, c1},
			RHS:    rhs,
			Order:  2,
		}
		if y2, ok := solveScalarODE(ode, D, baseVar); ok && y2 != nil {
			y1 := g2.Sub(coeff(D.DerivRationalFunc(y2))).Sub(a22.Mul(y2)).Div(a21).Simplify()
			if verifyCoupledRDESolution2x2(a11, a12, a21, a22, g1, g2, y1, y2, D) {
				return []*RationalFunc{y1, y2}, true
			}
		}
	}

	return nil, false
}

func verifyCoupledRDESolution2x2(
	a11, a12, a21, a22, g1, g2, y1, y2 *RationalFunc,
	D *DiffOperator,
) bool {
	if D == nil || y1 == nil || y2 == nil {
		return false
	}
	r1 := D.DerivRationalFunc(y1).Add(a11.Mul(y1)).Add(a12.Mul(y2)).Sub(g1).Simplify()
	r2 := D.DerivRationalFunc(y2).Add(a21.Mul(y1)).Add(a22.Mul(y2)).Sub(g2).Simplify()
	return r1.IsZero() && r2.IsZero()
}

// solveUpperTriangularRDE solves upper triangular system by back-substitution.
func solveUpperTriangularRDE(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string, n int, field *DifferentialField) ([]*RationalFunc, error) {
	solution := make([]*RationalFunc, n)

	for i := n - 1; i >= 0; i-- {
		// D(cᵢ) + A[i][i]·cᵢ = G[i] - Σⱼ>ᵢ A[i][j]·cⱼ
		rhs := G[i]
		for j := i + 1; j < n; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() && solution[j] != nil {
				rhs = rhs.Sub(A[i][j].Mul(solution[j]))
			}
		}

		solRF, ok, err := solveCoupledScalarRDE(A[i][i], rhs, D, baseVar, field)
		if err != nil {
			return nil, fmt.Errorf("upper triangular RDE %d failed: %w", i, err)
		}
		if !ok {
			return nil, fmt.Errorf("%w: upper triangular RDE %d has no solution", errCoupledRDENoSolution, i)
		}
		solution[i] = solRF
	}

	return solution, nil
}

// solveFullCoupledRDE solves a general coupled differential system D(c) + A·c = G
// using the cyclic vector method from Bronstein Chapter 9.
//
// The algorithm:
// 1. Find a cyclic vector v for the homogeneous system D(c) + A·c = 0
// 2. Convert to a scalar ODE of order n using companion form
// 3. Solve the scalar ODE using existing RischDE machinery
// 4. Reconstruct the vector solution from the scalar solution
//
// If no cyclic vector exists (rare), falls back to differential Gaussian elimination.
func solveFullCoupledRDE(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string, n int, field *DifferentialField) ([]*RationalFunc, error) {
	if n == 0 {
		return []*RationalFunc{}, nil
	}
	if n == 1 {
		// Scalar case: D(c) + A[0][0]·c = G[0]
		solRF, ok, err := solveCoupledScalarRDE(A[0][0], G[0], D, baseVar, field)
		if err != nil {
			return nil, fmt.Errorf("scalar RDE failed: %w", err)
		}
		if !ok {
			return nil, fmt.Errorf("%w: scalar RDE has no solution", errCoupledRDENoSolution)
		}
		return []*RationalFunc{solRF}, nil
	}

	// Try cyclic vector approach for n >= 2
	cyclicVec, isCyclic := findCyclicVector(A, D, baseVar, n)
	if isCyclic {
		// Convert to companion/scalar ODE form
		scalarODE, err := toCompanionODE(A, G, cyclicVec, D, baseVar, n, field)
		if err == nil && scalarODE != nil {
			// Solve the scalar ODE
			scalarSol, ok := solveScalarODE(scalarODE, D, baseVar)
			if ok {
				// Reconstruct vector solution and verify against original system
				vecSol, err := reconstructVectorSolution(scalarSol, cyclicVec, A, G, D, baseVar, n)
				if err == nil {
					return vecSol, nil
				}
			}
		}
	}

	// Fallback: differential Gaussian elimination
	return solveCoupledRDEByElimination(A, G, D, baseVar, n)
}

// findCyclicVector attempts to find a cyclic vector for the system D(c) + A·c = 0.
// A vector v is cyclic if {v, (D+A)v, (D+A)²v, ..., (D+A)^{n-1}v} are linearly independent.
// This means v generates the full solution space under repeated application of D+A.
func findCyclicVector(A [][]*RationalFunc, D *DiffOperator, baseVar string, n int) ([]*RationalFunc, bool) {
	// Try standard basis vectors e₁, e₂, ..., eₙ as candidates
	for trial := 0; trial < n; trial++ {
		v := make([]*RationalFunc, n)
		for i := 0; i < n; i++ {
			if i == trial {
				v[i] = rationalOne
			} else {
				v[i] = rationalZero
			}
		}

		if isCyclicVector(v, A, D, baseVar, n) {
			return v, true
		}
	}

	// Try sum of basis vectors
	v := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		v[i] = rationalOne
	}
	if isCyclicVector(v, A, D, baseVar, n) {
		return v, true
	}

	// Try bounded integer coefficient vectors over all coordinates.
	// Prefer exhaustive search when feasible, then sparse support search.
	coeffs := []int{-2, -1, 0, 1, 2}
	const exhaustiveLimit = 5000
	if cyclicPowInt(len(coeffs), n)-1 <= exhaustiveLimit {
		if candidate, ok := tryCyclicVectorCandidates(
			generateAllCoefficientVectors(n, coeffs),
			A, D, baseVar, n,
		); ok {
			return candidate, true
		}
	}

	// For larger n, cover all support patterns of size <= 3.
	// This avoids the previous bug where only the first two coordinates varied.
	if candidate, ok := tryCyclicVectorCandidates(
		generateSparseCoefficientVectors(n, coeffs, cyclicMinInt(3, n)),
		A, D, baseVar, n,
	); ok {
		return candidate, true
	}

	// Final dense deterministic fallback with all coordinates non-zero.
	// Helps for diagonalizable systems where cyclic vectors are typically dense.
	for scale := 1; scale <= 3; scale++ {
		dense := make([]*RationalFunc, n)
		for i := 0; i < n; i++ {
			val := int64(((i+1)*scale)%5 - 2)
			if val == 0 {
				val = int64(scale)
			}
			dense[i] = NewRationalConst(big.NewRat(val, 1))
		}
		if isCyclicVector(dense, A, D, baseVar, n) {
			return dense, true
		}
	}

	return nil, false
}

func tryCyclicVectorCandidates(candidates [][]*RationalFunc, A [][]*RationalFunc, D *DiffOperator, baseVar string, n int) ([]*RationalFunc, bool) {
	for _, candidate := range candidates {
		if isCyclicVector(candidate, A, D, baseVar, n) {
			return candidate, true
		}
	}
	return nil, false
}

func generateAllCoefficientVectors(n int, coeffs []int) [][]*RationalFunc {
	if n <= 0 {
		return nil
	}
	result := make([][]*RationalFunc, 0, cyclicPowInt(len(coeffs), n)-1)
	current := make([]int, n)
	var rec func(int)
	rec = func(pos int) {
		if pos == n {
			allZero := true
			for _, v := range current {
				if v != 0 {
					allZero = false
					break
				}
			}
			if allZero {
				return
			}
			result = append(result, intsToRFVector(current))
			return
		}
		for _, c := range coeffs {
			current[pos] = c
			rec(pos + 1)
		}
	}
	rec(0)
	return result
}

func generateSparseCoefficientVectors(n int, coeffs []int, maxSupport int) [][]*RationalFunc {
	if n <= 0 || maxSupport <= 0 {
		return nil
	}
	if maxSupport > n {
		maxSupport = n
	}

	result := make([][]*RationalFunc, 0)
	indices := make([]int, 0, maxSupport)

	var chooseSupport func(start, left int)
	chooseSupport = func(start, left int) {
		if left == 0 {
			nonZeroCoeffs := make([]int, 0, len(coeffs))
			for _, c := range coeffs {
				if c != 0 {
					nonZeroCoeffs = append(nonZeroCoeffs, c)
				}
			}
			assignments := make([]int, len(indices))
			var assign func(int)
			assign = func(pos int) {
				if pos == len(indices) {
					vec := make([]int, n)
					for i, idx := range indices {
						vec[idx] = assignments[i]
					}
					result = append(result, intsToRFVector(vec))
					return
				}
				for _, c := range nonZeroCoeffs {
					assignments[pos] = c
					assign(pos + 1)
				}
			}
			assign(0)
			return
		}
		for i := start; i <= n-left; i++ {
			indices = append(indices, i)
			chooseSupport(i+1, left-1)
			indices = indices[:len(indices)-1]
		}
	}

	for support := 1; support <= maxSupport; support++ {
		chooseSupport(0, support)
	}

	return result
}

func intsToRFVector(values []int) []*RationalFunc {
	vec := make([]*RationalFunc, len(values))
	for i, v := range values {
		if v == 0 {
			vec[i] = rationalZero
		} else {
			vec[i] = NewRationalConst(big.NewRat(int64(v), 1))
		}
	}
	return vec
}

func cyclicMinInt(a, b int) int {
	if a < b {
		return a
	}
	return b
}

func cyclicPowInt(base, exp int) int {
	if exp <= 0 {
		return 1
	}
	result := 1
	for i := 0; i < exp; i++ {
		result *= base
	}
	return result
}

// isCyclicVector checks if v is a cyclic vector by computing (D+A)^k v for k=0..n-1
// and checking linear independence.
func isCyclicVector(v []*RationalFunc, A [][]*RationalFunc, D *DiffOperator, baseVar string, n int) bool {
	if v == nil || len(v) != n {
		return false
	}

	// Build the matrix whose columns are v, (D+A)v, (D+A)²v, ...
	columns := make([][]*RationalFunc, n)
	current := make([]*RationalFunc, n)
	copy(current, v)

	for k := 0; k < n; k++ {
		columns[k] = make([]*RationalFunc, n)
		copy(columns[k], current)
		// Compute (D+A)*current = D(current) + A*current
		next := applyDPlusA(current, A, D, n)
		current = next
	}

	// Check if the matrix has full rank (columns are linearly independent)
	return hasFullRank(columns, n)
}

// applyDPlusA computes (D+A)·v = D(v) + A·v
func applyDPlusA(v []*RationalFunc, A [][]*RationalFunc, D *DiffOperator, n int) []*RationalFunc {
	result := make([]*RationalFunc, n)

	for i := 0; i < n; i++ {
		// D(vᵢ)
		Dvi := D.DerivRationalFunc(v[i])
		if Dvi == nil {
			Dvi = rationalZero
		}

		// (A·v)ᵢ = Σⱼ A[i][j]·v[j]
		Avi := rationalZero
		for j := 0; j < n; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() && v[j] != nil && !v[j].IsZero() {
				Avi = Avi.Add(A[i][j].Mul(v[j]))
			}
		}

		result[i] = Dvi.Add(Avi).Simplify()
	}

	return result
}

// hasFullRank checks if an n×n matrix (given as n column vectors) has full rank.
// Uses Gaussian elimination with rational function coefficients.
func hasFullRank(columns [][]*RationalFunc, n int) bool {
	if len(columns) != n {
		return false
	}

	// Build row-major matrix
	M := make([][]*RationalFunc, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*RationalFunc, n)
		for j := 0; j < n; j++ {
			if columns[j][i] != nil {
				M[i][j] = columns[j][i]
			} else {
				M[i][j] = rationalZero
			}
		}
	}

	// Gaussian elimination
	for col := 0; col < n; col++ {
		// Find pivot
		pivotRow := -1
		for row := col; row < n; row++ {
			if M[row][col] != nil && !M[row][col].IsZero() {
				pivotRow = row
				break
			}
		}
		if pivotRow < 0 {
			return false // No pivot found, rank < n
		}

		// Swap rows
		if pivotRow != col {
			M[col], M[pivotRow] = M[pivotRow], M[col]
		}

		// Eliminate below
		pivot := M[col][col]
		for row := col + 1; row < n; row++ {
			if M[row][col] == nil || M[row][col].IsZero() {
				continue
			}
			m := M[row][col].Div(pivot)
			for j := col; j < n; j++ {
				if M[col][j] != nil && !M[col][j].IsZero() {
					if M[row][j] == nil {
						M[row][j] = rationalZero
					}
					M[row][j] = M[row][j].Sub(m.Mul(M[col][j])).Simplify()
				}
			}
		}
	}

	return true
}

// scalarODE represents a scalar ODE: D^n(y) + a_{n-1}D^{n-1}(y) + ... + a_0·y = g
type scalarODE struct {
	Coeffs []*RationalFunc // a_0, a_1, ..., a_{n-1}
	RHS    *RationalFunc
	Order  int
}

type scalarODEDominantTerm struct {
	order int
	lc    *RationalFunc
}

// toCompanionODE converts D(c) + A·c = G to a scalar ODE using the cyclic vector.
// If v is cyclic, then y = v·c for some scalar y satisfies a scalar ODE.
func toCompanionODE(A [][]*RationalFunc, G []*RationalFunc, v []*RationalFunc, D *DiffOperator, baseVar string, n int, field *DifferentialField) (*scalarODE, error) {
	if n <= 1 {
		return nil, fmt.Errorf("toCompanionODE: n must be > 1")
	}

	// For a cyclic vector v, compute the sequence v, (D+A)v, ..., (D+A)^{n-1}v
	// Then (D+A)^n v can be written as a linear combination of these.
	// This gives the coefficients of the scalar ODE.

	powers := make([][]*RationalFunc, n+1)
	current := make([]*RationalFunc, n)
	copy(current, v)

	for k := 0; k <= n; k++ {
		powers[k] = make([]*RationalFunc, n)
		copy(powers[k], current)
		if k < n {
			current = applyDPlusA(current, A, D, n)
		}
	}

	// Solve for coefficients: powers[n] = Σᵢ aᵢ · powers[i]
	// This is a linear system in the aᵢ
	coeffs, ok := solveLinearDependence(powers[:n], powers[n], n, field)
	if !ok {
		return nil, fmt.Errorf("toCompanionODE: failed to express (D+A)^n v in terms of lower powers")
	}

	// Negate coefficients since we want D^n y + a_{n-1}D^{n-1}y + ... + a_0 y = 0
	for i := range coeffs {
		if coeffs[i] != nil {
			coeffs[i] = coeffs[i].Neg()
		}
	}

	// Compute RHS from G
	// The RHS of the scalar ODE comes from projecting G onto the cyclic vector space
	rhs := computeScalarRHS(G, v, n)

	return &scalarODE{
		Coeffs: coeffs,
		RHS:    rhs,
		Order:  n,
	}, nil
}

// solveLinearDependence expresses target as a linear combination of basis vectors.
// Each basis[i] and target are n-dimensional vectors of RationalFuncs.
// Returns coefficients c_i such that target = Σ c_i · basis[i].
func solveLinearDependence(basis [][]*RationalFunc, target []*RationalFunc, n int, field *DifferentialField) ([]*RationalFunc, bool) {
	numBasis := len(basis)
	if numBasis == 0 || n == 0 {
		return nil, false
	}

	// Build augmented matrix: each row is an equation for one component
	// [basis[0][i], basis[1][i], ..., basis[m-1][i] | target[i]] for i = 0..n-1
	aug := NewRFMatrix(n, numBasis+1)
	for i := 0; i < n; i++ {
		for j := 0; j < numBasis; j++ {
			if basis[j][i] != nil {
				aug.Set(i, j, basis[j][i])
			} else {
				aug.Set(i, j, rationalZero)
			}
		}
		if target[i] != nil {
			aug.Set(i, numBasis, target[i])
		} else {
			aug.Set(i, numBasis, rationalZero)
		}
	}

	var sol []*RationalFunc
	var err error
	if field != nil {
		sol, err = SolveLinearSystemAugmentedWithField(aug, field)
	} else {
		sol, err = SolveLinearSystemAugmented(aug)
	}
	if err != nil {
		return nil, false
	}

	return sol, true
}

// computeScalarRHS computes the RHS of the scalar ODE from the vector RHS G.
func computeScalarRHS(G []*RationalFunc, v []*RationalFunc, n int) *RationalFunc {
	// Simple projection: g = v · G
	result := rationalZero
	for i := 0; i < n; i++ {
		if v[i] != nil && !v[i].IsZero() && G[i] != nil && !G[i].IsZero() {
			result = result.Add(v[i].Mul(G[i]))
		}
	}
	return result.Simplify()
}

// solveScalarODE attempts to solve the scalar ODE using RischDE.
// For order > 1, this uses order reduction techniques.
func solveScalarODE(ode *scalarODE, D *DiffOperator, baseVar string) (*RationalFunc, bool) {
	if ode == nil {
		return nil, false
	}

	// Special exact case for Euler-type derivations D(v)=λ·v with constant λ:
	// if coefficients are constants and RHS is Laurent-polynomial in v, solve
	// coefficient-wise using the indicial polynomial.
	if sol, ok := solveScalarODEConstantCoeffLaurent(ode, D, baseVar); ok {
		return sol, true
	}

	// For first-order ODE: D(y) + a_0·y = g → standard RischDE
	if ode.Order == 1 {
		fPoly := RationalFuncToPolyOverField(ode.Coeffs[0], baseVar)
		gPoly := RationalFuncToPolyOverField(ode.RHS, baseVar)
		result, err := RischDEPoly(fPoly, gPoly, D, baseVar)
		if err != nil || !result.HasSolution {
			return nil, false
		}
		solRF, convErr := polyOverFieldToRationalFuncMultivariate(result.Y)
		if convErr != nil {
			return nil, false
		}
		return solRF, true
	}

	// For second-order: D²y + a_1·Dy + a_0·y = g
	// Use specialized handling when possible.
	if ode.Order == 2 {
		// Try y = 1 as a solution to the homogeneous equation
		// D²(1) + a_1·D(1) + a_0·1 = a_0
		// If a_0 = 0, then y=1 works and we can reduce order
		if ode.Coeffs[0] == nil || ode.Coeffs[0].IsZero() {
			// y = 1 is a solution, use variation of parameters
			// y = v where D(v) = y₁ satisfies D(y₁) + a_1·y₁ = g
			a1 := ode.Coeffs[1]
			if a1 == nil {
				a1 = rationalZero
			}
			fPoly := RationalFuncToPolyOverField(a1, baseVar)
			gPoly := RationalFuncToPolyOverField(ode.RHS, baseVar)
			result, err := RischDEPoly(fPoly, gPoly, D, baseVar)
			if err != nil || !result.HasSolution {
				return nil, false
			}
			wRF, convErr := polyOverFieldToRationalFuncMultivariate(result.Y)
			if convErr != nil {
				return nil, false
			}

			// The first RDE solves for w = D(y). Integrate w to recover y,
			// then verify against the original second-order equation.
			zeroPoly := NewPolyOverFieldConst(rationalZero)
			wPoly := RationalFuncToPolyOverField(wRF, baseVar)
			yResult, err := RischDEPoly(zeroPoly, wPoly, D, baseVar)
			if err != nil || yResult == nil || !yResult.HasSolution {
				return nil, false
			}
			yRF, convErr := polyOverFieldToRationalFuncMultivariate(yResult.Y)
			if convErr != nil {
				return nil, false
			}
			if residual := scalarODEResidual(ode, yRF, D); residual == nil || !residual.IsZero() {
				return nil, false
			}
			return yRF, true
		}

		// General second-order case: compute a degree bound and search.
		return solveSecondOrderBounded(ode, D, baseVar)
	}

	// For higher orders, compute a degree bound and search.
	return solveHigherOrderBounded(ode, D, baseVar)
}

func solveScalarODEConstantCoeffLaurent(ode *scalarODE, D *DiffOperator, baseVar string) (*RationalFunc, bool) {
	if ode == nil || D == nil || baseVar == "" || ode.Order <= 0 {
		return nil, false
	}
	lambda, ok := extractEulerDerivationScale(D, baseVar)
	if !ok || lambda == nil || lambda.IsZero() {
		return nil, false
	}

	// Require constant coefficients a_k.
	for k := 0; k < ode.Order; k++ {
		ak := rationalZero
		if k < len(ode.Coeffs) && ode.Coeffs[k] != nil {
			ak = ode.Coeffs[k]
		}
		if !IsConstantWithDerivation(ak, D) {
			return nil, false
		}
	}

	rhsCoeffs, ok := extractLaurentCoeffsInVar(ode.RHS, baseVar, D)
	if !ok {
		return nil, false
	}
	if len(rhsCoeffs) == 0 {
		return rationalZero, true
	}

	solution := rationalZero
	for exp, rhsCoeff := range rhsCoeffs {
		if rhsCoeff == nil || rhsCoeff.IsZero() {
			continue
		}
		m := NewRationalConst(big.NewRat(int64(exp), 1))
		mLambda := m.Mul(lambda).Simplify()

		indicial := powRationalFunc(mLambda, ode.Order)
		for k := 0; k < ode.Order; k++ {
			ak := rationalZero
			if k < len(ode.Coeffs) && ode.Coeffs[k] != nil {
				ak = ode.Coeffs[k]
			}
			if ak.IsZero() {
				continue
			}
			indicial = indicial.Add(ak.Mul(powRationalFunc(mLambda, k))).Simplify()
		}

		if indicial.IsZero() {
			// Resonance with non-zero forcing has no Laurent-polynomial solution.
			return nil, false
		}
		cm := rhsCoeff.Div(indicial).Simplify()
		solution = solution.Add(cm.Mul(laurentBasisMonomial(baseVar, exp))).Simplify()
	}

	// Exact check to avoid any unsupported edge case slipping through.
	if residual := scalarODEResidual(ode, solution, D); residual == nil || !residual.IsZero() {
		return nil, false
	}
	return solution, true
}

func extractEulerDerivationScale(D *DiffOperator, baseVar string) (*RationalFunc, bool) {
	if D == nil || D.VarDeriv == nil || baseVar == "" {
		return nil, false
	}
	dv := D.VarDeriv[baseVar]
	if dv == nil || dv.IsZero() {
		return nil, false
	}
	varRF := NewRationalFunc(NewPolyVar(baseVar), polyOne)
	ratio := dv.Div(varRF).Simplify()
	if !IsConstantWithDerivation(ratio, D) {
		return nil, false
	}
	return ratio, true
}

func extractLaurentCoeffsInVar(r *RationalFunc, varName string, D *DiffOperator) (map[int]*RationalFunc, bool) {
	result := map[int]*RationalFunc{}
	if r == nil || r.IsZero() {
		return result, true
	}

	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil {
		return nil, false
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil {
		return nil, false
	}
	denExp, denCoeff, ok := parseMonomialDenominator(denPoly, D)
	if !ok || denCoeff == nil || denCoeff.IsZero() {
		return nil, false
	}

	addCoeff := func(exp int, coeff *RationalFunc) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		c := coeff.Div(denCoeff).Simplify()
		if !IsConstantWithDerivation(c, D) {
			return false
		}
		targetExp := exp - denExp
		if prev, exists := result[targetExp]; exists && prev != nil && !prev.IsZero() {
			c = prev.Add(c).Simplify()
		}
		if c.IsZero() {
			delete(result, targetExp)
		} else {
			result[targetExp] = c
		}
		return true
	}

	if !addCoeff(0, numPoly.Const) {
		return nil, false
	}
	for t := numPoly.Head; t != nil; t = t.Next {
		if t.Exp < 0 {
			return nil, false
		}
		if !addCoeff(t.Exp, t.Coeff) {
			return nil, false
		}
	}
	return result, true
}

func parseMonomialDenominator(den *PolyOverField, D *DiffOperator) (int, *RationalFunc, bool) {
	den = normalizePolyOverFieldInput(den)
	if den == nil || den.IsZero() {
		return 0, nil, false
	}
	if den.Head == nil {
		if den.Const == nil || den.Const.IsZero() || !IsConstantWithDerivation(den.Const, D) {
			return 0, nil, false
		}
		return 0, den.Const, true
	}
	if den.Const != nil && !den.Const.IsZero() {
		return 0, nil, false
	}
	if den.Head.Next != nil || den.Head.Coeff == nil || den.Head.Coeff.IsZero() || den.Head.Exp < 0 {
		return 0, nil, false
	}
	if !IsConstantWithDerivation(den.Head.Coeff, D) {
		return 0, nil, false
	}
	return den.Head.Exp, den.Head.Coeff, true
}

func laurentBasisMonomial(varName string, exp int) *RationalFunc {
	if exp == 0 {
		return rationalOne
	}
	if exp > 0 {
		return NewRationalFunc(NewPolyMVTerm(varName, exp), polyOne)
	}
	return NewRationalFunc(polyOne, NewPolyMVTerm(varName, -exp))
}

func scalarODEResidual(ode *scalarODE, y *RationalFunc, D *DiffOperator) *RationalFunc {
	if ode == nil || D == nil {
		return nil
	}
	derivs := make([]*RationalFunc, ode.Order+1)
	derivs[0] = y
	for k := 1; k <= ode.Order; k++ {
		derivs[k] = D.DerivRationalFunc(derivs[k-1])
		if derivs[k] == nil {
			derivs[k] = rationalZero
		}
	}
	lhs := derivs[ode.Order]
	for k := 0; k < ode.Order; k++ {
		ak := rationalZero
		if k < len(ode.Coeffs) && ode.Coeffs[k] != nil {
			ak = ode.Coeffs[k]
		}
		if ak.IsZero() {
			continue
		}
		lhs = lhs.Add(ak.Mul(derivs[k])).Simplify()
	}
	return lhs.Sub(ode.RHS).Simplify()
}

// solveSecondOrderBounded tries polynomial solutions of bounded degree for 2nd order ODEs.
func solveSecondOrderBounded(ode *scalarODE, D *DiffOperator, baseVar string) (*RationalFunc, bool) {
	maxDeg, ok := computeScalarODEPolynomialDegreeBound(ode, baseVar)
	if !ok || maxDeg < 0 {
		return nil, false
	}

	for deg := 0; deg <= maxDeg; deg++ {
		// y = Σ cᵢ xⁱ for i = 0..deg
		// Substitute and match coefficients
		sol := tryPolynomialSolution(ode, D, baseVar, deg)
		if sol != nil {
			return sol, true
		}
	}

	return nil, false
}

// solveHigherOrderBounded tries polynomial solutions for higher-order ODEs.
// Uses the same bounded-degree polynomial trial as solveSecondOrderBounded.
func solveHigherOrderBounded(ode *scalarODE, D *DiffOperator, baseVar string) (*RationalFunc, bool) {
	return solveSecondOrderBounded(ode, D, baseVar)
}

// computeScalarODEPolynomialDegreeBound computes an upper bound on deg(y) for
// polynomial solutions of
//
//	D^n(y) + a_{n-1}D^{n-1}(y) + ... + a_0 y = g
//
// under the assumption that all coefficients are polynomial in baseVar.
//
// Let s = max(deg(a_k)-k, -n). For deg(y)=m, the highest degree term of the LHS
// is m+s, with leading coefficient governed by the indicial polynomial in m.
// If that indicial polynomial has a numeric (rational) representation, we use a
// Cauchy bound on its roots to account for cancellation cases m > deg(g)-s.
func computeScalarODEPolynomialDegreeBound(ode *scalarODE, baseVar string) (int, bool) {
	if ode == nil || ode.Order <= 0 {
		return 0, false
	}

	n := ode.Order
	rhsDeg, _, ok := rationalFuncDegreeAndLeadingCoeffInVar(ode.RHS, baseVar)
	if !ok {
		return 0, false
	}
	if rhsDeg < 0 {
		rhsDeg = 0
	}

	sMax := -n
	dominant := []scalarODEDominantTerm{{order: n, lc: rationalOne}}

	for k := 0; k < n; k++ {
		ak := rationalZero
		if k < len(ode.Coeffs) && ode.Coeffs[k] != nil {
			ak = ode.Coeffs[k]
		}
		if ak == nil || ak.IsZero() {
			continue
		}
		degAk, lcAk, ok := rationalFuncDegreeAndLeadingCoeffInVar(ak, baseVar)
		if !ok || degAk < 0 {
			return 0, false
		}
		shift := degAk - k
		if shift > sMax {
			sMax = shift
			dominant = []scalarODEDominantTerm{{order: k, lc: lcAk}}
			continue
		}
		if shift == sMax {
			dominant = append(dominant, scalarODEDominantTerm{order: k, lc: lcAk})
		}
	}

	bound := rhsDeg - sMax
	if bound < 0 {
		bound = 0
	}

	indicial, ok := buildIndicialPolynomialRat(dominant)
	if !ok {
		return bound, true
	}
	cauchy, ok := cauchyRootBoundInt(indicial)
	if ok && cauchy > bound {
		bound = cauchy
	}
	return bound, true
}

func rationalFuncDegreeAndLeadingCoeffInVar(r *RationalFunc, varName string) (int, *RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return -1, rationalZero, true
	}

	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil {
		return 0, nil, false
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil {
		return 0, nil, false
	}
	if denPoly.Degree() > 0 {
		return 0, nil, false
	}
	denConst := denPoly.Const
	if denConst == nil || denConst.IsZero() {
		return 0, nil, false
	}
	if numPoly.IsZero() {
		return -1, rationalZero, true
	}

	return numPoly.Degree(), numPoly.LeadingCoeff().Div(denConst).Simplify(), true
}

func buildIndicialPolynomialRat(terms []scalarODEDominantTerm) ([]*big.Rat, bool) {
	maxOrder := 0
	for _, t := range terms {
		if t.order > maxOrder {
			maxOrder = t.order
		}
	}
	coeffs := make([]*big.Rat, maxOrder+1)
	for i := range coeffs {
		coeffs[i] = big.NewRat(0, 1)
	}

	for _, t := range terms {
		lcRat, ok := rationalFuncAsRat(t.lc)
		if !ok {
			return nil, false
		}
		ff := fallingFactorialPolyRat(t.order)
		for i := 0; i < len(ff); i++ {
			if ff[i] == nil || ff[i].Sign() == 0 {
				continue
			}
			add := new(big.Rat).Mul(ff[i], lcRat)
			coeffs[i].Add(coeffs[i], add)
		}
	}
	return trimRatSlice(coeffs), true
}

func fallingFactorialPolyRat(k int) []*big.Rat {
	if k <= 0 {
		return []*big.Rat{big.NewRat(1, 1)}
	}
	p := []*big.Rat{big.NewRat(1, 1)}
	for i := 0; i < k; i++ {
		next := make([]*big.Rat, len(p)+1)
		for j := range next {
			next[j] = big.NewRat(0, 1)
		}
		iRat := big.NewRat(int64(i), 1)
		for j := 0; j < len(p); j++ {
			if p[j] == nil || p[j].Sign() == 0 {
				continue
			}
			// Multiply by (m - i): contributes -i*p[j] to degree j.
			term0 := new(big.Rat).Mul(new(big.Rat).Neg(iRat), p[j])
			next[j].Add(next[j], term0)
			// and +p[j] to degree j+1.
			next[j+1].Add(next[j+1], p[j])
		}
		p = next
	}
	return trimRatSlice(p)
}

func cauchyRootBoundInt(poly []*big.Rat) (int, bool) {
	poly = trimRatSlice(poly)
	if len(poly) <= 1 {
		return 0, false
	}
	lead := poly[len(poly)-1]
	if lead == nil || lead.Sign() == 0 {
		return 0, false
	}

	maxRatio := big.NewRat(0, 1)
	absLead := absBigRat(lead)
	for i := 0; i < len(poly)-1; i++ {
		if poly[i] == nil || poly[i].Sign() == 0 {
			continue
		}
		ratio := new(big.Rat).Quo(absBigRat(poly[i]), absLead)
		if ratio.Cmp(maxRatio) > 0 {
			maxRatio = ratio
		}
	}
	maxRatio.Add(maxRatio, big.NewRat(1, 1))

	num := new(big.Int).Set(maxRatio.Num())
	den := new(big.Int).Set(maxRatio.Denom())
	q := new(big.Int)
	r := new(big.Int)
	q.QuoRem(num, den, r)
	if r.Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	if !q.IsInt64() {
		return 0, false
	}
	if q.Sign() < 0 {
		return 0, true
	}
	return int(q.Int64()), true
}

func absBigRat(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Abs(r)
}

// tryPolynomialSolution attempts to find a polynomial solution of given degree.
func tryPolynomialSolution(ode *scalarODE, D *DiffOperator, baseVar string, deg int) *RationalFunc {
	if ode == nil || ode.Order == 0 {
		return nil
	}
	if D == nil {
		return nil
	}

	n := ode.Order
	numCoeffs := deg + 1

	// Build linear system for y = Σ c_i * baseVar^i with c_i in Const(k):
	// apply the actual field derivation D to each basis monomial and match
	// coefficients in baseVar. This is essential when D(baseVar) != 1
	// (e.g. hyperexponential variables with D(E)=E).
	numEqs := deg + n + 1
	aug := NewRFMatrix(numEqs, numCoeffs+1)

	// Precompute RHS coefficients.
	rhsCoeffs := extractRationalFuncCoeffs(ode.RHS, baseVar, numEqs)
	for j := 0; j < numEqs; j++ {
		if j < len(rhsCoeffs) && rhsCoeffs[j] != nil {
			aug.Set(j, numCoeffs, rhsCoeffs[j])
		}
	}

	// Precompute polynomial coefficients of a_k.
	akCoeffByK := make([][]*RationalFunc, n)
	for k := 0; k < n; k++ {
		ak := ode.Coeffs[k]
		if ak == nil || ak.IsZero() {
			continue
		}
		akCoeffByK[k] = extractRationalFuncCoeffs(ak, baseVar, numEqs)
	}

	// Fill columns: each unknown c_i multiplies L(baseVar^i).
	for i := 0; i < numCoeffs; i++ {
		basis := NewPolyOverFieldMonomial(baseVar, rationalOne, i)
		derivs := make([]*PolyOverField, n+1)
		derivs[0] = basis

		for k := 1; k <= n; k++ {
			dk, err := D.DerivPolyOverField(derivs[k-1])
			if err != nil {
				return nil
			}
			derivs[k] = dk
		}

		// D^n term.
		dnCoeffs := extractPolyOverFieldCoeffs(derivs[n], numEqs)
		for j := 0; j < numEqs; j++ {
			if dnCoeffs[j] == nil || dnCoeffs[j].IsZero() {
				continue
			}
			aug.Set(j, i, aug.Get(j, i).Add(dnCoeffs[j]))
		}

		// Σ a_k * D^k terms.
		for k := 0; k < n; k++ {
			akCoeffs := akCoeffByK[k]
			if len(akCoeffs) == 0 {
				continue
			}
			dkCoeffs := extractPolyOverFieldCoeffs(derivs[k], numEqs)
			for srcPow := 0; srcPow < len(dkCoeffs); srcPow++ {
				dkCoeff := dkCoeffs[srcPow]
				if dkCoeff == nil || dkCoeff.IsZero() {
					continue
				}
				for p := 0; p < len(akCoeffs); p++ {
					akCoeff := akCoeffs[p]
					if akCoeff == nil || akCoeff.IsZero() {
						continue
					}
					targetPow := srcPow + p
					if targetPow >= numEqs {
						continue
					}
					term := dkCoeff.Mul(akCoeff)
					aug.Set(targetPow, i, aug.Get(targetPow, i).Add(term))
				}
			}
		}
	}

	// Solve the linear system
	var sol []*RationalFunc
	var err error
	sol, err = SolveLinearSystemAugmented(aug)
	if err != nil || sol == nil {
		return nil
	}

	// Build the polynomial solution
	result := NewPolyOverFieldZero()
	for i := 0; i < numCoeffs; i++ {
		if sol[i] != nil && !sol[i].IsZero() {
			coeff := sol[i].Simplify()
			if D != nil && !IsConstantWithDerivation(coeff, D) {
				return nil
			}
			term := NewPolyOverFieldMonomial(baseVar, coeff, i)
			result = result.Add(term)
		}
	}

	if result.IsZero() && (ode.RHS == nil || ode.RHS.IsZero()) {
		return rationalZero
	}
	if result.IsZero() {
		return nil
	}

	rf, err := polyOverFieldToRationalFuncMultivariate(result)
	if err != nil {
		return nil
	}
	if residual := scalarODEResidual(ode, rf, D); residual == nil || !residual.IsZero() {
		return nil
	}
	return rf
}

func extractPolyOverFieldCoeffs(p *PolyOverField, maxDeg int) []*RationalFunc {
	coeffs := make([]*RationalFunc, maxDeg)
	for i := range coeffs {
		coeffs[i] = rationalZero
	}
	if p == nil || p.IsZero() {
		return coeffs
	}
	if p.Const != nil && !p.Const.IsZero() {
		coeffs[0] = coeffs[0].Add(p.Const).Simplify()
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp >= maxDeg || t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		coeffs[t.Exp] = coeffs[t.Exp].Add(t.Coeff).Simplify()
	}
	return coeffs
}

// fallingFactorial computes n(n-1)...(n-k+1)
func fallingFactorial(n, k int) *big.Rat {
	if k <= 0 {
		return big.NewRat(1, 1)
	}
	result := big.NewRat(1, 1)
	for i := 0; i < k; i++ {
		result.Mul(result, big.NewRat(int64(n-i), 1))
	}
	return result
}

// extractRationalFuncCoeffs extracts polynomial coefficients from a RationalFunc.
// Coefficients are returned as RationalFunc values so algebraic constants are preserved.
func extractRationalFuncCoeffs(r *RationalFunc, varName string, maxDeg int) []*RationalFunc {
	coeffs := make([]*RationalFunc, maxDeg)
	for i := range coeffs {
		coeffs[i] = rationalZero
	}
	if r == nil || r.IsZero() {
		return coeffs
	}

	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil {
		return coeffs
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil {
		return coeffs
	}
	if denPoly.Degree() > 0 {
		// Denominator depends on varName: not a polynomial in varName.
		return coeffs
	}
	denConst := denPoly.Const
	if denConst == nil || denConst.IsZero() {
		return coeffs
	}

	// Constant term
	if numPoly.Const != nil && !numPoly.Const.IsZero() {
		coeffs[0] = numPoly.Const.Div(denConst).Simplify()
	}
	// Other terms
	for t := numPoly.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp < maxDeg && t.Coeff != nil && !t.Coeff.IsZero() {
			coeffs[t.Exp] = t.Coeff.Div(denConst).Simplify()
		}
	}
	return coeffs
}

// solveRatLinearSystem solves a system of linear equations with rational coefficients.
func solveRatLinearSystem(aug [][]*big.Rat, nVars int) ([]*big.Rat, bool) {
	nRows := len(aug)
	if nRows == 0 || nVars == 0 {
		return nil, false
	}

	// Make a working copy
	M := make([][]*big.Rat, nRows)
	for i := range M {
		M[i] = make([]*big.Rat, nVars+1)
		for j := range M[i] {
			if aug[i][j] != nil {
				M[i][j] = new(big.Rat).Set(aug[i][j])
			} else {
				M[i][j] = big.NewRat(0, 1)
			}
		}
	}

	// Gaussian elimination with partial pivoting
	pivotCol := 0
	for row := 0; row < nRows && pivotCol < nVars; row++ {
		// Find pivot
		pivotRow := -1
		for r := row; r < nRows; r++ {
			if M[r][pivotCol] != nil && M[r][pivotCol].Sign() != 0 {
				pivotRow = r
				break
			}
		}
		if pivotRow < 0 {
			pivotCol++
			row--
			continue
		}

		// Swap
		if pivotRow != row {
			M[row], M[pivotRow] = M[pivotRow], M[row]
		}

		// Eliminate
		pivot := M[row][pivotCol]
		for r := row + 1; r < nRows; r++ {
			if M[r][pivotCol] == nil || M[r][pivotCol].Sign() == 0 {
				continue
			}
			m := new(big.Rat).Quo(M[r][pivotCol], pivot)
			for c := pivotCol; c <= nVars; c++ {
				sub := new(big.Rat).Mul(m, M[row][c])
				M[r][c].Sub(M[r][c], sub)
			}
		}
		pivotCol++
	}

	// Check for inconsistency
	for r := 0; r < nRows; r++ {
		allZero := true
		for c := 0; c < nVars; c++ {
			if M[r][c] != nil && M[r][c].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && M[r][nVars] != nil && M[r][nVars].Sign() != 0 {
			return nil, false // Inconsistent
		}
	}

	// Back substitution
	sol := make([]*big.Rat, nVars)
	for i := range sol {
		sol[i] = big.NewRat(0, 1)
	}

	for row := nRows - 1; row >= 0; row-- {
		// Find leading column
		leadCol := -1
		for c := 0; c < nVars; c++ {
			if M[row][c] != nil && M[row][c].Sign() != 0 {
				leadCol = c
				break
			}
		}
		if leadCol < 0 {
			continue
		}

		// sol[leadCol] = (M[row][nVars] - Σ M[row][c]*sol[c]) / M[row][leadCol]
		rhs := new(big.Rat).Set(M[row][nVars])
		for c := leadCol + 1; c < nVars; c++ {
			if M[row][c] != nil && M[row][c].Sign() != 0 && sol[c] != nil {
				sub := new(big.Rat).Mul(M[row][c], sol[c])
				rhs.Sub(rhs, sub)
			}
		}
		sol[leadCol] = new(big.Rat).Quo(rhs, M[row][leadCol])
	}

	return sol, true
}

// reconstructVectorSolution reconstructs the vector solution from the scalar solution.
//
// The naive reconstruction Y[i] = y · v[i] is only exact when v is an eigenvector
// of A, which is not generally true for cyclic vectors.  Rather than implementing
// the full multi-derivative reconstruction (which requires storing the Krylov
// transformation matrix), we verify the candidate against D(Y) + A·Y = G and
// return an error on mismatch, letting the caller fall through to a sound
// fallback solver.
func reconstructVectorSolution(scalarSol *RationalFunc, cyclicVec []*RationalFunc, A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string, n int) ([]*RationalFunc, error) {
	if scalarSol == nil {
		return nil, fmt.Errorf("nil scalar solution")
	}

	// Candidate: Y[i] = y · v[i]
	result := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		if cyclicVec[i] != nil && !cyclicVec[i].IsZero() {
			result[i] = scalarSol.Mul(cyclicVec[i]).Simplify()
		} else {
			result[i] = rationalZero
		}
	}

	// Verify: D(Y) + A·Y must equal G.
	for i := 0; i < n; i++ {
		// D(Y_i)
		dy := D.DerivRationalFunc(result[i])

		// (A·Y)_i = Σ_j A[i][j] · Y[j]
		ay := rationalZero
		for j := 0; j < n; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() && result[j] != nil && !result[j].IsZero() {
				ay = ay.Add(A[i][j].Mul(result[j]))
			}
		}

		// Residual = D(Y_i) + (A·Y)_i - G_i
		residual := dy.Add(ay)
		if i < len(G) && G[i] != nil && !G[i].IsZero() {
			residual = residual.Sub(G[i])
		}

		residual = residual.Simplify()
		if !residual.IsZero() {
			return nil, fmt.Errorf("cyclic vector reconstruction failed verification at component %d", i)
		}
	}

	return result, nil
}

func solveCoupledRDEByElimination(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string, n int) ([]*RationalFunc, error) {
	// First try permutation to upper triangular form as a fast path for weakly coupled systems
	perm, ok := permutationToUpperTriangular(A, n)
	if ok {
		APerm := make([][]*RationalFunc, n)
		GPerm := make([]*RationalFunc, n)
		for i := 0; i < n; i++ {
			APerm[i] = make([]*RationalFunc, n)
			oldI := perm[i]
			GPerm[i] = G[oldI]
			for j := 0; j < n; j++ {
				oldJ := perm[j]
				APerm[i][j] = A[oldI][oldJ]
			}
		}

		if zSol, err := solveUpperTriangularRDE(APerm, GPerm, D, baseVar, n, nil); err == nil {
			// Map back: Z_i = Y_{perm[i]}.
			ySol := make([]*RationalFunc, n)
			for i := 0; i < n; i++ {
				ySol[perm[i]] = zSol[i]
			}
			return ySol, nil
		}
	}

	// If permutation fails or its solution fails, uncouple by differential elimination:
	// derive one scalar ODE for y = Y_0, solve it with the scalar ODE solver
	// (which computes a degree bound), then reconstruct Y.
	uncoupledODE, recon, err := buildUncoupledODE(A, G, D, baseVar, n)
	if err != nil || uncoupledODE == nil {
		return nil, fmt.Errorf("coupled fallback uncoupling failed: %w", err)
	}

	scalarSol, ok := solveScalarODE(uncoupledODE, D, baseVar)
	if !ok || scalarSol == nil {
		return nil, fmt.Errorf("coupled fallback scalar ODE unsolved")
	}

	if recon == nil {
		return nil, fmt.Errorf("coupled fallback reconstruction unavailable")
	}
	vecSol, rErr := reconstructFromUncoupledMatrix(scalarSol, recon, D, n)
	if rErr != nil {
		return nil, fmt.Errorf("coupled fallback reconstruction failed: %w", rErr)
	}
	if !verifyCoupledSolution(vecSol, A, G, D, n) {
		return nil, fmt.Errorf("coupled fallback reconstruction failed verification")
	}
	return vecSol, nil
}

// verifyCoupledSolution verifies if Y is a solution to Y' + A*Y = G
func verifyCoupledSolution(Y []*RationalFunc, A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, n int) bool {
	if len(Y) != n || len(G) != n || len(A) != n {
		return false
	}

	for i := 0; i < n; i++ {
		dy := D.DerivRationalFunc(Y[i])
		if dy == nil {
			return false
		}

		ay := rationalZero
		for j := 0; j < n; j++ {
			if A[i][j] != nil && !A[i][j].IsZero() && Y[j] != nil && !Y[j].IsZero() {
				ay = ay.Add(A[i][j].Mul(Y[j]))
			}
		}

		residual := dy.Add(ay)
		if G[i] != nil && !G[i].IsZero() {
			residual = residual.Sub(G[i])
		}

		if !residual.Simplify().IsZero() {
			return false
		}
	}
	return true
}

type uncoupledReconstruction struct {
	Matrix [][]*RationalFunc // inverse of the coefficient matrix relating (Y_i) to (y^(j)-g_j)
	Inhom  []*RationalFunc   // g_j terms where v_j = y^(j) - g_j for j=0..n-1
}

// reconstructFromUncoupledMatrix reconstructs Y from the uncoupled scalar solution y
// using Y = R * (y, y', ..., y^{(n-1)})^T - R * g.
func reconstructFromUncoupledMatrix(y *RationalFunc, rec *uncoupledReconstruction, D *DiffOperator, n int) ([]*RationalFunc, error) {
	if y == nil || rec == nil || rec.Matrix == nil || len(rec.Matrix) != n {
		return nil, fmt.Errorf("invalid reconstruction inputs")
	}
	if len(rec.Inhom) < n {
		return nil, fmt.Errorf("invalid inhomogeneous reconstruction data")
	}

	// Compute derivatives of y up to n-1
	drv := make([]*RationalFunc, n)
	drv[0] = y
	for i := 1; i < n; i++ {
		drv[i] = D.DerivRationalFunc(drv[i-1])
		if drv[i] == nil {
			return nil, fmt.Errorf("failed to compute derivative %d of uncoupled solution", i)
		}
		drv[i] = drv[i].Simplify()
	}

	Y := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		sumDrv := rationalZero
		sumInhom := rationalZero
		for j := 0; j < n; j++ { // j corresponds to the j-th derivative of y
			if j >= len(rec.Matrix[i]) || rec.Matrix[i][j] == nil || rec.Matrix[i][j].IsZero() {
				continue
			}
			if drv[j] != nil && !drv[j].IsZero() {
				sumDrv = sumDrv.Add(rec.Matrix[i][j].Mul(drv[j]))
			}
			if rec.Inhom[j] != nil && !rec.Inhom[j].IsZero() {
				sumInhom = sumInhom.Add(rec.Matrix[i][j].Mul(rec.Inhom[j]))
			}
		}
		Y[i] = sumDrv.Sub(sumInhom).Simplify()
	}

	return Y, nil
}

// buildUncoupledODE transforms the system Y' + A Y = G into a single scalar ODE for Y_0.
// This implements a general differential elimination (uncoupling).
func buildUncoupledODE(A [][]*RationalFunc, G []*RationalFunc, D *DiffOperator, baseVar string, n int) (*scalarODE, *uncoupledReconstruction, error) {
	// Let y = Y_0. The equations define derivatives y, y', y'', ..., y^{(n)} as linear combinations
	// of Y_0, ..., Y_{n-1} plus terms from G and its derivatives.
	// We build a system of n equations to eliminate Y_1, ..., Y_{n-1} and find an ODE for y.

	if n <= 1 {
		return nil, nil, fmt.Errorf("system too small for uncoupling")
	}

	// yDerivs[k][j] = coefficient of Y_j in the expression for y^{(k)}
	// yDerivsG[k] = constant terms (from G) in the expression for y^{(k)}
	yDerivs := make([][]*RationalFunc, n+1)
	yDerivsG := make([]*RationalFunc, n+1)

	for i := 0; i <= n; i++ {
		yDerivs[i] = make([]*RationalFunc, n)
		for j := 0; j < n; j++ {
			yDerivs[i][j] = rationalZero
		}
		yDerivsG[i] = rationalZero
	}

	// y^{(0)} = Y_0
	yDerivs[0][0] = rationalOne

	// Compute successive derivatives: y^{(k+1)} = (y^{(k)})'
	// y^{(k)} = sum_j c_{k,j} Y_j + g_k
	// y^{(k+1)} = sum_j c_{k,j}' Y_j + sum_j c_{k,j} Y_j' + g_k'
	// Substitute Y_j' = G_j - sum_m A_{j,m} Y_m
	for k := 0; k < n; k++ {
		// g_{k+1} = g_k'
		if yDerivsG[k] != nil && !yDerivsG[k].IsZero() {
			yDerivsG[k+1] = D.DerivRationalFunc(yDerivsG[k])
		} else {
			yDerivsG[k+1] = rationalZero
		}

		for j := 0; j < n; j++ {
			c_kj := yDerivs[k][j]
			if c_kj == nil || c_kj.IsZero() {
				continue
			}

			// + c_{k,j}' Y_j
			dc_kj := D.DerivRationalFunc(c_kj)
			if dc_kj != nil && !dc_kj.IsZero() {
				yDerivs[k+1][j] = yDerivs[k+1][j].Add(dc_kj)
			}

			// Substitute Y_j'
			// + c_{k,j} * G_j
			if G[j] != nil && !G[j].IsZero() {
				cG := c_kj.Mul(G[j])
				yDerivsG[k+1] = yDerivsG[k+1].Add(cG)
			}

			// - c_{k,j} * sum_m A_{j,m} Y_m -> + Y_m * (-c_{k,j} * A_{j,m})
			for m := 0; m < n; m++ {
				if A[j][m] != nil && !A[j][m].IsZero() {
					term := c_kj.Mul(A[j][m]).Neg()
					yDerivs[k+1][m] = yDerivs[k+1][m].Add(term)
				}
			}
		}

		yDerivsG[k+1] = yDerivsG[k+1].Simplify()
		for j := 0; j < n; j++ {
			yDerivs[k+1][j] = yDerivs[k+1][j].Simplify()
		}
	}

	// We want to find a linear combination of y^{(0)}, ..., y^{(n)} that vanishes in Y_0...Y_{n-1}.
	// sum_{k=0}^n a_k * y^{(k)} = sum_{k=0}^n a_k * (sum_j c_{k,j} Y_j + g_k)
	// We need sum_k a_k c_{k,j} = 0 for all j=0...n-1
	// Let M be an n x (n+1) matrix where M_{j,k} = c_{k,j}
	// We need a vector a in the left nullspace of M.

	// Solve M*a = 0 where M_{j,k} = c_{k,j}; a is a non-trivial nullspace vector.
	M := make([][]*RationalFunc, n)
	for j := 0; j < n; j++ {
		M[j] = make([]*RationalFunc, n+1)
		for k := 0; k <= n; k++ {
			M[j][k] = yDerivs[k][j]
		}
	}
	a, err := solveHomogeneousNullVectorRF(M, n+1)
	if err != nil {
		return nil, nil, err
	}

	order := highestNonZeroIndexRF(a)
	if order <= 0 {
		return nil, nil, fmt.Errorf("uncoupling produced degenerate scalar equation")
	}
	if a[order] == nil || a[order].IsZero() {
		return nil, nil, fmt.Errorf("uncoupling failed: leading coefficient is zero")
	}
	leadInv := a[order].Inv()

	coeffs := make([]*RationalFunc, order)
	for k := 0; k < order; k++ {
		if a[k] != nil {
			coeffs[k] = a[k].Mul(leadInv).Simplify()
		} else {
			coeffs[k] = rationalZero
		}
	}

	rhs := rationalZero
	for k := 0; k <= order; k++ {
		if a[k] != nil && !a[k].IsZero() && yDerivsG[k] != nil && !yDerivsG[k].IsZero() {
			rhs = rhs.Add(a[k].Mul(yDerivsG[k]))
		}
	}
	rhs = rhs.Mul(leadInv).Simplify()

	uncoupledODE := &scalarODE{
		Order:  order,
		Coeffs: coeffs,
		RHS:    rhs,
	}

	// Attempt to build the reconstruction matrix R
	// We need to express Y_1...Y_{n-1} in terms of y, y', ...
	// The first n equations are: V = m * Y, where V = (v_0, ..., v_{n-1})^T, v_k = y^{(k)} - g_k
	// and m is the n x n matrix with m_{k,j} = c_{k,j} for k=0...n-1
	// Then Y = m^{-1} * V

	m_mat := NewRFMatrix(n, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			m_mat.Set(i, j, yDerivs[i][j])
		}
	}

	m_inv, iErr := InvertRFMatrix(m_mat)
	if iErr != nil {
		return nil, nil, fmt.Errorf("uncoupling reconstruction matrix is singular: %w", iErr)
	}

	rec := &uncoupledReconstruction{
		Matrix: make([][]*RationalFunc, n),
		Inhom:  make([]*RationalFunc, n),
	}
	for i := 0; i < n; i++ {
		rec.Matrix[i] = make([]*RationalFunc, n)
		for j := 0; j < n; j++ {
			rec.Matrix[i][j] = m_inv.Get(i, j)
		}
		rec.Inhom[i] = yDerivsG[i]
	}

	return uncoupledODE, rec, nil
}

func highestNonZeroIndexRF(v []*RationalFunc) int {
	for i := len(v) - 1; i >= 0; i-- {
		if v[i] != nil && !v[i].IsZero() {
			return i
		}
	}
	return -1
}

// solveHomogeneousNullVectorRF computes one nonzero vector x in ker(M),
// for M a rows x cols matrix over rational functions.
func solveHomogeneousNullVectorRF(M [][]*RationalFunc, cols int) ([]*RationalFunc, error) {
	rows := len(M)
	if rows == 0 || cols <= 0 {
		return nil, fmt.Errorf("invalid nullspace dimensions")
	}

	A := make([][]*RationalFunc, rows)
	for i := 0; i < rows; i++ {
		A[i] = make([]*RationalFunc, cols)
		for j := 0; j < cols; j++ {
			A[i][j] = rationalZero
			if j < len(M[i]) && M[i][j] != nil {
				A[i][j] = M[i][j].Simplify()
			}
		}
	}

	pivotCols := make([]int, 0, rows)
	pivotRows := make([]int, 0, rows)
	row := 0
	for col := 0; col < cols && row < rows; col++ {
		pivot := -1
		for r := row; r < rows; r++ {
			if A[r][col] != nil && !A[r][col].IsZero() {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		if pivot != row {
			A[row], A[pivot] = A[pivot], A[row]
		}

		pivotInv := A[row][col].Inv()
		for c := col; c < cols; c++ {
			A[row][c] = A[row][c].Mul(pivotInv).Simplify()
		}

		for r := 0; r < rows; r++ {
			if r == row {
				continue
			}
			factor := A[r][col]
			if factor == nil || factor.IsZero() {
				continue
			}
			for c := col; c < cols; c++ {
				A[r][c] = A[r][c].Sub(factor.Mul(A[row][c])).Simplify()
			}
		}

		pivotCols = append(pivotCols, col)
		pivotRows = append(pivotRows, row)
		row++
	}

	isPivot := make([]bool, cols)
	for _, pc := range pivotCols {
		isPivot[pc] = true
	}

	freeCols := make([]int, 0, cols)
	for c := 0; c < cols; c++ {
		if !isPivot[c] {
			freeCols = append(freeCols, c)
		}
	}
	if len(freeCols) == 0 {
		return nil, fmt.Errorf("homogeneous system has trivial kernel")
	}

	var best []*RationalFunc
	bestOrder := -1
	for _, free := range freeCols {
		x := make([]*RationalFunc, cols)
		for i := range x {
			x[i] = rationalZero
		}
		x[free] = rationalOne

		for idx := len(pivotCols) - 1; idx >= 0; idx-- {
			r := pivotRows[idx]
			p := pivotCols[idx]
			sum := rationalZero
			for c := p + 1; c < cols; c++ {
				if A[r][c] != nil && !A[r][c].IsZero() && x[c] != nil && !x[c].IsZero() {
					sum = sum.Add(A[r][c].Mul(x[c]))
				}
			}
			x[p] = sum.Neg().Simplify()
		}

		order := highestNonZeroIndexRF(x)
		if order > bestOrder {
			bestOrder = order
			best = x
		}
	}
	if best == nil {
		return nil, fmt.Errorf("failed to construct nonzero nullspace vector")
	}
	return best, nil
}

func permutationToUpperTriangular(A [][]*RationalFunc, n int) ([]int, bool) {
	adj := make([][]int, n)
	indeg := make([]int, n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if i == j {
				continue
			}
			if A[i][j] != nil && !A[i][j].IsZero() {
				adj[i] = append(adj[i], j)
				indeg[j]++
			}
		}
	}

	queue := make([]int, 0, n)
	for i := 0; i < n; i++ {
		if indeg[i] == 0 {
			queue = append(queue, i)
		}
	}

	order := make([]int, 0, n)
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		order = append(order, v)
		for _, w := range adj[v] {
			indeg[w]--
			if indeg[w] == 0 {
				queue = append(queue, w)
			}
		}
	}

	if len(order) != n {
		return nil, false
	}
	return order, true
}

// derivativeWRTBaseVar computes the derivative of p with respect to the base variable
// by differentiating the coefficients.
func derivativeWRTBaseVar(p *PolyOverField, baseVar string, D *DiffOperator) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	result := NewPolyOverFieldZero()

	// Differentiate constant term
	if p.Const != nil && !p.Const.IsZero() {
		dc := D.DerivRationalFunc(p.Const)
		if dc != nil && !dc.IsZero() {
			result = result.Add(NewPolyOverFieldConst(dc))
		}
	}

	// Differentiate each term
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			dc := D.DerivRationalFunc(t.Coeff)
			if dc != nil && !dc.IsZero() {
				term := NewPolyOverFieldMonomial(p.Var, dc, t.Exp)
				result = result.Add(term)
			}
		}
	}

	return result
}

// formalDerivativePolyOverField computes ∂p/∂θ formally.
func formalDerivativePolyOverField(p *PolyOverField, fieldVar string) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}
	if p.Var != fieldVar {
		return NewPolyOverFieldZero() // p is constant in fieldVar
	}

	result := NewPolyOverFieldZero()

	// d/dθ (cₖ θᵏ) = k·cₖ·θ^{k-1}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp > 0 && t.Coeff != nil && !t.Coeff.IsZero() {
			kRat := NewRationalConst(big.NewRat(int64(t.Exp), 1))
			newCoeff := t.Coeff.Mul(kRat)
			if t.Exp == 1 {
				result = result.Add(NewPolyOverFieldConst(newCoeff))
			} else {
				result = result.Add(NewPolyOverFieldMonomial(fieldVar, newCoeff, t.Exp-1))
			}
		}
	}

	return result
}

// polyOverFieldToSingleRF converts a PolyOverField to a single RationalFunc.
// p must be effectively constant (degree 0 in its variable).
func polyOverFieldToSingleRF(p *PolyOverField) (*RationalFunc, error) {
	if p == nil || p.IsZero() {
		return rationalZero, nil
	}
	if p.Head != nil {
		return nil, fmt.Errorf("polyOverFieldToSingleRF: expected degree-0 polynomial, got degree %d in %q", p.Degree(), p.Var)
	}
	if p.Const != nil {
		return p.Const, nil
	}
	return rationalZero, nil
}

// extractCoefficient extracts the coefficient of θ^k from a polynomial in θ.
func extractCoefficient(p *PolyOverField, fieldVar string, k int) (*RationalFunc, error) {
	if p == nil || p.IsZero() {
		return rationalZero, nil
	}

	// Check if p is in the right variable
	if p.Var != fieldVar && p.Var != "" {
		// p is constant in fieldVar - only k=0 makes sense.
		// In this case the full polynomial is the coefficient in the field variable;
		// do not silently drop non-constant terms in p.Var.
		if k == 0 {
			rf, err := polyOverFieldToRationalFuncMultivariate(p)
			if err != nil {
				return nil, fmt.Errorf("extractCoefficient: failed to convert coefficient polynomial in %q: %w", p.Var, err)
			}
			if rf == nil {
				return rationalZero, nil
			}
			return rf, nil
		}
		return rationalZero, nil
	}

	// k = 0: return constant term
	if k == 0 {
		if p.Const != nil {
			return p.Const, nil
		}
		return rationalZero, nil
	}

	// k > 0: look in terms
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == k {
			if t.Coeff != nil {
				return t.Coeff, nil
			}
			return rationalZero, nil
		}
	}
	return rationalZero, nil
}

// solveQuadraticCoupledRationalBaseField solves the 2×2 coupled system in the base rational
// function field Q(baseVar) by searching for rational solutions u,v ∈ Q(baseVar).
//
// It assumes all inputs are rational functions in baseVar with rational-number coefficients.
// For mixed extension towers (logs/exps/algebraics in the coefficient field), this helper
// intentionally returns ok=false rather than producing an incorrect result.
type quadraticCoupledPrepared struct {
	f0, f1, g0, g1, Z, alpha *RationalFunc
	h, f1Z                   *RationalFunc
	Q                        *PolyMV
	f0Q, f1Q, f1ZQ, hQ       *PolyMV
	rhs1, rhs2               *PolyMV
}

type quadraticCoeffOps[T any] struct {
	zero       func() T
	isZero     func(T) bool
	add        func(T, T) T
	sub        func(T, T) T
	scaleByInt func(T, int) T
}

func normalizeQuadraticCoupledInputs(f0, f1, g0, g1, Z, alpha *RationalFunc) (*RationalFunc, *RationalFunc, *RationalFunc, *RationalFunc, *RationalFunc, *RationalFunc) {
	if f0 == nil {
		f0 = rationalZero
	}
	if f1 == nil {
		f1 = rationalZero
	}
	if g0 == nil {
		g0 = rationalZero
	}
	if g1 == nil {
		g1 = rationalZero
	}
	if Z == nil {
		Z = rationalZero
	}
	if alpha == nil {
		alpha = rationalZero
	}
	return f0, f1, g0, g1, Z, alpha
}

func scaleNumeratorByQPowerOverDen(Q *PolyMV, r *RationalFunc, power int) (*PolyMV, error) {
	if r == nil || r.IsZero() {
		return NewPolyZero(), nil
	}
	if power < 1 {
		power = 1
	}
	qPow := Q
	for i := 1; i < power; i++ {
		qPow = qPow.Mul(Q)
	}
	qPowOverDen, err := PolyMVExactDiv(qPow, r.Den)
	if err != nil {
		if power == 1 {
			return nil, fmt.Errorf("exact division Q/den failed: %w", err)
		}
		return nil, fmt.Errorf("exact division Q^%d/den failed: %w", power, err)
	}
	return r.Num.Mul(qPowOverDen), nil
}

func prepareQuadraticCoupledSystemData(f0, f1, g0, g1, Z, alpha *RationalFunc) (*quadraticCoupledPrepared, error) {
	all := []*RationalFunc{f0, f1, g0, g1, Z, alpha}
	Q := NewPolyConst(big.NewRat(1, 1))
	for _, rf := range all {
		if rf == nil || rf.IsZero() {
			continue
		}
		if rf.Den == nil || rf.Den.IsZero() {
			return nil, fmt.Errorf("invalid denominator")
		}
		Q = polyMVLCM(Q, rf.Den)
	}
	if Q.IsZero() {
		return nil, fmt.Errorf("zero common denominator")
	}

	f1Z := f1.Mul(Z)
	h := f0.Add(alpha)

	f0Q, err := scaleNumeratorByQPowerOverDen(Q, f0, 1)
	if err != nil {
		return nil, fmt.Errorf("scaling f0 failed: %w", err)
	}
	f1Q, err := scaleNumeratorByQPowerOverDen(Q, f1, 1)
	if err != nil {
		return nil, fmt.Errorf("scaling f1 failed: %w", err)
	}
	f1ZQ, err := scaleNumeratorByQPowerOverDen(Q, f1Z, 1)
	if err != nil {
		return nil, fmt.Errorf("scaling f1*Z failed: %w", err)
	}
	hQ, err := scaleNumeratorByQPowerOverDen(Q, h, 1)
	if err != nil {
		return nil, fmt.Errorf("scaling f0+alpha failed: %w", err)
	}
	rhs1, err := scaleNumeratorByQPowerOverDen(Q, g0, 2)
	if err != nil {
		return nil, fmt.Errorf("scaling rhs1 failed: %w", err)
	}
	rhs2, err := scaleNumeratorByQPowerOverDen(Q, g1, 2)
	if err != nil {
		return nil, fmt.Errorf("scaling rhs2 failed: %w", err)
	}

	return &quadraticCoupledPrepared{
		f0:    f0,
		f1:    f1,
		g0:    g0,
		g1:    g1,
		Z:     Z,
		alpha: alpha,
		h:     h,
		f1Z:   f1Z,
		Q:     Q,
		f0Q:   f0Q,
		f1Q:   f1Q,
		f1ZQ:  f1ZQ,
		hQ:    hQ,
		rhs1:  rhs1,
		rhs2:  rhs2,
	}, nil
}

func solveQuadraticCoupledClearedSystem[T any, M any](
	qCoeffs, qPrimeCoeffs, f0QCoeffs, f1QCoeffs, f1ZQCoeffs, hQCoeffs, rhs1Coeffs, rhs2Coeffs []T,
	ops quadraticCoeffOps[T],
	buildMatrix func(rows, cols int) M,
	setEntry func(matrix M, row, col int, value T),
	solveMatrix func(matrix M, nVars int) ([]T, bool),
	buildCandidate func(sol []T, N int) (u, v *RationalFunc, ok bool),
) (u, v *RationalFunc, ok bool) {
	degQ := len(qCoeffs) - 1
	degQPrime := len(qPrimeCoeffs) - 1
	if degQ < 0 {
		degQ = 0
	}
	if degQPrime < 0 {
		degQPrime = 0
	}

	maxDegRHS := maxInt(len(rhs1Coeffs)-1, len(rhs2Coeffs)-1)
	maxN := maxDegRHS - degQ + 2
	if maxN < 0 {
		maxN = 0
	}
	// OVERRIDE (§6): The correct algorithm has no degree cap — it should search up to
	// maxDegRHS - degQ + 2. The hardCap is a performance guardrail to prevent excessive
	// computation for high-degree coupled systems. If an integrand requires a polynomial
	// solution with degree > 25, this cap will cause the solver to miss it.
	const hardCap = 25
	if maxN > hardCap {
		maxN = hardCap
	}

	coeffAt := func(coeffs []T, idx int) T {
		if idx < 0 || idx >= len(coeffs) {
			return ops.zero()
		}
		val := coeffs[idx]
		if ops.isZero(val) {
			return ops.zero()
		}
		return val
	}

	for N := 0; N <= maxN; N++ {
		nVars := 2 * (N + 1)

		maxDegEq1 := maxInt(
			maxInt((N-1)+degQ, N+degQPrime),
			maxInt(N+(len(f0QCoeffs)-1), maxInt(N+(len(f1ZQCoeffs)-1), len(rhs1Coeffs)-1)),
		)
		maxDegEq2 := maxInt(
			maxInt((N-1)+degQ, N+degQPrime),
			maxInt(N+(len(hQCoeffs)-1), maxInt(N+(len(f1QCoeffs)-1), len(rhs2Coeffs)-1)),
		)
		if maxDegEq1 < 0 {
			maxDegEq1 = 0
		}
		if maxDegEq2 < 0 {
			maxDegEq2 = 0
		}

		rows := (maxDegEq1 + 1) + (maxDegEq2 + 1)
		matrix := buildMatrix(rows, nVars+1)

		for k := 0; k <= maxDegEq1; k++ {
			for i := 0; i <= N; i++ {
				coeff := ops.zero()
				if i >= 1 {
					coeff = ops.add(coeff, ops.scaleByInt(coeffAt(qCoeffs, k-(i-1)), i))
				}
				coeff = ops.sub(coeff, coeffAt(qPrimeCoeffs, k-i))
				coeff = ops.add(coeff, coeffAt(f0QCoeffs, k-i))
				setEntry(matrix, k, i, coeff)
			}
			for i := 0; i <= N; i++ {
				setEntry(matrix, k, (N+1)+i, coeffAt(f1ZQCoeffs, k-i))
			}
			setEntry(matrix, k, nVars, coeffAt(rhs1Coeffs, k))
		}

		offset := maxDegEq1 + 1
		for k := 0; k <= maxDegEq2; k++ {
			row := offset + k
			for i := 0; i <= N; i++ {
				setEntry(matrix, row, i, coeffAt(f1QCoeffs, k-i))
			}
			for i := 0; i <= N; i++ {
				coeff := ops.zero()
				if i >= 1 {
					coeff = ops.add(coeff, ops.scaleByInt(coeffAt(qCoeffs, k-(i-1)), i))
				}
				coeff = ops.sub(coeff, coeffAt(qPrimeCoeffs, k-i))
				coeff = ops.add(coeff, coeffAt(hQCoeffs, k-i))
				setEntry(matrix, row, (N+1)+i, coeff)
			}
			setEntry(matrix, row, nVars, coeffAt(rhs2Coeffs, k))
		}

		sol, hasSol := solveMatrix(matrix, nVars)
		if !hasSol {
			continue
		}
		uCand, vCand, built := buildCandidate(sol, N)
		if !built {
			continue
		}
		return uCand, vCand, true
	}

	return nil, nil, false
}

type quadraticCoupledCoeffSet[T any] struct {
	q      []T
	qPrime []T
	f0Q    []T
	f1Q    []T
	f1ZQ   []T
	hQ     []T
	rhs1   []T
	rhs2   []T
}

func allQuadraticCoupledInputsInDomain(inputs []*RationalFunc, inDomain func(*RationalFunc) bool) bool {
	for _, rf := range inputs {
		if !inDomain(rf) {
			return false
		}
	}
	return true
}

func convertQuadraticCoupledCoeffSet[T any](
	prep *quadraticCoupledPrepared,
	convert func(*PolyMV) ([]T, error),
	derive func([]T) []T,
	errPrefix, domainLabel string,
) (*quadraticCoupledCoeffSet[T], error) {
	if prep == nil {
		return nil, fmt.Errorf("%s: nil prepared system", errPrefix)
	}
	if convert == nil {
		return nil, fmt.Errorf("%s: nil coefficient converter", errPrefix)
	}
	if derive == nil {
		return nil, fmt.Errorf("%s: nil coefficient derivative mapper", errPrefix)
	}

	convertNamed := func(name string, p *PolyMV) ([]T, error) {
		coeffs, err := convert(p)
		if err != nil {
			return nil, fmt.Errorf("%s: %s not in %s: %w", errPrefix, name, domainLabel, err)
		}
		return coeffs, nil
	}

	qCoeffs, err := convertNamed("Q", prep.Q)
	if err != nil {
		return nil, err
	}
	f0QCoeffs, err := convertNamed("f0Q", prep.f0Q)
	if err != nil {
		return nil, err
	}
	f1QCoeffs, err := convertNamed("f1Q", prep.f1Q)
	if err != nil {
		return nil, err
	}
	f1ZQCoeffs, err := convertNamed("f1ZQ", prep.f1ZQ)
	if err != nil {
		return nil, err
	}
	hQCoeffs, err := convertNamed("hQ", prep.hQ)
	if err != nil {
		return nil, err
	}
	rhs1Coeffs, err := convertNamed("rhs1", prep.rhs1)
	if err != nil {
		return nil, err
	}
	rhs2Coeffs, err := convertNamed("rhs2", prep.rhs2)
	if err != nil {
		return nil, err
	}

	qPrimeCoeffs := derive(qCoeffs)
	if qPrimeCoeffs == nil {
		qPrimeCoeffs = []T{}
	}

	return &quadraticCoupledCoeffSet[T]{
		q:      qCoeffs,
		qPrime: qPrimeCoeffs,
		f0Q:    f0QCoeffs,
		f1Q:    f1QCoeffs,
		f1ZQ:   f1ZQCoeffs,
		hQ:     hQCoeffs,
		rhs1:   rhs1Coeffs,
		rhs2:   rhs2Coeffs,
	}, nil
}

func verifyQuadraticCoupledCandidate(prep *quadraticCoupledPrepared, uCand, vCand *RationalFunc, D *DiffOperator, field *DifferentialField) bool {
	if prep == nil || D == nil || uCand == nil || vCand == nil {
		return false
	}
	res1 := D.DerivRationalFunc(uCand).Add(prep.f0.Mul(uCand)).Add(prep.f1Z.Mul(vCand)).Sub(prep.g0)
	res2 := D.DerivRationalFunc(vCand).Add(prep.h.Mul(vCand)).Add(prep.f1.Mul(uCand)).Sub(prep.g1)
	return IsZeroInField(res1, field) && IsZeroInField(res2, field)
}

func solveQuadraticCoupledPreparedSystem[T any, M any](
	prep *quadraticCoupledPrepared,
	coeffs *quadraticCoupledCoeffSet[T],
	ops quadraticCoeffOps[T],
	buildMatrix func(rows, cols int) M,
	setEntry func(matrix M, row, col int, value T),
	solveMatrix func(matrix M, nVars int) ([]T, bool),
	buildCandidate func(sol []T, N int) (u, v *RationalFunc, ok bool),
	D *DiffOperator,
	field *DifferentialField,
) (u, v *RationalFunc, ok bool) {
	if prep == nil || coeffs == nil {
		return nil, nil, false
	}
	uCand, vCand, found := solveQuadraticCoupledClearedSystem(
		coeffs.q, coeffs.qPrime, coeffs.f0Q, coeffs.f1Q, coeffs.f1ZQ, coeffs.hQ, coeffs.rhs1, coeffs.rhs2,
		ops, buildMatrix, setEntry, solveMatrix, buildCandidate,
	)
	if !found {
		return nil, nil, false
	}
	if verifyQuadraticCoupledCandidate(prep, uCand, vCand, D, field) {
		return uCand, vCand, true
	}
	return nil, nil, false
}

func solveQuadraticCoupledRationalBaseField(f0, f1, g0, g1, Z, alpha *RationalFunc, D *DiffOperator, baseVar string, field *DifferentialField) (u, v *RationalFunc, ok bool, err error) {
	f0, f1, g0, g1, Z, alpha = normalizeQuadraticCoupledInputs(f0, f1, g0, g1, Z, alpha)
	all := []*RationalFunc{f0, f1, g0, g1, Z, alpha}
	if !allQuadraticCoupledInputsInDomain(all, func(rf *RationalFunc) bool {
		return isRationalFuncInQx(rf, baseVar)
	}) {
		if field != nil {
			u, v, ok, err := solveQuadraticCoupledConstantBaseField(f0, f1, g0, g1, Z, alpha, D, baseVar, field)
			if err != nil || ok {
				return u, v, ok, err
			}
		}
		return nil, nil, false, nil
	}

	prep, err := prepareQuadraticCoupledSystemData(f0, f1, g0, g1, Z, alpha)
	if err != nil {
		return nil, nil, false, fmt.Errorf("solveQuadraticCoupledRationalBaseField: %w", err)
	}

	coeffs, err := convertQuadraticCoupledCoeffSet(
		prep,
		func(p *PolyMV) ([]*big.Rat, error) {
			return polyMVToRatSlice(p, baseVar)
		},
		derivRatSlice,
		"solveQuadraticCoupledRationalBaseField",
		fmt.Sprintf("Q(%s)", baseVar),
	)
	if err != nil {
		return nil, nil, false, err
	}

	ratOps := quadraticCoeffOps[*big.Rat]{
		zero: func() *big.Rat {
			return new(big.Rat)
		},
		isZero: func(r *big.Rat) bool {
			return r == nil || r.Sign() == 0
		},
		add: func(a, b *big.Rat) *big.Rat {
			out := new(big.Rat)
			if a != nil {
				out.Set(a)
			}
			if b != nil {
				out.Add(out, b)
			}
			return out
		},
		sub: func(a, b *big.Rat) *big.Rat {
			out := new(big.Rat)
			if a != nil {
				out.Set(a)
			}
			if b != nil {
				out.Sub(out, b)
			}
			return out
		},
		scaleByInt: func(a *big.Rat, n int) *big.Rat {
			out := new(big.Rat)
			if a != nil {
				out.Set(a)
				out.Mul(out, big.NewRat(int64(n), 1))
			}
			return out
		},
	}

	buildRatMatrix := func(rows, cols int) [][]*big.Rat {
		aug := make([][]*big.Rat, rows)
		for i := range aug {
			aug[i] = make([]*big.Rat, cols)
			for j := range aug[i] {
				aug[i][j] = new(big.Rat)
			}
		}
		return aug
	}
	setRatEntry := func(matrix [][]*big.Rat, row, col int, value *big.Rat) {
		if value == nil {
			matrix[row][col].SetInt64(0)
			return
		}
		matrix[row][col].Set(value)
	}
	solveRatMatrix := func(matrix [][]*big.Rat, nVars int) ([]*big.Rat, bool) {
		return solveRatLinearSystemAugmented(matrix, nVars)
	}
	buildRatCandidate := func(sol []*big.Rat, N int) (uCand, vCand *RationalFunc, ok bool) {
		U := NewPolyZero()
		V := NewPolyZero()
		for i := 0; i <= N; i++ {
			if i < len(sol) && sol[i] != nil && sol[i].Sign() != 0 {
				U = U.Add(NewPolyMVTerm(baseVar, i).Mul(NewPolyConst(new(big.Rat).Set(sol[i]))))
			}
			bIdx := (N + 1) + i
			if bIdx < len(sol) && sol[bIdx] != nil && sol[bIdx].Sign() != 0 {
				V = V.Add(NewPolyMVTerm(baseVar, i).Mul(NewPolyConst(new(big.Rat).Set(sol[bIdx]))))
			}
		}
		return NewRationalFunc(U, prep.Q), NewRationalFunc(V, prep.Q), true
	}

	uCand, vCand, found := solveQuadraticCoupledPreparedSystem(
		prep, coeffs,
		ratOps, buildRatMatrix, setRatEntry, solveRatMatrix, buildRatCandidate,
		D, field,
	)
	if !found {
		return nil, nil, false, nil
	}
	return uCand, vCand, true, nil
}

// solveQuadraticCoupledConstantBaseField solves the 2×2 coupled system in the base
// field K(baseVar) when coefficients lie in the constant field of K.
func solveQuadraticCoupledConstantBaseField(f0, f1, g0, g1, Z, alpha *RationalFunc, D *DiffOperator, baseVar string, field *DifferentialField) (u, v *RationalFunc, ok bool, err error) {
	if field == nil {
		return nil, nil, false, nil
	}
	f0, f1, g0, g1, Z, alpha = normalizeQuadraticCoupledInputs(f0, f1, g0, g1, Z, alpha)
	all := []*RationalFunc{f0, f1, g0, g1, Z, alpha}
	if !allQuadraticCoupledInputsInDomain(all, func(rf *RationalFunc) bool {
		return isRationalFuncInConstFieldX(rf, baseVar, field)
	}) {
		return nil, nil, false, nil
	}

	prep, err := prepareQuadraticCoupledSystemData(f0, f1, g0, g1, Z, alpha)
	if err != nil {
		return nil, nil, false, fmt.Errorf("solveQuadraticCoupledConstantBaseField: %w", err)
	}

	coeffs, err := convertQuadraticCoupledCoeffSet(
		prep,
		func(p *PolyMV) ([]*RationalFunc, error) {
			return polyMVToRFConstCoeffSlice(p, baseVar, field)
		},
		derivConstCoeffSliceRF,
		"solveQuadraticCoupledConstantBaseField",
		fmt.Sprintf("Const(K)(%s)", baseVar),
	)
	if err != nil {
		return nil, nil, false, err
	}

	rfOps := quadraticCoeffOps[*RationalFunc]{
		zero: func() *RationalFunc {
			return rationalZero
		},
		isZero: func(r *RationalFunc) bool {
			return r == nil || r.IsZero()
		},
		add: func(a, b *RationalFunc) *RationalFunc {
			if a == nil || a.IsZero() {
				if b == nil {
					return rationalZero
				}
				return b
			}
			if b == nil || b.IsZero() {
				return a
			}
			return a.Add(b)
		},
		sub: func(a, b *RationalFunc) *RationalFunc {
			if b == nil || b.IsZero() {
				if a == nil {
					return rationalZero
				}
				return a
			}
			if a == nil || a.IsZero() {
				return rationalZero.Sub(b)
			}
			return a.Sub(b)
		},
		scaleByInt: func(a *RationalFunc, n int) *RationalFunc {
			if a == nil || a.IsZero() {
				return rationalZero
			}
			return a.Mul(NewRationalFuncFromInt(n))
		},
	}
	buildRFMatrix := func(rows, cols int) *RFMatrix {
		return NewRFMatrix(rows, cols)
	}
	setRFEntry := func(matrix *RFMatrix, row, col int, value *RationalFunc) {
		if value == nil {
			matrix.Set(row, col, rationalZero)
			return
		}
		matrix.Set(row, col, value)
	}
	solveRFMatrix := func(matrix *RFMatrix, nVars int) ([]*RationalFunc, bool) {
		if inconsistentOverFreeParameters(matrix, baseVar, field) {
			return nil, false
		}
		sol, err := SolveLinearSystemAugmentedWithField(matrix, field)
		if err != nil || len(sol) != nVars {
			return nil, false
		}
		return sol, true
	}
	buildRFCandidate := func(sol []*RationalFunc, N int) (uCand, vCand *RationalFunc, ok bool) {
		uPoly := NewPolyOverFieldZero()
		vPoly := NewPolyOverFieldZero()
		for i := 0; i <= N; i++ {
			if i < len(sol) && sol[i] != nil && !IsZeroInField(sol[i], field) {
				if i == 0 {
					uPoly = uPoly.Add(NewPolyOverFieldConst(sol[i]))
				} else {
					uPoly = uPoly.Add(NewPolyOverFieldMonomial(baseVar, sol[i], i))
				}
			}
			bIdx := (N + 1) + i
			if bIdx < len(sol) && sol[bIdx] != nil && !IsZeroInField(sol[bIdx], field) {
				if i == 0 {
					vPoly = vPoly.Add(NewPolyOverFieldConst(sol[bIdx]))
				} else {
					vPoly = vPoly.Add(NewPolyOverFieldMonomial(baseVar, sol[bIdx], i))
				}
			}
		}

		uRF, err := PolyOverFieldToRationalFuncMultivariate(uPoly)
		if err != nil {
			return nil, nil, false
		}
		vRF, err := PolyOverFieldToRationalFuncMultivariate(vPoly)
		if err != nil {
			return nil, nil, false
		}
		qRF := NewRationalFunc(prep.Q, polyOne)
		return uRF.Div(qRF), vRF.Div(qRF), true
	}

	uCand, vCand, found := solveQuadraticCoupledPreparedSystem(
		prep, coeffs,
		rfOps, buildRFMatrix, setRFEntry, solveRFMatrix, buildRFCandidate,
		D, field,
	)
	if !found {
		return nil, nil, false, nil
	}
	return uCand, vCand, true, nil
}

func isRationalFuncInQx(r *RationalFunc, baseVar string) bool {
	if r == nil || r.IsZero() {
		return true
	}
	return polyMVIsUnivariateConstCoeff(r.Num, baseVar) && polyMVIsUnivariateConstCoeff(r.Den, baseVar)
}

func isRationalFuncInConstFieldX(r *RationalFunc, baseVar string, field *DifferentialField) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if field == nil {
		return false
	}
	if _, err := polyMVToRFConstCoeffSlice(r.Num, baseVar, field); err != nil {
		return false
	}
	if _, err := polyMVToRFConstCoeffSlice(r.Den, baseVar, field); err != nil {
		return false
	}
	return true
}

func polyMVIsUnivariateConstCoeff(p *PolyMV, baseVar string) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Var == "" {
		return true
	}
	if p.Var != baseVar {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			return false
		}
		// Coefficients must be constants in Q.
		if t.Coeff.Var != "" || t.Coeff.Head != nil {
			return false
		}
		if t.Coeff.Const == nil {
			return false
		}
	}
	if p.Const != nil && p.Const.Denom().Sign() == 0 {
		return false
	}
	return true
}

func polyMVToRFConstCoeffSlice(p *PolyMV, baseVar string, field *DifferentialField) ([]*RationalFunc, error) {
	if p == nil || p.IsZero() {
		return []*RationalFunc{rationalZero}, nil
	}
	if field == nil {
		return nil, fmt.Errorf("polyMVToRFConstCoeffSlice: nil field")
	}
	pof, err := polyMVToPolyOverFieldByVar(p, baseVar)
	if err != nil {
		return nil, err
	}
	deg := pof.Degree()
	if deg < 0 {
		return []*RationalFunc{rationalZero}, nil
	}
	coeffs := make([]*RationalFunc, deg+1)
	for i := range coeffs {
		coeffs[i] = rationalZero
	}
	if pof.Const != nil {
		coeffs[0] = pof.Const
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp <= deg {
			coeffs[t.Exp] = t.Coeff
		}
	}
	for i, coeff := range coeffs {
		if coeff == nil {
			coeffs[i] = rationalZero
			continue
		}
		if !IsConstantInField(coeff, field) {
			return nil, fmt.Errorf("polyMVToRFConstCoeffSlice: non-constant coefficient at degree %d", i)
		}
		reduced, err := ReduceRationalFuncModuloField(coeff, field)
		if err == nil && reduced != nil {
			coeffs[i] = reduced.Simplify()
		} else {
			coeffs[i] = coeff.Simplify()
		}
	}
	return trimRFCoeffSlice(coeffs), nil
}

func trimRFCoeffSlice(coeffs []*RationalFunc) []*RationalFunc {
	n := len(coeffs)
	for n > 1 {
		c := coeffs[n-1]
		if c == nil || c.IsZero() {
			n--
			continue
		}
		break
	}
	return coeffs[:n]
}

func derivConstCoeffSliceRF(coeffs []*RationalFunc) []*RationalFunc {
	if len(coeffs) <= 1 {
		return []*RationalFunc{rationalZero}
	}
	deriv := make([]*RationalFunc, len(coeffs)-1)
	for i := range deriv {
		deriv[i] = rationalZero
	}
	for i := 1; i < len(coeffs); i++ {
		if coeffs[i] == nil || coeffs[i].IsZero() {
			continue
		}
		deriv[i-1] = coeffs[i].Mul(NewRationalFuncFromInt(i)).Simplify()
	}
	return trimRFCoeffSlice(deriv)
}

// polyMVToRatSlice converts a univariate polynomial in baseVar with rational coefficients
// into a dense coefficient slice where coeffs[i] is the x^i coefficient.
func polyMVToRatSlice(p *PolyMV, baseVar string) ([]*big.Rat, error) {
	if p == nil || p.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, nil
	}
	if p.Var == "" {
		if p.Const == nil {
			return []*big.Rat{big.NewRat(0, 1)}, nil
		}
		return []*big.Rat{new(big.Rat).Set(p.Const)}, nil
	}
	if p.Var != baseVar {
		return nil, fmt.Errorf("polyMVToRatSlice: expected polynomial in %s, got %s", baseVar, p.Var)
	}
	if !polyMVIsUnivariateConstCoeff(p, baseVar) {
		return nil, fmt.Errorf("polyMVToRatSlice: non-constant coefficient encountered")
	}
	deg := p.Degree()
	coeffs := make([]*big.Rat, deg+1)
	for i := range coeffs {
		coeffs[i] = big.NewRat(0, 1)
	}
	if p.Const != nil {
		coeffs[0] = new(big.Rat).Set(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			continue
		}
		coeffs[t.Exp] = new(big.Rat).Set(t.Coeff.Const)
	}
	return trimRatSlice(coeffs), nil
}

func ratSliceToPolyMV(coeffs []*big.Rat, baseVar string) (*PolyMV, error) {
	coeffs = trimRatSlice(coeffs)
	if len(coeffs) == 0 {
		return NewPolyZero(), nil
	}
	// Build from highest degree down.
	var p *PolyMV = NewPolyZero()
	for exp := len(coeffs) - 1; exp >= 0; exp-- {
		if coeffs[exp] == nil || coeffs[exp].Sign() == 0 {
			continue
		}
		term := NewPolyMVTerm(baseVar, exp).Mul(NewPolyConst(new(big.Rat).Set(coeffs[exp])))
		p = p.Add(term)
	}
	return p, nil
}

func derivRatSlice(coeffs []*big.Rat) []*big.Rat {
	coeffs = trimRatSlice(coeffs)
	if len(coeffs) <= 1 {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	out := make([]*big.Rat, len(coeffs)-1)
	for i := 1; i < len(coeffs); i++ {
		c := coeffs[i]
		if c == nil || c.Sign() == 0 {
			out[i-1] = big.NewRat(0, 1)
			continue
		}
		out[i-1] = new(big.Rat).Mul(new(big.Rat).Set(c), big.NewRat(int64(i), 1))
	}
	return trimRatSlice(out)
}

func trimRatSlice(coeffs []*big.Rat) []*big.Rat {
	if len(coeffs) == 0 {
		return coeffs
	}
	i := len(coeffs) - 1
	for i > 0 {
		if coeffs[i] != nil && coeffs[i].Sign() != 0 {
			break
		}
		i--
	}
	return coeffs[:i+1]
}

func maxInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// solveRatLinearSystemAugmented solves an augmented linear system over Q using
// Gauss-Jordan elimination. It returns a particular solution with free variables set to 0.
func solveRatLinearSystemAugmented(aug [][]*big.Rat, nVars int) ([]*big.Rat, bool) {
	if len(aug) == 0 || nVars <= 0 {
		return nil, false
	}
	m := len(aug)
	n := nVars

	// Work on a deep copy since we'll mutate the matrix.
	work := make([][]*big.Rat, m)
	for i := range aug {
		if len(aug[i]) != n+1 {
			return nil, false
		}
		work[i] = make([]*big.Rat, n+1)
		for j := 0; j < n+1; j++ {
			work[i][j] = new(big.Rat).Set(aug[i][j])
		}
	}

	pivotRow := 0
	pivotCols := make([]int, n)
	for i := range pivotCols {
		pivotCols[i] = -1
	}

	for col := 0; col < n && pivotRow < m; col++ {
		piv := -1
		for r := pivotRow; r < m; r++ {
			if work[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv == -1 {
			continue
		}
		if piv != pivotRow {
			work[pivotRow], work[piv] = work[piv], work[pivotRow]
		}

		pivotVal := work[pivotRow][col]
		invPivot := new(big.Rat).Inv(pivotVal)
		for j := 0; j < n+1; j++ {
			work[pivotRow][j].Mul(work[pivotRow][j], invPivot)
		}

		for r := 0; r < m; r++ {
			if r == pivotRow {
				continue
			}
			factor := new(big.Rat).Set(work[r][col])
			if factor.Sign() == 0 {
				continue
			}
			for j := 0; j < n+1; j++ {
				tmp := new(big.Rat).Mul(factor, work[pivotRow][j])
				work[r][j].Sub(work[r][j], tmp)
			}
		}

		pivotCols[col] = pivotRow
		pivotRow++
	}

	// Check inconsistency.
	for r := 0; r < m; r++ {
		allZero := true
		for c := 0; c < n; c++ {
			if work[r][c].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && work[r][n].Sign() != 0 {
			return nil, false
		}
	}

	sol := make([]*big.Rat, n)
	for i := range sol {
		sol[i] = big.NewRat(0, 1)
	}
	for col := 0; col < n; col++ {
		r := pivotCols[col]
		if r >= 0 {
			sol[col] = new(big.Rat).Set(work[r][n])
		}
	}
	return sol, true
}
