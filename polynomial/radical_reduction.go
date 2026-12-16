// polynomial/radical_reduction.go
//
// Trager Appendix A: Simple Radical Reduction Operators
//
// For a simple radical extension k(y) where y^n = f ∈ k, every element
// can be written as Σ_{i=0}^{n-1} a_i · y^i with a_i ∈ k.
//
// The Ti operator projects onto the y^i component:
//   T_i(Σ a_j · y^j) = a_i
//
// These operators are defined via roots of unity:
//   T_i(α) = (1/n) Σ_{j=0}^{n-1} (σ^j(α)) / ω^{ij}
//
// where σ is the Galois automorphism σ(y) = ω·y and ω = e^{2πi/n}.
//
// For integration, we use the Ti operators to reduce integrands to simpler forms.
// Case 2: ∫ C/(W^k · y) dx reduces via degree matching
// Case 3: ∫ C/y dx uses logarithmic derivative reduction

package polynomial

import (
	"fmt"
	"math/big"
)

// TiOperator computes the Ti projection of an element in a radical extension.
// For element α = Σ_{j=0}^{n-1} a_j · y^j, returns a_i (the coefficient of y^i).
//
// Parameters:
//   - alpha: The element in k(y) as a RationalFunc
//   - i: The index of the projection (0 ≤ i < n)
//   - ext: The radical extension y^n = f
//
// Returns the coefficient a_i ∈ k.
func TiOperator(alpha *RationalFunc, i int, ext *RadicalExtension) (*RationalFunc, error) {
	if alpha == nil || alpha.IsZero() {
		return rationalZero, nil
	}

	if ext == nil {
		return nil, fmt.Errorf("TiOperator: nil radical extension")
	}

	n := ext.Degree
	if i < 0 || i >= n {
		return nil, fmt.Errorf("TiOperator: index i=%d out of range [0, %d)", i, n)
	}

	// Canonicalize α in k[y]/(y^n-f) so α is represented as Σ_{j=0}^{n-1} a_j y^j.
	// This handles denominators involving y via modular inversion.
	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err != nil {
		return nil, fmt.Errorf("TiOperator: building minimal polynomial failed: %w", err)
	}
	alphaPOF, err := rationalFuncToAlgebraicElementPOF(alpha, ext.Var, minPoly)
	if err != nil {
		return nil, fmt.Errorf("TiOperator: canonical reduction failed: %w", err)
	}

	coeff := coeffAtPolyOverField(alphaPOF, i)
	if coeff == nil {
		return rationalZero, nil
	}
	coeff = coeff.Simplify()
	// Coefficients of the y-basis representation must lie in the base field.
	if rationalFuncDependsOnVar(coeff, ext.Var) {
		return nil, fmt.Errorf("TiOperator: coefficient T_%d depends on radical variable %q after reduction", i, ext.Var)
	}
	return coeff, nil
}

// extractRadicalCoeffs extracts coefficients of y^j for j = 0..n-1 from a PolyMV
// in a simple radical extension y^n = f. Higher powers are reduced using y^n = f.
func extractRadicalCoeffs(p *PolyMV, ext *RadicalExtension) []*RationalFunc {
	n := ext.Degree
	result := make([]*RationalFunc, n)
	for i := range result {
		result[i] = rationalZero
	}

	if p == nil || p.IsZero() {
		return result
	}

	// Convert to a polynomial in y so we can collect all y-exponents even when y is
	// not the main variable.
	polyY, err := polyMVToPolyOverFieldByVar(p, ext.Var)
	if err != nil || polyY == nil {
		return result
	}

	// Constant term.
	if polyY.Const != nil && !polyY.Const.IsZero() {
		result[0] = result[0].Add(polyY.Const)
	}

	for t := polyY.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		exp := t.Exp
		if exp < n || ext.Radicand == nil {
			result[exp%n] = result[exp%n].Add(t.Coeff)
			continue
		}
		// Reduce y^exp using y^n = f so that each term lies in the basis
		// {1, y, ..., y^{n-1}}.
		// Source: Trager/images/Appendix/page_286.png (Appendix A.1, simple radical extension y^n=f,
		// basis {1, y, ..., y^{n-1}} and reduction by y^n = f).
		q := exp / n
		r := exp % n
		fPow := powRationalFunc(ext.Radicand, q)
		result[r] = result[r].Add(t.Coeff.Mul(fPow))
	}

	return result
}

// RadicalCase2Reduce handles Case 2 from Trager Appendix A.
// Integrates C/(W^k · y) where C, W ∈ k[x] and y^n = f.
//
// The reduction uses the formula:
//
//	∫ C/(W^k · y) dx = Σ b_j · y^{j-1} / W^{k-1} + ∫ A / (W^{k-1} · y) dx
//
// where the b_j are determined by equating highest degree terms.
func RadicalCase2Reduce(C, W *RationalFunc, k int, ext *RadicalExtension, D *DiffOperator) (*RationalFunc, *RationalFunc, error) {
	if ext == nil {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: nil extension")
	}

	if k <= 0 {
		return rationalZero, NewRationalFunc(C.Num, NewPolyVar(ext.Var)), nil
	}
	if C == nil || C.IsZero() {
		return rationalZero, rationalZero, nil
	}

	n := ext.Degree

	// For Case 2, we solve for coefficients b_j such that
	// D(Σ b_j · y^{j-1} / W^{k-1}) has the same leading part as C/(W^k · y)

	// Derivative of y^{j-1} / W^{k-1}:
	// D(y^{j-1}) = (j-1)·y^{j-2}·D(y) = (j-1)·y^{j-2}·(D(f)/(n·y^{n-1}))
	//            = (j-1)·D(f)·y^{j-n-1}/n
	// For y^{j-n-1}, if j-n-1 < 0, we use y^n = f to reduce

	// General degree constructive recurrence (Trager Appendix A.2.2):
	//   ((Bf)/(W^k y))' = (Bg - kW'hB)/(W^k y) + (B'h)/(W^{k-1} y),  h=f/W
	// Choose B such that Bg - kW'hB ≡ C (mod W), then
	//   C/(W^k y) = ((Bf)/(W^k y))' + (D - B'h)/(W^{k-1} y),  D=(C-(Bg-kW'hB))/W.
	// Repeating eliminates all powers of W.
	baseVar := findBaseVar(D)
	if baseVar == "" {
		baseVar = "x"
	}

	toPolyInBase := func(r *RationalFunc) (*PolyOverField, error) {
		if r == nil || r.IsZero() {
			return NewPolyOverFieldZero(), nil
		}
		if r.Den == nil || !r.Den.IsOne() {
			return nil, fmt.Errorf("expected polynomial over %s, got denominator %v", baseVar, r.Den)
		}
		p, err := polyMVToPolyOverFieldByVar(r.Num, baseVar)
		if err != nil {
			return nil, err
		}
		return normalizePolyOverFieldInput(p), nil
	}
	polyToRF := func(p *PolyOverField) (*RationalFunc, error) {
		if p == nil || p.IsZero() {
			return rationalZero, nil
		}
		return polyOverFieldFracToRationalFuncMultivariate(p, NewPolyOverFieldConst(rationalOne))
	}

	fPoly, err := toPolyInBase(ext.Radicand)
	if err != nil {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: non-polynomial radicand unsupported in general-degree case: %w", err)
	}
	WPoly, err := toPolyInBase(W)
	if err != nil {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: W must be polynomial in base field: %w", err)
	}
	CPoly, err := toPolyInBase(C)
	if err != nil {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: C must be polynomial in base field: %w", err)
	}
	if WPoly.IsZero() {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: zero W")
	}

	hPoly, remDiv, err := PolyDivide(fPoly, WPoly)
	if err != nil || !normalizePolyOverFieldInput(remDiv).IsZero() {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: W does not divide f in general-degree case")
	}

	fRF, err := polyToRF(fPoly)
	if err != nil {
		return nil, nil, err
	}
	hRF, err := polyToRF(hPoly)
	if err != nil {
		return nil, nil, err
	}
	Wprime := D.DerivRationalFunc(W)
	WprimePoly, err := toPolyInBase(Wprime)
	if err != nil {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: W' must stay in base field polynomial ring: %w", err)
	}
	WprimeRF, err := polyToRF(WprimePoly)
	if err != nil {
		return nil, nil, err
	}

	// g from (f/y)' = g/y with y^n = ext.Radicand.
	// Since y'/y = D(radicand)/(n*radicand), we have g = D(f) - f*(y'/y).
	Df := D.DerivRationalFunc(fRF)
	nRF := NewRationalConst(big.NewRat(int64(n), 1))
	yPrimeOverY := Df.Div(nRF.Mul(ext.Radicand)).Simplify()
	gRF := Df.Sub(fRF.Mul(yPrimeOverY)).Simplify()
	gPoly, err := toPolyInBase(gRF)
	if err != nil {
		return nil, nil, fmt.Errorf("RadicalCase2Reduce: g is not polynomial in base field: %w", err)
	}
	gRF, _ = polyToRF(gPoly)

	currentC := CPoly
	currentK := k
	algPart := rationalZero
	yRF := NewRationalFunc(NewPolyVar(ext.Var), polyOne)

	for currentK > 1 {
		kRF := NewRationalConst(big.NewRat(int64(currentK), 1))
		coeffRF := gRF.Sub(kRF.Mul(WprimeRF).Mul(hRF)).Simplify()
		coeffPoly, err := toPolyInBase(coeffRF)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: coefficient Bg-kW'hB leaves base polynomial ring: %w", err)
		}
		_, coeffMod, err := PolyDivide(coeffPoly, WPoly)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: modulo reduction failed: %w", err)
		}
		coeffMod = normalizePolyOverFieldInput(coeffMod)
		invCoeffMod, err := invertPolyOverFieldMod(coeffMod, WPoly)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: cannot invert coefficient modulo W: %w", err)
		}

		_, Cmod, err := PolyDivide(currentC, WPoly)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: C mod W failed: %w", err)
		}
		Bpoly := normalizePolyOverFieldInput(Cmod.Mul(invCoeffMod))
		_, Bpoly, err = PolyDivide(Bpoly, WPoly)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: B mod W reduction failed: %w", err)
		}
		Bpoly = normalizePolyOverFieldInput(Bpoly)
		BRF, _ := polyToRF(Bpoly)

		// Algebraic term: (Bf)/(W^k y)
		Wk := rationalOne
		for i := 0; i < currentK; i++ {
			Wk = Wk.Mul(W)
		}
		stepAlg := BRF.Mul(fRF).Div(Wk).Div(yRF).Simplify()
		algPart = algPart.Add(stepAlg).Simplify()

		// D = (C - (Bg-kW'hB))/W
		bgTerm := BRF.Mul(coeffRF).Simplify()
		bgPoly, err := toPolyInBase(bgTerm)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: Bg-kW'hB not polynomial in base field: %w", err)
		}
		numerD := normalizePolyOverFieldInput(currentC.Sub(bgPoly))
		Dpoly, rem, err := PolyDivide(numerD, WPoly)
		if err != nil || !normalizePolyOverFieldInput(rem).IsZero() {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: expected exact division by W in recurrence")
		}

		Bprime, err := D.DerivPolyOverField(Bpoly)
		if err != nil {
			return nil, nil, fmt.Errorf("RadicalCase2Reduce: derivative of B failed: %w", err)
		}
		BprimeH := Bprime.Mul(hPoly)
		currentC = normalizePolyOverFieldInput(Dpoly.Sub(BprimeH))
		currentK--
	}

	// Reduced to Case 3 numerator: currentC / W.
	currentCRF, _ := polyToRF(currentC)
	remainder := currentCRF.Div(W).Simplify()
	return algPart, remainder, nil
}

// RadicalCase3Reduce handles Case 3 from Trager Appendix A.
// Integrates C/y where C ∈ k and y^n = f.
//
// The return contains:
//   - AlgebraicPart: a rational element in k(y) produced by Case-3 reduction
//   - LogParts: logarithmic terms when the residual is a logarithmic derivative.
type RadicalCase3Result struct {
	AlgebraicPart *RationalFunc
	LogParts      []LogPart
}

// Uses Appendix A.2.3 reduction equation:
//
//	D(B*f/y) = (f*DB + g*B)/y, with g = ((n-1)/n)Df for y^n=f.
//
// When f*DB + g*B = C has a polynomial solution B, we get an algebraic antiderivative B*f/y.
// Otherwise, in the quadratic case we fall back to explicit logarithmic-derivative solving.
func RadicalCase3Reduce(C *RationalFunc, ext *RadicalExtension, D *DiffOperator) (*RadicalCase3Result, error) {
	return radicalCase3ReduceInternal(C, ext, D, true)
}

func radicalCase3ReduceInternal(C *RationalFunc, ext *RadicalExtension, D *DiffOperator, allowGeneralFallback bool) (*RadicalCase3Result, error) {
	if ext == nil {
		return nil, fmt.Errorf("RadicalCase3Reduce: nil extension")
	}

	result := &RadicalCase3Result{
		AlgebraicPart: rationalZero,
		LogParts:      nil,
	}

	if C == nil || C.IsZero() {
		return result, nil
	}
	if D == nil {
		return nil, fmt.Errorf("RadicalCase3Reduce: nil derivation")
	}
	if ext.Radicand == nil || ext.Radicand.IsZero() {
		return nil, fmt.Errorf("RadicalCase3Reduce: invalid radicand")
	}

	baseVar := findBaseVar(D)
	if baseVar == "" || baseVar == ext.Var {
		baseVar = "x"
	}
	yRF := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
	case3Integrand := C.Div(yRF).Simplify()
	tryGeneralCase3Fallback := func(reason string) (*RadicalCase3Result, error) {
		// First try a fully local algebraic RDE solve in k(y), independent of the
		// registered algebraic integrator hook.
		if localRes, ok, err := solveCase3ByLocalAlgebraicRDE(case3Integrand, ext, D, baseVar); err == nil && ok && localRes != nil {
			if localRes.AlgebraicPart != nil && !localRes.AlgebraicPart.IsZero() {
				result.AlgebraicPart = result.AlgebraicPart.Add(localRes.AlgebraicPart).Simplify()
			}
			if len(localRes.LogParts) > 0 {
				result.LogParts = append(result.LogParts, localRes.LogParts...)
			}
			return result, nil
		} else if err != nil {
			return nil, fmt.Errorf("RadicalCase3Reduce: %s; local algebraic RDE fallback failed: %w", reason, err)
		}

		if !allowGeneralFallback {
			// Non-recursive fallback for internal reduction calls: try the
			// registered algebraic integrator directly, but do not recurse back
			// through IntegrateRadical.
			if delegated, ok, err := integrateRadicalViaRegisteredAlgebraicIntegrator(case3Integrand, D, ext, baseVar, nil); ok {
				if err != nil {
					return nil, fmt.Errorf("RadicalCase3Reduce: %s; delegated non-recursive fallback failed: %w", reason, err)
				}
				if delegated == nil || !delegated.Elementary {
					return nil, fmt.Errorf("RadicalCase3Reduce: %s; delegated non-recursive fallback has no elementary antiderivative", reason)
				}
				if delegated.Integral != nil && !delegated.Integral.IsZero() {
					result.AlgebraicPart = result.AlgebraicPart.Add(delegated.Integral).Simplify()
				}
				if len(delegated.LogParts) > 0 {
					result.LogParts = append(result.LogParts, delegated.LogParts...)
				}
				return result, nil
			}
			return nil, fmt.Errorf("RadicalCase3Reduce: %s; recursive general fallback disabled", reason)
		}
		radRes, err := IntegrateRadical(case3Integrand, D, ext, baseVar)
		if err != nil {
			return nil, fmt.Errorf("RadicalCase3Reduce: %s; fallback general radical integration failed: %w", reason, err)
		}
		if radRes == nil || !radRes.Elementary {
			return nil, fmt.Errorf("RadicalCase3Reduce: %s; fallback general radical integration could not find elementary antiderivative", reason)
		}
		if radRes.Integral != nil && !radRes.Integral.IsZero() {
			result.AlgebraicPart = result.AlgebraicPart.Add(radRes.Integral).Simplify()
		}
		if len(radRes.LogParts) > 0 {
			result.LogParts = append(result.LogParts, radRes.LogParts...)
		}
		return result, nil
	}

	cPoly, err := rationalFuncToPolynomialInVar(C, baseVar, ext.Var)
	if err != nil {
		return nil, fmt.Errorf("RadicalCase3Reduce: C must be a base-field polynomial in %q: %w", baseVar, err)
	}
	fPoly, err := rationalFuncToPolynomialInVar(ext.Radicand, baseVar, ext.Var)
	if err != nil {
		return nil, fmt.Errorf("RadicalCase3Reduce: radicand must be a base-field polynomial in %q: %w", baseVar, err)
	}
	cPoly = normalizePolyOverFieldInput(cPoly)
	fPoly = normalizePolyOverFieldInput(fPoly)
	if cPoly.IsZero() || fPoly.IsZero() {
		return result, nil
	}

	// First try the direct A.2.3 reduction equation f*DB + g*B = C.
	if algPart, ok := solveCase3AlgebraicPartByRDE(cPoly, fPoly, ext, D, baseVar); ok {
		result.AlgebraicPart = algPart
		return result, nil
	}

	// For non-quadratic residuals, continue with the general radical integration
	// algorithm over the same extension (which includes delegated algebraic
	// integration when registered and local residue/polynomial reductions).
	if ext.Degree != 2 {
		return tryGeneralCase3Fallback(
			fmt.Sprintf("non-quadratic Case-3 residual requires general radical integration (degree %d)", ext.Degree),
		)
	}

	cCoeff, err := polyOverFieldDenseRatCoeffs(cPoly)
	if err != nil {
		return tryGeneralCase3Fallback(fmt.Sprintf("non-rational C coefficients are not supported by explicit Case-3 solver (%v)", err))
	}
	fCoeff, err := polyOverFieldDenseRatCoeffs(fPoly)
	if err != nil {
		return tryGeneralCase3Fallback(fmt.Sprintf("non-rational radicand coefficients are not supported by explicit Case-3 solver (%v)", err))
	}

	degC := len(cCoeff) - 1
	degF := len(fCoeff) - 1
	if degC < 0 || degF < 1 {
		return nil, fmt.Errorf("RadicalCase3Reduce: invalid polynomial degrees deg(C)=%d deg(f)=%d", degC, degF)
	}

	// For quadratic C/y, we solve:
	//   U' = C V
	//   f V' + (f'/2) V = C U
	// and then construct log(U+Vy). The linear system itself is the exact
	// coefficient-level encoding of D(log(U+Vy)) = C/y in k(y), y^2=f.
	//
	// This search is degree-adaptive. Large elementary cases can require high degrees
	// (e.g. Trager/Schultz examples with high-degree logarithm arguments).
	maxQ, err := quadraticCase3MaxQ(degF)
	if err != nil {
		return nil, fmt.Errorf("RadicalCase3Reduce: %w", err)
	}
	for q := 0; q <= maxQ; q++ {
		uRF, vRF, ok := solveQuadraticCase3UV(cCoeff, fCoeff, degC, q, baseVar)
		if !ok {
			continue
		}
		arg := NewPolyOverFieldMonomial(ext.Var, vRF, 1).Add(NewPolyOverFieldConst(uRF))
		arg = normalizePolyOverFieldInput(arg)
		if arg == nil || arg.IsZero() {
			continue
		}
		result.LogParts = []LogPart{{
			CoeffPoly: NewPolyOverFieldConst(rationalOne),
			ArgPoly:   arg,
		}}
		return result, nil
	}

	// Appendix A.2.3 gives the quadratic C/y case an explicit logarithmic
	// construction. Use the heavier registered algebraic integrator only as a
	// fallback after that direct UV search fails.
	if delegated, ok, err := integrateRadicalViaRegisteredAlgebraicIntegrator(case3Integrand, D, ext, baseVar, nil); ok {
		if err == nil && delegated != nil && delegated.Elementary {
			if delegated.Integral != nil && !delegated.Integral.IsZero() {
				result.AlgebraicPart = result.AlgebraicPart.Add(delegated.Integral).Simplify()
			}
			if len(delegated.LogParts) > 0 {
				result.LogParts = append(result.LogParts, delegated.LogParts...)
			}
			return result, nil
		}
	}

	return nil, fmt.Errorf("RadicalCase3Reduce: no polynomial log-derivative solution found for quadratic Case 3 up to deg(V)=%d", maxQ)
}

func solveCase3ByLocalAlgebraicRDE(case3Integrand *RationalFunc, ext *RadicalExtension, D *DiffOperator, baseVar string) (*RadicalCase3Result, bool, error) {
	if case3Integrand == nil || case3Integrand.IsZero() || ext == nil || D == nil {
		return nil, false, nil
	}
	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err != nil {
		return nil, false, err
	}

	gPoly, err := rationalFuncToAlgebraicElementPOF(case3Integrand, ext.Var, minPoly)
	if err != nil {
		return nil, false, nil
	}

	solverField := NewDifferentialField(baseVar)
	if solverField != nil && solverField.DerivOp != nil && D.VarDeriv != nil {
		for v, dv := range D.VarDeriv {
			solverField.DerivOp.VarDeriv[v] = dv
		}
	}

	algRes, err := RischDEAlgebraic(
		NewPolyOverFieldZero(),
		gPoly,
		minPoly,
		ext.Var,
		D,
		solverField,
	)
	if err != nil || algRes == nil || !algRes.HasSolution || algRes.Y == nil {
		return nil, false, nil
	}

	antideriv, convErr := polyOverFieldFracToRationalFuncMultivariate(algRes.Y, NewPolyOverFieldConst(rationalOne))
	if convErr != nil || antideriv == nil {
		return nil, false, nil
	}
	ok, verifyErr := verifySimpleRadicalDerivativeMatch(antideriv, case3Integrand, D, ext)
	if verifyErr != nil {
		return nil, false, nil
	}
	if !ok {
		return nil, false, nil
	}

	return &RadicalCase3Result{
		AlgebraicPart: antideriv,
		LogParts:      nil,
	}, true, nil
}

func solveCase3AlgebraicPartByRDE(cPoly, fPoly *PolyOverField, ext *RadicalExtension, D *DiffOperator, baseVar string) (*RationalFunc, bool) {
	if cPoly == nil || fPoly == nil || D == nil || ext == nil || ext.Radicand == nil {
		return nil, false
	}
	n := ext.Degree
	if n <= 1 {
		return nil, false
	}

	dfPoly, err := D.DerivPolyOverField(fPoly)
	if err != nil {
		return nil, false
	}
	scale := NewRationalConst(big.NewRat(int64(n-1), int64(n)))
	gPoly := normalizePolyOverFieldInput(dfPoly.Mul(NewPolyOverFieldConst(scale)))

	// Degree heuristic for polynomial B in f*DB + g*B = C.
	nBound := cPoly.Degree() + 2
	if nBound < 0 {
		nBound = 0
	}

	var B *PolyOverField
	// Constant base case (D = d/dx, D|K = 0): f*B' + g*B = C is K-linear in the coefficients of B
	// and RdeBoundDegreeBase (Bronstein p.199, Chapter 6/page_215.png) bounds deg B exactly. For
	// g = ((n-1)/n)*f', -lc(g)/lc(f) = -((n-1)/n)*deg f is never a positive integer, so the bound
	// is max(0, deg C - deg f + 1). SPDESolve decides the same question through an extended
	// Euclidean step on f and g, whose Bezout coefficients over K = Q(params) swell without bound:
	// the RUBI 1.1.2.5 siblings of as7d (Q(a..f), deg f = 6) stalled there in MultiplyInK
	// (Ferratica-ecnq). Same routing as RischDERationalWithField (Ferratica-g797).
	if rdeHasConstantBaseCoefficients(fPoly, gPoly, cPoly, D, baseVar) {
		exact := RdeBoundDegreeBase(fPoly, gPoly, cPoly).Bound
		y, hasSolution, decided := solveConstantBaseRDEByCoefficients(fPoly, gPoly, cPoly, baseVar, exact)
		if decided {
			if !hasSolution {
				return nil, false
			}
			B = y
		}
	}
	if B == nil {
		var err error
		B, err = SPDESolve(fPoly, gPoly, cPoly, D, baseVar, nBound)
		if err != nil || B == nil {
			return nil, false
		}
	}
	B = normalizePolyOverFieldInput(B)

	DB, err := D.DerivPolyOverField(B)
	if err != nil {
		return nil, false
	}
	check := normalizePolyOverFieldInput(fPoly.Mul(DB).Add(gPoly.Mul(B)).Sub(cPoly))
	if check != nil && !check.IsZero() {
		return nil, false
	}

	bRF, err := polyOverFieldFracToRationalFuncMultivariate(B, NewPolyOverFieldConst(rationalOne))
	if err != nil || bRF == nil {
		return nil, false
	}
	// B*f/y written as B*y^(n-1) (y^n = f): the same element in canonical reduced form, the form
	// the local algebraic RDE fallback returns. The division by y is what made ∫sqrt(x) print as
	// 2*x^2/(3*sqrt(x)) once the constant-base coefficient system (Ferratica-ecnq) started
	// deciding cases SPDE had failed on.
	yPow := polyOne
	for i := 0; i < n-1; i++ {
		yPow = yPow.Mul(NewPolyVar(ext.Var))
	}
	algPart := bRF.Mul(NewRationalFunc(yPow, polyOne)).Simplify()
	if algPart == nil {
		return nil, false
	}
	return algPart, true
}

func rationalFuncToPolynomialInVar(r *RationalFunc, baseVar, forbiddenVar string) (*PolyOverField, error) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if forbiddenVar != "" && rationalFuncDependsOnVar(r, forbiddenVar) {
		return nil, fmt.Errorf("depends on forbidden variable %q", forbiddenVar)
	}
	if r.Den == nil || !r.Den.IsOne() {
		return nil, fmt.Errorf("non-polynomial denominator %v", r.Den)
	}
	p, err := polyMVToPolyOverFieldByVar(r.Num, baseVar)
	if err != nil {
		return nil, err
	}
	return normalizePolyOverFieldInput(p), nil
}

func polyOverFieldDenseRatCoeffs(p *PolyOverField) ([]*big.Rat, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, nil
	}
	deg := p.Degree()
	if deg < 0 {
		return []*big.Rat{big.NewRat(0, 1)}, nil
	}
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = big.NewRat(0, 1)
		ci := coeffAtPolyOverField(p, i)
		if ci == nil || ci.IsZero() {
			continue
		}
		rat, ok := rationalFuncAsRat(ci.Simplify())
		if !ok || rat == nil {
			return nil, fmt.Errorf("coefficient at exp %d is not rational constant: %v", i, ci)
		}
		out[i] = new(big.Rat).Set(rat)
	}
	return out, nil
}

func buildPolyOverFieldFromRatCoeffs(coeffs []*big.Rat, varName string) *PolyOverField {
	p := NewPolyOverFieldZero()
	for exp, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		rf := NewRationalConst(new(big.Rat).Set(c))
		if exp == 0 {
			p = p.Add(NewPolyOverFieldConst(rf))
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial(varName, rf, exp))
	}
	return normalizePolyOverFieldInput(p)
}

func ratMulInt(a *big.Rat, n int) *big.Rat {
	if a == nil || n == 0 {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Mul(a, big.NewRat(int64(n), 1))
}

func safeAddInt(a, b int) (int, bool) {
	maxInt := int(^uint(0) >> 1)
	minInt := -maxInt - 1
	if b > 0 && a > maxInt-b {
		return 0, false
	}
	if b < 0 && a < minInt-b {
		return 0, false
	}
	return a + b, true
}

func quadraticCase3MaxQ(degF int) (int, error) {
	if degF < 0 {
		return 0, fmt.Errorf("invalid deg(f)=%d for Case-3 search bound", degF)
	}
	maxInt := int(^uint(0) >> 1)
	limit := (maxInt - 24) / 2
	if degF > limit {
		return 0, fmt.Errorf("deg(f)=%d too large for Case-3 search bound computation", degF)
	}
	// THIS IS A SEARCH BUDGET, NOT A DEGREE BOUND (Ferratica-98ud).
	//
	// No bound in deg(f) exists, and it is worth being explicit so nobody spends time deriving
	// one. Counting degrees in the Case-3 system cancels the unknown: U' = C V forces
	// deg U = deg C + deg V + 1, and substituting into f V' + (f'/2) V = C U gives
	// deg f = 2*deg C + 2 with deg V dropping out entirely. The system relates deg C to deg f
	// and says nothing about deg V.
	//
	// What actually bounds deg V is the ORDER OF THE DIVISOR CLASS in the Jacobian: the
	// logarithm argument U + V*y has degree equal to the smallest l with l*D principal. Schultz
	// (pdf/done/IntegrationOnCurves.md, sec 2) exhibits y^2 = x^6+4x^5+6x^4-12x^3+33x^2-16x --
	// deg f = 6 -- where the principal divisor is A^29/B^28, so "the integration succeeds with
	// the quantity inside the logarithm having degree 29", and notes that hyperelliptic curves
	// with torsion of even higher order can be constructed. So the requirement is unbounded in
	// deg f, and any cap is a budget whose exhaustion is a DECLINE, never a proof of absence.
	// RadicalCase3Reduce reports exhaustion as an error naming this budget, which is correct.
	//
	// THE LOW-DEGREE REGIME IS GENUINELY BOUNDED, which is what justifies the floor. For y^2 = f:
	//
	//   deg f <= 2  =>  genus 0: every degree-0 divisor is already principal, so l = 1.
	//   deg f 3..4  =>  genus 1: by Mazur's torsion theorem the order of a rational torsion
	//                   point on an elliptic curve over Q is at most 12.
	//
	// Both sit far below 24, so the floor covers every genus <= 1 case with margin. That answers
	// the standing worry about a deg(f) <= 4 case needing q > 24: over Q it cannot happen.
	//
	// MEASURED over a full 8-shard gate with per-call instrumentation:
	//
	//   404 calls: 376 exhausted, 27 solved at q=0, and exactly ONE at q=26 (deg f=6, deg C=2).
	//   The exhausted calls -- which set the cost, since each runs the scan to completion --
	//   are deg f = 1:71, 2:144, 3:114, 4:43, 5:2, 8:2.
	//
	// So 372 of 376 fruitless scans are genus <= 1, where the floor is provably adequate, and
	// only 4 are in the unbounded regime. Growing the budget fast for deg f >= 5 therefore costs
	// almost nothing (measured +1.7% of total scan work) while giving the one case that exercises
	// the scan a margin of 38 instead of 2.
	if degF <= 4 {
		return 24, nil
	}
	return 8*degF + 16, nil
}

func cloneRatMatrix(rows [][]*big.Rat) [][]*big.Rat {
	out := make([][]*big.Rat, len(rows))
	for i := range rows {
		out[i] = make([]*big.Rat, len(rows[i]))
		for j := range rows[i] {
			if rows[i][j] != nil {
				out[i][j] = new(big.Rat).Set(rows[i][j])
			} else {
				out[i][j] = big.NewRat(0, 1)
			}
		}
	}
	return out
}

func addNonZeroRat(row []*big.Rat, idx int, c *big.Rat) {
	if c == nil || c.Sign() == 0 {
		return
	}
	if row[idx] == nil {
		row[idx] = new(big.Rat).Set(c)
		return
	}
	row[idx].Add(row[idx], c)
}

func isAllZeroRow(row []*big.Rat, nVars int) bool {
	for i := 0; i < nVars; i++ {
		if row[i] != nil && row[i].Sign() != 0 {
			return false
		}
	}
	return true
}

func solveQuadraticCase3UV(
	cCoeff, fCoeff []*big.Rat,
	degC, degV int,
	baseVar string,
) (*RationalFunc, *RationalFunc, bool) {
	if degV < 0 {
		return nil, nil, false
	}
	degU, ok := safeAddInt(degC, degV)
	if !ok {
		return nil, nil, false
	}
	degU, ok = safeAddInt(degU, 1)
	if !ok || degU < 0 {
		return nil, nil, false
	}
	nU, ok := safeAddInt(degU, 1)
	if !ok || nU <= 0 {
		return nil, nil, false
	}
	nV, ok := safeAddInt(degV, 1)
	if !ok || nV <= 0 {
		return nil, nil, false
	}
	nVars, ok := safeAddInt(nU, nV)
	if !ok || nVars <= 0 {
		return nil, nil, false
	}

	uIdx := func(i int) int { return i }
	vIdx := func(i int) int { return nU + i }

	var rows [][]*big.Rat

	// Eq A: U' - C*V = 0
	maxDegA := degU
	cDeg := len(cCoeff) - 1
	if cDegV, ok := safeAddInt(cDeg, degV); ok && cDegV > maxDegA {
		maxDegA = cDegV
	}
	for k := 0; k <= maxDegA; k++ {
		row := make([]*big.Rat, nVars+1)
		for i := range row {
			row[i] = big.NewRat(0, 1)
		}
		if k+1 <= degU {
			addNonZeroRat(row, uIdx(k+1), big.NewRat(int64(k+1), 1))
		}
		for i := 0; i <= cDeg; i++ {
			if cCoeff[i] == nil || cCoeff[i].Sign() == 0 {
				continue
			}
			j := k - i
			if j < 0 || j > degV {
				continue
			}
			addNonZeroRat(row, vIdx(j), new(big.Rat).Neg(cCoeff[i]))
		}
		if !isAllZeroRow(row, nVars) {
			rows = append(rows, row)
		}
	}

	// Eq B: f*V' + (f'/2)*V - C*U = 0
	fDeg := len(fCoeff) - 1
	maxDegB, ok := safeAddInt(fDeg, degV)
	if !ok {
		return nil, nil, false
	}
	if cDegU, ok := safeAddInt(cDeg, degU); ok && cDegU > maxDegB {
		maxDegB = cDegU
	}
	for k := 0; k <= maxDegB; k++ {
		row := make([]*big.Rat, nVars+1)
		for i := range row {
			row[i] = big.NewRat(0, 1)
		}
		// f * V'
		for i := 0; i <= fDeg; i++ {
			if fCoeff[i] == nil || fCoeff[i].Sign() == 0 {
				continue
			}
			r := k - i
			j := r + 1
			if j < 0 || j > degV {
				continue
			}
			term := ratMulInt(fCoeff[i], j)
			addNonZeroRat(row, vIdx(j), term)
		}
		// (f'/2) * V
		for i := 1; i <= fDeg; i++ {
			if fCoeff[i] == nil || fCoeff[i].Sign() == 0 {
				continue
			}
			exp := i - 1
			j := k - exp
			if j < 0 || j > degV {
				continue
			}
			fdHalf := new(big.Rat).Mul(fCoeff[i], big.NewRat(int64(i), 2))
			addNonZeroRat(row, vIdx(j), fdHalf)
		}
		// -C * U
		for i := 0; i <= cDeg; i++ {
			if cCoeff[i] == nil || cCoeff[i].Sign() == 0 {
				continue
			}
			j := k - i
			if j < 0 || j > degU {
				continue
			}
			addNonZeroRat(row, uIdx(j), new(big.Rat).Neg(cCoeff[i]))
		}
		if !isAllZeroRow(row, nVars) {
			rows = append(rows, row)
		}
	}

	if len(rows) == 0 {
		return nil, nil, false
	}

	// Homogeneous system: enforce non-triviality with one normalization equation.
	indices := make([]int, 0, nVars)
	for j := degV; j >= 0; j-- {
		indices = append(indices, vIdx(j))
	}
	for j := degU; j >= 0; j-- {
		indices = append(indices, uIdx(j))
	}

	// buildFromSolution applies the exact coefficient-space checks and constructs the
	// (U, V) polynomials from a candidate solution vector. Shared by both the fast
	// nullspace path and the exact per-normalization fallback so their acceptance logic
	// is byte-for-byte identical.
	buildFromSolution := func(sol []*big.Rat) (*RationalFunc, *RationalFunc, bool) {
		if len(sol) != nVars || !ratLinearSolutionSatisfiesRows(rows, sol, nVars) {
			return nil, nil, false
		}
		uCoeff := make([]*big.Rat, nU)
		vCoeff := make([]*big.Rat, nV)
		for i := 0; i < nU; i++ {
			uCoeff[i] = new(big.Rat).Set(sol[uIdx(i)])
		}
		for i := 0; i < nV; i++ {
			vCoeff[i] = new(big.Rat).Set(sol[vIdx(i)])
		}
		uPoly := buildPolyOverFieldFromRatCoeffs(uCoeff, baseVar)
		vPoly := buildPolyOverFieldFromRatCoeffs(vCoeff, baseVar)
		if uPoly == nil || vPoly == nil || (uPoly.IsZero() && vPoly.IsZero()) {
			return nil, nil, false
		}
		uRF, errU := polyOverFieldFracToRationalFuncMultivariate(uPoly, NewPolyOverFieldConst(rationalOne))
		vRF, errV := polyOverFieldFracToRationalFuncMultivariate(vPoly, NewPolyOverFieldConst(rationalOne))
		if errU != nil || errV != nil || uRF == nil || vRF == nil {
			return nil, nil, false
		}
		return uRF, vRF, true
	}

	// The system U'-C·V = 0, f·V'+(f'/2)·V-C·U = 0 is homogeneous, so its solutions form
	// a subspace and each normalization var[normIdx]=1 just selects one representative.
	// The previous code re-solved the whole system once per normalization index
	// (radical_reduction.go: O(nVars) exact-rational Gaussian eliminations, each O(nVars^3)
	// with big.Rat coefficient growth — O(nVars^4), the dominant cost of a failing Case-3
	// scan and the source of the trig-carrier hang, Ferratica-e5ue). Instead
	// compute the solution space ONCE from the reduced row echelon form:
	//   dim 0 (only the trivial solution): no nontrivial (U,V) exists — every
	//         normalization would be inconsistent, so decline immediately.
	//   dim 1 (a unique log argument up to scale, the generic elementary case): the
	//         nullspace vector is unique up to scaling, and for a 1-dimensional space the
	//         unique solution with var[normIdx]=1 is exactly that vector divided by its
	//         normIdx component — byte-for-byte what solving rows+{var=1} returned. Try
	//         the normalization indices in the SAME order and accept the first that builds.
	//   dim >= 2 (rare, degenerate): fall back to the exact per-normalization search so a
	//         higher-dimensional space keeps solveRatLinearSystem's exact free-variable
	//         convention. Correctness is never traded for the fast path.
	nullDim, nv := case3HomogeneousNullspace(rows, nVars)
	switch {
	case nullDim == 0:
		return nil, nil, false
	case nullDim == 1:
		for _, normIdx := range indices {
			if nv[normIdx].Sign() == 0 {
				continue
			}
			inv := new(big.Rat).Inv(nv[normIdx])
			sol := make([]*big.Rat, nVars)
			for i := range sol {
				sol[i] = new(big.Rat).Mul(nv[i], inv)
			}
			if uRF, vRF, ok := buildFromSolution(sol); ok {
				return uRF, vRF, true
			}
		}
		return nil, nil, false
	default:
		for _, normIdx := range indices {
			aug := cloneRatMatrix(rows)
			norm := make([]*big.Rat, nVars+1)
			for i := range norm {
				norm[i] = big.NewRat(0, 1)
			}
			norm[normIdx] = big.NewRat(1, 1)
			norm[nVars] = big.NewRat(1, 1)
			aug = append(aug, norm)

			sol, ok := solveRatLinearSystem(aug, nVars)
			if !ok {
				continue
			}
			if uRF, vRF, ok := buildFromSolution(sol); ok {
				return uRF, vRF, true
			}
		}
		return nil, nil, false
	}
}

// case3HomogeneousNullspace forward-eliminates the coefficient columns (0..nVars-1) of a
// homogeneous system to (unreduced) row echelon form and returns the dimension of the
// solution space. When that dimension is exactly 1 it also returns the unique nullspace
// vector (free variable set to 1, others back-substituted). It deliberately does NOT
// normalize pivot rows: dividing a whole row by its pivot inflates big.Rat numerator and
// denominator sizes far faster than the fraction growth of plain elimination, which is the
// very cost this reduction exists to avoid. The elimination and back-substitution mirror
// solveRatLinearSystem exactly (first-nonzero partial pivoting, eliminate below, columns to
// the right in back-substitution), so for a 1-dimensional space the returned vector — once
// scaled so its normalization component is 1 — is byte-for-byte the solution that appending
// var[normIdx]=1 and solving would have produced. The RHS column is omitted because it is
// identically zero here.
func case3HomogeneousNullspace(rows [][]*big.Rat, nVars int) (nullDim int, nv []*big.Rat) {
	m := len(rows)
	M := make([][]*big.Rat, m)
	for i := range M {
		M[i] = make([]*big.Rat, nVars)
		for j := 0; j < nVars; j++ {
			if j < len(rows[i]) && rows[i][j] != nil {
				M[i][j] = new(big.Rat).Set(rows[i][j])
			} else {
				M[i][j] = big.NewRat(0, 1)
			}
		}
	}
	pivotCol := make([]int, 0, m)
	pivotRow := make([]int, 0, m)
	isPivot := make([]bool, nVars)
	row := 0
	for col := 0; col < nVars && row < m; col++ {
		pr := -1
		for r := row; r < m; r++ {
			if M[r][col].Sign() != 0 {
				pr = r
				break
			}
		}
		if pr < 0 {
			continue
		}
		M[row], M[pr] = M[pr], M[row]
		pivot := M[row][col]
		for r := row + 1; r < m; r++ {
			if M[r][col].Sign() == 0 {
				continue
			}
			mul := new(big.Rat).Quo(M[r][col], pivot)
			for c := col; c < nVars; c++ {
				M[r][c].Sub(M[r][c], new(big.Rat).Mul(mul, M[row][c]))
			}
		}
		pivotCol = append(pivotCol, col)
		pivotRow = append(pivotRow, row)
		isPivot[col] = true
		row++
	}
	nullDim = nVars - len(pivotCol)
	if nullDim != 1 {
		return nullDim, nil
	}
	fc := -1
	for c := 0; c < nVars; c++ {
		if !isPivot[c] {
			fc = c
			break
		}
	}
	nv = make([]*big.Rat, nVars)
	for i := range nv {
		nv[i] = big.NewRat(0, 1)
	}
	nv[fc] = big.NewRat(1, 1)
	for i := len(pivotCol) - 1; i >= 0; i-- {
		pc := pivotCol[i]
		r := pivotRow[i]
		acc := big.NewRat(0, 1)
		for c := pc + 1; c < nVars; c++ {
			if M[r][c].Sign() != 0 && nv[c].Sign() != 0 {
				acc.Add(acc, new(big.Rat).Mul(M[r][c], nv[c]))
			}
		}
		nv[pc] = new(big.Rat).Neg(new(big.Rat).Quo(acc, M[r][pc]))
	}
	return nullDim, nv
}

func ratLinearSolutionSatisfiesRows(rows [][]*big.Rat, sol []*big.Rat, nVars int) bool {
	if len(sol) < nVars {
		return false
	}
	for _, row := range rows {
		if len(row) < nVars+1 {
			return false
		}
		lhs := big.NewRat(0, 1)
		for i := 0; i < nVars; i++ {
			if row[i] == nil || row[i].Sign() == 0 || sol[i] == nil || sol[i].Sign() == 0 {
				continue
			}
			lhs.Add(lhs, new(big.Rat).Mul(row[i], sol[i]))
		}
		rhs := big.NewRat(0, 1)
		if row[nVars] != nil {
			rhs = row[nVars]
		}
		if lhs.Cmp(rhs) != 0 {
			return false
		}
	}
	return true
}

// NormalizeRadicalElement clears denominators involving the radical variable.
// For α = (n0 + n1·y)/(d0 + d1·y) where y^n = f, returns:
//
//	α = (n0' + n1'·y) / d where d ∈ k.
//
// This uses the conjugate multiplication technique.
func NormalizeRadicalElement(alpha *RationalFunc, ext *RadicalExtension) (*RationalFunc, error) {
	if alpha == nil || alpha.IsZero() {
		return rationalZero, nil
	}

	if ext == nil {
		return nil, fmt.Errorf("NormalizeRadicalElement: nil extension")
	}

	n := ext.Degree

	if n == 2 {
		return normalizeRadicalElementQuadratic(alpha, ext)
	}

	// General degree: canonicalize α in k[y]/(y^n-f). This clears denominators involving y
	// by replacing division with modular inversion modulo the minimal polynomial.
	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err != nil {
		return nil, fmt.Errorf("NormalizeRadicalElement: building minimal polynomial failed: %w", err)
	}
	pof, err := rationalFuncToAlgebraicElementPOF(alpha, ext.Var, minPoly)
	if err != nil {
		return nil, fmt.Errorf("NormalizeRadicalElement: canonical reduction failed: %w", err)
	}
	out, err := polyOverFieldToRationalFuncMultivariate(pof)
	if err != nil {
		return nil, fmt.Errorf("NormalizeRadicalElement: conversion failed: %w", err)
	}
	if out == nil {
		return rationalZero, nil
	}
	return out.Simplify(), nil
}

// normalizeRadicalElementQuadratic for y² = f.
func normalizeRadicalElementQuadratic(alpha *RationalFunc, ext *RadicalExtension) (*RationalFunc, error) {
	y := ext.Var
	f := ext.Radicand

	n0, n1 := extractRadicalCoeffsFromPolyMV(alpha.Num, ext)
	d0, d1 := extractRadicalCoeffsFromPolyMV(alpha.Den, ext)

	if d1.IsZero() {
		// Already normalized
		return alpha, nil
	}

	// Multiply by conjugate (d0 - d1·y)
	// Numerator: (n0 + n1·y)(d0 - d1·y) = (n0·d0 - n1·d1·f) + (n1·d0 - n0·d1)·y
	// Denominator: (d0 + d1·y)(d0 - d1·y) = d0² - d1²·f

	newN0 := n0.Mul(d0).Sub(n1.Mul(d1).Mul(f))
	newN1 := n1.Mul(d0).Sub(n0.Mul(d1))
	newDen := d0.Mul(d0).Sub(d1.Mul(d1).Mul(f))

	if newDen.IsZero() {
		return nil, fmt.Errorf("normalizeRadicalElementQuadratic: zero denominator after normalization")
	}

	// Build result: (newN0 + newN1·y) / newDen
	yPoly := NewPolyVar(y)
	numMV := newN0.Num.Mul(newDen.Den).Add(newN1.Num.Mul(yPoly).Mul(newDen.Den))
	denMV := newDen.Num.Mul(newN0.Den).Mul(newN1.Den)

	if denMV.IsZero() {
		return nil, fmt.Errorf("normalizeRadicalElementQuadratic: computation error")
	}

	return NewRationalFunc(numMV, denMV), nil
}

// ReduceRadicalPower reduces y^m to a form involving only y^0, ..., y^{n-1}.
// Uses y^n = f repeatedly.
//
// Returns coefficients [a_0, ..., a_{n-1}] such that y^m = Σ a_i · y^i.
func ReduceRadicalPower(m int, ext *RadicalExtension) ([]*RationalFunc, error) {
	if ext == nil {
		return nil, fmt.Errorf("ReduceRadicalPower: nil extension")
	}

	n := ext.Degree
	f := ext.Radicand
	if n <= 0 {
		return nil, fmt.Errorf("ReduceRadicalPower: invalid radical degree %d", n)
	}
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("ReduceRadicalPower: invalid radicand")
	}

	// Initialize result
	result := make([]*RationalFunc, n)
	for i := range result {
		result[i] = rationalZero
	}

	// Use Euclidean decomposition m = q*n + r with 0 <= r < n, valid for
	// positive and negative m. Then y^m = (y^n)^q * y^r = f^q * y^r.
	q := m / n
	r := m % n
	if r < 0 {
		r += n
		q--
	}
	fPow, err := rationalPow(f, q)
	if err != nil {
		return nil, fmt.Errorf("ReduceRadicalPower: cannot compute radicand power f^%d: %w", q, err)
	}
	result[r] = fPow
	return result, nil
}

// IntegrateSimpleRadical is the main entry point for Trager Appendix A integration.
// Integrates a rational function in a simple radical extension using
// the Ti operators and Case 2/3 reductions.
//
// This extends the existing IntegrateRadical with more sophisticated reductions.
func IntegrateSimpleRadical(a *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RadicalIntegrationResult, error) {
	return integrateSimpleRadicalInternal(a, D, ext, baseVar, true)
}

func integrateSimpleRadicalInternal(a *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string, tryStandardPath bool) (*RadicalIntegrationResult, error) {
	if a == nil || a.IsZero() {
		return &RadicalIntegrationResult{
			Integral:   rationalZero,
			Elementary: true,
		}, nil
	}

	// First, optionally try the standard integration path.
	var baseResult *RadicalIntegrationResult
	var baseErr error
	baseElementaryVerified := false
	if tryStandardPath {
		baseResult, baseErr = IntegrateRadical(a, D, ext, baseVar)
		if baseErr == nil && baseResult != nil && baseResult.Elementary {
			// Accept elementary standard-path results only when they carry explicit
			// transcendental parts (log parts) or when the rational antiderivative
			// differentiates back to the input.
			if len(baseResult.LogParts) > 0 {
				baseElementaryVerified = true
			} else if baseResult.Integral != nil {
				if D != nil && D.DerivRationalFunc(baseResult.Integral).Sub(a).Simplify().IsZero() {
					baseElementaryVerified = true
				}
			}
			if baseElementaryVerified {
				return baseResult, nil
			}
		}
	}

	// If standard path fails, try Appendix A reductions
	// 1. Normalize the integrand
	normalized, err := NormalizeRadicalElement(a, ext)
	if err != nil {
		return nil, err
	}

	// 2. Project onto components using Ti operators
	n := ext.Degree
	components := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		comp, err := TiOperator(normalized, i, ext)
		if err != nil {
			components[i] = rationalZero
		} else {
			components[i] = comp
		}
	}

	// 3. Integrate each component separately
	integral := rationalZero
	var logParts []LogPart
	var firstFailure error

	for i := 0; i < n; i++ {
		if components[i].IsZero() {
			continue
		}

		if i == 0 {
			// Component in base field
			baseIntegral, err := integrateRationalFuncInBaseField(components[i], D, baseVar)
			if err != nil {
				firstFailure = fmt.Errorf("IntegrateSimpleRadical: base component integration failed: %w", err)
				break
			}
			integral = integral.Add(baseIntegral)
		} else {
			// Component involves y^i.
			//
			// Only i = n-1 maps directly to Case 3:
			//   a_i*y^i = a_i*f / y
			// since y^n = f.
			//
			// For other i>0 in n>2, forcing Case 3 is incorrect. Defer to the
			// general radical integrator for that component.
			if i == n-1 {
				case3Input := components[i].Mul(ext.Radicand).Simplify()
				case3Result, err := radicalCase3ReduceInternal(case3Input, ext, D, tryStandardPath)
				if err != nil {
					firstFailure = fmt.Errorf("IntegrateSimpleRadical: case-3 reduction failed for component %d: %w", i, err)
					break
				}
				if case3Result != nil && case3Result.AlgebraicPart != nil && !case3Result.AlgebraicPart.IsZero() {
					integral = integral.Add(case3Result.AlgebraicPart)
				}
				if case3Result != nil && len(case3Result.LogParts) > 0 {
					logParts = append(logParts, case3Result.LogParts...)
				}
				continue
			}

			// General component fallback (e.g. y, y² for n=3 where only y² is Case 3).
			yPow := NewPolyVar(ext.Var)
			for j := 1; j < i; j++ {
				yPow = yPow.Mul(NewPolyVar(ext.Var))
			}
			compIntegrand := components[i].Mul(NewRationalFunc(yPow, polyOne)).Simplify()
			if !tryStandardPath {
				firstFailure = fmt.Errorf("IntegrateSimpleRadical: component %d requires general fallback with recursive standard path disabled", i)
				break
			}
			compRes, err := IntegrateRadical(compIntegrand, D, ext, baseVar)
			if err != nil || compRes == nil || !compRes.Elementary {
				if err != nil {
					firstFailure = fmt.Errorf("IntegrateSimpleRadical: component %d general fallback failed: %w", i, err)
				} else {
					firstFailure = fmt.Errorf("IntegrateSimpleRadical: component %d has no elementary antiderivative in fallback path", i)
				}
				break
			}
			if compRes.Integral != nil && !compRes.Integral.IsZero() {
				integral = integral.Add(compRes.Integral)
			}
			if len(compRes.LogParts) > 0 {
				logParts = append(logParts, compRes.LogParts...)
			}
		}
	}
	if firstFailure != nil {
		// Never claim success when fallback dropped a non-zero component.
		// If the primary algorithm produced a definitive answer, preserve it.
		if baseErr == nil && baseResult != nil && !baseResult.Elementary {
			return baseResult, nil
		}
		if baseErr != nil {
			return nil, fmt.Errorf("%w (standard path error: %v)", firstFailure, baseErr)
		}
		return nil, firstFailure
	}

	// Safety: when no logarithmic part was produced, the returned algebraic part
	// must differentiate back to the integrand in k(y). If not, signal failure so
	// callers can fall back to the general algebraic integrator.
	if len(logParts) == 0 {
		if ok, verifyErr := verifySimpleRadicalDerivativeMatch(integral, a, D, ext); verifyErr != nil {
			return nil, fmt.Errorf("IntegrateSimpleRadical: derivative verification failed: %w", verifyErr)
		} else if !ok {
			return nil, fmt.Errorf("IntegrateSimpleRadical: derivative verification failed (non-zero residual)")
		}
	}

	return &RadicalIntegrationResult{
		Integral:   integral,
		LogParts:   logParts,
		Elementary: true,
	}, nil
}

func verifySimpleRadicalDerivativeMatch(candidate, integrand *RationalFunc, D *DiffOperator, ext *RadicalExtension) (bool, error) {
	if D == nil || ext == nil {
		return false, fmt.Errorf("missing derivation or extension")
	}
	if candidate == nil {
		candidate = rationalZero
	}
	if integrand == nil {
		integrand = rationalZero
	}
	diff := derivRational(candidate, D, ext).Sub(integrand).Simplify()
	if diff == nil || diff.IsZero() || IsZeroConstant(diff) {
		return true, nil
	}
	if ext.Degree == 2 {
		diff = reducePolyByQuadratic(diff, ext.Var, ext.Radicand).Simplify()
		if diff == nil || diff.IsZero() || IsZeroConstant(diff) {
			return true, nil
		}
		return false, nil
	}
	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err != nil {
		return false, err
	}
	// Zero predicate over a radical FUNCTION extension: the numerator's reduction decides it,
	// so no power-basis canonicalization (and no modular inversion) is needed.
	reduced, err := reduceRationalFuncModuloAlgebraic(diff, minPoly, ext.Var, false, nil)
	if err != nil {
		return false, err
	}
	reduced = reduced.Simplify()
	return reduced == nil || reduced.IsZero() || IsZeroConstant(reduced), nil
}
