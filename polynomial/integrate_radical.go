package polynomial

import (
	"fmt"
	"math/big"
)

// RadicalExtension represents a simple radical extension k(t) where t^n = f ∈ k.
// This is the algebraic structure underlying sqrt, cube roots, etc.
//
// For example:
//   - √(1-x²): n=2, f=1-x², so t² = 1-x²
//   - ∛(x): n=3, f=x, so t³ = x
type RadicalExtension struct {
	Var      string        // Variable name for the radical (e.g., "y1")
	Degree   int           // n in t^n = f (2 for square root, 3 for cube root, etc.)
	Radicand *RationalFunc // f in t^n = f

	// routeWork is the request-local context of the integration request this extension serves, or
	// nil (direct library calls). Like DifferentialField.routeWork it is not part of the
	// extension's mathematics; its only consumer is the simple-radical adapter, which memoizes the
	// registered algebraic integrator per request (radical_adapter.go, Ferratica-e5gy2).
	// The radical helpers take no field, so the context travels on the extension they all share.
	routeWork *integrationRouteWork
}

// RadicalIntegrationResult holds the result of integrating in a radical extension.
type RadicalIntegrationResult struct {
	// Integral is the computed antiderivative (if Elementary is true)
	Integral *RationalFunc

	// LogParts contains logarithmic terms from residue reduction
	LogParts []LogPart

	// Elementary is true if the integral exists in elementary form
	Elementary bool
}

// IntegrateRadical integrates a rational function a ∈ k(t) where t^n = f ∈ k.
// This implements Bronstein's algorithm from Chapter 8 for simple radical extensions.
//
// The algorithm proceeds as follows:
// 1. Hermite Reduction: Find g₁ such that a - D(g₁) has square-free denominator
// 2. Residue Reduction: Extract logarithmic parts using norm and resultant
// 3. Polynomial Integration: Handle any remaining polynomial part
//
// Parameters:
//   - a: The integrand as a rational function in k(t)
//   - D: The derivation operator
//   - ext: The radical extension specification (t^n = f)
//   - baseVar: The base variable (usually "x")
//
// Returns the integral or a non-elementary indication.
func IntegrateRadical(a *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RadicalIntegrationResult, error) {
	return IntegrateRadicalWithField(a, D, ext, baseVar, nil)
}

// IntegrateRadicalWithField integrates a rational function a ∈ k(t) where t^n = f ∈ k,
// with access to the full differential field tower when available.
//
// This enables delegating selected cases (notably n>2) to the registered algebraic
// integrator, which implements Trager-style algebraic integration algorithms.
func IntegrateRadicalWithField(a *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string, field *DifferentialField) (*RadicalIntegrationResult, error) {
	if a == nil || a.IsZero() {
		return &RadicalIntegrationResult{
			Integral:   rationalZero,
			Elementary: true,
		}, nil
	}

	if ext == nil {
		return nil, fmt.Errorf("IntegrateRadical: radical extension must not be nil")
	}

	// Fast-path polynomial elements in k(t): no Hermite/residue work is needed,
	// so integrate directly in the polynomial radical layer.
	if a.Den != nil && a.Den.IsOne() {
		polyIntegral, err := RadicalPolyIntegrate(a, D, ext, baseVar)
		if err == nil {
			return &RadicalIntegrationResult{
				Integral:   polyIntegral,
				LogParts:   nil,
				Elementary: true,
			}, nil
		}
	}

	// Prefer the registered algebraic integrator when available.
	//
	// - For degree > 2 radicals, the local implementation is incomplete, so any
	//   delegated result (including errors) is authoritative.
	// - For quadratic radicals, delegation is tried first to capture elementary
	//   log/arctan parts from the full algebraic pipeline; on delegated error we
	//   fall back to the local quadratic path below.
	if res, ok, err := integrateRadicalViaRegisteredAlgebraicIntegrator(a, D, ext, baseVar, field); ok {
		if err == nil {
			return res, nil
		}
		if ext.Degree > 2 {
			return nil, err
		}
	}

	// Step 1: Hermite Reduction in k(t)
	// This gives us g₁ and h where a = D(g₁) + h and den(h) is square-free
	g1, h, err := RadicalHermiteReduce(a, D, ext, baseVar)
	if err != nil {
		return nil, fmt.Errorf("IntegrateRadical: Hermite reduction failed: %w", err)
	}

	// Step 2: Residue Reduction using norm computation
	// Extract logarithmic parts from h
	g2, logParts, isElementary, err := RadicalResidueReduce(h, D, ext, baseVar)
	if err != nil {
		return nil, fmt.Errorf("IntegrateRadical: Residue reduction failed: %w", err)
	}

	if !isElementary {
		return &RadicalIntegrationResult{
			Integral:   g1,
			LogParts:   logParts,
			Elementary: false,
		}, nil
	}

	// Step 3: Polynomial Integration
	// If there's a polynomial remainder, integrate it
	remainder := h.Sub(derivRational(g2, D, ext))
	if remainder != nil && !remainder.IsZero() {
		polyPart, err := RadicalPolyIntegrate(remainder, D, ext, baseVar)
		if err != nil {
			return nil, fmt.Errorf("IntegrateRadical: Polynomial integration failed: %w", err)
		}
		g2 = g2.Add(polyPart)
	}

	// Combine results: integral = g₁ + g₂
	integral := g1.Add(g2)

	return &RadicalIntegrationResult{
		Integral:   integral,
		LogParts:   logParts,
		Elementary: true,
	}, nil
}

// RadicalHermiteReduce performs Hermite reduction in a radical extension k(t).
// Given a = p/q ∈ k(t), finds g and h such that:
//   - a = D(g) + h
//   - den(h) is square-free
//
// The derivation D in k(t) satisfies D(t) = (t/nf)·D(f) for t^n = f.
func RadicalHermiteReduce(a *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, *RationalFunc, error) {
	// Convert a to PolyOverField for Hermite reduction
	aNum := RationalFuncToPolyOverField(NewRationalFunc(a.Num, polyOne), ext.Var)
	aDen := RationalFuncToPolyOverField(NewRationalFunc(a.Den, polyOne), ext.Var)

	if aNum == nil || aDen == nil {
		// a doesn't involve the radical variable, integrate in base field
		return rationalZero, a, nil
	}

	// Use existing HermiteReduce with modified derivative
	// The derivative of t in a radical extension t^n = f is:
	// D(t) = D(f)/(n·t^{n-1}) = t·D(f)/(n·f)
	gNum, gDen, hNum, hDen, err := HermiteReduce(aNum, aDen, D)
	if err != nil {
		return nil, nil, err
	}

	// Convert back to RationalFunc
	g := radicalPolyOverFieldFractionToRationalFunc(gNum, gDen, ext.Var)
	h := radicalPolyOverFieldFractionToRationalFunc(hNum, hDen, ext.Var)

	return g, h, nil
}

// RadicalResidueReduce performs residue reduction in a radical extension using the norm.
// For h with square-free denominator, this computes the logarithmic part of the integral.
//
// The key insight from Bronstein Chapter 8:
// - Compute the resultant R(z) = Res_t(num - z·D(den), den)
// - The roots of R(z) give the residues c_i
// - The logarithmic part is Σ c_i · log(gcd(num - c_i·D(den), den))
func RadicalResidueReduce(h *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, []LogPart, bool, error) {
	if h == nil || h.IsZero() {
		return rationalZero, nil, true, nil
	}

	// For quadratic extensions (n=2), we can use simplified norm formula
	if ext.Degree == 2 {
		return radicalResidueReduceQuadratic(h, D, ext, baseVar)
	}

	// For higher degree extensions, use general resultant method
	return radicalResidueReduceGeneral(h, D, ext, baseVar)
}

// radicalResidueReduceQuadratic implements the Rothstein-Trager algorithm for quadratic extensions.
//
// The goal is to compute the logarithmic part of the integral of h = Num/Den.
// In a quadratic extension K = k(t) where t^2 = f, any element can be written as a + b*t.
//
// The algorithm:
//  1. Write Num = n0 + n1*t and Den = d0 + d1*t.
//  2. Compute the derivative of Den in K: D(Den) = den' = g0 + g1*t.
//     Note: D(t) = D(f)/(2t) = D(f)*t / (2f).
//  3. Form the polynomial P(z) = Num - z * D(Den).
//     P(z) = (n0 - z*g0) + (n1 - z*g1)*t.
//  4. Compute the resultant w.r.t t: R(z) = Res_t(P(z), t^2 - f).
//     For quadratic, this is the Norm: N(A + B*t) = A^2 - B^2*f.
//     R(z) = (n0 - z*g0)^2 - (n1 - z*g1)^2 * f.
//  5. Factor R(z) to find residues c_i.
//  6. For each c_i, the log argument is gcd(Num - c_i*D(Den), Den).
//     Since Den is linear in t (irreducible in K), the gcd is Den itself.
//
// Returns the rational part (zero for pure log integration) and the log parts.
func radicalResidueReduceQuadratic(h *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, []LogPart, bool, error) {
	t := ext.Var
	f := ext.Radicand // f is a RationalFunc in k(x)

	// 1. Extract coefficients: h.Num = n0 + n1*t, h.Den = d0 + d1*t
	n0, n1 := extractRadicalCoeffsFromPolyMV(h.Num, ext)
	d0, d1 := extractRadicalCoeffsFromPolyMV(h.Den, ext)

	// If denominator doesn't involve t, fall back to base field integration logic
	// (This usually shouldn't happen if called correctly, but handled for safety)
	if d1.IsZero() {
		return rationalZero, nil, true, nil
	}

	// Special case: when d0 = 0 (denominator is purely d1*y with no constant term),
	// we can rationalize by multiplying by y/y² = y/f:
	//   (n0 + n1*y) / (d1*y) = (n0*y + n1*y²) / (d1*y²) = (n0*y + n1*f) / (d1*f)
	// This converts a "residue" case into a polynomial integration case.
	// Source: Trager/images/Appendix/page_286.png (Appendix A, rationalization of simple radicals)
	//
	// IMPORTANT: This only gives an elementary integral when D(f) is constant.
	// For y² = f, D(y) = D(f)/(2y), so D(2y) = D(f)/y.
	// Thus ∫ 1/y dx = 2y only when D(f) = 1 (f linear in base var).
	// When D(f) is not constant, the integral is typically non-elementary.
	if d0.IsZero() && !f.IsZero() {
		Df := D.DerivRationalFunc(f)
		if Df.IsZero() {
			// f is constant - this shouldn't happen for a proper radical, fallback
			return nil, nil, false, fmt.Errorf("radicalResidueReduceQuadratic: radicand has zero derivative")
		}

		// Check if D(f) is constant (D(D(f)) = 0)
		DDf := D.DerivRationalFunc(Df)
		if !DDf.IsZero() {
			// D(f) is not constant - the integral ∫ 1/y dx is non-elementary.
			// Fall through to standard residue reduction which will produce
			// symbolic log parts, correctly indicating the non-elementarity.
			// Do NOT apply the rationalization - it would give wrong answers.
		} else {
			// D(f) is constant - apply the rationalization formula
			// Compute the rationalized form: (n0*y + n1*f) / (d1*f)
			baseDen := d1.Mul(f)
			if baseDen.IsZero() {
				return nil, nil, false, fmt.Errorf("radicalResidueReduceQuadratic: zero base denominator after rationalization")
			}

			// For the linear part (n0/(d1*f))*y: this is ∫ c*y dx where c = n0/(d1*f)
			// Since D(y) = D(f)/(2y) for y² = f, we have:
			// D(2y) = 2*D(y) = 2*D(f)/(2y) = D(f)/y
			// So D(2y/D(f)) = 1/y when D(f) is constant
			// Thus g = 2*c*f/D(f) * y

			linearCoeff := rationalZero
			if !n0.IsZero() {
				linearCoeff = n0.Div(baseDen) // c = n0/(d1*f)
			}

			canApply := true
			var A *RationalFunc
			if !linearCoeff.IsZero() {
				twoRat := NewRationalConst(big.NewRat(2, 1))
				A = twoRat.Mul(linearCoeff).Mul(f).Div(Df)
				dA := D.DerivRationalFunc(A)
				if dA != nil && !dA.IsZero() {
					canApply = false
				}
			}

			if canApply {
				result := rationalZero

				// Linear term: ∫ linearCoeff*y dx = A*y, with A constant.
				if !linearCoeff.IsZero() && A != nil {
					yPoly := NewPolyVar(t)
					resultNum := A.Num.Mul(yPoly)
					resultDen := A.Den
					result = NewRationalFunc(resultNum, resultDen)
				}

				// Handle constant term n1/d1 if present (needs base field integration)
				if !n1.IsZero() {
					constCoeff := n1.Div(d1)
					// ∫ constCoeff dx in base field
					constIntegral, err := integrateRationalFuncInBaseField(constCoeff, D, baseVar)
					if err == nil && constIntegral != nil && !constIntegral.IsZero() {
						result = result.Add(constIntegral)
					}
				}

				return result, nil, true, nil
			}
		}
	}

	// 2. Compute coefficients of D(Den) = g0 + g1*t
	// D(d0 + d1*t) = D(d0) + D(d1)*t + d1*D(t)
	//              = D(d0) + D(d1)*t + d1 * (f' / 2f) * t
	//              = D(d0) + [ D(d1) + d1*f'/(2f) ] * t

	Dd0 := D.DerivRationalFunc(d0)
	Dd1 := D.DerivRationalFunc(d1)
	Df := D.DerivRationalFunc(f)

	// Calculate correction term: d1 * f' / (2f)
	// We construct the rational constant 2 correctly here.
	twoRat := NewRationalConst(big.NewRat(2, 1))
	twoF := f.Mul(twoRat) // 2*f

	// Check for singular f
	if twoF.IsZero() {
		return nil, nil, false, fmt.Errorf("radicalResidueReduceQuadratic: radicand f is zero")
	}

	// correction = d1 * Df / (2f)
	correction := d1.Mul(Df).Div(twoF)

	// g0 = D(d0)
	g0 := Dd0
	// g1 = D(d1) + correction
	g1 := Dd1.Add(correction)

	// 3. Compute R(z) coefficients [C0, C1, C2]
	// R(z) = (n0 - z*g0)^2 - (n1 - z*g1)^2 * f
	//      = [g0^2 - g1^2*f] z^2  +  [-2*n0*g0 + 2*n1*g1*f] z  +  [n0^2 - n1^2*f]

	C0, C1, C2 := computeQuadraticResultant(n0, n1, g0, g1, f)

	// 4. Construct R(z) as a PolyOverField in a new variable z
	// We use nil for p1, p2 as we don't have existing polynomials to check against,
	// just need a safe "z".
	zVar := generateUniqueVarName(nil, nil, "z")

	// Create monomials
	// C2 * z^2
	term2 := NewPolyOverFieldMonomial(zVar, C2, 2)
	// C1 * z^1
	term1 := NewPolyOverFieldMonomial(zVar, C1, 1)
	// C0 * z^0
	term0 := NewPolyOverFieldConst(C0)

	Rz := term2.Add(term1).Add(term0)

	// If resultant is zero, it implies Num and D(Den) share a factor or geometric obstruction.
	// For integration, we assume non-zero resultant for logarithmic parts.
	if Rz.IsZero() {
		return rationalZero, nil, true, nil
	}

	// 5. Factor R(z) to find residues
	// We use Squarefree factorization from residue_reduce.go
	sqFactors, err := Squarefree(Rz)
	if err != nil {
		return nil, nil, false, fmt.Errorf("radical residue squarefree failed: %w", err)
	}

	var logParts []LogPart

	// 6. Build LogParts
	// For t^2 = f, the GCD of (Num - c*D(Den), Den) in K is simply Den.
	// Rationale: Den = d0 + d1*t is degree 1 in t. It is irreducible in K (unless it's a unit).
	// The resultant condition ensures Num - c*D(Den) is a multiple of Den at the root c.
	// Thus the GCD is Den itself (normalized).

	// Construct ArgPoly = Den as a PolyOverField in t
	// We need Den in the form P(t) with coefficients in k(x).
	// Den = d0 + d1*t
	argPoly := NewPolyOverFieldMonomial(t, d1, 1).Add(NewPolyOverFieldConst(d0))

	for _, factor := range sqFactors {
		if factor.Degree() < 1 {
			continue
		}

		// Verify if the factor depends only on constants (for elementary integration)
		// or if we support dynamic residues. For now, we add all factors to support
		// the general algebraic structure Bronstein describes.

		logParts = append(logParts, LogPart{
			CoeffPoly: factor,  // The polynomial defining residues c_i
			ArgPoly:   argPoly, // The argument of the log is the denominator
		})
	}

	// The algebraic part of the integral is 0 for this step (residue reduction extracts logs).
	return rationalZero, logParts, true, nil
}

// computeQuadraticResultant calculates the coefficients of the quadratic polynomial in z:
// R(z) = (n0 - z*g0)^2 - (n1 - z*g1)^2 * f
// Returns C0 (const), C1 (linear coeff), C2 (quadratic coeff).
func computeQuadraticResultant(n0, n1, g0, g1, f *RationalFunc) (*RationalFunc, *RationalFunc, *RationalFunc) {
	// Helper for squaring
	sq := func(r *RationalFunc) *RationalFunc { return r.Mul(r) }

	// Helper for scaling by 2
	two := NewRationalConst(big.NewRat(2, 1))
	mul2 := func(r *RationalFunc) *RationalFunc { return r.Mul(two) }

	// Coefficient of z^2: g0^2 - g1^2 * f
	// Term A = (-g0)^2 = g0^2
	// Term B = (-g1)^2 * f = g1^2 * f
	C2 := sq(g0).Sub(sq(g1).Mul(f))

	// Coefficient of z^1: 2 * (n1*g1*f - n0*g0)
	// Expansion of (n0 - z g0)^2 gives -2 n0 g0 z
	// Expansion of -(n1 - z g1)^2 f gives -(-2 n1 g1) f z = + 2 n1 g1 f z
	termLinear1 := n1.Mul(g1).Mul(f)
	termLinear2 := n0.Mul(g0)
	C1 := mul2(termLinear1.Sub(termLinear2))

	// Coefficient of z^0: n0^2 - n1^2 * f
	C0 := sq(n0).Sub(sq(n1).Mul(f))

	return C0, C1, C2
}

// RadicalPolyIntegrate integrates a polynomial in t over k[t] where t^n = f.
// This handles the polynomial remainder after Hermite and residue reduction.
func RadicalPolyIntegrate(p *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, error) {
	if p == nil || p.IsZero() {
		return rationalZero, nil
	}

	// For polynomial integration in k[t], we use the reduction formula
	// For t^n = f (e.g., t² = 1-x²):
	//
	// ∫ c·t^m dx where c ∈ k
	//
	// Case 1: m < n (t^m is independent)
	//   Need to find antiderivative using D(g) = c·t^m
	//
	// Case 2: m >= n (use t^n = f to reduce)
	//   t^m = t^(m mod n) · f^(m/n)
	//   Then integrate the reduced form

	// Extract polynomial in t
	pPoly := RationalFuncToPolyOverField(p, ext.Var)
	if pPoly == nil {
		return rationalZero, nil
	}

	// For quadratic case (n=2), use specialized formulas
	if ext.Degree == 2 {
		return radicalPolyIntegrateQuadratic(pPoly, D, ext, baseVar)
	}

	// For general case, use iterative reduction
	return radicalPolyIntegrateGeneral(pPoly, D, ext, baseVar)
}

// radicalPolyIntegrateQuadratic integrates polynomials in k[t] for t² = f.
func radicalPolyIntegrateQuadratic(p *PolyOverField, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, error) {
	// p = a₀ + a₁·t where t² = f
	// ∫ a₀ dx + ∫ a₁·t dx
	//
	// For ∫ a₁·t dx = ∫ a₁·√f dx, this is the classical elliptic/algebraic integral

	f := ext.Radicand

	result := rationalZero

	// Constant term: ∫ a₀ dx (in base field)
	if p.Const != nil && !p.Const.IsZero() {
		// Integrate a₀ in the base field k
		a0Result, err := integrateRationalFuncInBaseField(p.Const, D, baseVar)
		if err != nil {
			return nil, fmt.Errorf("radicalPolyIntegrateQuadratic: base field integration failed: %w", err)
		}
		result = result.Add(a0Result)
	}

	// Linear term: ∫ a₁·t dx where t = √f
	// This is ∫ a₁·√f dx
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			// ∫ a₁·√f dx
			a1 := term.Coeff
			tIntegral, err := integrateXTimesRadical(a1, f, D, ext, baseVar)
			if err != nil {
				return nil, fmt.Errorf("radicalPolyIntegrateQuadratic: radical integration failed: %w", err)
			}
			result = result.Add(tIntegral)
		} else if term.Exp >= 2 {
			// For t² = f, t^m = t^(m mod 2) · f^(m/2)
			// Reduce and recursively integrate
			m := term.Exp
			coeff := term.Coeff

			// t^m = f^(m/2) if m even, or t·f^((m-1)/2) if m odd
			if m%2 == 0 {
				// t^m = f^(m/2), purely in base field
				power := m / 2
				fPower := rationalOne
				for i := 0; i < power; i++ {
					fPower = fPower.Mul(f)
				}
				// ∫ coeff·f^power dx
				integrand := coeff.Mul(fPower)
				baseResult, err := integrateRationalFuncInBaseField(integrand, D, baseVar)
				if err != nil {
					return nil, err
				}
				result = result.Add(baseResult)
			} else {
				// t^m = t·f^((m-1)/2)
				power := (m - 1) / 2
				fPower := rationalOne
				for i := 0; i < power; i++ {
					fPower = fPower.Mul(f)
				}
				// ∫ coeff·f^power·t dx
				scaledCoeff := coeff.Mul(fPower)
				tIntegral, err := integrateXTimesRadical(scaledCoeff, f, D, ext, baseVar)
				if err != nil {
					return nil, err
				}
				result = result.Add(tIntegral)
			}
		}
	}

	return result, nil
}

// radicalPolyIntegrateGeneral handles general degree radical extensions.
func radicalPolyIntegrateGeneral(p *PolyOverField, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, error) {
	if p == nil || p.IsZero() {
		return rationalZero, nil
	}
	if D == nil {
		return nil, fmt.Errorf("radicalPolyIntegrateGeneral: derivation must not be nil")
	}
	if ext == nil || ext.Degree <= 1 || ext.Var == "" || ext.Radicand == nil || ext.Radicand.IsZero() {
		return nil, fmt.Errorf("radicalPolyIntegrateGeneral: invalid radical extension")
	}

	// Delegate to the general simple-radical reducer (Trager Appendix A path),
	// but skip its standard-path retry to avoid recursion back into this function.
	pRF, err := polyOverFieldFracToRationalFuncMultivariate(p, NewPolyOverFieldConst(rationalOne))
	if err != nil {
		return nil, fmt.Errorf("radicalPolyIntegrateGeneral: cannot convert polynomial to rational function: %w", err)
	}
	simpleRes, err := integrateSimpleRadicalInternal(pRF, D, ext, baseVar, false)
	if err != nil {
		return nil, fmt.Errorf("radicalPolyIntegrateGeneral: simple-radical reduction failed: %w", err)
	}
	if simpleRes == nil || !simpleRes.Elementary || simpleRes.Integral == nil {
		return nil, fmt.Errorf("radicalPolyIntegrateGeneral: polynomial part has no elementary antiderivative")
	}
	// RadicalPolyIntegrate returns only the rational/algebraic primitive component.
	// Any residue/log terms should have been removed in earlier reduction stages.
	if len(simpleRes.LogParts) > 0 {
		return nil, fmt.Errorf("radicalPolyIntegrateGeneral: unexpected logarithmic terms in polynomial integration stage")
	}
	return simpleRes.Integral.Simplify(), nil
}

// Helper functions

// extractRadicalCoeffsFromPolyMV extracts coefficients of t^0 and t^1 from a PolyMV.
func extractRadicalCoeffsFromPolyMV(p *PolyMV, ext *RadicalExtension) (*RationalFunc, *RationalFunc) {
	if ext == nil || ext.Degree < 2 {
		return rationalZero, rationalZero
	}
	coeffs := extractRadicalCoeffs(p, ext)
	if len(coeffs) < 2 {
		return rationalZero, rationalZero
	}
	return coeffs[0], coeffs[1]
}

// TermByVar represents a term with its power of a specific variable.
type TermByVar struct {
	Power int
	Coeff *PolyMV
}

// CollectByVar groups terms by their power of a given variable.
// For a PolyMV with variable = varName, returns terms grouped by exponent.
// For a PolyMV with a different variable, returns everything as power 0.
func (p *PolyMV) CollectByVar(varName string) []TermByVar {
	if p == nil || p.IsZero() {
		return nil
	}

	result := make(map[int]*PolyMV)

	// Check if this polynomial's main variable is the one we're looking for
	if p.Var == varName {
		// Main variable matches - extract coefficients by power
		for term := p.Head; term != nil; term = term.Next {
			power := term.Exp
			coeff := term.Coeff
			if coeff == nil {
				coeff = polyOne
			}

			if result[power] == nil {
				result[power] = coeff
			} else {
				result[power] = result[power].Add(coeff)
			}
		}

		// Constant term (power 0) is in p.Const, but PolyMV with Var set doesn't have Const
		// The constant might be nested in the coefficient structure
	} else if p.Var == "" {
		// This is a constant polynomial - treat as power 0
		if p.Const != nil {
			result[0] = NewPolyConst(p.Const)
		}
	} else {
		// Different variable - this entire polynomial is power 0 of varName
		result[0] = p
	}

	// Convert map to slice
	var terms []TermByVar
	for power, coeff := range result {
		if coeff != nil && !coeff.IsZero() {
			terms = append(terms, TermByVar{Power: power, Coeff: coeff})
		}
	}

	return terms
}

// derivRationalFunc computes the derivative of a RationalFunc in the base field.
// Uses the DiffOperator's built-in derivative computation.
func derivRationalFunc(f *RationalFunc, D *DiffOperator) *RationalFunc {
	if f == nil {
		return rationalZero
	}
	// Use the DiffOperator's built-in derivative for RationalFunc
	return D.DerivRationalFunc(f)
}

// derivRational computes derivative in a radical extension.
func derivRational(f *RationalFunc, D *DiffOperator, ext *RadicalExtension) *RationalFunc {
	if f == nil {
		return rationalZero
	}
	if D == nil || ext == nil || ext.Var == "" || ext.Radicand == nil || ext.Degree <= 1 {
		return derivRationalFunc(f, D)
	}
	if D.VarDeriv != nil {
		if dExt, ok := D.VarDeriv[ext.Var]; ok && dExt != nil && !dExt.IsZero() {
			return D.DerivRationalFunc(f)
		}
	}

	// In k(t) with t^n = radicand, the extension derivation is:
	//   D(t) = D(radicand) / (n * t^(n-1)).
	Df := D.DerivRationalFunc(ext.Radicand)
	if Df == nil {
		Df = rationalZero
	}

	t := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
	den := NewRationalFuncFromInt(ext.Degree)
	for i := 0; i < ext.Degree-1; i++ {
		den = den.Mul(t)
	}
	if den.IsZero() {
		return derivRationalFunc(f, D)
	}
	Dt := Df.Div(den).Simplify()

	aug := &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
	if D.VarDeriv != nil {
		for v, dv := range D.VarDeriv {
			aug.VarDeriv[v] = dv
		}
	}
	aug.VarDeriv[ext.Var] = Dt

	return aug.DerivRationalFunc(f)
}

// radicalPolyOverFieldFractionToRationalFunc converts PolyOverField fraction to RationalFunc.
// Named differently to avoid conflict with existing polyOverFieldToRationalFunc in rioboo.go.
func radicalPolyOverFieldFractionToRationalFunc(num, den *PolyOverField, varName string) *RationalFunc {
	if num == nil || den == nil {
		return rationalZero
	}

	// Convert num/den to a RationalFunc, clearing any non-constant coefficient
	// denominators rather than panicking via ToPolyMV (radical reductions can
	// produce rational-function coefficients in the field variable).
	return rationalFuncFromPolyOverFieldRatio(num, den)
}

// integrateRationalFuncInBaseField integrates a rational function in k(x).
func integrateRationalFuncInBaseField(f *RationalFunc, D *DiffOperator, baseVar string) (*RationalFunc, error) {
	if f == nil || f.IsZero() {
		return rationalZero, nil
	}
	integral, hasRationalIntegral, err := integrateInBaseField(f, D)
	if err != nil {
		return nil, err
	}
	if !hasRationalIntegral || integral == nil {
		return nil, fmt.Errorf("integrateRationalFuncInBaseField: non-rational antiderivative in base field")
	}
	return integral, nil
}

// integrateXTimesRadical integrates coeff·√f where f is the radicand.
// This is the core algebraic integration step.
func integrateXTimesRadical(coeff, f *RationalFunc, D *DiffOperator, ext *RadicalExtension, baseVar string) (*RationalFunc, error) {
	if coeff == nil || coeff.IsZero() {
		return rationalZero, nil
	}
	if ext == nil || ext.Degree != 2 || f == nil {
		return nil, fmt.Errorf("integrateXTimesRadical: invalid quadratic radical integration input")
	}
	if D == nil {
		return nil, fmt.Errorf("integrateXTimesRadical: derivation must not be nil")
	}

	t := ext.Var
	y := NewRationalFunc(NewPolyVar(t), polyOne)
	integrand := coeff.Mul(y).Simplify()

	// 1) Try to solve directly in k(y): D(B) = coeff*y.
	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err == nil && minPoly != nil {
		solverField := NewDifferentialField(baseVar)
		if solverField != nil && solverField.DerivOp != nil && D != nil && D.VarDeriv != nil {
			for v, dv := range D.VarDeriv {
				solverField.DerivOp.VarDeriv[v] = dv
			}
		}
		gPoly := RationalFuncToPolyOverField(integrand, t)
		if gPoly == nil {
			gPoly = NewPolyOverFieldConst(integrand)
		}
		algRes, solveErr := RischDEAlgebraic(
			NewPolyOverFieldZero(),
			gPoly,
			minPoly,
			t,
			D,
			solverField,
		)
		if solveErr == nil && algRes != nil && algRes.HasSolution && algRes.Y != nil {
			B, convErr := polyOverFieldFracToRationalFuncMultivariate(algRes.Y, NewPolyOverFieldConst(rationalOne))
			if convErr == nil && B != nil {
				residual := derivRational(B, D, ext).Sub(integrand).Simplify()
				residual = reducePolyByQuadratic(residual, t, f).Simplify()
				if residual.IsZero() || IsZeroConstant(residual) {
					return B, nil
				}
			}
		}
	}

	// 2) Quadratic decomposition fallback:
	//    coeff*y = (coeff*f)/y, then decompose A/y in k(y).
	transformed := coeff.Mul(f).Div(y).Simplify()
	B, c := tryQuadraticDecompositionIntegration(transformed, t, f, D, baseVar, nil)
	if B != nil {
		if c == nil {
			c = rationalZero
		}
		if c.IsZero() {
			residual := derivRational(B, D, ext).Sub(integrand).Simplify()
			residual = reducePolyByQuadratic(residual, t, f).Simplify()
			if residual.IsZero() || IsZeroConstant(residual) {
				return B, nil
			}
			// If D(B) differs from the target by a constant multiple of the target,
			// renormalize once: D(B) = (1+k)·integrand => D(B/(1+k)) = integrand.
			if !integrand.IsZero() {
				k := residual.Div(integrand).Simplify()
				k = reducePolyByQuadratic(k, t, f).Simplify()
				if IsConstantWithDerivation(k, D) {
					onePlusK := rationalOne.Add(k).Simplify()
					if onePlusK != nil && !onePlusK.IsZero() {
						renorm := B.Div(onePlusK).Simplify()
						check := derivRational(renorm, D, ext).Sub(integrand).Simplify()
						check = reducePolyByQuadratic(check, t, f).Simplify()
						if check.IsZero() || IsZeroConstant(check) {
							return renorm, nil
						}
					}
				}
			}
		} else {
			return nil, fmt.Errorf("integrateXTimesRadical: requires transcendental integral contribution of 1/%s with coefficient %s", t, c.String())
		}
	}

	// 3) No algebraic antiderivative in k(y) was found.
	return nil, fmt.Errorf("integrateXTimesRadical: no algebraic antiderivative found in quadratic radical field")
}
