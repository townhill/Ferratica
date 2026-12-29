// polynomial/algebraic_factorization.go
//
// Factorization of polynomials over algebraic number fields K = ℚ(α).
// Based on Trager's thesis, Chapter 4 (pages 262-269).
//
// The algorithm uses the norm map N_{K/ℚ} to reduce factorization over K
// to factorization over ℚ:
//
//   1. Compute N(f) = Res_t(f(x,t), m(t)) ∈ ℚ[x]
//   2. Factor N(f) over ℚ using FactorUnivariateQ
//   3. Recover factors of f via GCD: for each factor g of N(f), gcd(f, g) is a factor of f over K

package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sync"
)

var (
	computeNormPolynomialFn = ComputeNormPolynomial
	factorUnivariateQFn     = FactorUnivariateQ
	polyGCDInNumberFieldFn  = PolyGCDInNumberField
	polyDivideInNumberField = PolyDivide
	polyDivideInKFullFn     = PolyDivideInKFull
)

// FactorOverNumberField factors f(x) over K = ℚ(α) where α has minimal polynomial minPoly.
//
// Parameters:
//   - f: polynomial in K[x] (coefficients may involve α)
//   - minPoly: minimal polynomial m(t) of α over ℚ, as a PolyOverField in algVar
//   - algVar: variable name representing α (e.g., "a" for √2)
//   - mainVar: the main variable of f (usually "x")
//
// Returns: slice of irreducible factors of f over K
func FactorOverNumberField(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) ([]*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("cannot factor zero polynomial")
	}

	// Handle constant polynomials
	if f.Degree() == 0 {
		return []*PolyOverField{f}, nil
	}

	// Handle linear polynomials (already irreducible)
	if f.Degree() == 1 {
		return []*PolyOverField{f}, nil
	}

	// Special case: f is in ℚ[x] (no algVar) and minPoly is small degree
	// Try to find linear factors by evaluating f at roots of minPoly
	if !polyOverFieldContainsVar(f, algVar) {
		deg := minPoly.Degree()
		if deg == 2 {
			factors, found := tryQuadraticExtensionFactors(f, minPoly, algVar, mainVar)
			if found {
				return factors, nil
			}
		} else if deg == 3 {
			factors, found := tryCubicExtensionFactors(f, minPoly, algVar, mainVar)
			if found {
				return factors, nil
			}
		} else if deg > 0 {
			// General case for any degree
			factors, found := tryGeneralExtensionFactors(f, minPoly, algVar, mainVar)
			if found {
				return factors, nil
			}
		}
	}

	// General algorithm using norm
	// Step 1: Compute the norm N(f) = Res_t(f(x,t), m(t))
	normF, err := computeNormPolynomialFn(f, minPoly, algVar, mainVar)
	if err != nil {
		return nil, fmt.Errorf("norm computation failed: %w", err)
	}

	// Step 2: Factor the norm over ℚ
	normFactors, err := factorUnivariateQFn(normF)
	if err != nil {
		return nil, fmt.Errorf("factoring norm failed: %w", err)
	}

	// Step 3: Recover factors of f via GCD
	var factors []*PolyOverField
	remaining := f

	for _, g := range normFactors {
		// Skip constant factors
		if g.Degree() < 1 {
			continue
		}

		// Compute gcd(remaining, g) in K[x]
		h, err := polyGCDInNumberFieldFn(remaining, g, minPoly, algVar, mainVar)
		if err != nil {
			return nil, fmt.Errorf("factor recovery failed for norm factor %s: %w", g.String(), err)
		}

		if h.Degree() > 0 && h.Degree() < remaining.Degree() {
			// The verification division must run IN K (coefficients reduced modulo the
			// minimal polynomial): plain PolyDivide left spurious non-zero remainders
			// whenever the cofactor product needs algVar reduction — e.g. factoring
			// y² − (9/4+2x) over K = Q[x]/(2x²−1) as (y−2x−1/2)(y+2x+1/2), whose product
			// only closes after x² → 1/2, so the valid branch factorization of Hearn #13's
			// pole prime was rejected (Ferratica-34en).
			quo, rem, err := polyDivideInKFullFn(remaining, h, minPoly, algVar, mainVar)
			if err != nil {
				return nil, fmt.Errorf("factor division failed for factor %s: %w", h.String(), err)
			}
			if rem != nil && !rem.IsZero() {
				return nil, fmt.Errorf("factor division left non-zero remainder for factor %s: remainder %s", h.String(), rem.String())
			}
			factors = append(factors, h)
			if quo != nil && quo.Degree() > 0 {
				remaining = quo
			}
		}
	}

	if remaining.Degree() > 0 {
		factors = append(factors, remaining)
	}

	if len(factors) == 0 {
		factors = []*PolyOverField{f}
	}

	// The direct norm route degenerates whenever N(f) is not squarefree — in particular for
	// every f in Q[mainVar] (algVar-free), where N(f) = f^[K:Q] and the gcd recovery cannot
	// separate conjugate factors, so f comes back unsplit even when it factors over K (e.g.
	// x^2+x+2 splits over Q[z]/(343z^6+49z^3+4), which contains sqrt(-7); plan R3.2). The
	// complete algorithm is Trager's SQUAREFREE-NORM substitution: factor N(f(x - s*alpha))
	// for a shift s making the norm squarefree, then shift the recovered factors back.
	// Source (not in the repo image set): B.M. Trager, "Algebraic Factoring and Rational
	// Function Integration", SYMSAC '76, pp. 219-226; also H. Cohen, "A Course in
	// Computational Algebraic Number Theory", Algorithm 3.6.4.
	// The same holds for each factor of a list that did split: z^3 - 8 over Q(omega) came back as
	// (z - 2)(z^2 + 2z + 4) (Ferratica-4zyj5). Only a squarefree N(f) proves the factors
	// above irreducible.
	if minPoly.Degree() < 2 || (len(factors) > 1 && isSquarefreeOverQ(normF)) {
		return factors, nil
	}
	var out []*PolyOverField
	for _, g := range factors {
		if g.Degree() >= 2 {
			if split, ok := factorViaSquarefreeNorm(g, minPoly, algVar, mainVar); ok && len(split) > 1 {
				out = append(out, split...)
				continue
			}
		}
		out = append(out, g)
	}
	return out, nil
}

// factorViaSquarefreeNorm implements the substitution step of Trager's norm-based
// factorization over K = Q(alpha): find s >= 1 with N(f(x - s*alpha)) squarefree, factor the
// norm over Q, recover the K-factors of the shifted polynomial by gcd, and shift back. The
// returned factors are monic in K. ok=false when no shift in budget yields a squarefree norm
// (e.g. f not squarefree) or any step fails — callers keep their previous result in that
// case.
func factorViaSquarefreeNorm(f, minPoly *PolyOverField, algVar, mainVar string) ([]*PolyOverField, bool) {
	if f == nil || f.IsZero() || f.Degree() < 2 || minPoly == nil || minPoly.Degree() < 2 {
		return nil, false
	}
	const maxShift = 8
	for s := int64(1); s <= maxShift; s++ {
		shifted, err := shiftMainVarByAlgebraic(f, algVar, mainVar, -s)
		if err != nil || shifted == nil || shifted.Degree() != f.Degree() {
			continue
		}
		norm, err := computeNormPolynomialFn(shifted, minPoly, algVar, mainVar)
		if err != nil || norm == nil || norm.IsZero() || norm.Degree() < 2 {
			continue
		}
		// Squarefree test by modular images (Brown 1971, Algorithm M; see isSquarefreeOverQ):
		// both verdicts are proofs, and an undecided image falls back to the exact gcd. The
		// rational Euclidean gcd took 437 s on a degree-72 norm (Ferratica-guoln).
		if !isSquarefreeOverQ(norm) {
			continue // norm not squarefree for this shift
		}
		normFactors, err := factorUnivariateQFn(norm)
		if err != nil || len(normFactors) == 0 {
			continue
		}
		var out []*PolyOverField
		degSum := 0
		failed := false
		for _, h := range normFactors {
			if h == nil || h.Degree() < 1 {
				continue
			}
			g, err := PolyGCDInNumberFieldFull(shifted, h, minPoly, algVar, mainVar)
			if err != nil || g == nil || g.IsZero() || g.Degree() < 1 {
				continue
			}
			gMonic, err := MakeMonicInK(g, minPoly, algVar, mainVar)
			if err != nil || gMonic == nil || gMonic.IsZero() {
				failed = true
				break
			}
			gBack, err := shiftMainVarByAlgebraic(gMonic, algVar, mainVar, s)
			if err != nil || gBack == nil || gBack.Degree() != gMonic.Degree() {
				failed = true
				break
			}
			out = append(out, gBack)
			degSum += gBack.Degree()
		}
		if failed || degSum != f.Degree() {
			continue
		}
		return out, true
	}
	return nil, false
}

// shiftMainVarByAlgebraic substitutes mainVar -> mainVar + c*algVar in f (Horner scheme),
// keeping coefficients as rational functions that may involve algVar.
func shiftMainVarByAlgebraic(f *PolyOverField, algVar, mainVar string, c int64) (*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if algVar == "" || mainVar == "" {
		return nil, fmt.Errorf("shiftMainVarByAlgebraic: missing variable names")
	}
	// Collect coefficients by exponent.
	deg := f.Degree()
	coeffs := make([]*RationalFunc, deg+1)
	if f.Const != nil && !f.Const.IsZero() {
		coeffs[0] = f.Const
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() || t.Exp < 0 || t.Exp > deg {
			continue
		}
		coeffs[t.Exp] = t.Coeff
	}
	// B = mainVar + c*algVar.
	cAlpha := NewRationalFunc(
		NewPolyVar(algVar).Mul(NewPolyConst(big.NewRat(c, 1))),
		NewPolyConst(big.NewRat(1, 1)),
	)
	B := NewPolyOverFieldMonomial(mainVar, NewRationalOne(), 1).
		Add(NewPolyOverFieldConst(cAlpha))
	// Horner from the top coefficient down.
	res := NewPolyOverFieldZero()
	res = &PolyOverField{Var: mainVar, Head: res.Head, Const: res.Const}
	for k := deg; k >= 0; k-- {
		res = res.Mul(B)
		if coeffs[k] != nil {
			res = res.Add(NewPolyOverFieldConst(coeffs[k]))
		}
	}
	res = &PolyOverField{Var: mainVar, Head: res.Head, Const: res.Const}
	return res, nil
}

// tryQuadraticExtensionFactors attempts to factor f in Q[x] over K = Q(alpha)
// where alpha is a root of a monic quadratic minPoly.
// Handles general monic quadratics t^2 + bt + c (not just t^2 - d).
func tryQuadraticExtensionFactors(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) ([]*PolyOverField, bool) {
	if minPoly.Degree() != 2 {
		return nil, false
	}
	if minPoly.Head == nil || minPoly.Head.Exp != 2 {
		return nil, false
	}
	if !minPoly.Head.Coeff.IsOne() {
		return nil, false
	}

	// Evaluate f at x = α: substitute α for x in f
	// f(α) should be 0 if (x - α) divides f
	fAtAlpha := evaluatePolyAtAlgebraic(f, algVar, mainVar)

	// Check if f(α) ≡ 0 (mod minPoly)
	// f(α) is a polynomial in α; reduce mod α² - d
	reduced := reduceModMinPoly(fAtAlpha, minPoly, algVar)

	if reduced != nil && reduced.IsZero() {
		// (x - α) is a factor!
		// Build (x - α): x - t where t represents α
		xMinusAlpha := buildXMinusAlpha(mainVar, algVar)

		// Divide f by (x - α) to get the quotient
		quo, rem, err := PolyDivideInK(f, xMinusAlpha, minPoly, algVar, mainVar)
		if err != nil || rem == nil || !rem.IsZero() {
			// Division failed or had remainder - shouldn't happen
			return nil, false
		}

		// Check if quotient also factors
		if quo.Degree() > 1 {
			// Try to factor the quotient recursively
			quoFactors, err := FactorOverNumberField(quo, minPoly, algVar, mainVar)
			if err == nil && len(quoFactors) > 0 {
				return append([]*PolyOverField{xMinusAlpha}, quoFactors...), true
			}
		}

		return []*PolyOverField{xMinusAlpha, quo}, true
	}

	// Try f(-α): check if (x + α) divides f
	xPlusAlpha := buildXPlusAlpha(mainVar, algVar)
	fAtMinusAlpha := evaluatePolyAtMinusAlgebraic(f, algVar, mainVar)
	reducedMinus := reduceModMinPoly(fAtMinusAlpha, minPoly, algVar)

	if reducedMinus != nil && reducedMinus.IsZero() {
		quo, rem, err := PolyDivideInK(f, xPlusAlpha, minPoly, algVar, mainVar)
		if err != nil || rem == nil || !rem.IsZero() {
			return nil, false
		}

		if quo.Degree() > 1 {
			quoFactors, err := FactorOverNumberField(quo, minPoly, algVar, mainVar)
			if err == nil && len(quoFactors) > 0 {
				return append([]*PolyOverField{xPlusAlpha}, quoFactors...), true
			}
		}

		return []*PolyOverField{xPlusAlpha, quo}, true
	}

	return nil, false
}

// tryCubicExtensionFactors attempts to factor f ∈ ℚ[x] over K = ℚ(∛d).
// For minPoly = t³ - d, we check if f(α) = 0 where α = ∛d.
// If f(α) = 0, then (x - α) divides f.
//
// Note: For cubic extensions, we also check f(ω·α) and f(ω²·α) where ω = e^(2πi/3)
// is a primitive cube root of unity. However, for real coefficients, only α is a real root.
// The complex conjugate roots produce quadratic factors over ℝ.
func tryCubicExtensionFactors(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) ([]*PolyOverField, bool) {
	if minPoly.Degree() != 3 {
		return nil, false
	}

	// Check form: should be t³ + c (pure cubic) or general cubic
	// For t³ - d: constant term is -d

	// Evaluate f at x = α
	fAtAlpha := evaluatePolyAtAlgebraic(f, algVar, mainVar)
	reduced := reduceModMinPoly(fAtAlpha, minPoly, algVar)

	if reduced != nil && reduced.IsZero() {
		// (x - α) is a factor!
		xMinusAlpha := buildXMinusAlpha(mainVar, algVar)

		quo, rem, err := PolyDivideInK(f, xMinusAlpha, minPoly, algVar, mainVar)
		if err != nil || rem == nil || !rem.IsZero() {
			return nil, false
		}

		// The quotient is degree (n-1), try to factor it further
		if quo.Degree() > 1 {
			quoFactors, err := FactorOverNumberField(quo, minPoly, algVar, mainVar)
			if err == nil && len(quoFactors) > 0 {
				return append([]*PolyOverField{xMinusAlpha}, quoFactors...), true
			}
		}

		return []*PolyOverField{xMinusAlpha, quo}, true
	}

	// For pure cubic t³ - d, the other roots are ω·α and ω²·α (complex).
	// These would give quadratic factors over ℝ of form x² + αx + α²
	// Try to find such a quadratic factor directly

	// Check if f(α²·x) has a pattern that gives a quadratic complement
	// For now, return false if linear factor not found
	return nil, false
}

// tryGeneralExtensionFactors attempts to factor f ∈ ℚ[x] over K = ℚ(α)
// for minimal polynomials of any degree.
// This uses the general approach: evaluate f(α) and check if it's zero mod minPoly.
func tryGeneralExtensionFactors(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) ([]*PolyOverField, bool) {
	if minPoly.Degree() < 1 {
		return nil, false
	}

	// Try the simple case: f(α) = 0, meaning (x - α) divides f
	fAtAlpha := evaluatePolyAtAlgebraic(f, algVar, mainVar)
	reduced := reduceModMinPoly(fAtAlpha, minPoly, algVar)

	if reduced != nil && reduced.IsZero() {
		xMinusAlpha := buildXMinusAlpha(mainVar, algVar)

		quo, rem, err := PolyDivideInK(f, xMinusAlpha, minPoly, algVar, mainVar)
		if err != nil || rem == nil || !rem.IsZero() {
			return nil, false
		}

		if quo.Degree() > 1 {
			quoFactors, err := FactorOverNumberField(quo, minPoly, algVar, mainVar)
			if err == nil && len(quoFactors) > 0 {
				return append([]*PolyOverField{xMinusAlpha}, quoFactors...), true
			}
		}

		return []*PolyOverField{xMinusAlpha, quo}, true
	}

	// For general algebraic extensions, we'd need to check other conjugate roots
	// This requires knowledge of the Galois group of the extension
	// For now, fall back to the norm-based algorithm
	return nil, false
}

// ComputeNormPolynomial computes N_{K/ℚ}(f) = Res_t(f(x,t), m(t)).
//
// This is the resultant of:
//   - f(x, t): the polynomial f where α is replaced by the variable t
//   - m(t): the minimal polynomial of α
//
// The result is a polynomial in ℚ[x] (the main variable).
func ComputeNormPolynomial(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
	return computeNormPolynomialWithWorkLimit(f, minPoly, algVar, mainVar, 0)
}

// computeNormPolynomialWithWorkLimit is ComputeNormPolynomial with a coefficient-work limit on
// the underlying subresultant PRS. maxWork <= 0 means unlimited, i.e. the historic behaviour.
func computeNormPolynomialWithWorkLimit(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string, maxWork int) (*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	if minPoly == nil || minPoly.IsZero() {
		return nil, fmt.Errorf("minimal polynomial cannot be nil or zero")
	}

	// Rewrite the generator into its power basis before eliminating it.
	//
	// EXACT, not an approximation: for MONIC m, Res(f, m) = Res(f mod m, m), because the general
	// identity Res(f, m) = lc(m)^(deg f - deg r)*Res(r, m) with r = f mod m has lc(m) = 1. The norm
	// polynomial produced is therefore identical; only the cost changes.
	//
	// Why it matters (Ferratica-qb8s). Captured operands at this call while tracing
	// int(x/((x^2+x+sqrt(3))*sqrt(1+x^4)), x): minPoly = a^2 - 3, yet f carried a^2, a^3, a^4,
	// a^5, ... completely unreduced -- 648*a^2 where 1944 was meant, 1296*a^3 where 3888*a was
	// meant -- a 7,655-character f. The generator was being carried as a free variable, so
	// coefficient degree compounded at every division step of the PRS. Same defect family as
	// Ferratica-a69e and the 5qyf promotion gap, one layer further in.
	//
	// SCOPE OF THE CLAIM, measured rather than assumed: this is representation hygiene, not the
	// fix for that integrand. The target completes in 234s WITHOUT this reduction and 247s with
	// it (same answer, Non-elementary), so it is not what unblocked it and it is not a speedup on
	// that case. It is kept because carrying unreduced generator powers into a resultant is wrong
	// in kind -- it inflates every downstream norm -- not because of a timing win.
	//
	// Non-monic minPoly keeps the old path: the identity then carries the lc(m) power and dropping
	// it would change the norm.
	if minPoly.Var == algVar {
		if lc := minPoly.LeadingCoeff(); lc != nil && lc.IsOne() {
			f = reducePolyOverFieldModMinPoly(f, minPoly, algVar)
		}
	}

	// Convert f to bivariate form f(x, t) where t replaces α
	// Each coefficient of f may contain α; we need to reinterpret it as a polynomial in t
	fBivariate, err := convertToNormForm(f, algVar, mainVar)
	if err != nil {
		return nil, fmt.Errorf("failed to convert to bivariate form: %w", err)
	}

	// Compute Res_t(fBivariate, minPoly)
	// Both are viewed as polynomials in t (algVar)
	rawResult, err := resultantWithCoefficientWorkLimit(fBivariate, minPoly, maxWork)
	if err != nil {
		return nil, fmt.Errorf("resultant computation failed: %w", err)
	}

	// The resultant eliminates algVar, leaving a polynomial in mainVar.
	// The result may be wrapped as a constant in the eliminated variable.
	result, err := unwrapResultant(rawResult, mainVar)
	if err != nil {
		return nil, fmt.Errorf("failed to unwrap resultant: %w", err)
	}

	return result, nil
}

// convertToNormForm converts f to the form needed for norm computation.
// f is a polynomial in mainVar with coefficients in ℚ(α).
// We need to view it as a polynomial in algVar with coefficients in ℚ(mainVar).
func convertToNormForm(f *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
	if f == nil {
		return NewPolyOverFieldZero(), nil
	}

	// If f doesn't contain algVar, it's already in ℚ[mainVar]
	// The resultant with minPoly will give f^[K:ℚ]
	if !polyOverFieldContainsVar(f, algVar) {
		// Return f as a constant in algVar
		return NewPolyOverFieldConst(convertPolyToSingleRational(f, mainVar)), nil
	}

	// f is in mainVar with coefficients that may contain algVar
	// We need to reinterpret: collect terms by power of algVar
	return reinterpretAsPolyIn(f, algVar, mainVar)
}

// reinterpretAsPolyIn takes a polynomial f in mainVar with coefficients in ℚ(algVar)
// and rewrites it as a polynomial in algVar with coefficients in ℚ(mainVar).
func reinterpretAsPolyIn(f *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
	// Collect all (algVar power, mainVar coefficient) pairs
	// f = Σ_i (Σ_j a_{ij} * α^j) * x^i
	// We want: Σ_j (Σ_i a_{ij} * x^i) * t^j

	// Find max degree of algVar in any coefficient
	maxAlgDeg := 0
	if f.Const != nil {
		deg := rationalFuncDegreeIn(f.Const, algVar)
		if deg > maxAlgDeg {
			maxAlgDeg = deg
		}
	}
	for t := f.Head; t != nil; t = t.Next {
		deg := rationalFuncDegreeIn(t.Coeff, algVar)
		if deg > maxAlgDeg {
			maxAlgDeg = deg
		}
	}

	// Build polynomial in algVar
	result := NewPolyOverFieldZero()

	for j := 0; j <= maxAlgDeg; j++ {
		// Collect coefficient of algVar^j from each term of f
		coeffOfAlgJ := NewPolyOverFieldZero()

		// Handle constant term
		if f.Const != nil && !f.Const.IsZero() {
			coeff := extractCoefficientOfVar(f.Const, algVar, j)
			if coeff != nil && !coeff.IsZero() {
				coeffOfAlgJ = coeffOfAlgJ.Add(NewPolyOverFieldConst(coeff))
			}
		}

		// Handle other terms
		for t := f.Head; t != nil; t = t.Next {
			coeff := extractCoefficientOfVar(t.Coeff, algVar, j)
			if coeff != nil && !coeff.IsZero() {
				// This contributes coeff * mainVar^t.Exp
				term := NewPolyOverFieldMonomial(mainVar, coeff, t.Exp)
				coeffOfAlgJ = coeffOfAlgJ.Add(term)
			}
		}

		// Add to result as coefficient of algVar^j
		if !coeffOfAlgJ.IsZero() {
			coeffRat := convertPolyToSingleRational(coeffOfAlgJ, mainVar)
			if j == 0 {
				result = result.Add(NewPolyOverFieldConst(coeffRat))
			} else {
				result = result.Add(NewPolyOverFieldMonomial(algVar, coeffRat, j))
			}
		}
	}

	return result, nil
}

// polyOverFieldContainsVar checks if f contains the given variable
func polyOverFieldContainsVar(f *PolyOverField, varName string) bool {
	if f == nil {
		return false
	}

	// Check if the main variable matches
	if f.Var == varName && f.Head != nil {
		return true
	}

	// Check coefficients
	if f.Const != nil && rationalFuncContainsVar(f.Const, varName) {
		return true
	}

	for t := f.Head; t != nil; t = t.Next {
		if rationalFuncContainsVar(t.Coeff, varName) {
			return true
		}
	}

	return false
}

// rationalFuncContainsVar checks if r contains the given variable
func rationalFuncContainsVar(r *RationalFunc, varName string) bool {
	if r == nil {
		return false
	}
	return polyHasVariable(r.Num, varName) || polyHasVariable(r.Den, varName)
}

// rationalFuncDegreeIn returns the degree of r in the given variable.
// This considers both numerator and denominator to correctly detect
// the presence and degree of varName in the rational function.
func rationalFuncDegreeIn(r *RationalFunc, varName string) int {
	if r == nil {
		return 0
	}
	numDeg := polyDegreeIn(r.Num, varName)
	denDeg := polyDegreeIn(r.Den, varName)
	if numDeg > denDeg {
		return numDeg
	}
	return denDeg
}

// polyDegreeIn returns the degree of p in the given variable
func polyDegreeIn(p *PolyMV, varName string) int {
	if p == nil {
		return 0
	}
	if p.Var == varName {
		return p.Degree()
	}
	// Check in coefficient
	maxDeg := 0
	if p.Const != nil {
		// Constant terms have degree 0 in any var
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil {
			d := polyDegreeIn(t.Coeff, varName)
			if d > maxDeg {
				maxDeg = d
			}
		}
	}
	return maxDeg
}

// extractCoefficientOfVar extracts the coefficient of varName^exp from r
func extractCoefficientOfVar(r *RationalFunc, varName string, exp int) *RationalFunc {
	if r == nil {
		return nil
	}

	// For simplicity, assume r = p/q where p may contain varName
	// and we want the coefficient of varName^exp in p (with q as denominator)
	numCoeff := extractPolyCoeffOfVar(r.Num, varName, exp)
	if numCoeff == nil || numCoeff.IsZero() {
		return nil
	}

	return NewRationalFunc(numCoeff, r.Den)
}

// extractPolyCoeffOfVar extracts the coefficient of varName^exp from p
func extractPolyCoeffOfVar(p *PolyMV, varName string, exp int) *PolyMV {
	if p == nil {
		return nil
	}

	if p.Var == varName {
		// p is already in varName: collect the coefficient of varName^exp. NOTE: arithmetic
		// (Add/Mul) can leave the constant part as a Head term with Exp == 0 rather than in
		// p.Const, so BOTH locations must be checked — the old exp==0 fast path read only
		// p.Const and silently dropped constants stored as exp-0 terms, which corrupted
		// every norm computed via reinterpretAsPolyIn (e.g. N(q(x - s*z)) lost the "+x+2"
		// of its z^0 coefficient; plan R3.2).
		result := NewPolyZero()
		if exp == 0 && p.Const != nil {
			result = result.Add(NewPolyConst(p.Const))
		}
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == exp && t.Coeff != nil {
				result = result.Add(t.Coeff)
			}
		}
		if result.IsZero() {
			return nil
		}
		return result
	}

	// p is in a different variable; varName might be in coefficients
	// Build result by extracting from each coefficient
	result := NewPolyZero()

	if p.Const != nil && exp == 0 {
		// Constant term contributes to exp=0
		result = result.Add(NewPolyConst(p.Const))
	}

	for t := p.Head; t != nil; t = t.Next {
		coeff := extractPolyCoeffOfVar(t.Coeff, varName, exp)
		if coeff != nil && !coeff.IsZero() {
			term := NewPolyMonomialCoeff(p.Var, coeff, t.Exp)
			result = result.Add(term)
		}
	}

	if result.IsZero() {
		return nil
	}
	return result
}

// convertPolyToSingleRational converts a PolyOverField to a single RationalFunc
// This is used when the polynomial should be treated as a coefficient
func convertPolyToSingleRational(f *PolyOverField, mainVar string) *RationalFunc {
	if f == nil || f.IsZero() {
		return NewRationalZero()
	}
	if f.Const != nil && f.Head == nil {
		return f.Const
	}
	// Convert the whole polynomial to a RationalFunc (clearing any non-constant
	// coefficient denominators rather than panicking via ToPolyMV).
	return rationalFuncFromPolyOverFieldQuotient(f, polyOne)
}

// NewPolyMonomialCoeff creates a monomial varName^exp * coeff where coeff is a PolyMV
func NewPolyMonomialCoeff(varName string, coeff *PolyMV, exp int) *PolyMV {
	if coeff == nil || coeff.IsZero() {
		return NewPolyZero()
	}
	return &PolyMV{
		Var: varName,
		Head: &TermMV{
			Coeff: coeff,
			Exp:   exp,
		},
	}
}

// unwrapResultant extracts the polynomial in targetVar from a resultant output.
// The resultant eliminates one variable, leaving a polynomial in targetVar.
// This polynomial may be wrapped as the Const field of a degree-0 PolyOverField.
func unwrapResultant(res *PolyOverField, targetVar string) (*PolyOverField, error) {
	if res == nil || res.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// If the result already has the target variable, return as-is
	if res.Var == targetVar && res.Head != nil {
		return res, nil
	}

	// If degree is 0, the polynomial is in the Const field
	if res.Degree() == 0 && res.Const != nil {
		r := res.Const.Simplify()
		if r == nil {
			return nil, fmt.Errorf("unwrapResultant: invalid constant resultant")
		}

		// Try to convert back to PolyOverField in targetVar
		numPoly, err := polyMVToPolyOverFieldByVar(r.Num, targetVar)
		if err != nil {
			return nil, fmt.Errorf("unwrapResultant: numerator conversion failed: %w", err)
		}

		if r.Den.IsOne() {
			return numPoly, nil
		}

		denPoly, err := polyMVToPolyOverFieldByVar(r.Den, targetVar)
		if err != nil {
			return nil, fmt.Errorf("unwrapResultant: denominator conversion failed: %w", err)
		}
		denPoly = normalizePolyOverFieldInput(denPoly)
		if denPoly.IsZero() {
			return nil, fmt.Errorf("unwrapResultant: zero denominator in resultant")
		}

		// A denominator independent of targetVar is a coefficient-field unit: clear it.
		if denPoly.Degree() == 0 {
			if denPoly.Const == nil || denPoly.Const.IsZero() {
				return nil, fmt.Errorf("unwrapResultant: invalid constant denominator in resultant")
			}
			scale := NewPolyOverFieldConst(denPoly.Const.Inv())
			return numPoly.Mul(scale), nil
		}

		// If denominator still depends on targetVar, only accept exact cancellation.
		quot, rem, divErr := PolyDivide(numPoly, denPoly)
		if divErr != nil {
			return nil, fmt.Errorf("unwrapResultant: exact division failed: %w", divErr)
		}
		if !rem.IsZero() {
			return nil, fmt.Errorf("unwrapResultant: non-polynomial resultant constant (denominator depends on %s)", targetVar)
		}
		return quot, nil
	}

	return res, nil
}

// PolyGCDInNumberField computes gcd(f, g) in K[x] where K = ℚ(α).
// When g contains the algebraic variable, this delegates to
// PolyGCDInNumberFieldFull which performs proper coefficient reduction
// modulo the minimal polynomial.
func PolyGCDInNumberField(f, g *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
	// If neither f nor g contains algVar, standard GCD suffices
	if !polyOverFieldContainsVar(f, algVar) && !polyOverFieldContainsVar(g, algVar) {
		return PolyGCD(f, g)
	}

	// Use the full K[x] GCD with coefficient reduction modulo minPoly
	return PolyGCDInNumberFieldFull(f, g, minPoly, algVar, mainVar)
}

// isRationalPerfectSquare checks if r = (p/q)^2 for some rational p/q.
// Returns (p/q, true) if so, or (nil, false) otherwise.
// Negative and zero inputs are not perfect squares (zero could be
// considered 0^2, but callers handle zero separately).
func isRationalPerfectSquare(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() <= 0 {
		return nil, false
	}

	num := r.Num()
	den := r.Denom()

	numSqrt := new(big.Int).Sqrt(num)
	denSqrt := new(big.Int).Sqrt(den)

	if new(big.Int).Mul(numSqrt, numSqrt).Cmp(num) != 0 {
		return nil, false
	}
	if new(big.Int).Mul(denSqrt, denSqrt).Cmp(den) != 0 {
		return nil, false
	}

	return new(big.Rat).SetFrac(numSqrt, denSqrt), true
}

// evaluatePolyAtAlgebraic evaluates f(x) at x = α, returning f(α) as a polynomial in algVar.
// f is in mainVar with rational coefficients.
func evaluatePolyAtAlgebraic(f *PolyOverField, algVar, mainVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}

	// f = Σ aᵢ x^i where aᵢ ∈ ℚ
	// f(α) = Σ aᵢ α^i
	result := NewPolyOverFieldZero()

	// Add constant term
	if f.Const != nil && !f.Const.IsZero() {
		result = result.Add(NewPolyOverFieldConst(f.Const))
	}

	// Add other terms: aᵢ * α^i
	for t := f.Head; t != nil; t = t.Next {
		// aᵢ * α^i
		term := NewPolyOverFieldMonomial(algVar, t.Coeff, t.Exp)
		result = result.Add(term)
	}

	return result
}

// evaluatePolyAtMinusAlgebraic evaluates f(x) at x = -α, returning f(-α).
func evaluatePolyAtMinusAlgebraic(f *PolyOverField, algVar, mainVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}

	// f(-α) = Σ aᵢ (-α)^i = Σ aᵢ (-1)^i α^i
	result := NewPolyOverFieldZero()

	if f.Const != nil && !f.Const.IsZero() {
		result = result.Add(NewPolyOverFieldConst(f.Const))
	}

	for t := f.Head; t != nil; t = t.Next {
		coeff := t.Coeff
		if t.Exp%2 == 1 {
			// Odd power: negate
			coeff = coeff.Neg()
		}
		term := NewPolyOverFieldMonomial(algVar, coeff, t.Exp)
		result = result.Add(term)
	}

	return result
}

// reduceModMinPoly reduces a polynomial in algVar modulo the minimal polynomial.
// For minPoly = α² - d, we replace α² with d.
func reduceModMinPoly(f *PolyOverField, minPoly *PolyOverField, algVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}

	if f.Var != algVar {
		return f
	}

	n := minPoly.Degree()
	if n < 1 {
		return f
	}

	// Get the value to substitute for α^n
	// minPoly = α^n + lower terms, so α^n = -(lower terms)
	substitution := computeSubstitution(minPoly, algVar)

	// Reduce until degree < n
	result := f
	for result.Degree() >= n {
		// Find highest degree term
		highDeg := result.Degree()
		var highCoeff *RationalFunc
		for t := result.Head; t != nil; t = t.Next {
			if t.Exp == highDeg {
				highCoeff = t.Coeff
				break
			}
		}
		if highCoeff == nil {
			break
		}

		// Replace α^highDeg with α^(highDeg-n) * substitution
		excess := highDeg - n
		replacement := NewPolyOverFieldZero()
		for t := substitution.Head; t != nil; t = t.Next {
			newExp := t.Exp + excess
			newCoeff := t.Coeff.Mul(highCoeff)
			replacement = replacement.Add(NewPolyOverFieldMonomial(algVar, newCoeff, newExp))
		}
		if substitution.Const != nil && !substitution.Const.IsZero() {
			if excess == 0 {
				replacement = replacement.Add(NewPolyOverFieldConst(substitution.Const.Mul(highCoeff)))
			} else {
				replacement = replacement.Add(NewPolyOverFieldMonomial(algVar, substitution.Const.Mul(highCoeff), excess))
			}
		}

		// Subtract the leading term and add replacement
		leadingTerm := NewPolyOverFieldMonomial(algVar, highCoeff, highDeg)
		result = result.Sub(leadingTerm).Add(replacement)
	}

	return result
}

// computeSubstitution computes what α^n equals from minPoly.
// If minPoly = lc*α^n + c_{n-1}α^{n-1} + ... + c_0, then
// α^n = -(c_{n-1}α^{n-1} + ... + c_0)/lc.
func computeSubstitution(minPoly *PolyOverField, algVar string) *PolyOverField {
	if minPoly == nil || minPoly.IsZero() {
		return NewPolyOverFieldZero()
	}
	n := minPoly.Degree()
	if n < 0 {
		return NewPolyOverFieldZero()
	}
	lc := minPoly.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return NewPolyOverFieldZero()
	}

	scale := lc.Inv().Neg() // multiply lower terms by -1/lc
	result := NewPolyOverFieldZero()

	// Add negative of all terms except the leading one
	for t := minPoly.Head; t != nil; t = t.Next {
		if t.Exp == n {
			continue // Skip leading term
		}
		result = result.Add(NewPolyOverFieldMonomial(algVar, t.Coeff.Mul(scale), t.Exp))
	}

	if minPoly.Const != nil && !minPoly.Const.IsZero() {
		result = result.Add(NewPolyOverFieldConst(minPoly.Const.Mul(scale)))
	}

	return result
}

// buildXMinusAlpha builds the polynomial (x - α) in mainVar with algVar coefficient.
func buildXMinusAlpha(mainVar, algVar string) *PolyOverField {
	// x - α = x + (-1)*α^1
	xTerm := NewPolyOverFieldMonomial(mainVar, NewRationalOne(), 1)
	alphaPoly := NewPolyVar(algVar)
	minusAlphaRat := NewRationalFunc(alphaPoly.Neg(), polyOne)
	minusAlphaTerm := NewPolyOverFieldConst(minusAlphaRat)
	return xTerm.Add(minusAlphaTerm)
}

// buildXPlusAlpha builds the polynomial (x + α) in mainVar with algVar coefficient.
func buildXPlusAlpha(mainVar, algVar string) *PolyOverField {
	xTerm := NewPolyOverFieldMonomial(mainVar, NewRationalOne(), 1)
	alphaPoly := NewPolyVar(algVar)
	alphaRat := NewRationalFunc(alphaPoly, polyOne)
	alphaTerm := NewPolyOverFieldConst(alphaRat)
	return xTerm.Add(alphaTerm)
}

// PolyDivideInK performs polynomial division in K[x] where K = ℚ(α).
// It divides f by g, reducing coefficients modulo minPoly.
func PolyDivideInK(f, g *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, *PolyOverField, error) {
	if g == nil || g.IsZero() {
		return nil, nil, fmt.Errorf("division by zero")
	}

	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldZero(), nil
	}
	// Dividing a polynomial in one variable by a polynomial in another is not a division in
	// K[x]; the coefficient loops below read both operands by exponent only and would treat y
	// as x (Ferratica-suq03).
	if _, err := resolveFieldVarErr(g, f); err != nil {
		return nil, nil, err
	}

	// For the special case of dividing by (x - α) or (x + α),
	// we can use synthetic division
	if g.Degree() == 1 && g.Var == mainVar {
		return syntheticDivisionInK(f, g, minPoly, algVar, mainVar)
	}

	// General case: use full K[x] arithmetic (coefficient reduction modulo minPoly).
	return PolyDivideInKFull(f, g, minPoly, algVar, mainVar)
}

// syntheticDivisionInK divides f by (x - r) where r may contain algVar.
// Returns (quotient, remainder, error).
func syntheticDivisionInK(f, g *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, *PolyOverField, error) {
	// g = x - r, so r = -constant/leading
	// For g = x + (-α), leading coeff is 1, constant is -α, so r = α
	// Synthetic division: q_i = a_i + r*q_{i+1}, starting from highest degree

	if g.Degree() != 1 {
		return nil, nil, fmt.Errorf("synthetic division requires degree 1 divisor")
	}

	// Extract r from g = x - r
	var r *RationalFunc
	if g.Const != nil {
		r = g.Const.Neg() // r = -constant (since g = x - r means constant = -r)
	} else {
		r = NewRationalZero()
	}

	// Collect coefficients of f in descending order
	n := f.Degree()
	coeffs := make([]*RationalFunc, n+1)
	for i := range coeffs {
		coeffs[i] = NewRationalZero()
	}

	if f.Const != nil {
		coeffs[0] = f.Const
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp <= n {
			coeffs[t.Exp] = t.Coeff
		}
	}

	// Synthetic division
	quotientCoeffs := make([]*RationalFunc, n)
	carry := NewRationalZero()

	for i := n; i >= 1; i-- {
		sum := coeffs[i].Add(carry)
		// Reduce sum modulo minPoly if it contains algVar
		sumReduced := reduceRationalFuncModMinPoly(sum, minPoly, algVar)
		quotientCoeffs[i-1] = sumReduced
		carry = sumReduced.Mul(r)
	}

	// Remainder is coeffs[0] + carry
	remainder := coeffs[0].Add(carry)
	remainderReduced := reduceRationalFuncModMinPoly(remainder, minPoly, algVar)

	// Build quotient polynomial
	quotient := NewPolyOverFieldZero()
	for i, c := range quotientCoeffs {
		if c != nil && !c.IsZero() {
			if i == 0 {
				quotient = quotient.Add(NewPolyOverFieldConst(c))
			} else {
				quotient = quotient.Add(NewPolyOverFieldMonomial(mainVar, c, i))
			}
		}
	}

	// Build remainder polynomial
	var rem *PolyOverField
	if remainderReduced.IsZero() {
		rem = NewPolyOverFieldZero()
	} else {
		rem = NewPolyOverFieldConst(remainderReduced)
	}

	return quotient, rem, nil
}

// reduceRationalFuncModMinPoly reduces a RationalFunc modulo minPoly.
// This handles the case where the numerator contains powers of algVar.
func reduceRationalFuncModMinPoly(r *RationalFunc, minPoly *PolyOverField, algVar string) *RationalFunc {
	if r == nil || r.IsZero() {
		return NewRationalZero()
	}

	// Check if numerator contains algVar
	if !polyHasVariable(r.Num, algVar) {
		return r
	}

	// Convert numerator to PolyOverField
	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, algVar)
	if err != nil {
		return r
	}

	// Reduce modulo minPoly
	reduced := reduceModMinPoly(numPoly, minPoly, algVar)

	// Convert back to RationalFunc (clearing any non-constant coefficient
	// denominators in the reduced element rather than panicking via ToPolyMV).
	return rationalFuncFromPolyOverFieldQuotient(reduced, r.Den)
}

// reducePolyOverFieldModMinPoly reduces every coefficient of f modulo minPoly in algVar, i.e.
// rewrites the algebraic generator into its power basis. Promoted from a test-only helper: the
// coefficient-level reduceRationalFuncModMinPoly was already production, but nothing on the norm
// path used it.
func reducePolyOverFieldModMinPoly(f, minPoly *PolyOverField, algVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}
	result := NewPolyOverFieldZero()
	if f.Const != nil && !f.Const.IsZero() {
		result = result.Add(NewPolyOverFieldConst(reduceRationalFuncModMinPoly(f.Const, minPoly, algVar)))
	}
	for t := f.Head; t != nil; t = t.Next {
		reduced := reduceRationalFuncModMinPoly(t.Coeff, minPoly, algVar)
		result = result.Add(NewPolyOverFieldMonomial(f.Var, reduced, t.Exp))
	}
	return result
}

// =============================================================================
// FULL ARITHMETIC IN K = ℚ(α)
// =============================================================================

// InvertInK computes 1/a in K = ℚ(α) using the extended GCD algorithm.
//
// Given a ∈ K, we find a^{-1} such that a * a^{-1} ≡ 1 (mod minPoly).
// This uses the extended Euclidean algorithm on polynomials.
// The optional field bounds the CONSTANT's degree during the inversion. It is needed when
// minPoly's coefficients lie in an algebraic extension K: without it the multiplication matrix
// and the elimination grow powers of K's generator without bound. Passing nothing reproduces the
// historic Q-only behaviour, so existing callers are unaffected.
func InvertInK(a *RationalFunc, minPoly *PolyOverField, algVar string, fields ...*DifferentialField) (*RationalFunc, error) {
	return invertInKMetered(a, minPoly, algVar, fields, nil)
}

// InvertInKWithWorkLimit is InvertInK with the multiplication-matrix solve charged against a
// deterministic work limit (the fieldWorkMeter units of field_work_meter.go). It returns the work
// spent, so a caller with its own budget can deduct it. Past the limit the error satisfies
// IsCoefficientWorkBudgetError: a decline ("not decided here"), never a statement about a
// (CLAUDE.md: declining is not a proof). A limit <= 0 only accounts and never declines.
//
// The caller this exists for is a Euclidean remainder sequence over K[z]/(P)[x] with K = Q(params)
// (algebraic.kArith.kxMonicGCD): its leading coefficients swell from step to step, and one unmetered
// inversion of a 724-term coefficient ran for minutes (Ferratica-r0v2w).
func InvertInKWithWorkLimit(a *RationalFunc, minPoly *PolyOverField, algVar string, limit int, fields ...*DifferentialField) (*RationalFunc, int, error) {
	meter := newFieldWorkMeter(limit)
	meter.prechargeBareiss = true
	inv, err := invertInKMetered(a, minPoly, algVar, fields, meter)
	return inv, meter.spentWork(), err
}

// IsCoefficientWorkBudgetError reports whether err is a coefficient work budget decline.
func IsCoefficientWorkBudgetError(err error) bool {
	return errors.Is(err, errPolynomialCoefficientWorkBudget)
}

// invertInKMetered is the body of InvertInK; a nil meter is the unmetered call.
func invertInKMetered(a *RationalFunc, minPoly *PolyOverField, algVar string, fields []*DifferentialField, meter *fieldWorkMeter) (*RationalFunc, error) {
	if a == nil || a.IsZero() {
		return nil, fmt.Errorf("cannot invert zero")
	}

	// If a is purely rational (no algVar), just invert normally
	if !polyHasVariable(a.Num, algVar) && !polyHasVariable(a.Den, algVar) {
		return a.Inv(), nil
	}

	// Convert a to a polynomial in algVar
	aPoly, err := polyMVToPolyOverFieldByVar(a.Num, algVar)
	if err != nil {
		return nil, fmt.Errorf("failed to convert: %w", err)
	}

	// Reduce a mod minPoly first
	if err := meter.chargePOF(aPoly); err != nil {
		return nil, err
	}
	aReduced := reduceModMinPoly(aPoly, minPoly, algVar)

	// Solve aReduced·u ≡ 1 (mod minPoly) for the coefficients of u.
	//
	// This replaces an extended Euclidean remainder sequence over PolyOverField. That
	// sequence divides through by a leading coefficient at every step, and since the
	// coefficients here are RationalFuncs in x, each such division calls Simplify — i.e.
	// PolyMVGCD on operands whose degrees grow with each iteration. For a degree-six
	// residue field over ℚ(x) (the cubic-radical family, 27z⁶+4) that swelled without
	// bound. The linear solve is the same mathematics with structurally bounded work: n
	// columns, each one multiply-and-reduce, then a single O(n³) elimination.
	inv, invErr := invertInKByMultiplicationMatrixMetered(aReduced, minPoly, algVar, constantFieldNormalizer(fields), meter)
	if invErr != nil {
		return nil, invErr
	}

	invRF := rationalFuncFromPolyOverFieldQuotient(inv, polyOne)
	// If a = N/D, the multiplication-matrix solve above computes N^{-1}
	// modulo minPoly.  Therefore a^{-1} = D*N^{-1}; dividing by D here
	// would instead produce 1/(N*D).
	result := invRF.Mul(NewRationalFunc(a.Den, polyOne))
	return result.Simplify(), nil
}

// MultiplyInK computes a * b in K = ℚ(α) with reduction modulo minPoly.
func MultiplyInK(a, b *RationalFunc, minPoly *PolyOverField, algVar string) *RationalFunc {
	if a == nil || b == nil {
		return NewRationalZero()
	}

	product := a.Mul(b)
	return reduceRationalFuncModMinPoly(product, minPoly, algVar)
}

// polyOverFieldExtGCD computes the extended GCD of two polynomials.
// Returns (gcd, s, t) such that gcd = s*a + t*b.
func polyOverFieldExtGCD(a, b *PolyOverField) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	if b == nil || b.IsZero() {
		return a, NewPolyOverFieldConst(NewRationalOne()), NewPolyOverFieldZero(), nil
	}
	if a == nil || a.IsZero() {
		return b, NewPolyOverFieldZero(), NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// Extended Euclidean algorithm
	oldR, r := a, b
	oldS, sVar := NewPolyOverFieldConst(NewRationalOne()), NewPolyOverFieldZero()
	oldT, tVar := NewPolyOverFieldZero(), NewPolyOverFieldConst(NewRationalOne())

	maxIter := oldR.Degree() + r.Degree() + 2
	if maxIter < 1 {
		maxIter = 1
	}
	iter := 0

	for !r.IsZero() {
		if iter >= maxIter {
			return nil, nil, nil, fmt.Errorf("polyOverFieldExtGCD: exceeded iteration bound %d", maxIter)
		}
		iter++

		// Polynomial division: oldR = q * r + rem
		q, rem, err := PolyDivide(oldR, r)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("polyOverFieldExtGCD division failed: %w", err)
		}
		if rem == nil {
			return nil, nil, nil, fmt.Errorf("polyOverFieldExtGCD division returned nil remainder")
		}
		if !rem.IsZero() && rem.Degree() >= r.Degree() {
			return nil, nil, nil, fmt.Errorf("polyOverFieldExtGCD non-decreasing remainder degree: deg(rem)=%d deg(divisor)=%d", rem.Degree(), r.Degree())
		}

		oldR, r = r, rem
		newS := oldS.Sub(q.Mul(sVar))
		newT := oldT.Sub(q.Mul(tVar))
		oldS, sVar = sVar, newS
		oldT, tVar = tVar, newT
	}

	return oldR, oldS, oldT, nil
}

// PolyGCDInNumberFieldFull computes gcd(f, g) in K[x] using the Euclidean algorithm
// with full coefficient arithmetic in K = ℚ(α).
func PolyGCDInNumberFieldFull(f, g *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
	if g == nil || g.IsZero() {
		return MakeMonicInK(f, minPoly, algVar, mainVar)
	}
	if f == nil || f.IsZero() {
		return MakeMonicInK(g, minPoly, algVar, mainVar)
	}

	// Euclidean algorithm
	a, b := f, g

	maxIter := a.Degree() + b.Degree() + 2
	if maxIter < 1 {
		maxIter = 1
	}
	iter := 0

	for !b.IsZero() {
		if iter >= maxIter {
			return nil, fmt.Errorf("PolyGCDInNumberFieldFull: exceeded iteration bound %d", maxIter)
		}
		iter++

		// NOTE: We must divide in K = Q(algVar)/(minPoly), not in Q(algVar).
		// Using PolyDivideInK (which can fall back to plain PolyDivide) can compute an
		// incorrect remainder when coefficients need reduction modulo minPoly (e.g.
		// gcd(y^3-1, y-z) in Q(z)[y] is 1, but in Q(z)/(z^2+z+1)[y] it is y-z).
		_, rem, err := polyDivideInKFullFn(a, b, minPoly, algVar, mainVar)
		if err != nil {
			return nil, err
		}
		if rem == nil {
			return nil, fmt.Errorf("PolyGCDInNumberFieldFull: division returned nil remainder")
		}
		if !rem.IsZero() && rem.Degree() >= b.Degree() {
			return nil, fmt.Errorf("PolyGCDInNumberFieldFull: non-decreasing remainder degree: deg(rem)=%d deg(divisor)=%d", rem.Degree(), b.Degree())
		}

		a, b = b, rem
	}

	// Make result monic
	return MakeMonicInK(a, minPoly, algVar, mainVar)
}

// PolyGCDInNumberFieldFullWithField computes a monic gcd in
//
//	(K[z]/(minPoly))[x],
//
// where K is the exact algebraic-constant field represented by field.  The older
// PolyGCDInNumberFieldFull is sufficient when minPoly has rational coefficients.  When its
// coefficients themselves contain a represented algebraic constant, every inversion in the
// Euclidean sequence must enforce both relations: minPoly(z)=0 and the relations of K.  Treating
// the K-generators as independent parameters can otherwise make a nonzero field element appear
// non-invertible, or can let its powers swell without bound.
func PolyGCDInNumberFieldFullWithField(
	f, g *PolyOverField,
	minPoly *PolyOverField,
	algVar, mainVar string,
	field *DifferentialField,
) (*PolyOverField, error) {
	if field == nil || !field.HasAlgebraicConstants() {
		return PolyGCDInNumberFieldFull(f, g, minPoly, algVar, mainVar)
	}
	if g == nil || g.IsZero() {
		return MakeMonicInKWithField(f, minPoly, algVar, mainVar, field)
	}
	if f == nil || f.IsZero() {
		return MakeMonicInKWithField(g, minPoly, algVar, mainVar, field)
	}

	a, b := f, g
	maxIter := a.Degree() + b.Degree() + 2
	if maxIter < 1 {
		maxIter = 1
	}
	for iter := 0; !b.IsZero(); iter++ {
		if iter >= maxIter {
			return nil, fmt.Errorf("PolyGCDInNumberFieldFullWithField: exceeded iteration bound %d", maxIter)
		}
		_, rem, err := PolyDivideInKFullWithField(a, b, minPoly, algVar, mainVar, field)
		if err != nil {
			return nil, err
		}
		if rem == nil {
			return nil, fmt.Errorf("PolyGCDInNumberFieldFullWithField: division returned nil remainder")
		}
		if !rem.IsZero() && rem.Degree() >= b.Degree() {
			return nil, fmt.Errorf(
				"PolyGCDInNumberFieldFullWithField: non-decreasing remainder degree: deg(rem)=%d deg(divisor)=%d",
				rem.Degree(), b.Degree())
		}
		a, b = b, rem
	}
	return MakeMonicInKWithField(a, minPoly, algVar, mainVar, field)
}

// MakeMonicInK makes a polynomial monic by dividing by its leading coefficient.
// The leading coefficient is inverted in K = ℚ(α).
func MakeMonicInK(f *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	if f.Degree() == 0 {
		// Constant polynomial - return 1
		return NewPolyOverFieldConst(NewRationalOne()), nil
	}

	lc := f.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, fmt.Errorf("MakeMonicInK: polynomial has zero leading coefficient")
	}

	if lc.IsOne() {
		return f, nil
	}

	// Invert leading coefficient in K
	lcInv, err := InvertInK(lc, minPoly, algVar)
	if err != nil {
		return nil, fmt.Errorf("MakeMonicInK: leading coefficient is not invertible in K: %w", err)
	}

	// Multiply each coefficient by lcInv
	result := NewPolyOverFieldZero()

	if f.Const != nil && !f.Const.IsZero() {
		newConst := MultiplyInK(f.Const, lcInv, minPoly, algVar)
		result = result.Add(NewPolyOverFieldConst(newConst))
	}

	for t := f.Head; t != nil; t = t.Next {
		newCoeff := MultiplyInK(t.Coeff, lcInv, minPoly, algVar)
		result = result.Add(NewPolyOverFieldMonomial(mainVar, newCoeff, t.Exp))
	}

	return result, nil
}

// MakeMonicInKWithField is MakeMonicInK over a residue extension whose coefficient field is
// itself algebraic.  It applies the ambient constant-field relations after every coefficient
// product so the returned polynomial is a canonical element of (K[z]/(minPoly))[x].
func MakeMonicInKWithField(
	f *PolyOverField,
	minPoly *PolyOverField,
	algVar, mainVar string,
	field *DifferentialField,
) (*PolyOverField, error) {
	if field == nil || !field.HasAlgebraicConstants() {
		return MakeMonicInK(f, minPoly, algVar, mainVar)
	}
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if f.Degree() == 0 {
		return NewPolyOverFieldConst(NewRationalOne()), nil
	}

	lc := f.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, fmt.Errorf("MakeMonicInKWithField: polynomial has zero leading coefficient")
	}
	lcInv, err := InvertInK(lc, minPoly, algVar, field)
	if err != nil {
		return nil, fmt.Errorf("MakeMonicInKWithField: leading coefficient is not invertible: %w", err)
	}

	result := NewPolyOverFieldZero()
	if f.Const != nil && !f.Const.IsZero() {
		coeff, mulErr := multiplyInKWithCoefficientField(f.Const, lcInv, minPoly, algVar, field)
		if mulErr != nil {
			return nil, mulErr
		}
		result = result.Add(NewPolyOverFieldConst(coeff))
	}
	for t := f.Head; t != nil; t = t.Next {
		coeff, mulErr := multiplyInKWithCoefficientField(t.Coeff, lcInv, minPoly, algVar, field)
		if mulErr != nil {
			return nil, mulErr
		}
		result = result.Add(NewPolyOverFieldMonomial(mainVar, coeff, t.Exp))
	}
	return CanonicalizePolyOverFieldInConstantField(result, field)
}

// PolyDivideInKFull performs polynomial division in K[x] with full coefficient arithmetic.
// This is a more robust version that handles algebraic coefficients properly.
func PolyDivideInKFull(f, g *PolyOverField, minPoly *PolyOverField, algVar, mainVar string) (*PolyOverField, *PolyOverField, error) {
	if g == nil || g.IsZero() {
		return nil, nil, fmt.Errorf("division by zero")
	}

	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldZero(), nil
	}
	if _, err := resolveFieldVarErr(g, f); err != nil {
		return nil, nil, err
	}

	if f.Degree() < g.Degree() {
		return NewPolyOverFieldZero(), f, nil
	}

	quotient := NewPolyOverFieldZero()
	remainder := f

	lcG := g.LeadingCoeff()
	if lcG == nil || lcG.IsZero() {
		return nil, nil, fmt.Errorf("divisor has zero leading coefficient")
	}

	// Invert leading coefficient of g
	lcGInv, err := InvertInK(lcG, minPoly, algVar)
	if err != nil {
		return nil, nil, fmt.Errorf("PolyDivideInKFull: non-invertible leading coefficient in K: %w", err)
	}

	degG := g.Degree()
	maxIter := f.Degree() + 1

	for iter := 0; iter < maxIter && remainder.Degree() >= degG; iter++ {
		degR := remainder.Degree()
		lcR := remainder.LeadingCoeff()

		if lcR == nil || lcR.IsZero() {
			break
		}

		// Coefficient of quotient term: lcR / lcG = lcR * lcGInv
		qCoeff := MultiplyInK(lcR, lcGInv, minPoly, algVar)
		qExp := degR - degG

		// Add to quotient
		qTerm := NewPolyOverFieldMonomial(mainVar, qCoeff, qExp)
		quotient = quotient.Add(qTerm)

		// Subtract q*g from remainder
		// We need to multiply each term of g by qCoeff
		subtractPoly := NewPolyOverFieldZero()
		if g.Const != nil && !g.Const.IsZero() {
			newConst := MultiplyInK(g.Const, qCoeff, minPoly, algVar)
			subtractPoly = subtractPoly.Add(NewPolyOverFieldMonomial(mainVar, newConst, qExp))
		}
		for t := g.Head; t != nil; t = t.Next {
			newCoeff := MultiplyInK(t.Coeff, qCoeff, minPoly, algVar)
			subtractPoly = subtractPoly.Add(NewPolyOverFieldMonomial(mainVar, newCoeff, t.Exp+qExp))
		}

		remainder = remainder.Sub(subtractPoly)

		// Reduce coefficients of remainder
		remainder = reducePolyCoeffsModMinPoly(remainder, minPoly, algVar)
	}

	return quotient, remainder, nil
}

// PolyDivideInKFullWithField performs Euclidean division in (K[z]/(minPoly))[x], reducing
// coefficients modulo both the residue relation and the represented algebraic-constant field.
func PolyDivideInKFullWithField(
	f, g *PolyOverField,
	minPoly *PolyOverField,
	algVar, mainVar string,
	field *DifferentialField,
) (*PolyOverField, *PolyOverField, error) {
	if field == nil || !field.HasAlgebraicConstants() {
		return PolyDivideInKFull(f, g, minPoly, algVar, mainVar)
	}
	if g == nil || g.IsZero() {
		return nil, nil, fmt.Errorf("division by zero")
	}
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldZero(), nil
	}
	if _, err := resolveFieldVarErr(g, f); err != nil {
		return nil, nil, err
	}
	if f.Degree() < g.Degree() {
		return NewPolyOverFieldZero(), f, nil
	}

	var err error
	f, err = CanonicalizePolyOverFieldInConstantField(f, field)
	if err != nil {
		return nil, nil, err
	}
	g, err = CanonicalizePolyOverFieldInConstantField(g, field)
	if err != nil {
		return nil, nil, err
	}

	quotient := NewPolyOverFieldZero()
	remainder := f
	lcG := g.LeadingCoeff()
	if lcG == nil || lcG.IsZero() {
		return nil, nil, fmt.Errorf("divisor has zero leading coefficient")
	}
	lcGInv, err := InvertInK(lcG, minPoly, algVar, field)
	if err != nil {
		return nil, nil, fmt.Errorf("PolyDivideInKFullWithField: non-invertible leading coefficient: %w", err)
	}

	degG := g.Degree()
	maxIter := f.Degree() + 1
	for iter := 0; iter < maxIter && !remainder.IsZero() && remainder.Degree() >= degG; iter++ {
		previousDegree := remainder.Degree()
		lcR := remainder.LeadingCoeff()
		if lcR == nil || lcR.IsZero() {
			break
		}
		qCoeff, mulErr := multiplyInKWithCoefficientField(lcR, lcGInv, minPoly, algVar, field)
		if mulErr != nil {
			return nil, nil, mulErr
		}
		qExp := previousDegree - degG
		quotient = quotient.Add(NewPolyOverFieldMonomial(mainVar, qCoeff, qExp))

		subtractPoly := NewPolyOverFieldZero()
		if g.Const != nil && !g.Const.IsZero() {
			coeff, coeffErr := multiplyInKWithCoefficientField(g.Const, qCoeff, minPoly, algVar, field)
			if coeffErr != nil {
				return nil, nil, coeffErr
			}
			subtractPoly = subtractPoly.Add(NewPolyOverFieldMonomial(mainVar, coeff, qExp))
		}
		for t := g.Head; t != nil; t = t.Next {
			coeff, coeffErr := multiplyInKWithCoefficientField(t.Coeff, qCoeff, minPoly, algVar, field)
			if coeffErr != nil {
				return nil, nil, coeffErr
			}
			subtractPoly = subtractPoly.Add(NewPolyOverFieldMonomial(mainVar, coeff, t.Exp+qExp))
		}
		remainder = remainder.Sub(subtractPoly)
		remainder = reducePolyCoeffsModMinPoly(remainder, minPoly, algVar)
		remainder, err = CanonicalizePolyOverFieldInConstantField(remainder, field)
		if err != nil {
			return nil, nil, err
		}
		if !remainder.IsZero() && remainder.Degree() >= previousDegree {
			return nil, nil, fmt.Errorf(
				"PolyDivideInKFullWithField: division did not lower degree (before=%d, after=%d)",
				previousDegree, remainder.Degree())
		}
	}
	quotient, err = CanonicalizePolyOverFieldInConstantField(quotient, field)
	if err != nil {
		return nil, nil, err
	}
	return quotient, remainder, nil
}

func multiplyInKWithCoefficientField(
	a, b *RationalFunc,
	minPoly *PolyOverField,
	algVar string,
	field *DifferentialField,
) (*RationalFunc, error) {
	product := MultiplyInK(a, b, minPoly, algVar)
	if field != nil && field.HasAlgebraicConstants() {
		var err error
		product, err = CanonicalizeRationalFuncInConstantField(product, field)
		if err != nil {
			return nil, fmt.Errorf("residue-field coefficient normalization failed: %w", err)
		}
		product = reduceRationalFuncModMinPoly(product, minPoly, algVar)
	}
	return product, nil
}

// reducePolyCoeffsModMinPoly reduces all coefficients of a polynomial modulo minPoly
func reducePolyCoeffsModMinPoly(f *PolyOverField, minPoly *PolyOverField, algVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}

	result := NewPolyOverFieldZero()

	if f.Const != nil && !f.Const.IsZero() {
		reduced := reduceRationalFuncModMinPoly(f.Const, minPoly, algVar)
		result = result.Add(NewPolyOverFieldConst(reduced))
	}

	for t := f.Head; t != nil; t = t.Next {
		reduced := reduceRationalFuncModMinPoly(t.Coeff, minPoly, algVar)
		if reduced != nil && !reduced.IsZero() {
			result = result.Add(NewPolyOverFieldMonomial(f.Var, reduced, t.Exp))
		}
	}

	return result
}

// =============================================================================
// NESTED ALGEBRAIC EXTENSIONS: K = ℚ(α₁, α₂, ..., αₙ)
// =============================================================================

// AlgebraicExtensionLevel represents one level of an algebraic extension tower.
// For K = ℚ(α, β), there are two levels: ℚ → ℚ(α) → ℚ(α, β).
type AlgebraicExtensionLevel struct {
	Var     string         // Variable name (e.g., "a" for √2)
	MinPoly *PolyOverField // Minimal polynomial over the base
	Degree  int            // Extension degree [K_i : K_{i-1}]
}

// NestedAlgebraicExtension represents K = ℚ(α₁, α₂, ..., αₙ)
// where each αᵢ is algebraic over ℚ(α₁, ..., α_{i-1}).
//
// Example: K = ℚ(√2, √3) has:
//   - Levels[0]: α₁ = √2 with minPoly t² - 2
//   - Levels[1]: α₂ = √3 with minPoly s² - 3
type NestedAlgebraicExtension struct {
	Levels []*AlgebraicExtensionLevel

	// AllowShiftedFactorization opts this tower in to Trager's shifted-norm factorization,
	// which is what makes a polynomial split completely when the UNSHIFTED norm is not
	// squarefree (the classic case being a polynomial that already splits in the tower, whose
	// plain norm is then a perfect power).
	//
	// It is off by default because the shift costs an extra computeTowerNorm per attempt, and
	// that function is this file's documented bottleneck. Gating it on a DEGREE BAND instead was
	// measured at 2.7x on the whole algebraic suite (~500s -> 1365s): a band cannot distinguish
	// a caller that needs a complete split from one that is content with the coarse answer, so
	// it taxes every tower factorization to serve the few that care.
	//
	// Callers that genuinely need completeness — residue-field construction over a nontrivial
	// coefficient field — set it explicitly.
	AllowShiftedFactorization bool

	// WorkBudget bounds the TOTAL tower-norm work this factorization may spend, measured in
	// coefficient BITS (see polyOverFieldCoefficientBits). Zero means unlimited, which is the
	// behaviour every caller had before the budget existed.
	//
	// Why bits and not degree (Ferratica-qb8s). Every pre-existing guard on this path —
	// splitFieldNormDegreeBudget, shiftedNormDegreeCeiling, the maxShift band — bounds DEGREE,
	// and degree does not bound the work. Measured on BuildSplitFieldComplete over a product of
	// five quadratics, where the shape, the degree (10) and the tower are IDENTICAL in every row
	// and only the constants' bit size changes:
	//
	//	constants ~ 1 bit  ->  0.56s      constants ~24 bits -> 38.27s
	//	constants ~ 8 bits -> 20.70s      constants ~32 bits -> 49.13s
	//	constants ~16 bits -> 29.41s
	//
	// The norm degree is 32 throughout, comfortably inside the degree budget of 60, so no degree
	// guard can see this axis at all; the cost is pure coefficient swell and it is unbounded.
	// A bit-based budget measures exactly the quantity that grows.
	WorkBudget int

	// workSpent accumulates against WorkBudget. It is per-NestedAlgebraicExtension, i.e. per
	// splitting-field construction, because the runaway is the SEQUENCE of norms, not any one
	// of them: the shift loop below re-runs the whole norm/squarefree/factor/gcd pipeline for
	// every shift, and each shift's operands are strictly larger than the last.
	workSpent int

	// primitive caches the certified primitive-element search of primitiveShiftCoeffs (tower_gcd.go)
	// for the tower's current shape; primitiveMu guards it. buildSplitFieldInto grows one
	// extension level by level, so the entry records the height and top level it was computed for
	// and is recomputed as soon as either changes.
	primitiveMu sync.Mutex
	primitive   *towerPrimitiveChoice

	// field caches the decisive field certificate of certifiedField (tower_field_certificate.go)
	// for the tower's current shape, keyed like primitive; fieldMu guards it.
	fieldMu sync.Mutex
	field   *towerFieldVerdict
}

// polyMVCoefficientBits sums the bit lengths of the integer numerators and denominators in p,
// saturating at cap (cap <= 0 means no saturation). Bits, not term counts: the existing
// term-count currency (polyOverFieldCoefficientWeight) is blind to coefficient swell at fixed
// degree and sparsity, which is the shape this budget exists to catch.
func polyMVCoefficientBits(p *PolyMV, cap int) int {
	if p == nil {
		return 0
	}
	bits := 0
	if p.Const != nil {
		bits += p.Const.Num().BitLen() + p.Const.Denom().BitLen()
	}
	for t := p.Head; t != nil; t = t.Next {
		if cap > 0 && bits > cap {
			return cap + 1
		}
		bits += polyMVCoefficientBits(t.Coeff, cap)
	}
	return bits
}

// polyOverFieldCoefficientBits is polyMVCoefficientBits over every coefficient of p.
func polyOverFieldCoefficientBits(p *PolyOverField, cap int) int {
	if p == nil {
		return 0
	}
	bits := 0
	add := func(r *RationalFunc) {
		if r == nil {
			return
		}
		bits += polyMVCoefficientBits(r.Num, cap)
		if r.Den != nil && !r.Den.IsOne() {
			bits += polyMVCoefficientBits(r.Den, cap)
		}
	}
	add(p.Const)
	for t := p.Head; t != nil; t = t.Next {
		if cap > 0 && bits > cap {
			return cap + 1
		}
		add(t.Coeff)
	}
	return bits
}

// chargeWork bills bits against the budget and reports whether the budget is now exhausted.
// Accounting happens whether or not a budget is set — only the DECLINE depends on WorkBudget —
// so the spend of an unbudgeted run stays measurable. That is what lets the budget be calibrated
// against the corpus instead of guessed, and what the regression tests assert on rather than
// wall-clock time. The cost is one linear walk of a polynomial the caller just spent far longer
// computing.
func (ne *NestedAlgebraicExtension) chargeWork(bits int) bool {
	if ne == nil {
		return false
	}
	ne.workSpent += bits
	return ne.WorkBudget > 0 && ne.workSpent > ne.WorkBudget
}

// WorkSpent reports the tower-norm work accounted so far, in coefficient bits.
func (ne *NestedAlgebraicExtension) WorkSpent() int {
	if ne == nil {
		return 0
	}
	return ne.workSpent
}

// factorizationOptions derives the per-call allowance handed to FactorUnivariateQ.
//
// SEPARATE CURRENCY, DELIBERATELY. WorkBudget above counts coefficient BITS of tower norms;
// the factorizer meters BIT-OPERATIONS, which is a different quantity even though both are
// deterministic and bit-derived. Reusing splitFieldWorkBudget's 200,000 numerically would be a
// unit error, so the allowance is its own calibrated constant and is only enabled when this tower
// is itself budgeted -- an unbudgeted caller keeps unlimited factorization, exactly as before.
func (ne *NestedAlgebraicExtension) factorizationOptions() FactorizationOptions {
	if ne == nil || ne.WorkBudget <= 0 {
		return FactorizationOptions{}
	}
	return FactorizationOptions{WorkBudget: splitFieldFactorizationWorkBudget}
}

// workExhausted reports whether a budget was set and has been spent.
func (ne *NestedAlgebraicExtension) workExhausted() bool {
	return ne != nil && ne.WorkBudget > 0 && ne.workSpent > ne.WorkBudget
}

// NewNestedAlgebraicExtension creates a new nested extension.
func NewNestedAlgebraicExtension() *NestedAlgebraicExtension {
	return &NestedAlgebraicExtension{
		Levels: make([]*AlgebraicExtensionLevel, 0),
	}
}

// AddLevel adds a new extension level.
func (ne *NestedAlgebraicExtension) AddLevel(varName string, minPoly *PolyOverField) {
	level := &AlgebraicExtensionLevel{
		Var:     varName,
		MinPoly: minPoly,
		Degree:  minPoly.Degree(),
	}
	ne.Levels = append(ne.Levels, level)
}

// TotalDegree returns [K : ℚ] = ∏[Kᵢ : K_{i-1}]
func (ne *NestedAlgebraicExtension) TotalDegree() int {
	if len(ne.Levels) == 0 {
		return 1
	}
	deg := 1
	for _, level := range ne.Levels {
		deg *= level.Degree
	}
	return deg
}

// FactorOverNestedExtension factors f(x) over K = ℚ(α₁, α₂, ..., αₙ).
//
// Algorithm:
//  1. Compute the tower norm: N_{K/ℚ}(f) = N_{K₁/ℚ}(N_{K/K₁}(f))
//  2. Factor N(f) over ℚ
//  3. Recover factors by GCD at each level
//
// Parameters:
//   - f: polynomial in K[x]
//   - ext: nested extension specification
//   - mainVar: the main variable of f (usually "x")
func FactorOverNestedExtension(f *PolyOverField, ext *NestedAlgebraicExtension, mainVar string) ([]*PolyOverField, error) {
	return factorOverNestedExtensionOpt(f, ext, mainVar, false)
}

// factorOverNestedExtensionOpt is FactorOverNestedExtension with an explicit choice about
// Trager's shifted-norm factorization. forceShift=true runs the shifted path for THIS call even
// when ext.AllowShiftedFactorization is false; it never changes ext, so it is safe to use on an
// extension that other goroutines or later builder steps also read, and it bills the same ext
// work budget as every other norm. forceShift=false is exactly FactorOverNestedExtension, which
// keeps the shifted path opt-in for the callers that do not need a complete split (the flag's
// doc comment records what forcing it everywhere cost). It only has an effect on towers of two
// or more levels; a single level goes through FactorOverNumberField, which handles the shift
// itself.
func factorOverNestedExtensionOpt(f *PolyOverField, ext *NestedAlgebraicExtension, mainVar string, forceShift bool) ([]*PolyOverField, error) {
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("cannot factor zero polynomial")
	}

	if ext == nil || len(ext.Levels) == 0 {
		// No extensions - factor over ℚ
		return FactorUnivariateQ(f)
	}

	if f.Degree() == 0 {
		return []*PolyOverField{f}, nil
	}

	if f.Degree() == 1 {
		return []*PolyOverField{f}, nil
	}

	// For a single extension, use the standard algorithm
	if len(ext.Levels) == 1 {
		level := ext.Levels[0]
		return FactorOverNumberField(f, level.MinPoly, level.Var, mainVar)
	}

	// For multiple extensions, use the tower approach
	return factorOverTower(f, ext, mainVar, forceShift)
}

// factorOverTower factors f over the extension tower.
// Uses the iterative approach: factor over ℚ first, then refine at each level.
//
// forceShift enables the shifted-norm path (and the tower-wide gcd recovery that goes with it)
// for this call only, in addition to ext.AllowShiftedFactorization; see
// factorOverNestedExtensionOpt.
func factorOverTower(f *PolyOverField, ext *NestedAlgebraicExtension, mainVar string, forceShift bool) ([]*PolyOverField, error) {
	complete := ext.AllowShiftedFactorization || forceShift

	// First, try to find linear factors by testing candidate roots
	// like √6 = √2·√3 for ℚ(√2, √3)
	if factors, found := tryLinearFactorsInNestedExtension(f, ext, mainVar, forceShift); found {
		return factors, nil
	}

	// TRAGER SHIFT. The norm method only recovers factors when the NORM IS SQUAREFREE. Without
	// a shift the method silently fails exactly when f already splits in L: for f = z^2+1, which
	// contains no tower variable, computeTowerNorm returns (z^2+1)^[L:Q], whose only rational
	// factor is z^2+1 itself, so gcd(f, g) = f and nothing splits — reported as "irreducible"
	// with no error (Ferratica-k6eu). The standard remedy is to factor f(x - s*theta)
	// for successive small s until the norm is squarefree, then undo the shift on the recovered
	// factors.
	if complete {
		if shifted, sFactors, ok := factorOverTowerWithShift(f, ext, mainVar); ok {
			return shifted, nil
		} else {
			_ = sFactors
		}
	}

	// Compute the full tower norm. Budgeted like the shifted path above: this is the same
	// computeTowerNorm that compositum.go records as "does not finish in 10+ minutes" at
	// moderate size, so it is charged too, not only the shift loop's copies of it.
	normF, err := computeTowerNormWithBudget(f, ext, mainVar)
	if err != nil {
		return nil, fmt.Errorf("tower norm computation failed: %w", err)
	}
	// Bill the norm, and HONOUR the verdict. This return value used to be discarded, so an
	// already-exhausted budget did not stop the expensive FactorUnivariateQ call below -- unlike
	// the shifted-norm loop, which breaks on the same signal. FactorUnivariateQ has no resource
	// bound of its own (Ferratica-t5xp: its Hensel precision follows landauBound =
	// 2^deg*max|a_i|, so a single call grows with coefficient bit length -- measured at 173s on a
	// degree-32 input with 1024-bit coefficients), which is exactly why entering it on a spent
	// budget must not happen.
	//
	// Degrading to the unfactored polynomial is conservative and correctness-preserving: the
	// caller treats f as irreducible and buildSplitFieldInto's next workExhausted() check turns
	// that into the documented ok=false decline. It is the same under-factorization the bounded
	// LLL path in factorization.go already uses when its own guard trips.
	if ext.chargeWork(polyOverFieldCoefficientBits(normF, 0)) {
		return []*PolyOverField{f}, nil
	}

	// Factor the norm over ℚ, under this tower's factorization allowance
	// (Ferratica-t5xp). An unbudgeted ext passes zero, which is unlimited.
	normFactors, err := FactorUnivariateQWithOptions(normF, ext.factorizationOptions())
	if err != nil {
		if errors.Is(err, ErrFactorizationWorkBudget) {
			// This caller IS entitled to degrade, and says so: the unfactored polynomial is a
			// conservative under-factorization, and buildSplitFieldInto's next workExhausted
			// check turns it into the documented ok=false decline. The factorizer itself must
			// never make that choice -- it returns the error and lets each caller decide.
			return []*PolyOverField{f}, nil
		}
		return nil, fmt.Errorf("factoring norm over ℚ failed: %w", err)
	}

	// Try to recover factors at each level
	factors := make([]*PolyOverField, 0)
	remaining := f

	for _, g := range normFactors {
		if g.Degree() < 1 {
			continue
		}

		// Recover the factor of f corresponding to this norm factor as gcd(remaining, g) taken
		// in L[mainVar] — that is, modulo ALL the tower's minimal polynomials at once.
		//
		// This used to loop over the levels taking a gcd modulo one level at a time, which is
		// not a gcd in L: reducing modulo a single level treats the other levels' generators as
		// transcendental, so the result can never see an element mixing generators, and the
		// factorization comes back too coarse WITHOUT an error. In
		// L = BuildSplitField((z^4-(4/27)z^2-1/8748)*(z^2-3)) the field's own arithmetic gives
		// (r0*r2)^2 = -1/8748 for two roots of the quartic, so i and hence zeta_3 lie in L, yet
		// z^2+1 and z^2+z+1 were both reported irreducible (Ferratica-k6eu).
		h := g
		// The tower-wide gcd is CORRECT where the per-level loop below is not, but it costs a
		// pseudo-division remainder sequence over the whole tower on every factor. Measured at
		// ~150s on the algebraic suite when applied unconditionally, so it is reserved for
		// callers that opted into complete factorization; everyone else keeps the historic
		// per-level behaviour, which is what origin/main ships and what the corpus is green on.
		if complete {
			if gcdH, gerr := PolyGCDOverTower(remaining, g, ext, mainVar); gerr == nil &&
				gcdH != nil && gcdH.Degree() > 0 && gcdH.Degree() <= remaining.Degree() {
				h = gcdH
			}
		}
		if h == g {
			// Fall back to the historical per-level refinement rather than regressing callers
			// whose towers this handles adequately.
			for i := 0; i < len(ext.Levels); i++ {
				level := ext.Levels[i]
				gcdLevel, err := PolyGCDInNumberFieldFull(remaining, h, level.MinPoly, level.Var, mainVar)
				if err != nil {
					continue
				}
				if gcdLevel.Degree() > 0 {
					h = gcdLevel
				}
			}
		}

		// h is a candidate only. On the per-level path it is "not a gcd in L" (see above), and
		// it can even be the norm factor g itself when no level saw a common factor. It used to
		// be appended unconditionally, with the remainder of PolyDivide (division over
		// Q(tower variables), not modulo the tower) discarded; when that division failed or left
		// a constant quotient, h stayed in the list while `remaining` was appended again below,
		// so the product of the returned factors need not be f. Accept h only when it divides
		// `remaining` in L[mainVar] (Ferratica-vhtgd).
		if h.Degree() > 0 && h.Degree() < remaining.Degree() {
			if quo, ok := towerExactQuotient(remaining, h, ext, mainVar); ok {
				factors = append(factors, h)
				remaining = quo
			}
		}
	}

	if remaining.Degree() > 0 {
		factors = append(factors, remaining)
	}

	if len(factors) == 0 {
		return []*PolyOverField{f}, nil
	}

	// Each accepted h divided the running quotient exactly, so the product is f by construction.
	// Check it anyway: a list whose product is not f (up to a unit of L) is not a factorization,
	// and the unfactored f is the conservative under-factorization this function already
	// returns on its budget paths.
	if len(factors) > 1 && !towerFactorsMultiplyTo(f, factors, ext, mainVar) {
		return []*PolyOverField{f}, nil
	}

	return factors, nil
}

// towerCoefficientIsNonzero reports whether the coefficient c is a well-defined nonzero element
// of L: its numerator and its denominator are both nonzero modulo the tower.
func towerCoefficientIsNonzero(c *RationalFunc, ext *NestedAlgebraicExtension) bool {
	if c == nil || c.IsZero() || c.Num == nil || c.Den == nil {
		return false
	}
	if ext == nil || len(ext.Levels) == 0 {
		return !c.Den.IsZero()
	}
	num := reduceModTower(c.Num, ext)
	den := reduceModTower(c.Den, ext)
	return num != nil && !num.IsZero() && den != nil && !den.IsZero()
}

// towerDivideExact divides a by b in L[mainVar], L the field given by the nested extension ext,
// and returns the quotient reduced modulo the tower. ok is true only when the division is exact
// in L[mainVar].
//
// PolyDivide divides over Q(tower variables), treating the generators as transcendental, so its
// denominators are products of powers of lc(b). When lc(b) is nonzero in the field L it is a unit
// there, every such denominator is a unit too, and reducing modulo the tower carries the identity
// a = quo*b + rem into L[mainVar] with deg(rem) < deg(b). Division by a polynomial with a unit
// leading coefficient is unique, so b divides a in L[mainVar] exactly when rem vanishes modulo
// the tower. The quotient is reduced with ReduceCoeffsModTower, which reduces numerator and
// denominator separately: that is the same element of L for the same reason (the denominator is
// a unit), and it makes the degree of the returned quotient its degree in L[mainVar].
//
// Anything else is ok = false, which the callers read as "not shown to divide": a leading
// coefficient of b that vanishes or is undefined modulo the tower (then deg(b) in L[mainVar] is
// not b.Degree()), a failed division, or a nonzero remainder. The argument needs L to be a
// field; over a tower that is only a product of fields a nonzero lc(b) need not be a unit.
func towerDivideExact(a, b *PolyOverField, ext *NestedAlgebraicExtension, mainVar string) (quo *PolyOverField, ok bool) {
	if a == nil || b == nil || (a.Var != "" && a.Var != mainVar) || (b.Var != "" && b.Var != mainVar) {
		return nil, false
	}
	if !towerCoefficientIsNonzero(b.LeadingCoeff(), ext) {
		return nil, false
	}
	q, rem, err := PolyDivide(ReduceCoeffsModTower(a, ext), ReduceCoeffsModTower(b, ext))
	if err != nil || q == nil || rem == nil || !IsZeroOverTower(rem, ext) {
		return nil, false
	}
	return ReduceCoeffsModTower(q, ext), true
}

// towerExactQuotient reports whether h divides remaining in L[mainVar] with a quotient of
// positive degree, and returns that quotient reduced modulo the tower (see towerDivideExact).
func towerExactQuotient(remaining, h *PolyOverField, ext *NestedAlgebraicExtension, mainVar string) (quo *PolyOverField, ok bool) {
	quo, ok = towerDivideExact(remaining, h, ext, mainVar)
	if !ok || quo.Degree() < 1 {
		return nil, false
	}
	return quo, true
}

// towerFactorsMultiplyTo reports whether the product of factors equals f up to a unit of L: f
// divided by the product in L[mainVar] leaves a nonzero constant quotient and no remainder.
func towerFactorsMultiplyTo(f *PolyOverField, factors []*PolyOverField, ext *NestedAlgebraicExtension, mainVar string) bool {
	if len(factors) == 0 {
		return false
	}
	prod := factors[0]
	for _, g := range factors[1:] {
		prod = ReduceCoeffsModTower(prod.Mul(g), ext)
	}
	unit, ok := towerDivideExact(f, prod, ext, mainVar)
	return ok && unit.Degree() == 0
}

// computeTowerNorm computes N_{K/ℚ}(f) by iterating through the extension tower.
// N_{K/ℚ}(f) = N_{K₁/ℚ}(N_{K₂/K₁}(...N_{Kₙ/K_{n-1}}(f)...))
//
// When f doesn't contain a variable at a level, N(f) = f^[K_i:K_{i-1}]
func computeTowerNorm(f *PolyOverField, ext *NestedAlgebraicExtension, mainVar string) (*PolyOverField, error) {
	return computeTowerNormWithBudget(f, ext, mainVar)
}

// computeTowerNormWithBudget is computeTowerNorm with ext's work budget applied to each
// level's resultant. With no budget set the two are identical.
func computeTowerNormWithBudget(f *PolyOverField, ext *NestedAlgebraicExtension, mainVar string) (*PolyOverField, error) {
	if len(ext.Levels) == 0 {
		return f, nil
	}

	result := f

	// Process from the top of the tower down to ℚ
	for i := len(ext.Levels) - 1; i >= 0; i-- {
		level := ext.Levels[i]

		// Check if result contains the extension variable
		if !polyOverFieldContainsVar(result, level.Var) {
			// f doesn't contain this variable, so N(f) = f^deg(minPoly)
			// This is because the norm of a constant is the constant^[K:base]
			result = polyOverFieldPower(result, level.Degree)
		} else {
			// Compute norm via resultant. Under a budget the resultant's subresultant PRS is
			// given a coefficient-work limit, so one level cannot swell without end: the PRS
			// reports errPolynomialCoefficientWorkBudget and the whole norm declines.
			norm, err := computeNormPolynomialWithWorkLimit(
				result, level.MinPoly, level.Var, mainVar, ext.normWorkLimit())
			if err != nil {
				return nil, fmt.Errorf("norm at level %d failed: %w", i, err)
			}
			result = norm
		}
	}

	return result, nil
}

// normWorkLimit is the per-resultant coefficient-work limit, in the sparse TERM-count currency
// that subresultantPRSWithCoefficientWorkLimit and polyOverFieldMulWorkEstimate already use.
// It bounds a SINGLE resultant, where WorkBudget bounds the whole sequence of them. Both axes
// are real and neither implies the other: a run of individually cheap norms is what the shift
// loop produces, while one norm on a wide tower is what compositum.go records as "does not
// finish in 10+ minutes". Zero (no budget) leaves the PRS unlimited, exactly as before.
func (ne *NestedAlgebraicExtension) normWorkLimit() int {
	if ne == nil || ne.WorkBudget <= 0 {
		return 0
	}
	return splitFieldNormPRSWorkLimit
}

// polyOverFieldPower computes p^n for PolyOverField
func polyOverFieldPower(p *PolyOverField, n int) *PolyOverField {
	if n == 0 {
		return NewPolyOverFieldConst(NewRationalOne())
	}
	if n == 1 {
		return p
	}

	result := NewPolyOverFieldConst(NewRationalOne())
	base := p

	for n > 0 {
		if n%2 == 1 {
			result = result.Mul(base)
		}
		base = base.Mul(base)
		n /= 2
	}

	return result
}

// CreateSqrt2Sqrt3Extension creates the extension ℚ(√2, √3).
// This is useful for testing nested extensions.
func CreateSqrt2Sqrt3Extension() *NestedAlgebraicExtension {
	ext := NewNestedAlgebraicExtension()

	// First level: ℚ(√2) with minPoly a² - 2
	aSquared := NewPolyOverFieldMonomial("a", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPolyA := aSquared.Add(minusTwo)
	ext.AddLevel("a", minPolyA)

	// Second level: ℚ(√2)(√3) with minPoly b² - 3
	// Note: √3 is still algebraic over ℚ(√2) with the same minimal polynomial
	bSquared := NewPolyOverFieldMonomial("b", NewRationalOne(), 2)
	minusThree := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1)))
	minPolyB := bSquared.Add(minusThree)
	ext.AddLevel("b", minPolyB)

	return ext
}

// tryLinearFactorsInNestedExtension tries to find linear factors of f
// by checking if f has roots that are products/sums of the extension generators.
func tryLinearFactorsInNestedExtension(f *PolyOverField, ext *NestedAlgebraicExtension, mainVar string, forceShift bool) ([]*PolyOverField, bool) {
	if len(ext.Levels) < 2 {
		return nil, false
	}

	// For ℚ(√2, √3), try roots like ±√6 = ±√2·√3
	// f(√6) = 0 means (x - √6) divides f

	// Build candidate roots as products of generators
	candidates := buildNestedCandidateRoots(ext)

	for _, candidate := range candidates {
		// Evaluate f at the candidate
		fAtCandidate := evaluatePolyAtNestedAlgebraic(f, candidate, ext, mainVar)

		// Reduce modulo all minimal polynomials
		reduced := reduceInNestedExtension(fAtCandidate, ext)

		if reduced != nil && reduced.IsZero() {
			// Found a root! Build the factor (x - candidate)
			factor := buildLinearFactorFromNestedRoot(candidate, mainVar)

			// Divide f by the factor using nested extension division
			quo, rem := syntheticDivisionByLinearInNestedExt(f, candidate, ext, mainVar)
			if rem != nil && !isRationalFuncZeroInExtension(rem, ext) {
				continue
			}

			// Recursively factor the quotient
			if quo.Degree() > 1 {
				quoFactors, err := factorOverNestedExtensionOpt(quo, ext, mainVar, forceShift)
				if err == nil && len(quoFactors) > 0 {
					return append([]*PolyOverField{factor}, quoFactors...), true
				}
			}

			return []*PolyOverField{factor, quo}, true
		}
	}

	return nil, false
}

// syntheticDivisionByLinearInNestedExt divides f by (x - root) in a nested extension.
// Returns quotient and remainder.
func syntheticDivisionByLinearInNestedExt(f *PolyOverField, root *RationalFunc, ext *NestedAlgebraicExtension, mainVar string) (*PolyOverField, *RationalFunc) {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero(), NewRationalZero()
	}

	deg := f.Degree()
	if deg < 1 {
		return NewPolyOverFieldZero(), f.Const
	}

	// Collect coefficients of f (as RationalFuncs)
	coeffs := make([]*RationalFunc, deg+1)
	for i := range coeffs {
		coeffs[i] = NewRationalZero()
	}

	// Constant term
	if f.Const != nil {
		coeffs[0] = f.Const
	}

	// Other terms
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp <= deg && t.Coeff != nil {
			coeffs[t.Exp] = t.Coeff
		}
	}

	// Synthetic division:
	// quotient coefficients q[i] = c[i+1] + root * q[i+1], starting from q[deg-1] = c[deg]
	quotientCoeffs := make([]*RationalFunc, deg)
	quotientCoeffs[deg-1] = coeffs[deg]

	for i := deg - 2; i >= 0; i-- {
		// q[i] = c[i+1] + root * q[i+1]
		product := multiplyRationalFuncInNestedExt(root, quotientCoeffs[i+1], ext)
		quotientCoeffs[i] = addRationalFuncInNestedExt(coeffs[i+1], product, ext)
	}

	// Remainder = c[0] + root * q[0]
	product := multiplyRationalFuncInNestedExt(root, quotientCoeffs[0], ext)
	remainder := addRationalFuncInNestedExt(coeffs[0], product, ext)

	// Build quotient polynomial
	quotient := NewPolyOverFieldZero()
	for i, c := range quotientCoeffs {
		if c != nil && !c.IsZero() {
			if i == 0 {
				quotient = quotient.Add(NewPolyOverFieldConst(c))
			} else {
				quotient = quotient.Add(NewPolyOverFieldMonomial(mainVar, c, i))
			}
		}
	}

	return quotient, remainder
}

// multiplyRationalFuncInNestedExt multiplies two RationalFuncs with reduction in nested extension
func multiplyRationalFuncInNestedExt(a, b *RationalFunc, ext *NestedAlgebraicExtension) *RationalFunc {
	if a == nil || b == nil {
		return NewRationalZero()
	}
	product := a.Mul(b)
	return reduceRationalFuncInNestedExtension(product, ext)
}

// addRationalFuncInNestedExt adds two RationalFuncs with reduction in nested extension
func addRationalFuncInNestedExt(a, b *RationalFunc, ext *NestedAlgebraicExtension) *RationalFunc {
	if a == nil {
		a = NewRationalZero()
	}
	if b == nil {
		b = NewRationalZero()
	}
	sum := a.Add(b)
	return reduceRationalFuncInNestedExtension(sum, ext)
}

// buildNestedCandidateRoots generates candidate roots for nested extensions.
// For ℚ(α, β), candidates include: ±α, ±β, ±α·β, ±(α+β), ±(α-β)
func buildNestedCandidateRoots(ext *NestedAlgebraicExtension) []*RationalFunc {
	if len(ext.Levels) < 2 {
		return nil
	}

	candidates := make([]*RationalFunc, 0, 2*len(ext.Levels)+4*len(ext.Levels)*(len(ext.Levels)-1))

	// Individual generators: ±αᵢ
	for _, level := range ext.Levels {
		genPoly := NewPolyVar(level.Var)
		candidates = append(candidates, NewRationalFunc(genPoly, polyOne))
		candidates = append(candidates, NewRationalFunc(genPoly.Neg(), polyOne))
	}

	// Pairwise products and sums for all pairs (i, j) with i < j
	for i := 0; i < len(ext.Levels); i++ {
		for j := i + 1; j < len(ext.Levels); j++ {
			ai := NewPolyVar(ext.Levels[i].Var)
			aj := NewPolyVar(ext.Levels[j].Var)
			product := ai.Mul(aj)
			candidates = append(candidates, NewRationalFunc(product, polyOne))
			candidates = append(candidates, NewRationalFunc(product.Neg(), polyOne))
			sum := ai.Add(aj)
			candidates = append(candidates, NewRationalFunc(sum, polyOne))
			diff := ai.Add(aj.Neg())
			candidates = append(candidates, NewRationalFunc(diff, polyOne))
		}
	}

	return candidates
}

// evaluatePolyAtNestedAlgebraic evaluates f(x) at x = candidate
func evaluatePolyAtNestedAlgebraic(f *PolyOverField, candidate *RationalFunc, ext *NestedAlgebraicExtension, mainVar string) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}

	// Build the result by substituting candidate for mainVar
	result := NewPolyOverFieldZero()

	// Constant term
	if f.Const != nil && !f.Const.IsZero() {
		result = result.Add(NewPolyOverFieldConst(f.Const))
	}

	// Sum: aᵢ * candidate^i
	for t := f.Head; t != nil; t = t.Next {
		// candidate^exp
		candidatePower := rationalFuncPower(candidate, t.Exp)
		// aᵢ * candidate^exp
		term := t.Coeff.Mul(candidatePower)
		result = result.Add(NewPolyOverFieldConst(term))
	}

	return result
}

// rationalFuncPower computes r^n
func rationalFuncPower(r *RationalFunc, n int) *RationalFunc {
	if n == 0 {
		return NewRationalOne()
	}
	if n == 1 {
		return r
	}

	result := NewRationalOne()
	base := r

	for n > 0 {
		if n%2 == 1 {
			result = result.Mul(base)
		}
		base = base.Mul(base)
		n /= 2
	}

	return result
}

// reduceInNestedExtension reduces a polynomial modulo all minimal polynomials in the tower.
// This handles both PolyOverField structure and RationalFunc coefficients containing algebraic expressions.
func reduceInNestedExtension(f *PolyOverField, ext *NestedAlgebraicExtension) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}

	result := f

	// First, reduce the structure of f itself
	for _, level := range ext.Levels {
		result = reduceModMinPoly(result, level.MinPoly, level.Var)
	}

	// Then, reduce any RationalFunc coefficients that contain algebraic expressions
	// The constant term may be a RationalFunc with algebraic numerator
	if result.Const != nil && !result.Const.IsZero() {
		reducedConst := reduceRationalFuncInNestedExtension(result.Const, ext)
		diff := reducedConst.Sub(result.Const).Simplify()
		if !diff.IsZero() {
			result = result.Sub(NewPolyOverFieldConst(result.Const))
			if !reducedConst.IsZero() {
				result = result.Add(NewPolyOverFieldConst(reducedConst))
			}
		}
	}

	// Check if the result is effectively zero
	if isPolyOverFieldZeroInExtension(result, ext) {
		return NewPolyOverFieldZero()
	}

	return result
}

// reduceRationalFuncInNestedExtension reduces a RationalFunc modulo all minimal polynomials
func reduceRationalFuncInNestedExtension(r *RationalFunc, ext *NestedAlgebraicExtension) *RationalFunc {
	if r == nil || r.IsZero() {
		return NewRationalZero()
	}

	// Reduce numerator as a polynomial
	num := r.Num
	for _, level := range ext.Levels {
		num = reducePolyMVModMinPoly(num, level.MinPoly, level.Var)
	}

	// Reduce denominator as a polynomial
	den := r.Den
	for _, level := range ext.Levels {
		den = reducePolyMVModMinPoly(den, level.MinPoly, level.Var)
	}

	return NewRationalFunc(num, den).Simplify()
}

// reducePolyMVModMinPoly reduces a PolyMV modulo a minimal polynomial
func reducePolyMVModMinPoly(p *PolyMV, minPoly *PolyOverField, algVar string) *PolyMV {
	if p == nil || p.IsZero() {
		return polyZero
	}

	// If p's variable is the algVar, reduce it
	if p.Var == algVar {
		// Convert to PolyOverField, reduce, convert back
		pof, err := polyMVToPolyOverFieldByVar(p, algVar)
		if err != nil {
			return p
		}
		reduced := reduceModMinPoly(pof, minPoly, algVar)
		if mv, ok := reduced.ToPolyMVOK(); ok {
			return mv
		}
		// Reduced element carries non-polynomial (rational-function) coefficients,
		// which a PolyMV cannot represent; leave p unreduced rather than panic.
		return p
	}

	// If p's variable is different, reduce the coefficients
	result := polyZero
	if p.Const != nil {
		result = NewPolyConst(p.Const)
	}

	for t := p.Head; t != nil; t = t.Next {
		reducedCoeff := reducePolyMVModMinPoly(t.Coeff, minPoly, algVar)
		if reducedCoeff != nil && !reducedCoeff.IsZero() {
			term := NewPolyMVTerm(p.Var, t.Exp)
			result = result.Add(term.Mul(reducedCoeff))
		}
	}

	return result
}

// isPolyOverFieldZeroInExtension checks if a PolyOverField represents zero in the extension
func isPolyOverFieldZeroInExtension(f *PolyOverField, ext *NestedAlgebraicExtension) bool {
	if f == nil || f.IsZero() {
		return true
	}

	// Check if this is a constant polynomial
	if f.Degree() == 0 && f.Const != nil {
		// The constant should be zero in the extension
		return isRationalFuncZeroInExtension(f.Const, ext)
	}

	return false
}

// isRationalFuncZeroInExtension checks if a RationalFunc represents zero in the extension
func isRationalFuncZeroInExtension(r *RationalFunc, ext *NestedAlgebraicExtension) bool {
	if r == nil || r.IsZero() {
		return true
	}

	// Reduce and check
	reduced := reduceRationalFuncInNestedExtension(r, ext)
	return reduced.IsZero()
}

// buildLinearFactorFromNestedRoot builds (x - root) as a PolyOverField
func buildLinearFactorFromNestedRoot(root *RationalFunc, mainVar string) *PolyOverField {
	// x - root
	xTerm := NewPolyOverFieldMonomial(mainVar, NewRationalOne(), 1)
	rootTerm := NewPolyOverFieldConst(root.Neg())
	return xTerm.Add(rootTerm)
}

// factorOverTowerWithShift implements Trager's shifted-norm factorization over a nested tower:
// find s with Norm(f(x - s*theta)) squarefree, factor that norm over Q, recover each factor of
// the shifted polynomial as a gcd taken in L[mainVar], and undo the shift.
//
// theta = sum c_i*(generator i) with the coefficients of primitiveShiftCoeffs: a theta CERTIFIED
// to be a primitive element of the tower (its characteristic polynomial is squarefree), which for
// most towers is the plain sum of the generators. It has to be certified, because for a
// non-primitive theta the norm of f(x - s*theta) with f in Q[x] is never squarefree, for any s
// (bead qb3t: the tower a^3 = m, b^2 + a*b + a^2 = 0 with the plain sum a + b).
//
// Squarefreeness of the norm is the exact condition that makes the recovery valid, and it is
// tested rather than assumed, so an unlucky s simply moves on to the next s. The recovery step
// itself does not depend on theta at all (it needs only a squarefree norm). What a certified
// primitive theta buys is that a good s EXISTS: with E = Q(theta) this is Trager's setting
// (SYMSAC '76; Cohen Algorithm 3.6.4), where all but finitely many integers s work; for a
// non-primitive theta and f in Q[x] none does.
//
// Returns ok=false when no shift in the budget produced a squarefree norm, leaving the caller to
// fall back to its previous behaviour.
// shiftedNormDegreeCeiling is the norm degree above which NO shift is attempted, only the
// single unshifted norm.
//
// The bound is empirical, like splitFieldNormDegreeBudget above it, and the two measurements
// that fix it are:
//   - the degree-8 residue norm of int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) sits at
//     8*8 = 64 and genuinely NEEDS a shift to split, so the ceiling must be above 64;
//   - the mixed 2x3 corpus reaches norm degree ~216 (see compositum.go), where a single
//     computeTowerNorm already costs minutes. Allowing 2 extra norms there took
//     TestCommonResidueField_MixedCorpusClosed from seconds to 20m23s and timed the whole
//     algebraic suite out.
//
// 96 separates the two cleanly. Raising it re-admits the corpus blowup; lowering it below 64
// silently drops the capability that makes the constant-field residue path work at all.
const shiftedNormDegreeCeiling = 96

func factorOverTowerWithShift(
	f *PolyOverField,
	ext *NestedAlgebraicExtension,
	mainVar string,
) ([]*PolyOverField, int, bool) {
	// COST GUARD. computeTowerNorm is the known bottleneck of this file: its degree grows like
	// deg(f)*dim(tower) with severe coefficient swell, and it is documented in compositum.go as
	// "does not finish in 10+ minutes" at moderate size. The shift loop calls it once per
	// candidate shift, so an unbounded loop multiplies that cost by maxShift and turns a slow
	// factorization into a hang — measured: it took the algebraic suite from ~9 minutes to over
	// 6 hours before this guard.
	//
	// Bound it exactly the way the splitting-field builder bounds itself, with the same budget:
	// decline the shifted path up front when the norm degree would exceed it. Declining is
	// always sound here; the caller falls back to the unshifted behaviour.
	towerDim := 1
	for _, lv := range ext.Levels {
		towerDim *= lv.Degree
	}
	// COST BAND. computeTowerNorm is this file's known bottleneck (compositum.go: "does not
	// finish in 10+ minutes" at moderate size) and the shift loop calls it once per shift, so
	// the number of shifts must scale DOWN as the norm degree grows. An unbounded loop took the
	// algebraic suite from ~9 minutes to over 6 hours; blanket-blocking every shift above the
	// budget instead lost real capability, because the degree-8 residue norm of
	// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) genuinely needs a shift to split (norm degree
	// 8*8 = 64, just over the budget of 60).
	//
	// s = 0 costs exactly one norm — the same as the unshifted path this replaces — so it is
	// never gated.
	normDeg := f.Degree() * towerDim
	maxShift := 6
	switch {
	case normDeg > shiftedNormDegreeCeiling:
		maxShift = 0
	case normDeg > splitFieldNormDegreeBudget:
		maxShift = 1
	}
	var shiftCoeffs []*big.Int // theta's coefficients, resolved lazily at the first s > 0
	for s := 0; s <= maxShift; s++ {
		// WORK BUDGET (Ferratica-qb8s). Every iteration below re-runs the FULL
		// pipeline — tower norm, squarefreeness, rational factorization, one tower gcd per
		// norm factor — and each shift's operands are strictly larger than the last one's,
		// because shifting by s*theta grows the coefficients monotonically. Measured on the
		// five-quadratic case at norm degree 32, printing the norm's size per shift:
		//
		//	s=1 strlen=1319   s=3 strlen=1439   s=5 strlen=1498
		//	s=2 strlen=1394   s=4 strlen=1473   s=6 strlen=1518
		//
		// with FactorUnivariateQ costing 5.2s-6.2s on EVERY one of them and every one of them
		// failing for the same structural reason, for 37.31s spent in a single refactor step
		// that then declined anyway. Nothing here bounded that, which is what made the builder
		// able to run without end. Stopping when the budget is spent is sound: the caller
		// falls back to the unshifted path, and BuildSplitField's contract is an ok=false
		// decline, never a guess.
		if ext.workExhausted() {
			break
		}
		fs := f
		if s > 0 {
			// Resolve theta once, at the first real shift, and reuse it for the undo below:
			// the shift and its inverse must be built from the same theta.
			if shiftCoeffs == nil {
				shiftCoeffs, _ = ext.primitiveShiftCoeffs()
			}
			fs = ReduceCoeffsModTower(
				ComposePolyOverField(f, towerShiftArgument(ext, mainVar, s, -1, shiftCoeffs), mainVar), ext)
		}
		if fs == nil || fs.Degree() != f.Degree() {
			continue
		}
		normF, err := computeTowerNormWithBudget(fs, ext, mainVar)
		if err != nil || normF == nil || normF.Degree() < 1 {
			continue
		}
		// Bill the norm actually produced. Its size is the honest proxy for what the rest of
		// this iteration costs: isSquarefreeOverQ, FactorUnivariateQ and PolyGCDOverTower all
		// run on it or on operands derived from it.
		if ext.chargeWork(polyOverFieldCoefficientBits(normF, 0)) {
			break
		}
		if !isSquarefreeOverQ(normF) {
			continue
		}
		normFactors, err := FactorUnivariateQWithOptions(normF, ext.factorizationOptions())
		if err != nil || len(normFactors) == 0 {
			if errors.Is(err, ErrFactorizationWorkBudget) {
				break // allowance spent: stop shifting rather than re-paying it per shift
			}
			continue
		}
		// IRREDUCIBLE NORM IS A DECISION, NOT A FAILED SHIFT.
		//
		// Trager's squarefree-norm theorem (B.M. Trager, "Algebraic Factoring and Rational
		// Function Integration", SYMSAC '76, pp. 219-226; H. Cohen, "A Course in Computational
		// Algebraic Number Theory", Algorithm 3.6.4 — the same sources cited by
		// factorViaSquarefreeNorm above): when N = Norm(fs) is SQUAREFREE, the irreducible
		// factors g_i of N over Q give the COMPLETE factorization of fs over L as the gcds
		// gcd(fs, g_i), each of which is irreducible over L. A squarefree norm that is
		// irreducible over Q therefore says fs is irreducible over L. That is a fact about fs,
		// and no further shift can change a fact: shifting only re-coordinates the same
		// polynomial.
		//
		// The loop used to treat this as a failed attempt (len(out) < 2 -> continue) and pay
		// for every remaining shift to re-derive the same answer. Measured on the
		// five-quadratic case, all six shifts returned "1 factors" at ~6s each.
		//
		// Guarded on the norm having its full expected degree, so a degenerate norm can never
		// be read as an irreducibility proof.
		//
		// "Irreducible" means exactly ONE NON-CONSTANT factor, not len(normFactors) == 1
		// (Ferratica-4r0j): the factor list of FactorUnivariateQ carries the sign and
		// content of N as a separate constant factor at index 0, so a negative-lc irreducible
		// norm comes back as [-1, N] under the exact-product convention (and a non-primitive one
		// already came back as [c, N], missing this shortcut and paying for every remaining
		// shift). The constant factor is irrelevant to the decision: the product of the list is
		// exactly N, so the single non-constant factor has the full degree.
		nonConstNormFactors := 0
		for _, g := range normFactors {
			if g != nil && g.Degree() >= 1 {
				nonConstNormFactors++
			}
		}
		if nonConstNormFactors == 1 && normF.Degree() == f.Degree()*towerDim {
			return []*PolyOverField{f}, 0, true
		}
		// Recover one factor per norm factor as gcd(fs, g) in L[mainVar]. Deliberately NOT by
		// dividing fs down as factors are found: the gcds have tower-valued coefficients, and
		// ordinary PolyDivide is not division in L. Instead take all the gcds independently and
		// accept only when their degrees account for deg(fs) exactly — that total is what
		// certifies the collection really is a complete factorization.
		var out []*PolyOverField
		total := 0
		for _, g := range normFactors {
			if g == nil || g.Degree() < 1 {
				continue
			}
			h, gerr := PolyGCDOverTower(fs, g, ext, mainVar)
			if gerr != nil || h == nil || h.Degree() < 1 || h.Degree() > fs.Degree() {
				continue
			}
			out = append(out, h)
			total += h.Degree()
		}
		if len(out) < 2 || total != fs.Degree() {
			continue // not a complete split; try the next shift
		}
		if s > 0 {
			undo := towerShiftArgument(ext, mainVar, s, +1, shiftCoeffs)
			for i, h := range out {
				out[i] = ReduceCoeffsModTower(ComposePolyOverField(h, undo, mainVar), ext)
			}
		}
		return out, s, true
	}
	return nil, 0, false
}

// constantFieldNormalizer builds the coefficient-field normal form used to bound representations
// during inversion. Returns nil (identity) when no field is supplied.
func constantFieldNormalizer(fields []*DifferentialField) RFNormalizer {
	if len(fields) == 0 || fields[0] == nil {
		return nil
	}
	field := fields[0]
	return func(r *RationalFunc) *RationalFunc {
		if r == nil || r.IsZero() {
			return r
		}
		out, err := CanonicalizeRationalFuncInConstantField(r, field)
		if err != nil || out == nil {
			return r
		}
		return out
	}
}
