package polynomial

import (
	"fmt"
	"math/big"
)

// AlgebraicNumber represents an algebraic number as an element of Q(θ)
// where θ is a root of the minimal polynomial.
//
// For example, √2 is represented with:
//   - MinimalPoly: x² - 2
//   - Rep: x (meaning θ itself)
//   - RootIndex: 0 (selecting the first root)
//
// The representation Rep is a polynomial in θ with rational coefficients,
// reduced modulo MinimalPoly to have degree < deg(MinimalPoly).
type AlgebraicNumber struct {
	MinimalPoly *PolyMV // Minimal polynomial of θ over Q
	Rep         *PolyMV // Representation as polynomial in θ
	RootIndex   int     // Which root of MinimalPoly (for sign/ordering)
}

// NewAlgebraicNumber creates an algebraic number from a minimal polynomial
// and a representation.
func NewAlgebraicNumber(minPoly, rep *PolyMV, rootIdx int) *AlgebraicNumber {
	if minPoly == nil || minPoly.IsZero() {
		return nil
	}

	// Reduce rep modulo minPoly
	reduced := rep
	if rep != nil && rep.Degree() >= minPoly.Degree() {
		_, r := polyMVDivRem(rep, minPoly)
		reduced = r
	}

	return &AlgebraicNumber{
		MinimalPoly: minPoly,
		Rep:         reduced,
		RootIndex:   rootIdx,
	}
}

// IsZero tests if this algebraic number equals zero using the norm method.
//
// An element α ∈ Q(θ) is zero if and only if Norm_{Q(θ)/Q}(α) = 0.
// The norm is computed as the resultant of α (as poly in θ) and the minimal poly.
func (a *AlgebraicNumber) IsZero() bool {
	if a == nil || a.Rep == nil {
		return true
	}

	if a.Rep.IsZero() {
		return true
	}

	// If Rep is a nonzero constant, it's definitely not zero
	if a.Rep.IsConstant() {
		return a.Rep.Const.Sign() == 0
	}

	// Compute norm = Resultant(Rep, MinimalPoly) w.r.t. the variable
	norm := ResultantPolyMV(a.Rep, a.MinimalPoly)

	// α = 0 ⟺ Norm(α) = 0
	return norm.IsZero()
}

// IsOne tests if this algebraic number equals one.
func (a *AlgebraicNumber) IsOne() bool {
	if a == nil || a.Rep == nil {
		return false
	}
	return a.Rep.IsOne()
}

// Add adds two algebraic numbers in the same extension.
func (a *AlgebraicNumber) Add(b *AlgebraicNumber) *AlgebraicNumber {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}

	// They must be in the same extension
	sum := a.Rep.Add(b.Rep)
	return NewAlgebraicNumber(a.MinimalPoly, sum, a.RootIndex)
}

// Sub subtracts two algebraic numbers.
func (a *AlgebraicNumber) Sub(b *AlgebraicNumber) *AlgebraicNumber {
	if a == nil {
		return b.Neg()
	}
	if b == nil {
		return a
	}

	diff := a.Rep.Sub(b.Rep)
	return NewAlgebraicNumber(a.MinimalPoly, diff, a.RootIndex)
}

// Neg negates an algebraic number.
func (a *AlgebraicNumber) Neg() *AlgebraicNumber {
	if a == nil {
		return nil
	}
	return NewAlgebraicNumber(a.MinimalPoly, a.Rep.Neg(), a.RootIndex)
}

// Mul multiplies two algebraic numbers in the same extension.
func (a *AlgebraicNumber) Mul(b *AlgebraicNumber) *AlgebraicNumber {
	if a == nil || b == nil {
		return nil
	}

	prod := a.Rep.Mul(b.Rep)
	return NewAlgebraicNumber(a.MinimalPoly, prod, a.RootIndex)
}

// Inv computes the multiplicative inverse using extended GCD.
// Returns nil if the element is zero.
func (a *AlgebraicNumber) Inv() *AlgebraicNumber {
	if a == nil || a.IsZero() {
		return nil
	}

	// Use extended GCD: gcd(Rep, MinimalPoly) = s*Rep + t*MinimalPoly
	// Since MinimalPoly is irreducible and Rep ≠ 0 mod MinimalPoly,
	// gcd = 1 (up to a constant), so s*Rep ≡ 1 (mod MinimalPoly)
	gcd, s, _ := polyMVExtendedGCD(a.Rep, a.MinimalPoly)

	if gcd.IsZero() {
		return nil
	}

	// Normalize: inv = s / gcd
	inv := s
	if !gcd.IsOne() && !gcd.IsZero() && gcd.IsConstant() {
		invGcd := new(big.Rat).Inv(gcd.Const)
		inv = s.Mul(NewPolyConst(invGcd))
	}

	return NewAlgebraicNumber(a.MinimalPoly, inv, a.RootIndex)
}

// Div divides two algebraic numbers.
func (a *AlgebraicNumber) Div(b *AlgebraicNumber) *AlgebraicNumber {
	if b == nil || b.IsZero() {
		return nil
	}
	bInv := b.Inv()
	if bInv == nil {
		return nil
	}
	return a.Mul(bInv)
}

// String returns a string representation.
func (a *AlgebraicNumber) String() string {
	if a == nil {
		return "nil"
	}
	return fmt.Sprintf("%v mod %v", a.Rep, a.MinimalPoly)
}

// ResultantPolyMV computes the resultant of two univariate polynomials.
// Res(f, g) = ∏_{f(α)=0} g(α) (up to leading coefficient factors)
//
// This is computed using the Sylvester matrix determinant or
// the subresultant PRS algorithm.
func ResultantPolyMV(f, g *PolyMV) *PolyMV {
	if f == nil || f.IsZero() || g == nil || g.IsZero() {
		return polyZero
	}

	// If either is constant, resultant is trivial
	if f.IsConstant() {
		// Res(c, g) = c^deg(g)
		return polyMVPow(f, g.Degree())
	}
	if g.IsConstant() {
		// Res(f, c) = c^deg(f)
		return polyMVPow(g, f.Degree())
	}

	// Use subresultant PRS for efficiency
	return subresultantResultant(f, g)
}

// subresultantResultant computes the resultant using the subresultant PRS.
func subresultantResultant(f, g *PolyMV) *PolyMV {
	if f.Degree() < g.Degree() {
		// Res(f, g) = (-1)^(deg f * deg g) * Res(g, f)
		sign := 1
		if (f.Degree()*g.Degree())%2 == 1 {
			sign = -1
		}
		res := subresultantResultant(g, f)
		if sign == -1 {
			return res.Neg()
		}
		return res
	}

	// PRS algorithm
	var h, d *PolyMV = polyOne, polyOne
	a, b := f, g

	const maxIter = 100
	iter := 0

	for !b.IsZero() && iter < maxIter {
		iter++
		delta := a.Degree() - b.Degree()

		// Pseudo-remainder
		_, r, prErr := a.PseudoRem(b)
		if prErr != nil || r.IsZero() {
			break
		}

		// Update for next iteration
		a = b
		lcB := b.LeadingCoeff()

		// b = r / (h * d^delta)
		divisor := h.Mul(polyMVPow(d, delta))
		if !divisor.IsZero() && !divisor.IsOne() {
			b, _ = PolyMVExactDiv(r, divisor)
			if b == nil {
				b = r // fallback
			}
		} else {
			b = r
		}

		// Update h and d
		h = lcB
		d = h
	}

	if b.IsZero() {
		// GCD is non-trivial, resultant is 0
		if a.Degree() > 0 {
			return polyZero
		}
		return a
	}

	return b.LeadingCoeff()
}

// polyMVPow computes p^n for polynomial p.
func polyMVPow(p *PolyMV, n int) *PolyMV {
	if n == 0 {
		return polyOne
	}
	if n == 1 {
		return p
	}

	result := polyOne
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

// polyMVDivRem performs polynomial division a = q*b + r.
func polyMVDivRem(a, b *PolyMV) (*PolyMV, *PolyMV) {
	if b == nil || b.IsZero() {
		return nil, nil
	}
	if a == nil || a.IsZero() {
		return polyZero, polyZero
	}

	q := polyZero
	r := a

	degB := b.Degree()
	lcB := b.LeadingCoeff()

	const maxIter = 100
	iter := 0

	for !r.IsZero() && r.Degree() >= degB && iter < maxIter {
		iter++
		delta := r.Degree() - degB
		lcR := r.LeadingCoeff()

		// coeff = lcR / lcB
		var coeff *PolyMV
		if lcB.IsConstant() && lcR.IsConstant() {
			coeffRat := new(big.Rat).Quo(lcR.Const, lcB.Const)
			coeff = NewPolyConst(coeffRat)
		} else {
			// Polynomial coefficients - try exact division
			var err error
			coeff, err = PolyMVExactDiv(lcR, lcB)
			if err != nil {
				// Division not exact - return what we have
				return q, r
			}
		}

		term := NewPolyMVTerm(a.Var, delta).Mul(coeff)
		q = q.Add(term)
		r = r.Sub(b.Mul(term))
	}

	return q, r
}

// polyMVExtendedGCD computes the extended GCD of two polynomials.
// Returns (gcd, s, t) such that gcd = s*a + t*b.
func polyMVExtendedGCD(a, b *PolyMV) (*PolyMV, *PolyMV, *PolyMV) {
	if b == nil || b.IsZero() {
		return a, polyOne, polyZero
	}
	if a == nil || a.IsZero() {
		return b, polyZero, polyOne
	}

	// Extended Euclidean algorithm
	oldR, r := a, b
	oldS, s := polyOne, polyZero
	oldT, t := polyZero, polyOne

	const maxIter = 100
	iter := 0

	for !r.IsZero() && iter < maxIter {
		iter++
		q, rem := polyMVDivRem(oldR, r)
		if rem == nil {
			break
		}

		oldR, r = r, rem
		oldS, s = s, oldS.Sub(q.Mul(s))
		oldT, t = t, oldT.Sub(q.Mul(t))
	}

	return oldR, oldS, oldT
}

// NormBasedIsZero tests if a RationalFunc represents zero using the norm method.
// This is useful when the RationalFunc contains algebraic constants.
//
// For example, √2 - 2/√2 = √2 - √2 = 0, but structurally they look different.
func NormBasedIsZero(r *RationalFunc, minPoly *PolyMV) bool {
	if r == nil {
		return true
	}

	// Quick structural check
	if r.IsZero() {
		return true
	}

	// If no minimal polynomial provided, fall back to structural check
	if minPoly == nil || minPoly.IsZero() {
		return r.Num.IsZero()
	}

	// Convert RationalFunc to AlgebraicNumber
	// r = Num/Den, so we test if Num = 0 in the algebraic extension
	alg := NewAlgebraicNumber(minPoly, r.Num, 0)
	return alg.IsZero()
}

// isPurelyRational checks if a RationalFunc contains only rational number coefficients
// (no transcendental extension variables).
func isPurelyRational(r *RationalFunc) bool {
	if r == nil {
		return true
	}
	if r.IsZero() {
		return true
	}

	// Check numerator
	if !polyMVIsPurelyRational(r.Num) {
		return false
	}

	// Check denominator
	if !polyMVIsPurelyRational(r.Den) {
		return false
	}

	return true
}

// polyMVIsPurelyRational checks if a polynomial has only rational number coefficients
// and no variables (i.e., it's a constant rational).
func polyMVIsPurelyRational(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return true
	}

	// A purely rational polynomial should have no variable, just a constant
	if p.Var != "" {
		return false
	}

	return p.IsConstant()
}

// CreateImaginaryUnit creates the algebraic extension Q(i) where i² = -1.
// MinimalPoly: x² + 1
func CreateImaginaryUnit(varName string) *AlgebraicNumber {
	// x² + 1
	x := NewPolyVar(varName)
	xSquared := x.Mul(x)
	one := NewPolyConst(big.NewRat(1, 1))
	minPoly := xSquared.Add(one)

	// i is represented as x
	return NewAlgebraicNumber(minPoly, x, 0)
}

// =============================================================================
// CONSTANT FIELD MEMBERSHIP (Bronstein Ch. 4)
// =============================================================================

// IsInConstantField tests if the element f is in the constant field Const(K).
// Uses Bronstein Ch. 4 algorithm: for transcendental extensions, f is constant
// iff Df = 0 and all coefficients are constant in the base field.
// For algebraic extensions, uses norm reduction.
//
// Parameters:
//   - f: element to test
//   - D: derivation on the field
//   - field: the differential field K
//
// Returns true if f ∈ Const(K), false otherwise.
func IsInConstantField(f *RationalFunc, D *DiffOperator, field *DifferentialField) bool {
	if f == nil {
		return true // nil is treated as zero, which is constant
	}

	// Quick check: Df = 0 is necessary for f to be constant
	if D == nil {
		return isConstantInTower(f, D, field, 0)
	}
	Df := D.DerivRationalFunc(f)
	if Df == nil {
		return true
	}
	Df = Df.Simplify()
	if !IsZeroInField(Df, field) {
		return false
	}

	return true
}

// maxConstantCheckDepth prevents infinite recursion in constant field checks.
const maxConstantCheckDepth = 20

// isConstantInTower recursively checks if f is constant through the extension tower.
// For each extension type:
//   - Primitive (log): coefficients must be constant in base, no log variable dependence
//   - Exponential (exp): coefficients must be constant in base
//   - Hypertangent (tan): similar to exponential
//   - Algebraic: use norm to reduce to base field
func isConstantInTower(f *RationalFunc, D *DiffOperator, field *DifferentialField, depth int) bool {
	if depth > maxConstantCheckDepth {
		return false // Assume not constant if too deep
	}

	if f == nil || f.IsZero() {
		return true
	}

	// If no extensions, f is in Q(x)
	// A constant in Q(x) must not depend on x
	if field == nil || len(field.Extensions) == 0 {
		return isConstantInBaseField(f, field)
	}

	// Get the top extension
	topExt := field.Extensions[len(field.Extensions)-1]
	topVar := topExt.Var

	// Check if f depends on the top variable
	if !rationalFuncDependsOnVar(f, topVar) {
		// f is in the subfield K_{n-1}, recurse
		subfield := stripTopExtension(field)
		return isConstantInTower(f, D, subfield, depth+1)
	}

	// f depends on topVar - need to analyze based on extension type
	switch topExt.Type {
	case ExtensionLog, ExtensionExp, ExtensionTan,
		ExtensionPrimitive, ExtensionArctan, ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc, ExtensionArccot,
		ExtensionErf, ExtensionEi, ExtensionLi, ExtensionSi, ExtensionCi, ExtensionLi2, ExtensionTi2, ExtensionClausen2, ExtensionEllipticF, ExtensionEllipticE,
		ExtensionFresnelS, ExtensionFresnelC, ExtensionGammaInc, ExtensionDigamma, ExtensionPolyGamma, ExtensionIncompleteBeta:
		// For transcendental extensions: f ∈ Const(K(t)) iff
		// f ∈ Const(K) (i.e., f doesn't depend on t and is constant below)
		// But we've already established f depends on topVar, so it's not constant
		// unless f is actually a constant polynomial in t with constant coefficients
		return isConstantTranscendental(f, topVar, D, field, depth)

	case ExtensionAlgebraic:
		// For algebraic extensions: f ∈ Const(K(θ)) iff Norm(f) ∈ Const(K)
		return isConstantAlgebraic(f, topExt.MinimalPoly, topVar, D, field, depth)

	default:
		// Unknown extension type - use derivative test only
		Df := D.DerivRationalFunc(f)
		return Df == nil || Df.IsZero()
	}
}

// isConstantInBaseField checks if f is a constant in the base field Q(x).
// A constant must have Df = 0 and not depend on x.
func isConstantInBaseField(f *RationalFunc, field *DifferentialField) bool {
	if f == nil || f.IsZero() {
		return true
	}

	// Get base variable
	baseVar := "x"
	if field != nil {
		baseVar = field.BaseVar
	}

	// f must not depend on the base variable
	if rationalFuncDependsOnVar(f, baseVar) {
		return false
	}

	// f must be a rational constant
	return f.IsConstant()
}

// isConstantTranscendental checks constant membership for transcendental extensions.
// For f ∈ K(t) where t is log/exp/tan:
// f is constant iff f is constant in t (degree 0) and the coefficient is constant in K.
func isConstantTranscendental(f *RationalFunc, topVar string, D *DiffOperator, field *DifferentialField, depth int) bool {
	// Extract coefficients with respect to topVar
	numCoeffs, numDeg := extractPolyMVCoeffsInVar(f.Num, topVar)
	denCoeffs, denDeg := extractPolyMVCoeffsInVar(f.Den, topVar)

	// For f to be constant, it must be degree 0 in topVar
	if numDeg > 0 || denDeg > 0 {
		// Has non-constant dependence on topVar
		return false
	}

	// f = numCoeffs[0] / denCoeffs[0], both in K
	var numConst, denConst *PolyMV
	if len(numCoeffs) > 0 {
		numConst = numCoeffs[0]
	}
	if len(denCoeffs) > 0 {
		denConst = denCoeffs[0]
	}

	// Build the constant coefficient as a RationalFunc in the subfield
	constF := NewRationalFunc(numConst, denConst)
	if constF == nil {
		return true // Zero is constant
	}

	// Check if this is constant in the subfield
	subfield := stripTopExtension(field)
	return isConstantInTower(constF, D, subfield, depth+1)
}

// isConstantAlgebraic checks constant membership for algebraic extensions.
// For f ∈ K(θ) where θ is algebraic over K:
// f is constant iff f expressed as polynomial in θ has all constant coefficients.
func isConstantAlgebraic(f *RationalFunc, minPoly *PolyOverField, topVar string, D *DiffOperator, field *DifferentialField, depth int) bool {
	if minPoly == nil {
		// No minimal polynomial - fall back to derivative test
		Df := D.DerivRationalFunc(f)
		return Df == nil || Df.IsZero()
	}

	// Extract coefficients with respect to θ
	numCoeffs, _ := extractPolyMVCoeffsInVar(f.Num, topVar)
	denCoeffs, _ := extractPolyMVCoeffsInVar(f.Den, topVar)

	// Each coefficient must be constant in the base field
	subfield := stripTopExtension(field)

	for _, coeff := range numCoeffs {
		if coeff != nil && !coeff.IsZero() {
			coeffRF := NewRationalFunc(coeff, polyOne)
			if !isConstantInTower(coeffRF, D, subfield, depth+1) {
				return false
			}
		}
	}

	for _, coeff := range denCoeffs {
		if coeff != nil && !coeff.IsZero() {
			coeffRF := NewRationalFunc(coeff, polyOne)
			if !isConstantInTower(coeffRF, D, subfield, depth+1) {
				return false
			}
		}
	}

	return true
}

// extractPolyMVCoeffsInVar extracts the coefficients of p as a polynomial in varName.
// Returns (coefficients, degree) where coefficients[i] is the coefficient of varName^i.
func extractPolyMVCoeffsInVar(p *PolyMV, varName string) ([]*PolyMV, int) {
	if p == nil || p.IsZero() {
		return []*PolyMV{polyZero}, 0
	}

	// If p's main variable is not varName, treat p as constant in varName
	if p.Var != varName {
		return []*PolyMV{p}, 0
	}

	// Find max degree
	maxDeg := 0
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp > maxDeg {
			maxDeg = term.Exp
		}
	}

	// Build coefficient array
	coeffs := make([]*PolyMV, maxDeg+1)
	for i := range coeffs {
		coeffs[i] = polyZero
	}

	// Constant term
	if p.Const != nil {
		coeffs[0] = NewPolyConst(p.Const)
	}

	// Higher degree terms
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp >= 0 && term.Exp <= maxDeg && term.Coeff != nil {
			coeffs[term.Exp] = term.Coeff
		}
	}

	return coeffs, maxDeg
}

// stripTopExtension creates a new field without the top extension.
func stripTopExtension(field *DifferentialField) *DifferentialField {
	if field == nil || len(field.Extensions) == 0 {
		return field
	}

	// Create a new field with the same base
	newField := NewDifferentialField(field.BaseVar)

	// Copy all extensions except the last one
	for i := 0; i < len(field.Extensions)-1; i++ {
		ext := field.Extensions[i]
		newExt := &Extension{
			Var:            ext.Var,
			Type:           ext.Type,
			Operand:        ext.Operand,
			Deriv:          ext.Deriv,
			MinimalPoly:    ext.MinimalPoly,
			OpenDerivative: ext.OpenDerivative,
		}
		newField.Extensions = append(newField.Extensions, newExt)

		// Copy derivative info
		if ext.Deriv != nil {
			newField.DerivOp.VarDeriv[ext.Var] = ext.Deriv
		}
	}

	return newField
}

// IsConstantRational tests if a RationalFunc is a constant (no variables).
// This is a simpler check than IsInConstantField when you don't have a field context.
func IsConstantRational(f *RationalFunc) bool {
	if f == nil || f.IsZero() {
		return true
	}

	// Check if both numerator and denominator are constant
	if !polyMVIsConstant(f.Num) {
		return false
	}
	if !polyMVIsConstant(f.Den) {
		return false
	}

	return true
}

// polyMVIsConstant checks if a polynomial is a constant (has no variables).
func polyMVIsConstant(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return true
	}

	// A constant polynomial has no variable and no terms (only Const)
	if p.Var != "" {
		return false
	}

	return p.Head == nil
}
