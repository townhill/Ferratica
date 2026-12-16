package algebraic

import (
	"ferratica/polynomial"
)

// simplifyAlgebraicFunction simplifies an AlgebraicFunction using the minimal polynomial.
// It reduces y^2 -> Z where y^2 - Z = 0 is the minimal polynomial.
func simplifyAlgebraicFunction(f *AlgebraicFunction, ext *AlgebraicExtension) *AlgebraicFunction {
	if f == nil || f.Rep == nil || f.Rep.IsZero() {
		return f
	}

	// The Rep is already reduced modulo the minimal polynomial by NewAlgebraicFunction.
	// But we may have a rational function in the form (a0 + a1*y) / (b0 + b1*y + b2*y^2 + ...)
	// which after reduction is stored as a single PolyOverField.
	//
	// For simplification, we need to:
	// 1. Factor out common terms from coefficients
	// 2. Apply algebraic identities

	// Extract Z from minimal poly: y^2 = Z
	minPoly := ext.MinimalPoly
	if minPoly.Degree() != 2 {
		return f // Only handle quadratic extensions
	}

	Z := minPoly.Const
	if Z == nil || Z.IsZero() {
		return f
	}
	Z = Z.Neg() // y^2 - (-Z) = 0 means y^2 = -Z, but minPoly has Const = -Z, so Z = -Const

	// Try to simplify the rational part by substituting y^2 = Z
	simplifiedRep := simplifyPolyOverFieldWithMinPoly(f.Rep, ext.ExtVar, Z)
	if simplifiedRep == nil {
		return f
	}

	return NewAlgebraicFunction(simplifiedRep, ext)
}

// simplifyPolyOverFieldWithMinPoly simplifies a PolyOverField by substituting higher powers
// of the extension variable using the minimal polynomial relation y^2 = Z.
// This is automatically done during construction, so this function focuses on
// simplifying the coefficient rational functions.
func simplifyPolyOverFieldWithMinPoly(p *polynomial.PolyOverField, extVar string, Z *polynomial.RationalFunc) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}

	// p should already be reduced (deg < 2 in y for quadratic extension)
	// It has the form: const + coeff*y where const and coeff are RationalFunc in x
	//
	// For expressions like (4*x^3 - 4*y^2*x) / (x^2 + y^2)^2 reduced mod y^2 = Z:
	// We need to substitute y^2 = Z in the coefficient rational functions.

	// Simplify constant coefficient
	var simplifiedConst *polynomial.RationalFunc
	if p.Const != nil && !p.Const.IsZero() {
		simplifiedConst = simplifyRationalFuncWithZ(p.Const, extVar, Z)
	}

	// Simplify linear coefficient
	var simplifiedTerms []*polynomial.TermOverField
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		simplifiedCoeff := simplifyRationalFuncWithZ(t.Coeff, extVar, Z)
		simplifiedTerms = append(simplifiedTerms, &polynomial.TermOverField{
			Coeff: simplifiedCoeff,
			Exp:   t.Exp,
		})
	}

	// Reconstruct the polynomial
	result := &polynomial.PolyOverField{
		Var:   p.Var,
		Const: simplifiedConst,
	}
	if len(simplifiedTerms) > 0 {
		result.Head = simplifiedTerms[0]
		for i := 0; i < len(simplifiedTerms)-1; i++ {
			simplifiedTerms[i].Next = simplifiedTerms[i+1]
		}
	}

	return result
}

// simplifyRationalFuncWithZ simplifies a RationalFunc by reducing y^2 -> Z
// where Z is -minPoly.Const. For RationalFunc coefficients that don't
// contain y, this just applies standard GCD simplification.
func simplifyRationalFuncWithZ(r *polynomial.RationalFunc, extVar string, Z *polynomial.RationalFunc) *polynomial.RationalFunc {
	if r == nil {
		return nil
	}

	// Standard simplification
	r = r.Simplify()

	// If the coefficient contains the extension variable, we can substitute
	// But PolyOverField coefficients are in k(x), not k(x,y), so this shouldn't happen
	// Just return simplified form
	return r
}

// SimplifyRationalPartWithMinPoly is called from algebraicResultToPolynomial
// to simplify the rational part before conversion.
func SimplifyRationalPartWithMinPoly(ratPart *AlgebraicFunction) *polynomial.PolyOverField {
	if ratPart == nil || ratPart.Rep == nil || ratPart.Rep.IsZero() {
		return polynomial.NewPolyOverFieldZero()
	}

	ext := ratPart.Extension
	if ext == nil || ext.MinimalPoly == nil {
		return ratPart.Rep
	}

	// Try to simplify by GCD cancellation
	// The Rep is a PolyOverField in y where the value might be a fraction
	// that has numerator and denominator that can be simplified

	simplified := simplifyAlgebraicFunction(ratPart, ext)
	if simplified != nil {
		return simplified.Rep
	}

	return ratPart.Rep
}
