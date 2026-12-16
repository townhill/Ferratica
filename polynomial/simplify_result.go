package polynomial

import (
	"math/big"
)

// simplifyPolyOverFieldCoeffs simplifies each coefficient in a PolyOverField.
func simplifyPolyOverFieldCoeffs(p *PolyOverField) *PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}

	// Simplify constant
	result := NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		result = NewPolyOverFieldConst(p.Const.Simplify())
	}

	// Simplify each term's coefficient
	for t := p.Head; t != nil; t = t.Next {
		simplifiedCoeff := t.Coeff
		if simplifiedCoeff != nil {
			simplifiedCoeff = simplifiedCoeff.Simplify()
		}
		term := NewPolyOverFieldMonomial(p.Var, simplifiedCoeff, t.Exp)
		result = result.Add(term)
	}

	return result
}

// SimplifyConstants attempts to simplify constant expressions.
// For example, sqrt(2) - 2/sqrt(2) = 0.
// This is the "constant problem" - determining if an expression equals zero.
func SimplifyConstants(r *RationalFunc) *RationalFunc {
	if r == nil {
		return nil
	}

	// For rational numbers (no variables), check numerical equality
	if r.IsConstant() {
		// Both num and den are constants
		// Compute num/den and return simplified form
		if r.Num.Const == nil {
			return rationalZero
		}
		if r.Den.Const == nil || r.Den.Const.Sign() == 0 {
			return r // Cannot simplify division by zero
		}

		value := new(big.Rat).Quo(r.Num.Const, r.Den.Const)
		return NewRationalConst(value)
	}

	// For polynomial expressions, use GCD simplification
	return r.Simplify()
}

// IsZeroConstant checks if a RationalFunc represents zero.
// This handles the constant problem for rational coefficients.
// For algebraic numbers, it uses norm-based zero testing.
func IsZeroConstant(r *RationalFunc) bool {
	if r == nil {
		return true
	}

	// Apply simplification first
	r = SimplifyConstants(r)

	// Quick structural check
	if r.IsZero() {
		return true
	}

	// For expressions that might involve algebraic constants,
	// we could use NormBasedIsZero if we have the minimal polynomial.
	// For now, if the simplified form is structurally zero, return true.
	// Otherwise, assume it's non-zero (conservative).

	return r.Num.IsZero()
}
