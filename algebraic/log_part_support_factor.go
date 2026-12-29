package algebraic

import "ferratica/polynomial"

// Pole supports over a non-constant coefficient field (Ferratica-uj1wd, -5ig78).
//
// On a curve y over k(θ), θ a monomial over k = C(x)(...) (the mixed case, Bronstein 1990), the support
// B(θ) of the pole denominator has coefficients in k, not in the constants. Its places are those over the
// irreducible factors of B in k[θ] (Stichtenoth Thm 3.3.7 over the base field k(θ); Bronstein 1990 Def. 1.3
// for normal and special places). FactorUnivariateQ splits nothing whose coefficients carry x, so a product
// of primes linear in θ, such as 4*(θ + 5 - b^2)*(x^2*θ + 5*x^2 + 1) from
// d/dx(log(b+y) + atan(x*y)), y^2 = e^x + 5, went on as one "prime", and the branch-aware construction of
// the log argument (Trager Ch.5 §5.3, printed pp.277-278) never saw its linear factors.
//
// factorMonicOverRationalFunctions factors over Q(symbols) with irreducible factors
// (polynomial/factor_monic_hensel.go). When k is a purely transcendental extension of the constants, generated
// by x, the monomials below θ and the parameters, irreducibility over Q(those symbols) is irreducibility over
// k. A coefficient symbol that is an algebraic generator is not free: a factorization found with it read as
// a symbol is still one over k, but an irreducible factor need not stay irreducible, so the old path is kept.

// supportOverNonConstantCoefficients reports that the coefficients of support involve x or a monomial
// below the curve's base variable, and that every such symbol is transcendental.
func supportOverNonConstantCoefficients(support *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	if support == nil || support.Degree() < 2 || field == nil || field.HasAlgebraicConstants() {
		return false
	}
	nonConstant := false
	for _, v := range polynomial.PolyOverFieldCoefficientVariables(support) {
		if v == support.Var {
			return false
		}
		if v == field.BaseVar {
			nonConstant = true
			continue
		}
		if ext := field.GetExtension(v); ext != nil {
			if ext.Type == polynomial.ExtensionAlgebraic {
				return false
			}
			nonConstant = true
		}
	}
	return nonConstant
}

// factorSupportOverCoefficientFunctions returns the monic irreducible factors of support over the field of
// its coefficients, or nil when it was not factored.
func factorSupportOverCoefficientFunctions(support *polynomial.PolyOverField) []*polynomial.PolyOverField {
	monic, _, err := polynomial.PolyMonic(support)
	if err != nil || monic == nil || monic.Degree() < 2 {
		return nil
	}
	return polynomial.FactorMonicOverRationalFunctions(monic)
}
