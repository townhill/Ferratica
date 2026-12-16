package polynomial

import (
	"fmt"
)

// NormToQ computes the norm of a polynomial from K = Q(alpha) down to Q, where alpha is the
// algebraic constant named constVar and minPoly is its minimal polynomial over Q.
//
//	NormToQ(R, minPoly, constVar) = Res_alpha(minPoly(alpha), R(z, alpha))
//
// The result is a polynomial in R's own variable with RATIONAL coefficients, whose roots are
// the roots of R together with the roots of every Galois conjugate R^sigma.
//
// Why this exists (Trager, Integration of Algebraic Functions, Ch. 5 p.275): to compute the
// logarithmic terms we must work in a coefficient field containing all the roots of the residue
// polynomial R. When the integrand contains algebraic numbers, R's coefficients lie in a
// nontrivial K and the splitting-field machinery — which is built over Q — cannot see it at
// all. Descending by the norm produces a genuine Q-polynomial that the existing builders
// accept, and whose splitting field contains every root of R.
//
// CAUTION for callers: the roots of the norm are a SUPERSET of the roots of R — they include
// the conjugates' roots, which are residues of the conjugate integrand and have no places on
// our curve. A caller computing the residue span must filter the roots back down to those
// satisfying R under a fixed embedding of K (see ConstEmbedding); using the norm's roots
// directly would span a larger space than Trager's construction allows and silently corrupt the
// residue basis.
//
// Returns an error when R does not actually involve constVar (nothing to descend, the caller
// should use R unchanged) or when the elimination fails to produce rational coefficients.
func NormToQ(R, minPoly *PolyOverField, constVar string) (*PolyOverField, error) {
	if R == nil || R.Degree() < 1 {
		return nil, fmt.Errorf("NormToQ: need a degree >= 1 polynomial")
	}
	if minPoly == nil || minPoly.Degree() < 1 {
		return nil, fmt.Errorf("NormToQ: need a degree >= 1 minimal polynomial")
	}
	if constVar == "" {
		return nil, fmt.Errorf("NormToQ: missing constant variable")
	}
	if R.Var == constVar {
		return nil, fmt.Errorf("NormToQ: R's main variable collides with the constant %q", constVar)
	}

	// Re-index R as a polynomial in constVar whose coefficients lie in Q[R.Var]. Renaming the
	// main variable would COLLIDE the two variables instead of re-indexing.
	mv, err := polyOverFieldToPolyMV(R)
	if err != nil {
		return nil, fmt.Errorf("NormToQ: converting R to multivariate form: %w", err)
	}
	rInC, err := PolyMVToPolyOverFieldByVar(mv, constVar)
	if err != nil {
		return nil, fmt.Errorf("NormToQ: re-indexing R by %q: %w", constVar, err)
	}
	if rInC == nil || rInC.Degree() < 1 {
		return nil, fmt.Errorf("NormToQ: R does not involve the constant %q", constVar)
	}

	res, err := Resultant(minPoly, rInC)
	if err != nil {
		return nil, fmt.Errorf("NormToQ: resultant: %w", err)
	}
	if res == nil || res.IsZero() {
		return nil, fmt.Errorf("NormToQ: resultant vanished (R shares a factor with the minimal polynomial)")
	}

	// The resultant has eliminated constVar, so it has degree 0 in it; the value sits in the
	// constant coefficient as a RationalFunc in R.Var.
	value := res.Const
	if value == nil || value.IsZero() {
		if lc := res.LeadingCoeff(); lc != nil && !lc.IsZero() {
			value = lc
		} else {
			return nil, fmt.Errorf("NormToQ: resultant has no constant term")
		}
	}
	norm := RationalFuncToPolyOverField(value, R.Var)
	if norm == nil || norm.Degree() < 1 {
		return nil, fmt.Errorf("NormToQ: norm did not reduce to a polynomial in %q", R.Var)
	}
	if !PolyOverFieldHasRationalCoeffs(norm) {
		return nil, fmt.Errorf("NormToQ: norm retained non-rational coefficients: %v", norm)
	}
	return norm, nil
}

// PolyOverFieldHasRationalCoeffs reports whether every coefficient of p is a rational constant,
// i.e. whether p is an honest element of Q[p.Var].
func PolyOverFieldHasRationalCoeffs(p *PolyOverField) bool {
	if p == nil {
		return false
	}
	if p.Const != nil && !p.Const.IsConstant() {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsConstant() {
			return false
		}
	}
	return true
}

// SplittingInputWithConstant returns N*(z) = NormToQ(R) * minPoly(z), the polynomial whose
// splitting field L over Q is guaranteed to contain BOTH every root of R and the algebraic
// constant alpha itself.
//
// The minPoly factor is NOT decorative. The splitting field of the norm alone need not contain
// K: for R = z^2 - 2 over K = Q(sqrt(3)) the norm is (z^2-2)^2, whose splitting field is
// Q(sqrt(2)) and does not contain sqrt(3). Trager's construction needs a single field
// containing K as well as the residues (p.275), so alpha must be adjoined explicitly.
//
// minPoly is supplied in constVar and is re-expressed in R's variable for the product.
func SplittingInputWithConstant(R, minPoly *PolyOverField, constVar string) (*PolyOverField, error) {
	norm, err := NormToQ(R, minPoly, constVar)
	if err != nil {
		return nil, err
	}
	minInZ := RenameMainVarPolyOverField(minPoly, R.Var)
	if minInZ == nil || minInZ.Degree() < 1 {
		return nil, fmt.Errorf("SplittingInputWithConstant: could not re-express the minimal polynomial in %q", R.Var)
	}
	return norm.Mul(minInZ), nil
}

// SubstituteConstantInPolyOverField replaces every occurrence of the algebraic constant
// constVar in p's coefficients by the supplied image, which is a polynomial in the residue
// variable.
//
// This is the step that turns data over K = Q(alpha) into data over the SINGLE-generator
// residue field Q[z]/(Norm(P)): the k-ladder reduces only modulo the orbit polynomial and
// treats alpha as a transcendental parameter, so alpha must be eliminated in favour of z before
// that machinery applies.
//
// The caller MUST use one and the same image for every object it substitutes into (numerator,
// derivative of the pole denominator, pole denominator). The images of alpha are
// Galois-conjugate, and mixing them describes neither the integrand nor its conjugate.
func SubstituteConstantInPolyOverField(
	p *PolyOverField,
	constVar string,
	image *PolyOverField,
) (*PolyOverField, error) {
	if p == nil {
		return nil, nil
	}
	if constVar == "" || image == nil {
		return p, nil
	}
	imgRF, err := PolyOverFieldToRationalFuncMultivariate(image)
	if err != nil {
		return nil, fmt.Errorf("SubstituteConstantInPolyOverField: image is not a rational function: %w", err)
	}
	return substituteInPolyOverFieldCoeffs(p, map[string]*RationalFunc{constVar: imgRF})
}
