package algebraic

import (
	"sort"

	"ferratica/polynomial"
)

// differentialPoleDenominator returns the poles that dx itself contributes on a curve over the base
// variable θ. Since dx = dθ/D(θ), an integrand f with no pole denominator of its own still has the
// zeros of D(θ) as poles: on y² = θ, θ = tan(x), ∫y dx = ∫y/(1+θ²) dθ. The result is the numerator of
// D(θ) as a polynomial in θ, or nil when that gives no polynomial of positive degree.
//
// Only θ can supply it. The residue polynomial is Res_θ(Norm(A − z·D'), D), whose norm is a function
// of θ (Trager Ch.5 §5.2, printed p.275), so a polynomial in another generator cannot stand in for D.
// When D(θ) supplies nothing but another generator t has such a derivative, this declines with
// ErrResidueCoefficientsNotConstant: the residue step has no D it could use. On y3² = 1 + y2 over
// y2² = x + t, t = exp(x), the base y2 is itself algebraic and t = y2² − x. The decline is wider than
// necessary, since it also covers a θ with D(θ) = 1 beside an unrelated exponential.
//
// A derivative whose denominator is in a variable other than θ is not used (derivativeNumeratorInOwnVar),
// so nil does not prove that dx is free of poles: θ = tan(log(x)) has D(θ) = (1+θ²)/x and gives nil.
//
// The log part and the two steps that combine its terms (combineRationalResidueBasisColumn,
// combineResidueLogTerm) all call this, so they build their divisors from the same D.
//
// This used to take the generator whose derivative had the highest degree, in map order. Ties were
// broken at random, so sqrt(1+sqrt(x+exp(x))) was undecided on some runs and on the others ended in
// the resultant's "incompatible field variables" error (Ferratica-bl7hl).
func differentialPoleDenominator(ext *AlgebraicExtension, D *polynomial.DiffOperator) (*polynomial.PolyOverField, error) {
	if ext == nil || D == nil {
		return nil, nil
	}
	if den := derivativeNumeratorInOwnVar(ext.BaseVar, ext.BaseVar, D); den != nil {
		return den, nil
	}
	others := make([]string, 0, len(D.VarDeriv))
	for v := range D.VarDeriv {
		if v != ext.BaseVar && v != ext.ExtVar {
			others = append(others, v)
		}
	}
	sort.Strings(others)
	for _, v := range others {
		if den := derivativeNumeratorInOwnVar(v, ext.BaseVar, D); den != nil {
			return nil, &ResidueCoefficientsNotConstantError{
				Var: v, BaseVar: ext.BaseVar, PoleDenominator: compactAlgebraicTraceFormula(den.String()),
			}
		}
	}
	return nil, nil
}

// derivativeNumeratorInOwnVar returns the numerator of D(v) as a polynomial in v when its degree in v is
// positive, else nil. A D(v) whose denominator is not in the base variable is left out, as before.
func derivativeNumeratorInOwnVar(v, baseVar string, D *polynomial.DiffOperator) *polynomial.PolyOverField {
	deriv := D.VarDeriv[v]
	if deriv == nil || deriv.Num == nil {
		return nil
	}
	if deriv.Den != nil && deriv.Den.Degree() > 0 && deriv.Den.Var != "" && deriv.Den.Var != baseVar {
		return nil
	}
	num, err := polyMVToPolyOverField(deriv.Num, v)
	if err != nil || num == nil || num.Degree() <= 0 {
		return nil
	}
	return num
}
