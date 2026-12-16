package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// splitParametricResidueOrbitsByPoles refines the factorization of Trager's residue polynomial
// R(z) over a parametric constant field K = Q(params) (Ferratica-oc2bi).
//
// THE GAP. factorResiduePolynomial splits R(z) by squarefree decomposition and then factors each
// layer over Q (or over Q(alpha) for one algebraic constant). Over Q(params) that second step
// cannot split anything, so for ∫sqrt(x^2+a)/(x(x-1)) dx the squarefree layer
// R(z) = z^4 − (2a+1)z^2 + a(a+1) = (z^2 − a)(z^2 − (a+1)) came back as ONE "irreducible" orbit;
// K[z]/(R) is then not a field and the branch construction failed inverting a zero divisor
// ("non-invertible leading coefficient in K").
//
// THE SPLIT (Trager Ch.5 §5.2, printed p.276, formula (7), Trager/images/Chapter 5/page_275.png):
// R(Z) = resultant_X(resultant_Y(Z·D'(X) − G(X,Y), F(X,Y)), D(X)). The outer resultant is
// multiplicative in D, so every factor of the pole denominator over K contributes its own factor
// of R. For a linear factor x − rho of the support on y^2 = M(x), with A(rho, y) = alpha + beta·y
// and d = D'(rho), the residues at the two places over rho are (alpha ± beta·sqrt(M(rho)))/d
// (Thm 5.2, printed p.275: the residue is the value of G/D' there), so that factor is
//
//	R_rho(z) = (d·z − alpha)^2 − beta^2·M(rho),
//
// which is reducible over K exactly when beta = 0 or M(rho) is a square in K. Each candidate built
// from these factors is accepted only when it DIVIDES the squarefree layer exactly, so the split
// never depends on the derivation above being complete: a candidate that is not a factor is
// ignored, and whatever is not accounted for stays in the list as the cofactor, exactly as the
// layer did before. A quadratic candidate is irreducible because its discriminant 4·beta²·M(rho)/d²
// is not a square in K (exactSquareRootInK failed on M(rho)); if that test merely failed to decide,
// the downstream field arithmetic declines as it did on the unsplit layer.
//
// SCOPE: quadratic simple radicals y^2 = M(x) over a constant field with NO algebraic constants
// (that case has its own factorizer, FactorOverNumberField), function poles only, and only layers
// with parametric coefficients (Q[z] layers are factored over Q already). A layer that does not
// actually split is returned unchanged, so every input the refinement cannot improve keeps its
// previous representation byte for byte.
func splitParametricResidueOrbitsByPoles(
	factors []*polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, denomPoly *polynomial.PolyOverField,
	basis *IntegralBasis,
	field *polynomial.DifferentialField,
) []*polynomial.PolyOverField {
	if len(factors) == 0 || A == nil || A.Rep == nil || DPrime == nil || denomPoly == nil ||
		denomPoly.Degree() < 2 || basis == nil || basis.Extension == nil ||
		(field != nil && field.HasAlgebraicConstants()) {
		return factors
	}
	needs := false
	zVar := ""
	for _, f := range factors {
		if f != nil && f.Degree() >= 2 && f.Var != "" && !polyOverFieldCoeffsInQOfVar(f, f.Var) {
			needs = true
			zVar = f.Var
			break
		}
	}
	if !needs {
		return factors
	}
	candidates := parametricPoleResidueCandidates(A, DPrime, denomPoly, basis, zVar, field)
	if len(candidates) == 0 {
		return factors
	}
	out := make([]*polynomial.PolyOverField, 0, len(factors)+len(candidates))
	for _, f := range factors {
		if f == nil || f.Degree() < 2 || f.Var != zVar || polyOverFieldCoeffsInQOfVar(f, f.Var) {
			out = append(out, f)
			continue
		}
		rest := f
		var pieces []*polynomial.PolyOverField
		for _, q := range candidates {
			if rest.Degree() < q.Degree() || rest.Degree() < 1 {
				continue
			}
			quo, rem, err := polynomial.PolyDivideModuloField(rest, q, field)
			if err != nil || quo == nil || rem == nil || !rem.IsZero() {
				continue
			}
			pieces = append(pieces, q)
			rest = quo
		}
		if len(pieces) == 0 || (len(pieces) == 1 && rest.Degree() < 1) {
			out = append(out, f) // nothing split: keep the layer exactly as it was
			continue
		}
		out = append(out, pieces...)
		if rest.Degree() >= 1 {
			out = append(out, rest)
		}
	}
	return out
}

// parametricPoleResidueCandidates returns the distinct monic factors over K of R_rho(z) for the
// linear support factors x − rho (see splitParametricResidueOrbitsByPoles). Branch places
// (M(rho) = 0, zero residue by Trager §5.4, printed p.278) and places where the data cannot be
// evaluated contribute nothing.
func parametricPoleResidueCandidates(
	A *AlgebraicFunction,
	DPrime, denomPoly *polynomial.PolyOverField,
	basis *IntegralBasis,
	zVar string,
	field *polynomial.DifferentialField,
) []*polynomial.PolyOverField {
	ext := basis.Extension
	if ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 || ext.BaseVar == "" || zVar == "" ||
		A.Rep.Degree() > 1 {
		return nil
	}
	mMV, ok := extensionRadicand(ext)
	if !ok || mMV == nil {
		return nil
	}
	m := polynomial.PolyMVToPolyOverField(mMV, ext.BaseVar)
	if m == nil || m.Degree() < 1 {
		return nil
	}
	support := denomPoly
	if b, err := tragerSupportPolynomial(denomPoly, DPrime); err == nil && b != nil && !b.IsZero() && b.Degree() > 0 {
		support = b
	}
	supportFactors, err := factorTragerSupportOverCoefficientField(support, field)
	if err != nil || len(supportFactors) == 0 {
		return nil
	}
	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	monicLinear := func(root *polynomial.RationalFunc) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial(zVar, one, 1).
			Add(polynomial.NewPolyOverFieldConst(root.Neg().Simplify()))
	}
	var out []*polynomial.PolyOverField
	add := func(q *polynomial.PolyOverField) {
		if q == nil || q.Degree() < 1 {
			return
		}
		for _, have := range out {
			if have.Degree() == q.Degree() && have.Sub(q).IsZero() {
				return
			}
		}
		out = append(out, q)
	}
	for _, f := range supportFactors {
		if f == nil || f.Degree() != 1 {
			continue
		}
		roots, rerr := extractRootsOfFactor(f)
		if rerr != nil || len(roots) == 0 {
			continue
		}
		rho := roots[0]
		mRho, e1 := evalPolyOverFieldAtRF(m, ext.BaseVar, rho)
		d, e2 := evalPolyOverFieldAtRF(DPrime, ext.BaseVar, rho)
		aRho, e3 := substitutePolyOverFieldRF(A.Rep, ext.BaseVar, rho)
		if e1 != nil || e2 != nil || e3 != nil || mRho == nil || d == nil || aRho == nil ||
			mRho.IsZero() || d.IsZero() {
			continue
		}
		alpha := coeffAtPolyOverField(aRho, 0).Div(d).Simplify()
		beta := coeffAtPolyOverField(aRho, 1).Div(d).Simplify()
		if beta.IsZero() {
			add(monicLinear(alpha))
			continue
		}
		if s, okS := exactSquareRootInK(mRho); okS && s != nil && !s.IsZero() {
			bs := beta.Mul(s).Simplify()
			add(monicLinear(alpha.Add(bs).Simplify()))
			add(monicLinear(alpha.Sub(bs).Simplify()))
			continue
		}
		// z^2 − 2·alpha·z + alpha^2 − beta^2·M(rho), irreducible over K.
		q := polynomial.NewPolyOverFieldMonomial(zVar, one, 2)
		if !alpha.IsZero() {
			q = q.Add(polynomial.NewPolyOverFieldMonomial(zVar, two.Mul(alpha).Neg().Simplify(), 1))
		}
		if c0 := alpha.Mul(alpha).Sub(beta.Mul(beta).Mul(mRho)).Simplify(); !c0.IsZero() {
			q = q.Add(polynomial.NewPolyOverFieldConst(c0))
		}
		add(q)
	}
	return out
}
