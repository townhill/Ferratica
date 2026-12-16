package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// ConstEmbedding is a FIXED embedding phi: K -> L of the algebraic constant field
// K = Q(alpha) into the splitting field L, sending the generator alpha to a chosen root of its
// minimal polynomial in L.
//
// WHY THIS IS A VALUE AND NOT A FUNCTION. K has [K:Q] distinct embeddings into L (for
// alpha = sqrt(3): alpha -> +s and alpha -> -s). They are Galois-conjugate, so each yields a
// valid antiderivative OF ITS OWN CONJUGATE INTEGRAND — either choice is individually fine. The
// failure mode is MIXING them: embedding the residues under phi_s while the pole/place data is
// embedded under phi_{-s} produces a primitive of neither integrand, and the corruption is
// silent because every shape and degree still matches.
//
// The structural defence is that this value is constructed ONCE and threaded to every consumer;
// nothing downstream may re-derive the image of alpha. The exact defence is that the assembled
// logarithmic part must still satisfy sum_i a_i * v_i'/v_i = h exactly in the ORIGINAL field
// with alpha symbolic (verifyLogPartDerivative) — a conjugate-mixed result fails that identity.
// Callers that cannot determine the correct branch a priori should try both embeddings and keep
// only the one that verifies.
type ConstEmbedding struct {
	SF       *polynomial.SplitField
	ConstVar string                    // the constant's variable name, e.g. "c1"
	Image    []*big.Rat                // phi(alpha) as a coordinate vector in L
	MinPoly  *polynomial.PolyOverField // minimal polynomial of alpha over Q, in ConstVar
	Branch   int                       // index of the chosen root, for diagnostics and conjugate retry
}

// ConstEmbeddings returns every embedding of K = Q(alpha) into sf, one per root of minPoly in
// sf. It returns ok=false when minPoly has no root in sf, which means sf does not contain K and
// the caller built the splitting field from the wrong polynomial (see
// polynomial.SplittingInputWithConstant: the minimal polynomial must be a factor of the
// splitting input precisely so that this cannot happen).
func ConstEmbeddings(
	sf *polynomial.SplitField,
	minPoly *polynomial.PolyOverField,
	constVar string,
) ([]*ConstEmbedding, bool, error) {
	if sf == nil || minPoly == nil || minPoly.Degree() < 1 || constVar == "" {
		return nil, false, fmt.Errorf("ConstEmbeddings: missing inputs")
	}
	roots, ok, err := sf.RootsOfPolynomialInField(minPoly, minPoly.Var)
	if err != nil {
		return nil, false, fmt.Errorf("ConstEmbeddings: locating alpha in L: %w", err)
	}
	if !ok || len(roots) == 0 {
		return nil, false, nil
	}
	out := make([]*ConstEmbedding, 0, len(roots))
	for i, r := range roots {
		emb := &ConstEmbedding{
			SF:       sf,
			ConstVar: constVar,
			Image:    r,
			MinPoly:  minPoly,
			Branch:   i,
		}
		// Self-check: the image must actually satisfy the minimal polynomial in L.
		val, vok := sf.EvalRationalPolyAtRoot(minPoly, r)
		if !vok || !sf.IsZeroVec(val) {
			return nil, false, fmt.Errorf("ConstEmbeddings: candidate image of %s does not satisfy its minimal polynomial", constVar)
		}
		out = append(out, emb)
	}
	return out, true, nil
}

// EmbedRationalFunc maps an element of K, presented as a RationalFunc in ConstVar with rational
// coefficients, to its image in L. Returns ok=false if the input involves any variable other
// than ConstVar (it is then not an element of K) or if its denominator embeds to zero.
func (e *ConstEmbedding) EmbedRationalFunc(rf *polynomial.RationalFunc) ([]*big.Rat, bool) {
	if e == nil || e.SF == nil {
		return nil, false
	}
	if rf == nil || rf.IsZero() {
		return e.SF.Scalar(new(big.Rat)), true
	}
	num, ok := e.embedPolyMV(rf.Num)
	if !ok {
		return nil, false
	}
	den, ok := e.embedPolyMV(rf.Den)
	if !ok {
		return nil, false
	}
	if e.SF.IsZeroVec(den) {
		return nil, false
	}
	inv, ok := e.SF.Inv(den)
	if !ok {
		return nil, false
	}
	return e.SF.Mul(num, inv)
}

// embedPolyMV maps a multivariate polynomial that involves at most ConstVar into L.
func (e *ConstEmbedding) embedPolyMV(p *polynomial.PolyMV) ([]*big.Rat, bool) {
	if p == nil {
		return e.SF.Scalar(new(big.Rat)), true
	}
	uni, err := polynomial.PolyMVToPolyOverFieldByVar(p, e.ConstVar)
	if err != nil || uni == nil {
		// No occurrence of ConstVar: it must then be a rational constant.
		if c, ok := polyMVRationalConstant(p); ok {
			return e.SF.Scalar(c), true
		}
		return nil, false
	}
	// Horner in phi(alpha) over the rational coefficients of uni.
	if !polynomial.PolyOverFieldHasRationalCoeffs(uni) {
		return nil, false // involves a variable other than ConstVar
	}
	val, ok := e.SF.EvalRationalPolyAtRoot(uni, e.Image)
	if !ok {
		return nil, false
	}
	return val, true
}

// EmbedPoly maps a polynomial whose coefficients lie in K into a coefficient vector over L,
// indexed by degree (result[d] is the image of the coefficient of mainVar^d). This is the input
// form expected by SplitField.EvalEmbeddedPolyAtRoot.
func (e *ConstEmbedding) EmbedPoly(p *polynomial.PolyOverField) ([][]*big.Rat, bool) {
	if e == nil || e.SF == nil || p == nil {
		return nil, false
	}
	deg := p.Degree()
	out := make([][]*big.Rat, deg+1)
	for i := range out {
		out[i] = e.SF.Scalar(new(big.Rat))
	}
	if p.Const != nil && !p.Const.IsZero() {
		v, ok := e.EmbedRationalFunc(p.Const)
		if !ok {
			return nil, false
		}
		out[0] = v
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		v, ok := e.EmbedRationalFunc(t.Coeff)
		if !ok {
			return nil, false
		}
		out[t.Exp] = v
	}
	return out, true
}

// IsRootOfEmbedded reports whether the field element r satisfies p under this embedding, i.e.
// whether phi(p)(r) == 0 exactly in L. This is the test that separates the residues of OUR
// integrand from those of its Galois conjugate (Trager Ch. 5 p.275): the descended norm's roots
// include both, and only those satisfying the original R under the FIXED embedding are ours.
func (e *ConstEmbedding) IsRootOfEmbedded(p *polynomial.PolyOverField, r []*big.Rat) (bool, error) {
	coeffs, ok := e.EmbedPoly(p)
	if !ok {
		return false, fmt.Errorf("IsRootOfEmbedded: %v is not a polynomial over K(%s)", p, e.ConstVar)
	}
	val, ok := e.SF.EvalEmbeddedPolyAtRoot(coeffs, r)
	if !ok {
		return false, fmt.Errorf("IsRootOfEmbedded: evaluation failed")
	}
	return e.SF.IsZeroVec(val), nil
}

// polyMVRationalConstant extracts p as a rational constant, following the exp-0 chain when the
// constant is nested under a main variable rather than stored directly.
func polyMVRationalConstant(p *polynomial.PolyMV) (*big.Rat, bool) {
	for cur := p; cur != nil; {
		if cur.Var == "" {
			if cur.Const == nil {
				return new(big.Rat), true
			}
			return new(big.Rat).Set(cur.Const), true
		}
		var zero *polynomial.PolyMV
		for t := cur.Head; t != nil; t = t.Next {
			if t.Exp != 0 {
				return nil, false // genuinely involves cur.Var
			}
			zero = t.Coeff
		}
		if zero == nil {
			if cur.Const == nil {
				return new(big.Rat), true
			}
			return new(big.Rat).Set(cur.Const), true
		}
		cur = zero
	}
	return new(big.Rat), true
}

// ResidueFieldDescent expresses an algebraic constant INSIDE the residue field of a descended
// orbit, so that a residue field which nominally needs two generators (the constant alpha and
// the residue rho) can be presented with a SINGLE generator.
//
// Why this matters: the k-ladder's arithmetic — kArith.red, InvertInK, MultiplyInK,
// PolyGCDInNumberFieldFull, MakeMonicInK — all reduce modulo the orbit polynomial P in the
// residue variable only, and treat any other variable as a transcendental parameter. Handed an
// orbit over K = Q(alpha) they therefore never apply alpha's own relation, and
// kResidueLogTermForFactor rejects such an orbit outright (polyOverFieldCoeffsInQOfVar). Rather
// than make every one of those routines two-generator aware, descend: Q[z]/(Norm_{K/Q}(P))
// contains BOTH rho and alpha, because rho generates the orbit's residue field over K.
//
// Returns the descended (rational) orbit together with alpha's image as a polynomial in the
// residue variable. Branch selects which root of the minimal polynomial is used; the choices are
// Galois-conjugate, so exactly the consistency discipline described on ConstEmbedding applies —
// pick one, use it for EVERY substitution, and let the exact derivative identity reject a
// mismatched pair.
type ResidueFieldDescent struct {
	Orbit      *polynomial.PolyOverField // the original orbit over K
	Descended  *polynomial.PolyOverField // Norm_{K/Q}(orbit), rational, in the residue variable
	ConstVar   string                    // the constant's variable, e.g. "c1"
	ConstImage *polynomial.PolyOverField // alpha as a polynomial in the residue variable
	Branch     int                       // which root of the minimal polynomial was chosen
	Branches   int                       // how many were available
}

// DescendResidueFieldToQ builds the single-generator presentation described above. It returns
// ok=false when the orbit is already rational (nothing to descend) or when the constant does not
// lie in the descended residue field.
func DescendResidueFieldToQ(
	orbit, minPoly *polynomial.PolyOverField,
	constVar string,
	branch int,
) (*ResidueFieldDescent, bool, error) {
	if orbit == nil || orbit.Degree() < 1 || minPoly == nil || minPoly.Degree() < 1 || constVar == "" {
		return nil, false, fmt.Errorf("DescendResidueFieldToQ: missing inputs")
	}
	norm, err := polynomial.NormToQ(orbit, minPoly, constVar)
	if err != nil {
		return nil, false, nil // already rational, or not descendable
	}
	// alpha lies in Q[z]/(norm) exactly when its minimal polynomial acquires a linear factor
	// there. Each linear factor c - e(z) gives one embedding.
	facs, ferr := polynomial.FactorOverNumberField(minPoly, norm, norm.Var, constVar)
	if ferr != nil {
		return nil, false, fmt.Errorf("DescendResidueFieldToQ: locating %s in the residue field: %w", constVar, ferr)
	}
	var images []*polynomial.PolyOverField
	for _, q := range facs {
		if q == nil || q.Degree() != 1 || q.Const == nil {
			continue
		}
		img := polynomial.RationalFuncToPolyOverField(q.Const.Neg(), norm.Var)
		if img == nil {
			continue
		}
		images = append(images, img)
	}
	if len(images) == 0 {
		return nil, false, nil // the constant is not in this residue field
	}
	if branch < 0 || branch >= len(images) {
		return nil, false, fmt.Errorf("DescendResidueFieldToQ: branch %d out of range (%d available)", branch, len(images))
	}
	return &ResidueFieldDescent{
		Orbit:      orbit,
		Descended:  norm,
		ConstVar:   constVar,
		ConstImage: images[branch],
		Branch:     branch,
		Branches:   len(images),
	}, true, nil
}

// VerifyConstImage checks that the recorded image really satisfies the constant's minimal
// polynomial modulo the descended orbit — i.e. that the presentation is sound. This is an exact
// check, not a plausibility one: a wrong image would make every later substitution describe a
// different field.
func (d *ResidueFieldDescent) VerifyConstImage(minPoly *polynomial.PolyOverField) bool {
	if d == nil || d.ConstImage == nil || minPoly == nil {
		return false
	}
	acc := polynomial.NewPolyOverFieldZero()
	deg := minPoly.Degree()
	coeffs := make([]*polynomial.RationalFunc, deg+1)
	for i := range coeffs {
		coeffs[i] = polynomial.NewRationalZero()
	}
	if minPoly.Const != nil {
		coeffs[0] = minPoly.Const
	}
	for t := minPoly.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp <= deg && t.Coeff != nil {
			coeffs[t.Exp] = t.Coeff
		}
	}
	for i := deg; i >= 0; i-- {
		if i < deg {
			acc = acc.Mul(d.ConstImage)
		}
		if !coeffs[i].IsZero() {
			acc = acc.Add(polynomial.NewPolyOverFieldConst(coeffs[i]))
		}
	}
	_, rem, err := polynomial.PolyDivide(acc, d.Descended)
	return err == nil && rem != nil && rem.IsZero()
}
