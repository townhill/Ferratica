package algebraic

import (
	"errors"
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Local branch blocks over the linear support primes of a residue orbit, and the RootSum
// coefficient of their product (Ferratica-oc2bi).
//
// THE DEFECT. On y^2 = (a-b)x^2 + b the remainder -y/(x^3-x) has the residue orbit 4z^2 = a at
// the two places (1, -2z) and (-1, -2z). constructAlgArgumentFromLinearDenominator globalized
// the local block y + 2z at each of them as the TANGENT line there (quadraticTangentBranchArgument)
// and merged the two tangents by their LCM, i.e. their product T1·T2. A tangent to a conic has
// contact two, so div(T1·T2) = 2·D_z − 2·(∞1 + ∞2), while the coefficient stayed z: every residue
// came out twice too large and the exact subtraction at the routing gate failed. The product is
// in fact (b/a)·(y + 2z)^2.
//
// Trager Ch.5 §5.3 (printed pp.276-278, Trager/images/Chapter 5/page_275.png - page_277.png) is
// the source for both parts of the repair:
//
//   - The building block for the residue r is [h, B] with h vanishing at the places over the
//     roots of B where the residue is r, and the construction is "lucky" when the degree of N1,
//     the part of Norm(h) that is not prime to B, equals the number of places with residue r
//     (pp.277-278). When N2 = 1 as well, h has no other finite zero and is itself a function whose
//     divisor is D_z minus poles at infinity. quadraticLocalBlocksAreGenerators tests exactly
//     that for every local block y + c, and when all of them pass they are used as they are.
//   - Otherwise the tangent globalization stays, and "the minimum multiple of this divisor that
//     is principal will provide us with the appropriate scaling of the candidate coefficient"
//     (p.276): the coefficient is z/m for an argument whose divisor is m·D_z.
//     quadraticMergedTangentRootCoefficient reads m off the norm of the merged product, the
//     multi-block companion of quadraticTangentRootCoefficient.
//
// Either way the assembled log part is accepted only by the exact derivative gate.

// linearSupportBlock is the local branch block selected over one linear support prime x - rho:
// the monic gcd_y(F(rho, y), A(rho, y) - z·D'(rho)) in K(z)[y], K(z) = K[z]/(P).
type linearSupportBlock struct {
	rho              *polynomial.RationalFunc
	local            *polynomial.PolyOverField
	selectedNoBranch bool
}

// errLinearBlockPoleAtBranchPlace marks that A has a pole at the support root, so the local gcd
// construction of Trager Ch.5 §5.3 (printed p.277) is not defined there. It is a decline of that
// construction, never a verdict about the integrand.
var errLinearBlockPoleAtBranchPlace = errors.New("local block not constructible: A has a pole at the place")

// linearSupportLocalBlock computes the local block over the linear support factor f (Trager
// Ch.5 §5.3, printed p.277: G − r·D' vanishes exactly at the places with residue r). ok is false
// when f contributes no block: no extractable root, a branch place with provably zero residue
// (§5.4, printed p.278), or no selected branch (selectedNoBranch).
func linearSupportLocalBlock(
	f, P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	zRF *polynomial.RationalFunc,
	field *polynomial.DifferentialField,
) (linearSupportBlock, bool, error) {
	rfs, err := extractRootsOfFactor(f)
	if err != nil || len(rfs) == 0 {
		return linearSupportBlock{}, false, nil
	}
	r := rfs[0]
	out := linearSupportBlock{rho: r}

	// Trager Ch. 5, §5.4: on a simple unnested radical y^n = F(x) the integrand has
	// residue zero at every branch place, so a place above a root of F can never carry
	// one of P's (necessarily nonzero) residues. Skipping it here is that theorem, not
	// a fallback: without it the evaluations below hit A's genuine pole at the branch
	// point and abort the whole integration — which is how the (a^3+b^3*x)^(2/3) family
	// failed. Places that are NOT provably zero-residue still go through unchanged, so
	// a real evaluation failure is still reported rather than silently dropped.
	if branchPlaceHasProvablyZeroResidue(A, ext, r, f) {
		return out, false, nil
	}

	// Evaluate the defining polynomial F(x,y) at x=a.
	Fa, err := substitutePolyOverFieldRF(ext.MinimalPoly, ext.BaseVar, r)
	if err != nil {
		return out, false, err
	}
	// Evaluate A(x,y) at x=a.
	Aa, err := substitutePolyOverFieldRF(A.Rep, ext.BaseVar, r)
	if err != nil {
		// review 2026-10-29: a pole of A at a branch place is a decline of the local gcd
		// construction, not an integration failure.
		if errors.Is(err, errSubstitutionZeroDenominator) {
			return out, false, fmt.Errorf("%w (x = %s): %w", errLinearBlockPoleAtBranchPlace, r.String(), err)
		}
		return out, false, err
	}
	// Evaluate D'(x) at the coefficient-field point a.
	dpa, err := evalPolyOverFieldAtRF(DPrime, ext.BaseVar, r)
	if err != nil {
		return out, false, err
	}
	zdpa := zRF.Mul(dpa).Simplify()
	zTerm := polynomial.NewPolyOverFieldConst(zdpa)
	zTerm = &polynomial.PolyOverField{Var: ext.ExtVar, Head: zTerm.Head, Const: zTerm.Const}
	diff := Aa.Sub(zTerm)

	// Compute gcd_y in K[y] where K = Q(z)/(P(z)).
	ga, err := polynomial.PolyGCDInNumberFieldFullWithField(Fa, diff, P, P.Var, ext.ExtVar, field)
	if err != nil {
		return out, false, err
	}
	if ga == nil || ga.IsZero() || ga.Degree() <= 0 {
		out.selectedNoBranch = true
		return out, false, nil
	}
	if monic, err := polynomial.MakeMonicInKWithField(ga, P, P.Var, ext.ExtVar, field); err == nil && monic != nil && !monic.IsZero() {
		ga = monic
	}
	out.local = ga
	return out, true, nil
}

// quadraticLocalBlocksAreGenerators reports whether every local block y + c_rho of the orbit P
// over the linear support roots is a global function whose finite zeros are places of the
// orbit's residue divisor, each simple — Trager's lucky building block with N2 = 1 (Ch.5 §5.3,
// printed pp.277-278).
//
// On y^2 = M(x), Norm(y + c) = c^2 − M(x), of degree deg M in x, and y + c vanishes at the place
// (x0, −c) over each root x0 of the norm and nowhere else at finite distance (the conjugate place
// carries the value 2c ≠ 0). The test asks that EVERY root of the norm be one of the support roots
// rho' whose own local block is the same y + c, i.e. the place (rho', −c) has residue z. The rho'
// are distinct roots of the squarefree support, so deg M of them account for the whole norm,
// which is then squarefree: every zero is simple. A norm root anywhere else (another pole with a
// different residue, a non-linear prime, a non-pole) fails the count and the caller keeps the
// tangent globalization.
func quadraticLocalBlocksAreGenerators(
	P *polynomial.PolyOverField,
	blocks []linearSupportBlock,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) bool {
	if P == nil || P.Degree() < 2 || P.Var == "" || len(blocks) == 0 || ext == nil ||
		ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return false
	}
	mMV, ok := extensionRadicand(ext)
	if !ok || mMV == nil {
		return false
	}
	m := polynomial.PolyMVToPolyOverField(mMV, ext.BaseVar)
	if m == nil || m.Degree() < 1 {
		return false
	}
	k := &kArith{P: P, zVar: P.Var, constField: field}
	constOf := func(b *polynomial.PolyOverField) (*polynomial.RationalFunc, bool) {
		if b == nil || b.Degree() != 1 || b.LeadingCoeff() == nil || !b.LeadingCoeff().IsOne() {
			return nil, false
		}
		c := b.Const
		if c == nil {
			c = polynomial.NewRationalZero()
		}
		if polyMVContainsVar(c.Num, ext.BaseVar) || polyMVContainsVar(c.Den, ext.BaseVar) {
			return nil, false
		}
		return c, true
	}
	consts := make([]*polynomial.RationalFunc, len(blocks))
	mAt := make([]*polynomial.RationalFunc, len(blocks))
	for i, b := range blocks {
		c, okC := constOf(b.local)
		if !okC || k.isZero(c) {
			return false
		}
		consts[i] = c
		v, err := evalPolyOverFieldAtRF(m, ext.BaseVar, b.rho)
		if err != nil || v == nil {
			return false
		}
		mAt[i] = v
	}
	for i := range blocks {
		cSq := k.red(k.mul(consts[i], consts[i]))
		if cSq == nil {
			return false
		}
		roots := 0
		for j := range blocks {
			normAt := k.red(cSq.Sub(mAt[j]))
			if normAt == nil {
				return false
			}
			if !k.isZero(normAt) {
				continue
			}
			same := k.red(consts[j].Sub(consts[i]))
			if same == nil || !k.isZero(same) {
				return false // (rho_j, −c_i) is the conjugate place: its residue is not z
			}
			roots++
		}
		if roots != m.Degree() {
			return false
		}
	}
	return true
}

// quadraticMergedTangentRootCoefficient is the RootSum coefficient z/m of a merged branch
// argument v of y-degree two on y^2 = M(x) whose divisor is m·D_z at every finite place (the
// product of tangent blocks merged by mergeTragerBranchBlock). Reducing v ≡ α + β·y, its norm
// α² − β²·M is a polynomial in x; it must be free of z after reduction modulo P (a product of
// blocks y + z·L_i has norm Π(M + p·L_i²)) and of the exact form c·S^m with S squarefree, i.e.
// one contact order at every zero. Anything else returns nil, which keeps the coefficient z,
// and the exact derivative gate decides; m = 1 also returns nil.
func quadraticMergedTangentRootCoefficient(
	P, argument *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) *polynomial.PolyOverField {
	if P == nil || P.Degree() < 2 || P.Var == "" || argument == nil || argument.Degree() != 2 ||
		ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 ||
		polyOverFieldCoeffsInQOfVar(P, P.Var) {
		return nil
	}
	if lc := P.LeadingCoeff(); lc != nil && !lc.IsZero() && !lc.IsOne() {
		P = P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	}
	mMV, ok := extensionRadicand(ext)
	if !ok || mMV == nil {
		return nil
	}
	mRF := polynomial.NewRationalFunc(mMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
	k := &kArith{P: P, zVar: P.Var, constField: field}
	v2, v1, v0 := coeffAtPolyOverField(argument, 2), coeffAtPolyOverField(argument, 1), coeffAtPolyOverField(argument, 0)
	if v2 == nil || v2.IsZero() {
		return nil
	}
	if v1 == nil {
		v1 = polynomial.NewRationalZero()
	}
	if v0 == nil {
		v0 = polynomial.NewRationalZero()
	}
	alpha := k.red(v0.Add(v2.Mul(mRF)))
	beta := k.red(v1)
	if alpha == nil || beta == nil {
		return nil
	}
	norm := k.red(k.mul(alpha, alpha).Sub(k.mul(k.mul(beta, beta), mRF)))
	if norm == nil || norm.IsZero() || polyMVContainsVar(norm.Num, P.Var) || polyMVContainsVar(norm.Den, P.Var) {
		return nil
	}
	norm = norm.Simplify()
	if norm.Den == nil || polyMVContainsVar(norm.Den, ext.BaseVar) {
		return nil
	}
	normPoly := polynomial.PolyMVToPolyOverField(norm.Num, ext.BaseVar)
	if normPoly == nil || normPoly.Degree() <= 0 {
		return nil
	}
	g, err := polynomial.PolyGCDModuloField(normPoly, formalDerivativePolyOverField(normPoly), field)
	if err != nil || g == nil || g.IsZero() || g.Degree() <= 0 {
		return nil
	}
	sqfree, rem, err := polynomial.PolyDivideModuloField(normPoly, g, field)
	if err != nil || sqfree == nil || rem == nil || !rem.IsZero() || sqfree.Degree() <= 0 ||
		normPoly.Degree()%sqfree.Degree() != 0 {
		return nil
	}
	mult := normPoly.Degree() / sqfree.Degree()
	if mult < 2 {
		return nil
	}
	// One contact order everywhere: normPoly = c·sqfree^mult exactly.
	power := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	power = &polynomial.PolyOverField{Var: normPoly.Var, Head: power.Head, Const: power.Const}
	for i := 0; i < mult; i++ {
		power = power.Mul(sqfree)
	}
	quo, rem2, err := polynomial.PolyDivideModuloField(normPoly, power, field)
	if err != nil || quo == nil || rem2 == nil || !rem2.IsZero() || quo.Degree() != 0 {
		return nil
	}
	return polynomial.NewPolyOverFieldMonomial(P.Var,
		polynomial.NewRationalConst(big.NewRat(1, int64(mult))), 1)
}
