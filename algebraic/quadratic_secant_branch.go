package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Branch-aware log argument over a NON-LINEAR pole prime of a quadratic curve
// (Ferratica-s3bey).
//
// The setting is a curve w^2 = m(x) over K = Q(params), m a polynomial in the base variable x
// (a conic when deg m <= 2), a Hermite remainder with simple poles, and a pole prime f(x) that is
// irreducible over K of degree >= 2. Its residues form a quadratic orbit P(z) = z^2 + p0 whose
// constant term is PARAMETRIC. constructAlgArgumentFromLinearDenominator cannot build the
// Trager branch block there: the residue-field branch code works in Q(z)/(P)[y], and A - z*D'
// reduced modulo f still carries the residue representatives of x, so the gcd it needs is a gcd
// over K(x), which that code does not do.
//
// Trager Ch.5 §5.3 (printed pp.277-278; Trager/images/Chapter 5/page_276.png, page_277.png)
// does not need such a gcd: by Thm 5.2 the residue of G/D at a place over a root of D is G/D'
// there; by Prop 5.3 min(ord B, ord(G - r D')) is 1 at the places with residue r and 0 elsewhere,
// and the building block is [h(x,y,r), B(x)] with h = (G - r D')/A1. Trager modifies h by adding
// multiples of B (here f), and tests the choice by its NORM: "The norm of h is a polynomial in X
// whose degree is the sum of the order of the finite zeros of h ... j is 'lucky' as long as degree
// N1 is the same as the multiplicity of r". p.277 adds that in genus 0 the gcd is well defined.
//
// Specialization (a SECANT through the points over the prime). Write A = A0(x) + A1(x) y with
// A0 ≡ 0 and A1 a unit modulo f. At a place (x_r, y_r) over a root of f the residue is
// A(x_r, y_r)/D'(x_r) = A1 y_r/D'(x_r), so it equals z exactly when
//
//	y_r = z T(x_r),   T ≡ D' A1^{-1} (mod f),   deg T < deg f,
//
// and T does not depend on z. h = (G - z D')/A1 reduced modulo f is therefore
//
//	g_z = y - z T(x),
//
// whose conjugate under y -> -y is -y - z T, so Norm(g_z) = z^2 T^2 - m = c T^2 - m with
// c = z^2 = -p0 in K. The orbit lives over f exactly when f | c T^2 - m (then (x_r, z T(x_r)) is a
// point of the curve, because (z T)^2 = c T^2 = m there). The norm is then lucky exactly when
// c T^2 - m = lambda f with lambda in K^*: its finite zeros are the roots of f, each simple, and
// the other place over x_r (y = -z T) is not a zero because z T(x_r) != 0. So the finite divisor
// of g_z is the sum of the places over f with residue z, each with multiplicity 1, and its poles
// are at infinity only (g_z is integral over K[x]). The log term is
// Σ_{P(z)=0} z log(g_z): res_Q(z dlog g_z) = z at those places, and the same sum run over -z
// produces the residue -z at the conjugate places, as the integrand has.
//
// Everything is exact arithmetic in K[x]/(f); nothing is numerical. The function proves only the
// FINITE divisor of g_z. Whether the places over x = infinity cancel in the orbit sum, and
// whether no other residue is missed, is decided by the exact derivative check every log part
// passes through (Declining is not a proof: any failed condition here returns (nil, false) and
// the caller proceeds as it did before this construction existed).
//
// quadraticTangentRootCoefficient returns nil for the argument built here (its norm is
// -lambda f, squarefree), so the RootSum coefficient stays z, which is the right one for simple
// zeros.
func quadraticSecantBranchArgument(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, f *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, bool) {
	if P == nil || P.Degree() != 2 || P.Var == "" || A == nil || A.Rep == nil || DPrime == nil ||
		f == nil || f.IsZero() || f.Degree() < 1 || ext == nil || ext.MinimalPoly == nil ||
		ext.MinimalPoly.Degree() != 2 || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, false
	}
	// The orbit's roots are all that matters; make it monic first (as the tangent construction
	// does) and read it as z^2 + p0.
	if lc := P.LeadingCoeff(); lc != nil && !lc.IsZero() && !lc.IsOne() {
		P = P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	}
	if P.Degree() != 2 || P.LeadingCoeff() == nil || !P.LeadingCoeff().IsOne() ||
		!quadraticResiduePolynomialHasZeroLinearTerm(P) || !polyOverFieldCoeffsMentionNoFieldVariable(P, ext) {
		return nil, false
	}
	p0 := P.Const
	if p0 == nil || polynomial.IsZeroInField(p0, field) {
		return nil, false // z = 0 is not a residue orbit
	}
	c := p0.Neg() // z^2 = c in K

	mMV, ok := extensionRadicand(ext)
	if !ok || mMV == nil {
		return nil, false
	}
	m := polynomial.PolyMVToPolyOverField(mMV, ext.BaseVar)
	if m == nil || m.IsZero() || (m.Degree() > 0 && m.Var != ext.BaseVar) {
		return nil, false
	}

	// A = A0 + A1 y (y-degree at most 1).
	if A.Rep.Degree() > 1 || (A.Rep.Degree() == 1 && A.Rep.Var != ext.ExtVar) {
		return nil, false
	}
	a0 := A.Rep.Const
	var a1 *polynomial.RationalFunc
	if A.Rep.Degree() == 1 {
		for t := A.Rep.Head; t != nil; t = t.Next {
			if t.Exp == 1 {
				a1 = t.Coeff
			}
		}
	}
	if a1 == nil || a1.IsZero() {
		return nil, false
	}

	// f must be unramified: coprime to m. (A branch place has residue 0 on a simple radical, so
	// no nonzero orbit lives there; excluding it also keeps z T(x_r) != 0 below.)
	gcdFM, err := polynomial.PolyGCDModuloField(f, m, field)
	if err != nil || gcdFM == nil || gcdFM.IsZero() || gcdFM.Degree() != 0 {
		return nil, false
	}
	// f squarefree: lambda*f then has only simple roots, so every zero of g_z is simple.
	gcdFF, err := polynomial.PolyGCDModuloField(f, formalDerivativePolyOverField(f), field)
	if err != nil || gcdFF == nil || gcdFF.IsZero() || gcdFF.Degree() != 0 {
		return nil, false
	}

	// A0 ≡ 0 (mod f), A1 a unit modulo f, T ≡ D' A1^{-1} (mod f).
	if a0 != nil && !a0.IsZero() {
		r0, ok := rationalFuncModPrime(a0, f, ext.BaseVar, field)
		if !ok || !r0.IsZero() {
			return nil, false
		}
	}
	r1, ok := rationalFuncModPrime(a1, f, ext.BaseVar, field)
	if !ok || r1.IsZero() {
		return nil, false
	}
	r1Inv, ok := polyInverseModPrimeInField(r1, f, field)
	if !ok {
		return nil, false
	}
	_, dp, err := polynomial.PolyDivideModuloField(DPrime, f, field)
	if err != nil || dp == nil || dp.IsZero() {
		return nil, false // D' ≡ 0 (mod f): a repeated pole, not a simple one
	}
	T, ok := polyMulModPrimeInField(dp, r1Inv, f, field)
	if !ok || T.IsZero() {
		return nil, false
	}
	// T A1 ≡ D' (mod f): the residue at (x_r, z T(x_r)) is exactly z.
	check, ok := polyMulModPrimeInField(T, r1, f, field)
	if !ok {
		return nil, false
	}
	if diff, derr := reduceModPrimeInField(check.Sub(dp), f, field); derr != nil || !diff.IsZero() {
		return nil, false
	}

	// Orbit and lucky-norm test: c T^2 - m = lambda f with lambda in K^*.
	norm := polynomial.NewPolyOverFieldConst(c).Mul(T).Mul(T).Sub(m)
	q, rem, err := polynomial.PolyDivideModuloField(norm, f, field)
	if err != nil || q == nil || rem == nil || !rem.IsZero() || q.IsZero() || q.Degree() != 0 {
		return nil, false
	}

	// g_z = y - z T(x).
	tRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(T)
	if err != nil || tRF == nil {
		return nil, false
	}
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar(P.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	zT := z.Mul(tRF).Neg().Simplify()
	if field != nil {
		zT, err = polynomial.CanonicalizeRationalFuncInConstantField(zT, field)
		if err != nil || zT == nil {
			return nil, false
		}
	}
	return polynomial.NewPolyOverFieldVar(ext.ExtVar).Add(polynomial.NewPolyOverFieldConst(zT)), true
}

// reduceModPrimeInField returns a mod prime in K[x], K the represented coefficient field.
func reduceModPrimeInField(a, prime *polynomial.PolyOverField, field *polynomial.DifferentialField) (*polynomial.PolyOverField, error) {
	_, rem, err := polynomial.PolyDivideModuloField(a, prime, field)
	return rem, err
}

// polyMulModPrimeInField returns a*b mod prime in K[x].
func polyMulModPrimeInField(a, b, prime *polynomial.PolyOverField, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	rem, err := reduceModPrimeInField(a.Mul(b), prime, field)
	if err != nil || rem == nil {
		return nil, false
	}
	return rem, true
}

// polyInverseModPrimeInField computes a^{-1} mod prime in K[x] by the extended Euclidean
// algorithm, dividing in K (so algebraic constants of field are elements, not variables). It
// reports false when a is not a unit modulo prime. The caller re-checks a*inv ≡ 1.
func polyInverseModPrimeInField(a, prime *polynomial.PolyOverField, field *polynomial.DifferentialField) (*polynomial.PolyOverField, bool) {
	r0 := prime
	r1, err := reduceModPrimeInField(a, prime, field)
	if err != nil || r1 == nil || r1.IsZero() {
		return nil, false
	}
	s0 := polynomial.NewPolyOverFieldZero()
	s1 := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for steps := 0; r1.Degree() > 0; steps++ {
		if steps > prime.Degree()+a.Degree()+4 {
			return nil, false
		}
		quo, rem, derr := polynomial.PolyDivideModuloField(r0, r1, field)
		if derr != nil || quo == nil || rem == nil {
			return nil, false
		}
		s2 := s0.Sub(quo.Mul(s1))
		r0, r1 = r1, rem
		s0, s1 = s1, s2
		if r1.IsZero() {
			return nil, false
		}
	}
	lc := r1.Const
	if lc == nil || polynomial.IsZeroInField(lc, field) {
		return nil, false
	}
	inv := s1.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	out, err := reduceModPrimeInField(inv, prime, field)
	if err != nil || out == nil {
		return nil, false
	}
	// a*out ≡ 1 (mod prime).
	one, ok := polyMulModPrimeInField(a, out, prime, field)
	if !ok {
		return nil, false
	}
	diff, err := reduceModPrimeInField(one.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())), prime, field)
	if err != nil || diff == nil || !diff.IsZero() {
		return nil, false
	}
	return out, true
}

// rationalFuncModPrime reduces num/den in K(x) to its representative modulo prime in K[x],
// reporting false when den is not a unit modulo prime.
func rationalFuncModPrime(
	r *polynomial.RationalFunc,
	prime *polynomial.PolyOverField,
	baseVar string,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, bool) {
	if r == nil || r.IsZero() {
		return polynomial.NewPolyOverFieldZero(), true
	}
	num := polynomial.PolyMVToPolyOverField(r.Num, baseVar)
	den := polynomial.PolyMVToPolyOverField(r.Den, baseVar)
	if num == nil || den == nil || den.IsZero() {
		return nil, false
	}
	numMod, err := reduceModPrimeInField(num, prime, field)
	if err != nil || numMod == nil {
		return nil, false
	}
	if numMod.IsZero() {
		return numMod, true
	}
	denInv, ok := polyInverseModPrimeInField(den, prime, field)
	if !ok {
		return nil, false
	}
	return polyMulModPrimeInField(numMod, denInv, prime, field)
}

// multiplySecantBlocks forms the product of secant arguments g_1 ... g_k over DISTINCT primes
// (their finite divisors are disjoint, so the product has each place with multiplicity one) and
// reduces it modulo the minimal polynomial and the orbit relation P(z) = 0. A single block is
// returned as is. ok is false when the reduction is not representable, in which case the caller
// treats the secant construction as not applicable.
func multiplySecantBlocks(
	blocks []*polynomial.PolyOverField,
	P *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, bool) {
	if len(blocks) == 0 {
		return nil, false
	}
	if len(blocks) == 1 {
		return blocks[0], true
	}
	prod := blocks[0]
	for _, b := range blocks[1:] {
		prod = prod.Mul(b)
	}
	_, rem, err := polynomial.PolyDivide(prod, ext.MinimalPoly)
	if err != nil || rem == nil || rem.IsZero() {
		return nil, false
	}
	// Reduce every coefficient modulo P(z): z^2 = c.
	if P.Degree() != 2 {
		return nil, false
	}
	mon := P
	if lc := P.LeadingCoeff(); lc != nil && !lc.IsZero() && !lc.IsOne() {
		mon = P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	}
	k := &kArith{P: mon, zVar: P.Var, constField: field}
	out := polynomial.NewPolyOverFieldZero()
	if rem.Const != nil && !rem.Const.IsZero() {
		c0 := k.red(rem.Const)
		if c0 == nil {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldConst(c0))
	}
	for t := rem.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		ck := k.red(t.Coeff)
		if ck == nil {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, ck, t.Exp))
	}
	if out.IsZero() || out.Degree() <= 0 {
		return nil, false
	}
	return out, true
}
