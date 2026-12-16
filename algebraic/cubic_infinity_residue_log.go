package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// cubicInfinityResidueLogTerm builds the logarithmic part for y^3 = M(x) with deg M = 3, where the
// integrand's residues all sit at the places over x = infinity.
//
// WHY A SEPARATE CONSTRUCTION. Trager Ch.5's finite machinery reduces the residues at the roots of
// the pole denominator; when there is no finite pole it has nothing to work on, and IntegrateLogPart
// declines with the typed "infinity-divisor logarithmic construction ... not yet implemented". That
// is the case here: for y^3 = M with M squarefree of degree 3, the differential dx/y is REGULAR at
// every finite branch place -- above a root of M the place is totally ramified, ord(y) = 1 and
// ord(dx) = e-1 = 2, so ord(dx/y) = 1 -- while at infinity y ~ omega^k * x and dx/y ~ -dt/t, giving
// residues -omega^(-k) whose sum is zero, as the residue theorem requires.
//
// THE CONSTRUCTION. Infinity splits into three places, indexed by the cube roots of unity: at
// Q(mu) the branch is y = s*mu*x + O(1) with s^3 = m3. The functions that see only those places
// are the "lines" L + c*y for L = alpha*x + beta LINEAR, because Norm(L + c*y) = L^3 + c^3*M.
// Requiring the x^3 and x^2 terms of L^3 + M to vanish DETERMINES L,
//
//	alpha^3 + m3 = 0,      3*alpha^2*beta + m2 = 0,
//
// after which L^3 + M = xCoeff*x + constTerm and c^3 = 1 is forced. Taking s = -alpha, the line
// regular at Q(mu) is the one with alpha + c*s*mu = 0, i.e. c = mu^2: the function attached to
// Q(mu) is L + mu^2*y, determined by the PLACE and not by the residue value there.
//
// The remaining two coefficients decide which divisor those lines cut out, and there are exactly
// two usable shapes -- a nonzero constant (order 3) or a multiple of L (order 2); see the case
// analysis on cubicInfinityResidueLogTermCandidate. Solving the residue conditions gives
//
//	sum over mu with mu^3 = 1 of (rho(mu)/order) * log(L + mu^2*y),
//
// with rho(mu) the residue at Q(mu). The order is not a fudge: it is the multiple at which the
// basis divisor becomes principal, the same "some power of the divisor is principal" that Trager
// Ch.6 §6.2 is about, appearing here as l = 2 and l = 3 exactly as it did for the finite
// cube-root cases.
//
// The term is EXACTLY VERIFIED against the integrand before it is returned, so a shape this
// derivation does not cover is declined rather than guessed at.
func cubicInfinityResidueLogTerm(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	RzInf *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*LogTerm, bool) {
	if h == nil || D == nil {
		return nil, false
	}
	if RzInf == nil || RzInf.Var == "" {
		return nil, false
	}
	term, ok := cubicInfinityResidueLogTermCandidate(h, basis, RzInf.Var)
	if !ok || term == nil {
		return nil, false
	}
	verified, _, err := verifyLogPartDerivative(h, []LogTerm{*term}, basis, D, field)
	if err != nil || !verified {
		return nil, false
	}
	return term, true
}

// cubicInfinityResidueLogTermCandidate is the construction WITHOUT the standalone verification.
//
// It exists because the term is only the whole logarithmic part when the residues live at
// infinity ALONE. When the integrand also has finite residues the term is one block of Trager's
// ℚ-basis (Ch.5 §5.2-5.3) and cannot verify on its own; the caller assembling the blocks verifies
// their SUM instead — see residue_span_split.go. Every caller does one or the other, so the
// candidate never reaches an answer unverified.
//
// PARAMETERIZED BY THE PLACE, NOT BY THE RESIDUE. The three places over x = ∞ are indexed by the
// cube roots of unity: at Q(μ) we have y = s·μ·x + O(1) with s³ = m₃, and s = −α is the rational
// cube root the line already fixes. The line that is regular at Q(μ) is the one with
// α + c·s·μ = 0, i.e. c = μ², so the function attached to Q(μ) is L + μ²·y — determined by the
// PLACE. Its coefficient is that place's residue over the order,
//
//	ρ(μ)/order,     ρ(μ) = −Σ_k ℓ_k·s^k·μ^k,
//
// where ℓ_k is the leading coefficient at infinity of the y^k coefficient of the integrand and
// only the k with deg(c_k) + k = −1 contribute (deg(c_k) + k > −1 is a higher-order pole at
// infinity: not a logarithmic differential there, and declined).
//
// Writing the coefficient as the RootSum parameter itself instead — the residues ARE cube roots
// of unity for ∫dx/y on a monic-cubic radicand — collapses the two indexings into one and is
// wrong the moment the integrand is scaled or carries a numerator: ∫2·dx/y has residues 2μ² while
// its lines are unchanged. Keeping ρ(μ) explicit is what makes the family come out rather than
// the single normalization.
func cubicInfinityResidueLogTermCandidate(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	zVar string,
) (*LogTerm, bool) {
	if h == nil || h.Rep == nil || basis == nil || zVar == "" {
		return nil, false
	}
	M, okM := cubicInfinityModelRadicand(basis)
	if !okM {
		return nil, false
	}
	ext := basis.Extension
	m := cubicCoefficients(M)
	if m == nil {
		return nil, false
	}
	m3, m2, m1, m0 := m[3], m[2], m[1], m[0]

	// alpha^3 = -m3, needed exactly in Q.
	alpha, okA := exactRationalCubeRoot(new(big.Rat).Neg(m3))
	if !okA || alpha.Sign() == 0 {
		return nil, false
	}
	// beta = -m2 / (3*alpha^2)
	denom := new(big.Rat).Mul(big.NewRat(3, 1), new(big.Rat).Mul(alpha, alpha))
	if denom.Sign() == 0 {
		return nil, false
	}
	beta := new(big.Rat).Quo(new(big.Rat).Neg(m2), denom)

	// L is now fixed, and L^3 + M has neither an x^3 nor an x^2 term:
	//
	//	L^3 + M = xCoeff*x + constTerm,     xCoeff = 3*alpha*beta^2 + m1,  constTerm = beta^3 + m0
	//
	// Which of the two remaining coefficients survive decides WHICH divisor the lines cut out,
	// and there are exactly two usable shapes.
	//
	// (a) L^3 + M is a nonzero CONSTANT (xCoeff = 0). Norm(L + mu^2*y) = L^3 + M is then a unit:
	//     the lines have NO finite zeros and div(L + mu^2*y) = 2*Q(mu) - Q(mu') - Q(mu''). The
	//     residue of Σ lambda(mu)*dlog at Q(mu0) is 3*lambda(mu0) - Σlambda = 3*lambda(mu0), so
	//     the order is 3. This is the shape of int dx/(1-x^3)^(1/3), where L = x and
	//     (x+y)(x+w*y)(x+w^2*y) = x^3+y^3 = 1.
	//
	// (b) L^3 + M = c*L with c != 0. The root x0 of L is then necessarily a root of M, so it
	//     carries a single TOTALLY RAMIFIED place Q_L, and ord(L) = 3 > 1 = ord(y) there makes
	//     ord(L + mu^2*y) = 1 at the SAME place for every mu. So
	//     div(L + mu^2*y) = Q_L + Q(mu) - Q(mu') - Q(mu''): the residue at Q_L is Σlambda = 0 and
	//     the residue at Q(mu0) is 2*lambda(mu0), giving order 2. (Had the three finite zeros been
	//     distinct places this construction would fail, and it is the ramification that saves it.)
	//
	// Anything else leaves a line whose divisor meets the finite places in a way neither shape
	// describes, and is declined. Both orders are the multiple at which the basis divisor becomes
	// principal — the same "some power of the divisor is principal" as Trager Ch.6 §6.2.
	xCoeff := new(big.Rat).Add(new(big.Rat).Mul(big.NewRat(3, 1),
		new(big.Rat).Mul(alpha, new(big.Rat).Mul(beta, beta))), m1)
	constTerm := new(big.Rat).Add(new(big.Rat).Mul(beta, new(big.Rat).Mul(beta, beta)), m0)

	var order int64
	switch {
	case xCoeff.Sign() == 0 && constTerm.Sign() != 0:
		order = 3 // case (a): unit lines
	case xCoeff.Sign() != 0 &&
		new(big.Rat).Mul(xCoeff, beta).Cmp(new(big.Rat).Mul(constTerm, alpha)) == 0:
		order = 2 // case (b): L^3 + M = (xCoeff/alpha)*L, one ramified finite zero
	default:
		return nil, false
	}

	// s is the cube root of m3 that the line construction already fixed: s = -alpha.
	s := new(big.Rat).Neg(alpha)
	rho, okRho := cubicInfinityBranchResidue(h, ext.BaseVar, zVar, s)
	if !okRho || rho == nil || rho.IsZero() {
		return nil, false
	}
	// The coefficient rho(mu)/order solves the residue conditions only when the residues at the
	// three places over infinity SUM TO ZERO. That is forced, not assumed: every line's divisor
	// has the same total weight at infinity, so any combination of them carries total infinity
	// residue zero, and no assignment of coefficients can produce a nonzero sum.
	//
	// Sum_{mu^3=1} rho(mu) = 3*rho_0, so the condition is exactly that rho has no constant term.
	// Both callers satisfy it for a reason rather than by luck. With no finite residues it is the
	// residue theorem. In the split case (residue_span_split.go) the finite residues sum to
	// -Sum rho, and that value lies in BOTH Q-spans, which the split condition says meet only in
	// 0. Checking it here keeps the construction honest on its own terms instead of relying on
	// the caller.
	if c0 := rho.Const; c0 != nil && !c0.IsZero() {
		return nil, false
	}

	// argument = (alpha*x + beta) + z^2*y, with z the branch root (z^3 = 1).
	zSq := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(zVar).Mul(polynomial.NewPolyVar(zVar)),
		polynomial.NewPolyConst(big.NewRat(1, 1)))
	lRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1))).
		Mul(polynomial.NewRationalConst(alpha)).
		Add(polynomial.NewRationalConst(beta))
	arg := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, zSq, 1).
		Add(polynomial.NewPolyOverFieldConst(lRF))

	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	unity := polynomial.NewPolyOverFieldMonomial(zVar, one, 3).
		Sub(polynomial.NewPolyOverFieldConst(one))

	term := LogTerm{
		CoeffPoly:   unity,
		AlgArgument: arg,
		RootCoeffPoly: rho.Mul(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(1, order)))),
	}
	return &term, true
}

// cubicInfinityBranchResidue returns the residue of the differential h·dx at the place over
// x = ∞ indexed by the branch root z (z³ = 1), as an exact polynomial in z of degree < 3.
//
// With y = s·z·x + O(1) and t = 1/x, a term c_k(x)·y^k·dx contributes
//
//	−ℓ_k·(s·z)^k·t^(−deg(c_k)−k−2)·dt,
//
// so it meets t^(−1) exactly when deg(c_k) + k = −1 and contributes −ℓ_k·s^k·z^k then. Lower
// degrees are regular (the corrections to y only raise the order further), and deg(c_k) + k > −1
// is a pole of order ≥ 2 at infinity — the differential is not logarithmic there and no residue
// construction applies, so that declines.
func cubicInfinityBranchResidue(
	h *AlgebraicFunction,
	xVar, zVar string,
	s *big.Rat,
) (*polynomial.PolyOverField, bool) {
	coeffs := [3]*big.Rat{new(big.Rat), new(big.Rat), new(big.Rat)}
	apply := func(c *polynomial.RationalFunc, k int) bool {
		if c == nil || c.IsZero() {
			return true
		}
		if k < 0 || k > 2 {
			return false
		}
		degree, leading, ok := rationalFunctionInfinityLeading(c, xVar)
		if !ok || degree+k > -1 {
			return false
		}
		if degree+k < -1 {
			return true
		}
		contrib := new(big.Rat).Neg(leading)
		for i := 0; i < k; i++ {
			contrib.Mul(contrib, s)
		}
		coeffs[k].Add(coeffs[k], contrib)
		return true
	}
	if !apply(h.Rep.Const, 0) {
		return nil, false
	}
	for term := h.Rep.Head; term != nil; term = term.Next {
		if !apply(term.Coeff, term.Exp) {
			return nil, false
		}
	}
	rho := polynomial.NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c.Sign() == 0 {
			continue
		}
		rho = rho.Add(polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(c), k))
	}
	return rho, true
}

// cubicCoefficients returns [m0,m1,m2,m3] of a degree-3 PolyOverField whose coefficients are
// rational constants, or nil when any coefficient is not a bare rational.
func cubicCoefficients(p *polynomial.PolyOverField) []*big.Rat {
	out := make([]*big.Rat, 4)
	for i := range out {
		out[i] = new(big.Rat)
	}
	constOf := func(rf *polynomial.RationalFunc) (*big.Rat, bool) {
		if rf == nil || rf.IsZero() {
			return new(big.Rat), true
		}
		if rf.Den == nil || !rf.Den.IsOne() || rf.Num == nil || !rf.Num.IsConstant() || rf.Num.Const == nil {
			return nil, false
		}
		return new(big.Rat).Set(rf.Num.Const), true
	}
	if p.Const != nil {
		c, ok := constOf(p.Const)
		if !ok {
			return nil
		}
		out[0] = c
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > 3 {
			return nil
		}
		c, ok := constOf(t.Coeff)
		if !ok {
			return nil
		}
		out[t.Exp] = c
	}
	return out
}

// cubicInfinityModelRadicand returns M for the model this construction covers: y^3 = M(x) with M
// a degree-3 polynomial over the base. It is the CHEAP structural precondition, split out so a
// caller can decide whether the infinity route is even applicable before paying for the residues
// at infinity (deg+1 norms) or for a splitting field.
func cubicInfinityModelRadicand(basis *IntegralBasis) (*polynomial.PolyOverField, bool) {
	if basis == nil || basis.Extension == nil {
		return nil, false
	}
	ext := basis.Extension
	if ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 3 {
		return nil, false
	}
	radicand, n, okR := isSimpleRadical(ext.MinimalPoly, ext)
	if !okR || n != 3 || radicand == nil || radicand.Den == nil || !radicand.Den.IsOne() {
		return nil, false
	}
	M := polynomial.PolyMVToPolyOverField(radicand.Num, ext.BaseVar)
	if M == nil || M.Degree() != 3 {
		return nil, false
	}
	return M, true
}
