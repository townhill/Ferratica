package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// quadraticInfinityResidueLogTerm builds the logarithmic part for the conic y² = q(x), deg q = 2,
// when the reduced differential h·dx has residues only at the two places over x = ∞.
//
// WHY A SEPARATE CONSTRUCTION. Trager Ch.5's finite machinery reduces the residues at the roots
// of the pole denominator; with no finite pole it has nothing to work on and IntegrateLogPart
// declines with the typed "infinity-divisor logarithmic construction ... not yet implemented".
// That is exactly where every polynomial-times-radical integrand P(x)·sqrt(q) with SYMBOLIC
// coefficients ended up once its exact part was removed: Hermite leaves h = K/y with K a constant
// of K = Q(params), and K·dx/y is regular at every finite place (ord(y) = 1 and ord(dx) = 1 at
// the two ramified places) while at infinity y ~ ±sqrt(c₂)·x gives simple poles with residues
// ∓K/sqrt(c₂). The core then declined an elementary genus-0 integral, the string cascade's Euler
// chart answered instead with a 15 KB sum, and its canonicalization hung
// (Ferratica-gulq3).
//
// THE CONSTRUCTION (Trager Ch.5, printed p.273, eq. (2)-(3), Trager/images/Chapter 5/page_272.png:
// the coefficients of the log terms form a Q-basis of the residue span and each argument's divisor
// is the matching residue divisor). Index the two places by the branch root z, z² = c₂, with
// y = z·x + O(1) at Q(z). The function
//
//	u(z) = 2·z·y + 2·c₂·x + c₁
//
// has no finite zero or pole: it is integral, and u(z)·u(−z) = (2·c₂·x + c₁)² − 4·c₂·y² =
// c₁² − 4·c₂·c₀ is a nonzero constant (q squarefree). At Q(z) its leading terms add up to 4·c₂·x
// (a simple pole); at Q(−z) they cancel, and the pole of u(−z) there forces a simple zero. Hence
//
//	div u(z) = Q(−z) − Q(z),
//
// the degree-0 divisor on the two infinite places, principal as it must be on a genus-0 curve.
// With ρ(z) the residue of h·dx at Q(z), the term
//
//	Σ_{z² = c₂} λ(z)·log u(z),   λ(z) = −ρ(z)/2,
//
// has residue λ(−z₀) − λ(z₀) = ρ(z₀) at Q(z₀) and none elsewhere; the residue theorem (no finite
// residues) forces ρ(z) = ρ₁·z, so λ(z) = κ·z with κ = −ρ₁/2 ∈ K. When c₂ = s² is a square in K
// the two places are K-rational and the sum collapses to the single term 2·κ·s·log u(s), since
// u(s)·u(−s) is constant. Otherwise the term is emitted as Trager's RootSum over z² − c₂ with the
// generalized coefficient κ·z (LogTerm.RootCoeffPoly).
//
// The term is EXACTLY VERIFIED by the derivative gate before it is returned (Trager Ch.4 Thm 4.5 /
// Cor 4.6, printed p.270): a shape this derivation does not cover is declined, never guessed at.
func quadraticInfinityResidueLogTerm(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	RzInf *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*LogTerm, bool) {
	if h == nil || D == nil || RzInf == nil || RzInf.Var == "" {
		return nil, false
	}
	term, ok := quadraticInfinityResidueLogTermCandidate(h, basis, D, RzInf.Var, field)
	if !ok || term == nil {
		return nil, false
	}
	verified, _, err := verifyLogPartDerivative(h, []LogTerm{*term}, basis, D, field)
	if err != nil || !verified {
		return nil, false
	}
	return term, true
}

// quadraticInfinityResidueLogTermCandidate is the construction WITHOUT the standalone
// verification; see quadraticInfinityResidueLogTerm for the derivation. It covers y² = q(x) with
// q a polynomial of degree exactly 2 whose coefficients are constants of the derivation (symbolic
// parameters included), and an h whose differential has at most simple poles over x = ∞ with
// residues summing to zero there.
func quadraticInfinityResidueLogTermCandidate(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	zVar string,
	field *polynomial.DifferentialField,
) (*LogTerm, bool) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil || zVar == "" {
		return nil, false
	}
	ext := basis.Extension
	x, y := ext.BaseVar, ext.ExtVar
	if x == "" || y == "" || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, false
	}
	// Plain d/dx over K(x)[y]: the branch expansion y = z·x + O(1) below assumes D(x) = 1.
	if dx := D.VarDeriv[x]; dx == nil || !dx.IsOne() {
		return nil, false
	}
	radicand, n, okR := isSimpleRadical(ext.MinimalPoly, ext)
	if !okR || n != 2 || radicand == nil || radicand.Den == nil || !radicand.Den.IsOne() {
		return nil, false
	}
	q, err := polynomial.PolyMVToPolyOverFieldByVar(radicand.Num, x)
	if err != nil || q == nil || q.Degree() != 2 {
		return nil, false
	}
	c2, c1, c0 := coeffAtPolyOverField(q, 2), coeffAtPolyOverField(q, 1), coeffAtPolyOverField(q, 0)
	for _, c := range []*polynomial.RationalFunc{c2, c1, c0} {
		if c == nil || !rationalFuncIsDerivationConstant(c, ext, D, field) {
			return nil, false
		}
	}
	if zeroInConstantField(c2, field) {
		return nil, false
	}
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	disc := c1.Mul(c1).Sub(four.Mul(c2).Mul(c0)).Simplify()
	if zeroInConstantField(disc, field) {
		return nil, false // y² = c₂·(x − r)²: two lines, not a conic; u(z) would have finite zeros
	}

	// ρ(z) = ρ₀ + ρ₁·z, the residue of h·dx at the place Q(z). With t = 1/x, dx = −dt/t² and
	// y = z·x + O(1), a term c_k(x)·y^k with c_k ~ ℓ_k·x^{d_k} contributes −ℓ_k·z^k·t^{−d_k−k−2}·dt:
	// it meets t^{−1} exactly when d_k + k = −1. Lower degrees are regular there, and d_k + k > −1
	// is a pole of order ≥ 2, which is not a logarithmic differential: declined.
	rho0, rho1 := polynomial.NewRationalZero(), polynomial.NewRationalZero()
	apply := func(c *polynomial.RationalFunc, k int) bool {
		if c == nil || c.IsZero() {
			return true
		}
		if k < 0 || k > 1 {
			return false
		}
		degree, leading, ok := rationalFuncInfinityLeadingInK(c, x, field)
		if !ok || !rationalFuncIsDerivationConstant(leading, ext, D, field) {
			return false
		}
		if degree+k > -1 {
			return false
		}
		if degree+k < -1 {
			return true
		}
		if k == 0 {
			rho0 = rho0.Sub(leading)
		} else {
			rho1 = rho1.Sub(leading)
		}
		return true
	}
	if !apply(h.Rep.Const, 0) {
		return nil, false
	}
	for t := h.Rep.Head; t != nil; t = t.Next {
		if !apply(t.Coeff, t.Exp) {
			return nil, false
		}
	}
	rho0, rho1 = rho0.Simplify(), rho1.Simplify()
	// Σ over the two places of ρ(z) is 2·ρ₀; with no finite residue the residue theorem forces 0.
	if !zeroInConstantField(rho0, field) || zeroInConstantField(rho1, field) {
		return nil, false
	}
	// SCOPE (CLAUDE.md §7, documented deviation): a conic with RATIONAL coefficients and a rational
	// residue is left to the pre-exact numeric routes, which answer such integrands — and the
	// images that the exp-quadratic and nested-radical pullbacks hand to IntegrateString — with
	// the real log/atanh forms their callers re-parse and their tests pin (the numeric Euler
	// chart, inv-sqrt-quadratic-complete-square). Answering them here is mathematically the same
	// integral but changes those printed forms (core-succeeding-can-be-a-regression). The
	// construction itself does not depend on this restriction; lift it together with the
	// display expectations of those routes.
	if c0.IsConstant() && c1.IsConstant() && c2.IsConstant() && rho1.IsConstant() {
		return nil, false
	}
	kappa := rho1.Neg().Div(polynomial.NewRationalConst(big.NewRat(2, 1))).Simplify() // λ(z) = κ·z

	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(x), polynomial.NewPolyConst(big.NewRat(1, 1)))
	linear := two.Mul(c2).Mul(xRF).Add(c1) // 2·c₂·x + c₁

	// c₂ = s² in K: both places are K-rational, one plain term 2·κ·s·log(2·s·y + 2·c₂·x + c₁).
	if s, okS := exactSquareRootInK(c2); okS && s != nil && !s.IsZero() {
		arg := polynomial.NewPolyOverFieldMonomial(y, two.Mul(s), 1).
			Add(polynomial.NewPolyOverFieldConst(linear))
		return &LogTerm{
			Coeff:    two.Mul(kappa).Mul(s).Simplify(),
			Argument: NewAlgebraicFunction(arg, ext),
		}, true
	}

	// RootSum over the branch roots: Σ_{z² − c₂ = 0} (κ·z)·log(2·z·y + 2·c₂·x + c₁).
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	coeffPoly := polynomial.NewPolyOverFieldMonomial(zVar, one, 2).
		Sub(polynomial.NewPolyOverFieldConst(c2))
	arg := polynomial.NewPolyOverFieldMonomial(y, two.Mul(zRF), 1).
		Add(polynomial.NewPolyOverFieldConst(linear))
	return &LogTerm{
		CoeffPoly:         coeffPoly,
		AlgArgument:       arg,
		RootCoeffPoly:     polynomial.NewPolyOverFieldMonomial(zVar, kappa, 1),
		ExplicitQuadratic: true, // u(z)·u(−z) = c₁² − 4c₂c₀ is constant: see the derivation above
	}, true
}

// rationalFuncInfinityLeadingInK returns deg_x(rf) and the leading coefficient of rf at x = ∞
// (lc(num)/lc(den) as an element of the coefficient field), the parametric companion of
// rationalFunctionInfinityLeading, which reads rational numbers only. It declines when a formal leading coefficient is zero
// modulo the relations of the algebraic constants of field: the degree is then lower.
func rationalFuncInfinityLeadingInK(rf *polynomial.RationalFunc, variable string, field *polynomial.DifferentialField) (int, *polynomial.RationalFunc, bool) {
	if rf == nil || rf.IsZero() || rf.Num == nil || rf.Den == nil || variable == "" {
		return 0, nil, false
	}
	num, err := polynomial.PolyMVToPolyOverFieldByVar(rf.Num, variable)
	if err != nil || num == nil || num.IsZero() {
		return 0, nil, false
	}
	den, err := polynomial.PolyMVToPolyOverFieldByVar(rf.Den, variable)
	if err != nil || den == nil || den.IsZero() {
		return 0, nil, false
	}
	numLC, denLC := num.LeadingCoeff(), den.LeadingCoeff()
	if zeroInConstantField(numLC, field) || zeroInConstantField(denLC, field) {
		return 0, nil, false
	}
	return num.Degree() - den.Degree(), numLC.Div(denLC).Simplify(), true
}

// completeQuadraticLogPartAtInfinity completes a finite log part on the conic y^2 = q(x) by the
// logarithmic block of the residues at the two places over x = ∞ (Ferratica-oc2bi).
//
// Trager's divisors run over ALL places (Ch.5 p.278: "each root r_j ... can be associated with
// the set of places P_j where the integrand had residue equal to r_j"), and the places over
// x = ∞ carry residues of their own: for ∫sqrt(x^2+a)/(x(x-1)) dx the finite orbits z^2 = a and
// z^2 = a+1 give tangent-line terms whose conjugate poles at infinity cancel, while h·dx itself
// has the residues ∓1 there. The finite terms then leave a remainder ω = h − Σ dlog(terms) whose
// only residues are at infinity, and on a conic that is the case
// quadraticInfinityResidueLogTermCandidate builds (its derivation: div u(z) = Q(−z) − Q(z),
// Trager p.273 eqs (2)-(3)). With the infinity block added ω has no residue anywhere, and a
// residue-free differential on a genus-0 curve is exact; completeLogPartWithExactRemainder decides
// that constructively (RischDEAlgebraic) and re-verifies h = D(G) + Σ dlog(all terms) exactly.
// Every step that does not hold declines (ok = false); nothing here is a verdict.
//
// The candidate keeps its rational-conic scope (CLAUDE.md §7 note there): a conic with rational
// coefficients and a rational residue at infinity is left to the established genus-0 completion,
// which answers those (the 525l rows) in arctan/log form; completing them here replaced that answer.
func completeQuadraticLogPartAtInfinity(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, *AlgebraicFunction, bool) {
	if h == nil || len(terms) == 0 || basis == nil || basis.Extension == nil || D == nil {
		return nil, nil, false
	}
	omega, ok := logPartRemainderAfterTerms(h, terms, basis, D, field)
	if !ok || omega == nil || algebraicFunctionIsZeroInField(omega, field) {
		return nil, nil, false
	}
	zVar := freshRootSumVarAvoiding(basis.Extension, D, terms)
	inf, ok := quadraticInfinityResidueLogTermCandidate(omega, basis, D, zVar, field)
	if !ok || inf == nil {
		return nil, nil, false
	}
	all := append(append([]LogTerm(nil), terms...), *inf)
	// Display form BEFORE the verification, so the verified terms are the printed ones: every
	// quadratic orbit is put into bare-root form and marked for the explicit two-root display.
	// Σ-notation does not parse, and the routes that integrate an image and re-parse the printed
	// primitive (the square-factor radical reduction, the pullbacks) read this completion's
	// answers on parametric conics, where the genus-0 completion used to print the explicit
	// form: (1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^3) shipped two Σ terms that its complex-AD gate
	// could not read.
	for i := range all {
		all[i] = explicitQuadraticOrbitDisplay(all[i])
	}
	G, ok := completeLogPartWithExactRemainder(h, all, basis, D, field)
	if !ok {
		return nil, nil, false
	}
	return all, G, true
}

// explicitQuadraticOrbitDisplay rewrites a RootSum over a quadratic orbit with coefficient λ·z
// (λ ∈ K) into bare-root form, Σ_{P(w/λ)=0} w·log v(w/λ) (paisBareRootForm, the same sum term by
// term), and marks a bare-root quadratic orbit with no linear term for the explicit two-root
// display (LogTerm.ExplicitRootPair, printed by formatExplicitQuadraticRootPair as
// r·log(A + r·B) − r·log(A − r·B), r² = −p0/p2). The conic infinity block (ExplicitQuadratic) has a
// constant norm, so its pair is the single 2·r·log(A + r·B). Display only: the formatter re-checks
// the shape and keeps the Σ when it does not fit, and the term's meaning is unchanged
// (conic_parametric.go does the same for the genus-0 completion's Argument terms).
func explicitQuadraticOrbitDisplay(lt LogTerm) LogTerm {
	lt = paisBareRootForm(lt)
	P := lt.CoeffPoly
	if P == nil || P.Degree() != 2 || P.Var == "" || lt.RootCoeffPoly != nil ||
		lt.AlgArgument == nil || lt.Argument != nil || lt.IsArctan {
		return lt
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return lt
		}
	}
	lt.ExplicitRootPair = true
	lt.ExplicitRootPairConstantNorm = lt.ExplicitQuadratic
	return lt
}

// freshRootSumVarAvoiding is a RootSum variable distinct from the curve's variables and every
// variable the derivation knows (the parameters among them; a parameter named z must not be
// captured, Ferratica aux-variable collisions). The name is z, z1, z2, ...: the formatter
// and the string verifiers recognise only those as RootSum variables (isZVariable). Other terms may
// use the same name, since each RootSum binds its own variable.
func freshRootSumVarAvoiding(ext *AlgebraicExtension, D *polynomial.DiffOperator, _ []LogTerm) string {
	taken := map[string]bool{}
	if ext != nil {
		taken[ext.BaseVar] = true
		taken[ext.ExtVar] = true
	}
	if D != nil {
		for v := range D.VarDeriv {
			taken[v] = true
		}
		for v := range D.ConstantVars {
			taken[v] = true
		}
	}
	name := "z"
	for i := 1; taken[name]; i++ {
		name = fmt.Sprintf("z%d", i)
	}
	return name
}

// isNumericConstantGenusZeroResult reports an elementary result on y^2 = q(x), deg q <= 2, over a number field K != Q: no
// parameters, no generator besides x, y and the algebraic constants, and residue polynomials of degree at most 2, so that the
// exact check stays cheap. The service's string certificate works over Q(params)(x) and declines every radicand such as
// x^2 + sqrt(2), so without this one the correct answer is reported as unsupported (Ferratica-g9bqr).
func isNumericConstantGenusZeroResult(res *IntegrationResult, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if field == nil || D == nil || !field.HasAlgebraicConstants() || len(D.ConstantVars) > 0 {
		return false
	}
	ext := basis.Extension
	if !holomorphicPlainBaseDerivation(D, ext.BaseVar, ext.ExtVar) {
		return false
	}
	radicand, n, ok := isSimpleRadical(ext.MinimalPoly, ext)
	if !ok || n != 2 || radicand == nil || radicand.Num == nil || radicand.Den == nil {
		return false
	}
	// y^2 = a/b and (b*y)^2 = a*b have the same function field.
	q, err := polynomial.PolyMVToPolyOverFieldByVar(radicand.Num.Mul(radicand.Den), ext.BaseVar)
	if err != nil || q == nil || q.Degree() < 1 || q.Degree() > 2 || zeroInConstantField(q.LeadingCoeff(), field) {
		return false
	}
	known := map[string]bool{ext.BaseVar: true, ext.ExtVar: true}
	for v := range D.VarDeriv {
		known[v] = known[v] || field.GetAlgebraicConstant(v) != nil
		if !known[v] {
			return false
		}
	}
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly != nil && lt.CoeffPoly.Degree() > maxRecordOnlyResidueDegree {
			return false
		}
	}
	return true
}

// certifyParametricConicResult sets VerifiedExactly on an elementary result for an integrand on a
// parametric conic (isParametricConicIntegrand, the class of the parametric genus-0 completion,
// Ferratica-xxwqk) when verifyIntegrationResultExactly accepts THIS result against THIS f:
// exact differentiation in the function field, the same check and the same cost guard
// (parametricRootSumVerifiable) that completion applies to its own answers. Without the flag the
// service skips the string verification of such a parametric RootSum, reports it unsupported and
// lets the Euler last resort replace it (sqrt(x^2+a)/(x(x-1))).
//
// SCOPE (CLAUDE.md §7 guardrail): only results whose log part the quadratic gate completed with
// the infinity block (completedAtInfinity, Ferratica-oc2bi). Certifying every generic
// result on a parametric conic was tried and changed three established outcomes: the radical
// transport carried the merged model's "verified" record onto its transported answer
// (TestTransportRootSumWithDeclaredParameters), and two half-angle chart rows declined once their
// nested images came back as certified RootSums (TestSineSqrtOverMonomialBaseAnswersByRootSum,
// TestHalfAngleRadicalRationalSecondaryRadicalRows). The correct general rule is the service
// trusting any exactly verified core result without those side effects; until then the flag stays
// with the two producers that need it. Results produced in a transformed model are rebuilt by
// their wrappers (the squarefree normalization), which drops both flags, so VerifiedExactly is only
// set on a result verified against the integrand it is returned for. Nothing is certified when the
// check declines.
func certifyParametricConicResult(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, res *IntegrationResult) {
	if res == nil || !res.IsElementary || res.VerifiedExactly || basis == nil || basis.Extension == nil ||
		!logTermsVerifiableAtBoundedCost(res.LogTerms) {
		return
	}
	parametric := len(res.LogTerms) > 0 && res.completedAtInfinity && isParametricConicIntegrand(f, basis, D, field)
	if !parametric && !isNumericConstantGenusZeroResult(res, basis, D, field) {
		return
	}
	if res.verifiedInCore { // the same exact check against f; repeating it doubled the time of sqrt(x^2+1)/(x+sqrt(2))
		res.VerifiedExactly = true
		return
	}
	vfield := field
	if vfield == nil {
		vfield = polynomial.NewDifferentialField(basis.Extension.BaseVar)
		vfield.DerivOp = D
	}
	if verifyIntegrationResultExactly(f, res, basis, D, vfield) {
		res.VerifiedExactly = true
	}
}
