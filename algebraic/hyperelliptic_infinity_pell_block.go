package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// The infinity block of a hyperelliptic log part with residues at finite AND infinite places
// (Ferratica-umy91).
//
// THE CASE. On y² = M(x), M ∈ K[x] squarefree of even degree 2m ≥ 4 (genus m − 1 ≥ 1, K = Q or
// Q(params)), an integrand odd in y whose remainder h·dx has simple poles both at finite places and
// at the two places Q(±z) over x = ∞, z² = lc(M). sqrt(a+b·x²+c·x⁴)/x is the model: after the
// infinite-place reduction (Schultz (4.7)-(4.9), infinite_place_reduction.go) h = (2a+b·x²)·y/(2x·q)
// has residues ±sqrt(a) at the places over x = 0 and ±b/(2·sqrt(c)) at Q(±z).
//
// Trager's divisors run over ALL places (Ch.5, printed p.278: "each root r_j ... can be associated
// with the set of places P_j where the integrand had residue equal to r_j"), and the log part is
// Σ c_j·log(u_j) with div(u_j) a multiple of D_j (printed pp.273-274). The finite routes build their
// terms with no zero or pole at infinity (quadraticAntiInvariantGenerator: div(u) = l·(D_z − ι(D_z))
// EXACTLY), so those terms reproduce the finite residues and nothing else, and their exact
// remainder ω = h − Σ dlog(terms) has residues only at Q(±z). The conic route
// (completeQuadraticLogPartAtInfinity) closes that remainder with the line 2zy + 2c₂x + c₁; on a
// curve of genus ≥ 1 the divisor Q(−z) − Q(z) is no longer principal and the block needs its order.
//
// THE BLOCK. The class [Q(−z) − Q(z)] is decided by polynomial.HyperellipticInfinityPellUnit
// (Trager Ch.6 §6.1-6.3: two good reductions pin the order N, Thm 6.4 / Cor 6.5, printed p.283; the
// unit is then a convergent of sqrt(M/lc M) over K((1/x))). With A² − (M/lc M)·B² = C ∈ K*, the
// function
//
//	f(z) = A + (B·z/lc M)·y = A + (B/z)·y
//
// has f(z)·f(−z) = A² − B²·M/lc M = C, so it is a unit at every finite place, and its divisor is
// N·(Q(−z) − Q(z)) up to the labelling of the two places. ω is odd in y (h is, and every finite term
// is anti-invariant under ι: y ↦ −y), so its residues at Q(z) and Q(−z) are ρ(z) = −ℓ·z and ρ(−z) =
// ℓ·z, read off the coefficient C_ω(x) of y in ω: with t = 1/x and y = z·x^m·(1 + O(t)),
// C_ω·y·dx = −ℓ·z·dt/t + O(1)·dt when deg C_ω = −m − 1 and ℓ = lc_∞(C_ω). The term
//
//	Σ_{z² = lc M} κ·z·log f(z)
//
// has residue κ·z·ord_{Q(z)} f(z) − κ·z·ord_{Q(z)} f(−z) = 2κ·z·ord_{Q(z)} f(z) at Q(z) (the two
// orders are opposite since f(z)·f(−z) is constant), and none elsewhere. Rather than fixing the
// sign of ord_{Q(z)} f(z) from the orientation of the convergent, κ is read off the exact derivative
// of the term with κ = 1: its y-coefficient has the same shape, with leading coefficient ℓ₁ at
// degree −m − 1, so κ = ℓ/ℓ₁ matches the residues. When lc M = s² is a square in K the two places are
// K-rational and the sum is the single term 2·κ·s·log f(s) (f(s)·f(−s) is constant).
//
// ACCEPTANCE. ω − d(block) has no residue anywhere. If h is elementary it is then exact (Trager Ch.5
// p.273: a residue-free logarithmic part vanishes), and completeLogPartWithExactRemainder finds G
// constructively and re-verifies h = D(G) + Σ dlog(all terms) EXACTLY in the function field. Every
// step that does not hold declines (ok = false); nothing here is a verdict. In particular a
// non-torsion class, which the Pell decision may prove, is NOT turned into a non-elementary result:
// it says only that this block does not exist.
func completeHyperellipticLogPartAtInfinity(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, *AlgebraicFunction, bool) {
	if h == nil || len(terms) == 0 || basis == nil || basis.Extension == nil || D == nil {
		return nil, nil, false
	}
	// SCOPE: an anti-invariant remainder h = C(x)*y. A mixed h0(x) + C(x)*y belongs to the y-degree
	// split (y_degree_component_split.go, Trager App. A.1), which integrates each component on its
	// own and whose printed sums are pinned (TestReportedTargetMixedYDegree*); completing the whole
	// here would pre-empt it with the same function in another form. The split's y^1 component
	// reaches this block through its own call when it needs it.
	if !algebraicFunctionOddInY(h) {
		return nil, nil, false
	}
	if _, _, ok := hyperellipticPellBlockModel(basis, D, field); !ok {
		return nil, nil, false // cheap structural gate before the remainder is formed
	}
	omega, ok := logPartRemainderAfterTerms(h, terms, basis, D, field)
	if !ok || omega == nil || algebraicFunctionIsZeroInField(omega, field) {
		return nil, nil, false
	}
	zVar := freshRootSumVarAvoiding(basis.Extension, D, terms)
	inf, why, ok := hyperellipticPellInfinityLogTerm(omega, basis, D, field, zVar)
	if !ok || inf == nil {
		mrlDebugf("hyperelliptic infinity block declined: %s", why)
		return nil, nil, false
	}
	all := append(append([]LogTerm(nil), terms...), *inf)
	// The same display normalisation as the conic completion, BEFORE the verification, so the
	// verified terms are the printed ones (explicitQuadraticOrbitDisplay is display only).
	for i := range all {
		all[i] = explicitQuadraticOrbitDisplay(all[i])
	}
	G, ok := completeLogPartWithExactRemainder(h, all, basis, D, field)
	if !ok {
		mrlDebugf("hyperelliptic infinity block: the completed log part did not close exactly")
		return nil, nil, false
	}
	return all, G, true
}

// hyperellipticPellBlockModel checks the structural scope of the block and returns the radicand M
// and m = deg M / 2: the model y² = M with M ∈ K[x] of even degree ≥ 4 and constant coefficients,
// the plain derivation d/dx, no algebraic constants (the Pell decision works over Q(params)) and no
// tower generator other than y.
func hyperellipticPellBlockModel(
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, int, bool) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || D == nil {
		return nil, 0, false
	}
	ext := basis.Extension
	x, y := ext.BaseVar, ext.ExtVar
	if x == "" || y == "" || ext.MinimalPoly.Degree() != 2 {
		return nil, 0, false
	}
	if !holomorphicPlainBaseDerivation(D, x, y) {
		return nil, 0, false
	}
	if field != nil {
		if field.HasAlgebraicConstants() {
			return nil, 0, false
		}
		for _, e := range field.Extensions {
			if e == nil || e.Type != polynomial.ExtensionAlgebraic || e.Var != y {
				return nil, 0, false
			}
		}
	}
	radicand, n, ok := isSimpleRadical(ext.MinimalPoly, ext)
	if !ok || n != 2 || radicand == nil || radicand.Den == nil || !radicand.Den.IsOne() {
		return nil, 0, false
	}
	M, err := polynomial.PolyMVToPolyOverFieldByVar(radicand.Num, x)
	if err != nil || M == nil || M.Degree() < 4 || M.Degree()%2 != 0 {
		return nil, 0, false
	}
	for d := 0; d <= M.Degree(); d++ {
		if c := coeffAtPolyOverField(M, d); c != nil && !c.IsZero() && !rationalFuncIsDerivationConstant(c, ext, D, nil) {
			return nil, 0, false
		}
	}
	return M, M.Degree() / 2, true
}

// hyperellipticPellInfinityLogTerm builds the block of the file comment for the remainder omega.
func hyperellipticPellInfinityLogTerm(
	omega *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	zVar string,
) (*LogTerm, string, bool) {
	M, m, ok := hyperellipticPellBlockModel(basis, D, field)
	if !ok {
		return nil, "model out of scope", false
	}
	if zVar == "" {
		return nil, "no RootSum variable", false
	}
	ext := basis.Extension
	x, y := ext.BaseVar, ext.ExtVar
	ell, ok := hyperellipticInfinityResidueLeading(omega, x, m, ext, D)
	if !ok {
		return nil, "the remainder is not odd in y with a simple pole of nonzero residue at the places over x = ∞", false
	}
	A, B, _, order, why, ok := polynomial.HyperellipticInfinityPellUnit(M)
	if !ok {
		return nil, "no Pell unit for [∞₊ − ∞₋]: " + why, false
	}
	Arf, errA := polynomial.PolyOverFieldToRationalFuncMultivariate(A)
	Brf, errB := polynomial.PolyOverFieldToRationalFuncMultivariate(B)
	if errA != nil || errB != nil || Arf == nil || Brf == nil || Brf.IsZero() {
		return nil, "the Pell unit could not be converted", false
	}
	lc := M.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, "the radicand has no leading coefficient", false
	}

	// The unit-coefficient term: log f(s) when lc M = s² in K, else Σ_{z² = lc M} z·log f(z).
	var unit LogTerm
	if s, okS := exactSquareRootInK(lc); okS && s != nil && !s.IsZero() {
		arg := polynomial.NewPolyOverFieldMonomial(y, Brf.Div(s).Simplify(), 1).
			Add(polynomial.NewPolyOverFieldConst(Arf))
		unit = LogTerm{Coeff: polynomial.NewRationalOne(), Argument: NewAlgebraicFunction(arg, ext)}
	} else {
		zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
		coeffPoly := polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalOne(), 2).
			Sub(polynomial.NewPolyOverFieldConst(lc))
		arg := polynomial.NewPolyOverFieldMonomial(y, Brf.Mul(zRF).Div(lc).Simplify(), 1).
			Add(polynomial.NewPolyOverFieldConst(Arf))
		unit = LogTerm{
			CoeffPoly:     coeffPoly,
			AlgArgument:   arg,
			RootCoeffPoly: polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalOne(), 1),
			// f(z)·f(−z) = A² − (M/lc M)·B² is the Pell constant: the formatter may print the
			// two-root form (see LogTerm.ExplicitQuadratic).
			ExplicitQuadratic: true,
		}
	}
	dUnit, okD, derr := logTermDerivative(unit, basis, D, field)
	if derr != nil || !okD || dUnit == nil {
		return nil, fmt.Sprintf("the unit term could not be differentiated (err=%v)", derr), false
	}
	ell1, ok := hyperellipticInfinityResidueLeading(dUnit, x, m, ext, D)
	if !ok || ell1 == nil || ell1.IsZero() {
		return nil, "the Pell unit's logarithmic derivative has no residue at infinity (inconsistent certificate)", false
	}
	kappa := ell.Div(ell1).Simplify()
	if kappa == nil || kappa.IsZero() || !rationalFuncIsDerivationConstant(kappa, ext, D, nil) {
		return nil, "the matching coefficient is not a nonzero constant", false
	}
	mrlDebugf("hyperelliptic infinity block: Pell unit of order %d, coefficient %s", order, kappa.String())
	if unit.CoeffPoly == nil {
		unit.Coeff = kappa
		return &unit, "", true
	}
	unit.RootCoeffPoly = polynomial.NewPolyOverFieldMonomial(zVar, kappa, 1)
	return &unit, "", true
}

// hyperellipticInfinityResidueLeading returns ℓ with residue −ℓ·z at the place Q(z) over x = ∞
// (y = z·x^m·(1 + O(1/x)), z² = lc M) for a differential ω·dx with ω = C(x)·y: the leading
// coefficient of C at infinity when deg C = −m − 1. ok = false when ω is not odd in y, when its
// pole at infinity is not simple (deg C > −m − 1), when it has no residue there (deg C < −m − 1),
// or when the leading coefficient is not a constant.
func hyperellipticInfinityResidueLeading(
	omega *AlgebraicFunction,
	x string,
	m int,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
) (*polynomial.RationalFunc, bool) {
	if !algebraicFunctionOddInY(omega) {
		return nil, false
	}
	C := polynomial.NewRationalZero()
	for t := omega.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp != 1 {
			return nil, false
		}
		C = C.Add(t.Coeff)
	}
	C = C.Simplify()
	if C.IsZero() {
		return nil, false
	}
	degree, leading, ok := rationalFuncInfinityLeadingInK(C, x, nil)
	if !ok || degree != -m-1 || leading == nil || leading.IsZero() || !rationalFuncIsDerivationConstant(leading, ext, D, nil) {
		return nil, false
	}
	return leading, true
}

// certifyHyperellipticPellResult sets VerifiedExactly on an elementary result whose log part the
// Pell block completed (completedByPellBlock) when verifyIntegrationResultExactly accepts THIS
// result against THIS f: exact differentiation in the function field, under the same cost guard
// (logTermsVerifiableAtBoundedCost) as certifyParametricConicResult, whose scoping it follows.
//
// WHY. The block's answers are sqrt/log forms, for which the service skips the string verification
// and reports the outcome unsupported unless the core certifies it
// (polynomial.IntegrationResult.CertifiedInFunctionField). 1/sqrt(sec(x) - cos(x)) has the
// half-angle image y^2 = 1 - t^4 with residues at x = 0 and at infinity, which the block now
// decides; uncertified, its correct answer shipped as unsupported in place of the verified answer
// of the kappa chart (TestKappaChartMergedImageRows). Only results the block completed are
// certified, so no established outcome changes status. Nothing is certified when the check
// declines.
func certifyHyperellipticPellResult(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, res *IntegrationResult) {
	if res == nil || !res.IsElementary || res.VerifiedExactly || !res.completedByPellBlock || len(res.LogTerms) == 0 ||
		f == nil || f.Extension == nil || !logTermsVerifiableAtBoundedCost(res.LogTerms) {
		return
	}
	if basis == nil || basis.Extension != f.Extension {
		// IntegrateWithFieldTraced may be called without a basis (the pipeline computes its own);
		// the check needs the basis of THIS integrand's extension.
		b, err := ComputeIntegralBasis(f.Extension)
		if err != nil || b == nil || b.Extension != f.Extension {
			return
		}
		basis = b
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
