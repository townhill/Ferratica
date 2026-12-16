package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Stage c557a of Ferratica-c557: the ELEMENTARY-SIDE CONSTRUCTION for residues that sit at
// SEVERAL places.
//
// Why. Phase D (combination_divisor.go) builds ONE place per residue and, since lbk5, refuses (Built
// = false) when an orbit has more places than one per residue: by Trager Ch.5 (printed p.278,
// Trager/images/Chapter 5/page_277.png) the multiplicity of z_k as a root of R(Z) is the number of
// places carrying that residue. The full-residue-divisor reduction (residue_divisor_reduction.go)
// reduces those divisors modulo p and can prove NON-torsion, but until this file nothing built the
// divisors over the common residue field K_c, so an integrand whose residue divisors are TORSION
// (hence elementary in the divisor sense) never reached Phase G.
//
// Witness. On y³ = a + b x³ the integral of dx/((c + d x³)(a + b x³)^(2/3)) is elementary when
// ad = 2bc,
//
//	Σ_{w³ = K} (w/(6dK))·log(x·y − w),   K = −b c²/d²,
//
// (for a = b = c = 1, d = 2 this is Σ_{108 z³ = 1} z·log(x·y + 3z) with w = −3z). The residues are
// roots of z³ = 2/(27 a b c³), each at THREE places, and the residue divisors (sums of those places
// minus the places at infinity) are 2-torsion. Family rule: for a, b, c, d nonzero with ad ≠ bc, the
// integral is elementary iff ad = 2bc.
//
// What. Trager Prop 5.3 and Thm 5.2 (printed pp.275-277): the places where the integrand has residue
// r are the places over the roots x0 of the pole denominator where G − r·D' vanishes, and the
// residue at an unramified place is the value of G/D' there. So at each root x0 of den lying in K_c,
// every place with residue z_k over x0 is a common root of
//
//	F(x0, Y)           (the fibre of the curve),
//	A(x0, Y) − z_k·D'(x0),
//
// i.e. a linear factor of their gcd over K_c[Y]. The residue points P ∈ E(K_c) of all those places,
// mapped to the Q-model of the Weierstrass curve exactly as Phase G's residuePlacePointOverK does,
// give the class of D_k; Q_j = Σ_k m_kj·Σ_{P ∈ D_k} P is the class of C_j.
//
// Torsion and the generator. C_j has degree zero (see the degree check below), so it is principal
// iff Q_j = O (Silverman GTM 106 Cor III.3.5, p.63). When N·Q_j = O exactly in E(K_c), N·C_j is
// principal; the generator is Miller's function h with div h = N·C_j, built by MillerGeneratorOverK
// (Silverman Thm XI.8.1, pp.393-394, div(h_{P,Q}) = (P) + (Q) − (P+Q) − (O)) and self-verified
// against the target divisor. The generators then feed the EXISTING RootSum emission (see
// emitMultiPlaceLogTerms for which of its two forms, and why).
//
// Presentation. End to end the field must carry the base-root generator w = (a + b x³)^(1/3), not
// y = (a + b x³)^(2/3): the FieldBuilder's default y³ = (a + b x³)² has a degree-6 radicand, no
// Weierstrass model, and fails in the classical log-term construction before this code is reached.
// polynomial/builder.go radicandIsRationalCubicCurve extends the base-root canonicalisation of
// Ferratica-i8ck (linear radicands) to rational cubic ones.
//
// Soundness / scope. A decline here is never a verdict (CLAUDE.md "declining is not a proof"); the
// emitted terms are checked by the exact derivative gate in resolveMixedResidueLatticeOutcome,
// unchanged, and a mismatch keeps its typed ElementaryGeneratorUnsupportedError. This stage adds no
// non-elementary classification. Scope: the Q-model of the curve exists (a per-prime model is finite
// field only, so a radicand without a rational root or with a non-cube leading coefficient is out of
// scope), every place with a nonzero residue is K_c-rational, and the residues at infinity are zero.

const (
	// multiPlaceMinPrimes is the number of distinct totally-split good primes at which the
	// place-reduction scan must have recorded an order for EVERY direction before the construction
	// is attempted. It is a COST gate, not a verdict: the exact check N·Q_j = O below is what
	// decides, and it costs a dim(K_c)-dimensional elliptic-curve computation per direction that
	// would be wasted on a scan that simply ran out of primes.
	multiPlaceMinPrimes = 3

	// multiPlaceMaxOrder bounds the candidate torsion order N_j (the lcm of the scan's recorded
	// orders of C_j). Over a number field of degree <= elementaryTorsionDimCap the torsion of an
	// elliptic curve is far below this; a larger candidate means the scan's orders were not a
	// single torsion order, so no construction is attempted.
	multiPlaceMaxOrder = 64

	// multiPlaceDimCap bounds [K_c : Q]. CLAUDE.md §7 override, a cost guard and never a verdict: the
	// search does root-finding, gcds and elliptic-curve arithmetic over K_c, and the reduced emission
	// and the exact gate run in K_c(x)[y]. All of it was measured at dimension 6 only (the
	// ad = 2bc family, including the number-field model of Ferratica-y7kl, whose field E has
	// dimension 6 on 1/((1+x^3)(2+x^3)^(2/3)) and 1/((1+4x^3)(1+2x^3)^(2/3))), so a much larger field
	// is declined rather than attempted blind. The correct version has no cap and is limited by
	// elementaryTorsionDimCap alone, once measured beyond 6. Measured at the cap's edge: on
	// 1/((3+10x^3)(3+5x^3)^(2/3)) E has dimension 18 (K_c has 6), the lift and the lattice are built,
	// and the place search then declines because the POLE roots (-3/10)^(1/3) are not in E either: the
	// field that would hold every place is Q(w, 2^(1/3), 3^(1/3), 5^(1/3)) of degree 54, above this cap
	// and above elementaryTorsionDimCap. That decline is the guard working, not a verdict.
	multiPlaceDimCap = 24
)

// multiPlaceResiduePlaces is the result of the multi-place residue search: for every residue root
// crf.Roots[k], the images in E(K_c) of ALL places whose residue is that root.
type multiPlaceResiduePlaces struct {
	Model  *genus1WeierstrassModel
	Points [][]ecPointK // Points[k]: the places with residue crf.Roots[k]
	// XCoords[k][i] is the x-coordinate (an element of K_c) of Points[k][i]'s place, kept for the
	// trace and for tests.
	XCoords [][][]*big.Rat
}

// multiPlaceKxKAtX evaluates the coefficients of f (rational functions of x alone) at x = x0 ∈ K_c
// and returns the polynomial in the main variable of f as a dense kxK.
func multiPlaceKxKAtX(sf *polynomial.SplitField, f *polynomial.PolyOverField, x0 []*big.Rat) (kxK, bool) {
	if f == nil {
		return nil, false
	}
	deg := f.Degree()
	if deg < 0 {
		return kxK{sf.Scalar(new(big.Rat))}, true
	}
	out := make(kxK, deg+1)
	for i := range out {
		out[i] = sf.Scalar(new(big.Rat))
	}
	if f.Const != nil {
		v, ok := sf.EvalUnivariateRationalFuncAtRoot(f.Const, x0)
		if !ok {
			return nil, false
		}
		out[0] = v
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		v, ok := sf.EvalUnivariateRationalFuncAtRoot(t.Coeff, x0)
		if !ok {
			return nil, false
		}
		out[t.Exp] = v
	}
	return out, true
}

// multiPlaceEvalKxK evaluates p at y ∈ K_c by Horner.
func multiPlaceEvalKxK(sf *polynomial.SplitField, p kxK, y []*big.Rat) ([]*big.Rat, bool) {
	acc := sf.Scalar(new(big.Rat))
	for i := len(p) - 1; i >= 0; i-- {
		prod, ok := sf.Mul(acc, y)
		if !ok {
			return nil, false
		}
		acc = prod
		if p[i] != nil {
			acc = kVecAdd(acc, p[i])
		}
	}
	return acc, true
}

// multiPlaceRootFinder finds the roots in K_c of a polynomial over Q.
//
// The direct search (SplitField.RootsOfPolynomialInField) factors over the multi-level tower. It
// used to return a polynomial as irreducible when it splits in K_c: over the tower a^3 = 2/27,
// b^2 + ab + a^2 = 0 it reported x^2 - x + 1 and 2x^3 + 1 irreducible although both split
// (their roots are -ω, -ω² and -ω^i/2^(1/3) with ω = b/a). Ferratica-qb3t fixed both
// causes: the shift element of Trager's shifted-norm factorization was the plain sum of the
// generators, which is not a primitive element of this tower, and RootsOfPolynomialInField ran
// no shift at all on a tower built without AllowShiftedFactorization. The direct search is now
// complete up to the tower's work budget.
//
// The fallback is retained for fields whose shared work budget is spent, where the direct search
// declines. It presents K_c with ONE generator θ (the Primitive Element Theorem, as the emission
// does: kPrimitiveElement) and factors over that simple extension, where Trager's norm method
// applies directly; every root is then re-verified against q in K_c by exact evaluation, so a
// wrong factorization is a decline, never a wrong root.
type multiPlaceRootFinder struct {
	sf   *polynomial.SplitField
	xVar string
	ext  *AlgebraicExtension

	primTried bool
	theta     []*big.Rat
	minPoly   *polynomial.PolyOverField
	zVar      string
}

func (rf *multiPlaceRootFinder) primitive() bool {
	if rf.primTried {
		return rf.minPoly != nil
	}
	rf.primTried = true
	theta, powers, express, ok := kPrimitiveElement(rf.sf)
	if !ok {
		return false
	}
	rf.zVar = emissionRootVar(rf.ext)
	if rf.zVar == rf.xVar {
		return false
	}
	P, _, okP := kMinimalPolyFromPowers(express, powers, rf.sf.Dim, rf.zVar, polynomial.NewRationalConst(big.NewRat(1, 1)))
	if !okP || P == nil {
		return false
	}
	rf.theta, rf.minPoly = theta, P
	return true
}

// roots returns all deg(q) distinct roots of q in K_c, or ok=false when q does not split there.
func (rf *multiPlaceRootFinder) roots(q *polynomial.PolyOverField) ([][]*big.Rat, bool) {
	if rs, ok, err := rf.sf.RootsOfPolynomialInField(q, rf.xVar); err == nil && ok {
		return rs, true
	}
	if !rf.primitive() {
		return nil, false
	}
	factors, err := polynomial.FactorOverNumberField(q, rf.minPoly, rf.zVar, rf.xVar)
	if err != nil || len(factors) != q.Degree() {
		return nil, false
	}
	seen := map[string]bool{}
	var out [][]*big.Rat
	for _, lin := range factors {
		if lin == nil || lin.Degree() != 1 || lin.Const == nil || lin.LeadingCoeff() == nil {
			return nil, false
		}
		c0, ok0 := rf.sf.EvalUnivariateRationalFuncAtRoot(lin.Const, rf.theta)
		c1, ok1 := rf.sf.EvalUnivariateRationalFuncAtRoot(lin.LeadingCoeff(), rf.theta)
		if !ok0 || !ok1 {
			return nil, false
		}
		inv, okI := rf.sf.Inv(c1)
		if !okI {
			return nil, false
		}
		root, okM := rf.sf.Mul(kVecScale(big.NewRat(-1, 1), c0), inv)
		if !okM {
			return nil, false
		}
		if v, okV := rf.sf.EvalRationalPolyAtRoot(q, root); !okV || !rf.sf.IsZeroVec(v) {
			return nil, false
		}
		key := ecFactorKVectorKey(root)
		if seen[key] {
			return nil, false
		}
		seen[key] = true
		out = append(out, root)
	}
	return out, true
}

// multiPlaceDenominatorRoots returns the roots in K_c of every non-branch irreducible factor of the
// pole denominator. The pole denominator may contain the branch factor M (over whose roots the
// places are ramified and the residues are zero): those factors are skipped, exactly as the
// reduction scan skips a branch pole modulo p, and the completeness count below is what makes that
// sound. ok=false (with a reason) is a decline.
func multiPlaceDenominatorRoots(
	sf *polynomial.SplitField,
	den *polynomial.PolyOverField,
	ext *AlgebraicExtension,
) ([][]*big.Rat, string) {
	xVar := ext.BaseVar
	M, okM := extensionRadicand(ext)
	if !okM {
		return nil, "the extension is not a binomial radical"
	}
	mPoly, err := polynomial.PolyMVToPolyOverFieldByVar(M, xVar)
	if err != nil || mPoly == nil {
		return nil, "the radicand is not a polynomial over Q in x"
	}
	factors, err := polynomial.FactorUnivariateQ(den)
	if err != nil {
		return nil, fmt.Sprintf("the pole denominator does not factor over Q: %v", err)
	}
	var distinct []*polynomial.PolyOverField
	for _, q := range factors {
		if q == nil || q.Degree() < 1 {
			continue
		}
		if containsAssociate(distinct, q) {
			return nil, "the pole denominator is not squarefree"
		}
		distinct = append(distinct, q)
	}
	finder := &multiPlaceRootFinder{sf: sf, xVar: xVar, ext: ext}
	var roots [][]*big.Rat
	for _, q := range distinct {
		// A factor dividing M has all its roots on branch points (M(x0) = 0): ramified, skipped.
		if _, rem, derr := polynomial.PolyDivide(mPoly, q); derr == nil && rem != nil && rem.IsZero() {
			continue
		}
		rs, ok := finder.roots(q)
		if !ok {
			return nil, fmt.Sprintf("places not K_c-rational: the degree-%d pole factor %s does not split over the common residue field", q.Degree(), q.String())
		}
		roots = append(roots, rs...)
	}
	if len(roots) == 0 {
		return nil, "the pole denominator has no unramified root"
	}
	return roots, ""
}

// buildMultiPlaceResiduePoints finds, for every nonzero residue root z_k, ALL the places carrying
// it, as points of E(K_c). A nil result carries the reason for the decline.
//
// infinityResiduesZero must be true only when the residues at every place over x = ∞ are PROVED
// zero (newInfinityResidueProbe(...).provedNoNonzeroResidues()); it is a parameter, not a guess.
func buildMultiPlaceResiduePoints(
	crf *CommonResidueField,
	lat *ResidueLattice,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	Rz *polynomial.PolyOverField,
	infinityResiduesZero bool,
) (*multiPlaceResiduePlaces, string) {
	return buildMultiPlaceResiduePointsOnModel(crf, lat, A, DPrime, den, basis, Rz, infinityResiduesZero, nil)
}

// buildMultiPlaceResiduePointsOnModel is buildMultiPlaceResiduePoints with the Weierstrass model
// supplied by the caller. A nil model means the Q-model of placeReductionModel, exactly as before; a
// model over a number field (buildCubicModelOverK, for a radicand whose root is not rational) must
// have been built over THIS crf.SF.
func buildMultiPlaceResiduePointsOnModel(
	crf *CommonResidueField,
	lat *ResidueLattice,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	Rz *polynomial.PolyOverField,
	infinityResiduesZero bool,
	model *genus1WeierstrassModel,
) (*multiPlaceResiduePlaces, string) {
	if crf == nil || crf.SF == nil || lat == nil || A == nil || A.Rep == nil || DPrime == nil || den == nil ||
		basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || Rz == nil {
		return nil, "missing input"
	}
	if !infinityResiduesZero {
		return nil, "the residues at the places over x = infinity are not proved zero"
	}
	if crf.Emb != nil {
		return nil, "a nontrivial coefficient field K: the Q-model of the curve is not the model of the integrand's field"
	}
	sf := crf.SF
	if sf.Dim > elementaryTorsionDimCap || sf.Dim > multiPlaceDimCap {
		return nil, fmt.Sprintf("the common residue field has dimension %d > %d (cost guard)", sf.Dim, multiPlaceDimCap)
	}
	ext := basis.Extension
	xVar := ext.BaseVar
	mp := ext.MinimalPoly
	d := mp.Degree()
	// The Q-model unless the caller supplies a number-field model. A per-prime model
	// (perPrimeCubicModel) is finite-field only, so without a model over a field that holds the
	// radicand's root a radicand with no rational root, or a leading coefficient that is not a
	// rational cube, is out of scope.
	if model == nil {
		var okMod bool
		model, okMod = placeReductionModel(ext)
		if !okMod || model == nil {
			return nil, "no Q-model of the curve (radicand without a rational root or with a non-cube leading coefficient)"
		}
	}
	if den.Var != xVar || den.Degree() < 1 || DPrime.IsZero() ||
		!polyOverFieldCoeffVarsWithin(den, xVar) || !polyOverFieldCoeffVarsWithin(DPrime, xVar) ||
		!polyOverFieldCoeffVarsWithin(A.Rep, xVar) || !polyOverFieldCoeffVarsWithin(mp, xVar) {
		return nil, "the integrand data are not functions of x alone"
	}
	mult, okMult := orbitMultiplicities(crf, Rz)
	if !okMult {
		return nil, "the residue multiplicities are unknown"
	}
	xRoots, reason := multiPlaceDenominatorRoots(sf, den, ext)
	if xRoots == nil {
		return nil, reason
	}

	n := len(crf.Roots)
	out := &multiPlaceResiduePlaces{
		Model:   model,
		Points:  make([][]ecPointK, n),
		XCoords: make([][][]*big.Rat, n),
	}
	curveB := model.curveBVec(sf)
	zero := sf.Scalar(new(big.Rat))
	for _, x0 := range xRoots {
		fK, okF := multiPlaceKxKAtX(sf, mp, x0)
		aK, okA := multiPlaceKxKAtX(sf, A.Rep, x0)
		dpVal, okD := sf.EvalRationalPolyAtRoot(DPrime, x0)
		if !okF || !okA || !okD || kxKDeg(sf, fK) != d {
			return nil, "could not evaluate the fibre, the numerator or D' at a pole"
		}
		if sf.IsZeroVec(dpVal) {
			return nil, "D' vanishes at a pole (a repeated pole or a degenerate residue)"
		}
		if sf.IsZeroVec(fK[0]) {
			continue // a branch pole slipped through the factor test: ramified, skipped like the scan does
		}
		for k := 0; k < n; k++ {
			zdp, ok := sf.Mul(crf.Roots[k].Coords, dpVal)
			if !ok {
				return nil, "field arithmetic failed"
			}
			// A(x0, Y) - z_k D'(x0).
			diff := make(kxK, len(aK))
			copy(diff, aK)
			if len(diff) == 0 {
				diff = kxK{zero}
			}
			diff[0] = kVecSub(diff[0], zdp)
			g, okG := kxKGCD(sf, fK, diff)
			if !okG {
				return nil, "polynomial gcd over the common residue field failed"
			}
			switch kxKDeg(sf, g) {
			case 0:
				continue // no place over x0 carries the residue z_k
			case 1:
				// A unique K_c-rational place. y0 = -g0 (g is monic).
			default:
				return nil, "several places over one pole share a residue (a gcd of degree >= 2): out of scope"
			}
			y0 := kVecScale(big.NewRat(-1, 1), g[0])
			// Exact re-verification, independent of the gcd: the place is on the curve and its
			// residue is z_k.
			if v, okV := multiPlaceEvalKxK(sf, fK, y0); !okV || !sf.IsZeroVec(v) {
				return nil, "a place found by the gcd is not on the curve"
			}
			av, okAv := multiPlaceEvalKxK(sf, aK, y0)
			if !okAv || !sf.IsZeroVec(kVecSub(av, zdp)) {
				return nil, "a place found by the gcd does not carry the residue"
			}
			pt, okPt := weierstrassPointOverK(sf, model, x0, y0)
			if !okPt || pt.inf || !ecOnCurveK(sf, curveB, pt) {
				return nil, "a place does not map onto the Weierstrass model"
			}
			out.Points[k] = append(out.Points[k], pt)
			out.XCoords[k] = append(out.XCoords[k], x0)
		}
	}

	// Completeness (Trager p.278): each root must carry exactly as many places as its multiplicity
	// in R. A shortfall means a place is not K_c-rational, was lost, or a branch pole carries a
	// nonzero residue; in every case the divisor found is not the divisor of the integrand.
	seen := map[string]bool{}
	for k := 0; k < n; k++ {
		if want := mult[crf.Roots[k].OrbitIndex]; len(out.Points[k]) != want {
			return nil, fmt.Sprintf("residue root %d carries %d K_c-rational places but has multiplicity %d in R: the divisor is incomplete", k, len(out.Points[k]), want)
		}
		for _, pt := range out.Points[k] {
			key := ecPointKey(pt)
			if seen[key] {
				return nil, "two places map to the same point of the Weierstrass model"
			}
			seen[key] = true
		}
	}
	// Degree zero. With every residue at infinity zero, the finite places carry all the nonzero
	// residues and the residue theorem Σ res_P = 0 with the Q-independence of the basis b_j gives
	// deg C_j = Σ_k m_kj·n_k = 0. Checked, not assumed: a nonzero degree means ramified places or a
	// lost place, and the class of C_j would then depend on the base point of the model.
	for j := 0; j < lat.Rank; j++ {
		deg := new(big.Int)
		for k := 0; k < n; k++ {
			deg.Add(deg, new(big.Int).Mul(lat.IntCoords[k][j], big.NewInt(int64(len(out.Points[k])))))
		}
		if deg.Sign() != 0 {
			return nil, fmt.Sprintf("the combination divisor of direction %d has degree %s, not 0", j, deg.String())
		}
	}
	return out, ""
}

// multiPlaceCandidateOrders is the cost gate of the construction. It reads the per-prime orders the
// place-reduction scan recorded for each direction and returns N_j, the lcm of the orders of C_j
// over the primes, provided
//
//   - the scan produced NO non-torsion certificate (an incompatible pair would have returned one),
//   - at least multiPlaceMinPrimes distinct primes recorded an order for every direction, so the
//     scan did not simply run out of primes, and
//   - every N_j is at most multiPlaceMaxOrder.
//
// Good reduction at a totally split prime p >= 5 is injective on torsion (e = 1 < p - 1), so when C_j
// is torsion of order n every recorded order equals n; N_j is only a CANDIDATE and the exact test
// N_j·Q_j = O in E(K_c) decides. A nil result is a decline.
func multiPlaceCandidateOrders(scan *placeReductionScan, rank int) ([]*big.Int, string) {
	if scan == nil || scan.Certificate != nil {
		return nil, "the place-reduction scan certified non-torsion or did not run"
	}
	primes := make([]map[int64]bool, rank)
	orders := make([]*big.Int, rank)
	for j := range orders {
		primes[j] = map[int64]bool{}
		orders[j] = big.NewInt(1)
	}
	for _, o := range scan.Orders {
		if o.Direction < 0 || o.Direction >= rank || o.Order < 1 {
			return nil, "the place-reduction scan recorded an invalid order"
		}
		primes[o.Direction][o.Prime] = true
		orders[o.Direction] = lcmBigInt(orders[o.Direction], big.NewInt(o.Order))
	}
	for j := 0; j < rank; j++ {
		if len(primes[j]) < multiPlaceMinPrimes {
			return nil, fmt.Sprintf("direction %d: the scan recorded orders at only %d primes (need %d)", j, len(primes[j]), multiPlaceMinPrimes)
		}
		if orders[j].Cmp(big.NewInt(multiPlaceMaxOrder)) > 0 {
			return nil, fmt.Sprintf("direction %d: candidate torsion order %s exceeds %d", j, orders[j].String(), multiPlaceMaxOrder)
		}
	}
	return orders, ""
}

// constructMultiPlaceElementaryGenerators forms Q_j = Σ_k m_kj·Σ_{P ∈ D_k} P ∈ E(K_c) for every
// direction, tests N_j·Q_j = O exactly, computes the exact order n_j and runs Miller for
// n_j·C_j over ALL the places, with the divisor self-verified. ok=false is a decline (no claim).
func constructMultiPlaceElementaryGenerators(
	crf *CommonResidueField,
	lat *ResidueLattice,
	places *multiPlaceResiduePlaces,
	candidate []*big.Int,
) ([]ElementaryGenerator, string) {
	sf := crf.SF
	n := len(crf.Roots)
	if len(candidate) != lat.Rank || len(places.Points) != n {
		return nil, "inconsistent inputs"
	}
	// S_k = Σ_{P ∈ D_k} P, the class of D_k (the base point O contributes nothing to the sum).
	sums := make([]ecPointK, n)
	for k := 0; k < n; k++ {
		s := ecPointK{inf: true}
		for _, pt := range places.Points[k] {
			var ok bool
			if s, ok = ecAddK(sf, s, pt); !ok {
				return nil, "elliptic-curve arithmetic over the common residue field failed"
			}
		}
		sums[k] = s
	}
	var flat []ecPointK
	var flatRoot []int
	for k := 0; k < n; k++ {
		for _, pt := range places.Points[k] {
			flat = append(flat, pt)
			flatRoot = append(flatRoot, k)
		}
	}

	gens := make([]ElementaryGenerator, 0, lat.Rank)
	for j := 0; j < lat.Rank; j++ {
		Q := ecPointK{inf: true}
		for k := 0; k < n; k++ {
			c := lat.IntCoords[k][j]
			if c.Sign() == 0 {
				continue
			}
			cP, ok := ecScalarK(sf, c, sums[k])
			if !ok {
				return nil, "elliptic-curve arithmetic over the common residue field failed"
			}
			if Q, ok = ecAddK(sf, Q, cP); !ok {
				return nil, "elliptic-curve arithmetic over the common residue field failed"
			}
		}
		ord, ok := ecPointOrderOverK(sf, Q, candidate[j])
		if !ok {
			return nil, fmt.Sprintf("direction %d: %s·Q_j is not the identity in E(K_c), so C_j is not %s-torsion: no claim", j, candidate[j], candidate[j])
		}
		coeffs := make([]*big.Int, len(flat))
		for i := range flat {
			coeffs[i] = new(big.Int).Mul(ord, lat.IntCoords[flatRoot[i]][j])
		}
		gen, okG := MillerGeneratorOverK(sf, flat, coeffs)
		if !okG {
			return nil, fmt.Sprintf("direction %d: Miller's algorithm did not reproduce the divisor %s·C_j", j, ord)
		}
		if j >= len(lat.BasisResidue) || lat.BasisResidue[j] < 0 || lat.BasisResidue[j] >= n {
			return nil, "invalid basis residue"
		}
		root := lat.BasisResidue[j]
		gens = append(gens, ElementaryGenerator{
			Direction:    j,
			Order:        ord,
			Scale:        new(big.Int).Set(lat.Scale[j]),
			BasisResidue: root,
			BasisValue:   cloneRatVector(crf.Roots[root].Coords),
			Gen:          gen,
		})
		mrlDebugf("multi-place direction %d: order %s over %d places, Miller factors=%d", j, ord, len(flat), len(gen.Factors))
	}
	return gens, ""
}

// multiPlaceElementaryCertification packages the constructed generators for the existing emission.
// It records what verifyElementaryGeneratorCertificate records for a Phase-D system, with the
// combination-divisor status replaced by the multi-place construction's own.
func multiPlaceElementaryCertification(
	latticeBundle *CommonResidueLatticeCertification,
	gens []ElementaryGenerator,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
) (*ElementaryGeneratorCertification, error) {
	lat := latticeBundle.Lattice
	if len(gens) != lat.Rank {
		return nil, fmt.Errorf("multi-place generators: generator count %d != rank %d", len(gens), lat.Rank)
	}
	orders := make([]*big.Int, len(gens))
	scales := make([]*big.Int, len(gens))
	basisResidue := make([]int, len(gens))
	for j, gen := range gens {
		if gen.Direction != j || gen.Order == nil || gen.Order.Sign() <= 0 || gen.Scale == nil || gen.Gen == nil {
			return nil, fmt.Errorf("multi-place generators: generator %d is malformed", j)
		}
		orders[j] = new(big.Int).Set(gen.Order)
		scales[j] = new(big.Int).Set(gen.Scale)
		basisResidue[j] = gen.BasisResidue
	}
	// Native emission needs a model with an exact inverse substitution for Miller's factors. The
	// rational-root cubic, direct and squared models are recognised by
	// elementaryGeneratorNativeEmissionSupported; the number-field cubic model of this construction
	// (cubicModelOverK, Ferratica-y7kl) is not a model that function can rebuild, so it is
	// recognised here, by the model the generators were actually constructed on.
	native := elementaryGeneratorNativeEmissionSupported(latticeBundle, basis)
	if !native && model != nil && model.kind == g1ModelCubicOverK && model.cubicK != nil &&
		latticeBundle.Field.SF.Dim >= 2 && latticeBundle.Field.SF.Dim <= elementaryTorsionDimCap {
		native = true
	}
	return &ElementaryGeneratorCertification{
		Generators: gens,
		Certificate: &ElementaryGeneratorCertificate{
			Status:                           ElementaryGeneratorStatusCertified,
			Rank:                             lat.Rank,
			FieldDimension:                   latticeBundle.Field.SF.Dim,
			GeneratorCount:                   len(gens),
			Orders:                           orders,
			Scales:                           scales,
			BasisResidue:                     basisResidue,
			CombinationDivisorStatus:         MultiPlaceDivisorStatusConstructed,
			AllCombinationTorsionChecked:     true,
			GeneratorsDivisorVerified:        true,
			NativePrimitiveEmissionSupported: native,
			SourceCitations: []string{
				"Trager/images/Chapter 5/page_276.png and page_277.png: Prop 5.3 / Thm 5.2 places over the roots of the pole denominator, and the multiplicity of a residue in R is its number of places (printed pp.275-278)",
				"Trager/images/Chapter 6/page_279.png: principal divisors are generators with matching divisor orders",
				"Silverman GTM 106 Cor III.3.5 (p.63): a degree-0 divisor is principal iff its points sum to O; Thm XI.8.1 (pp.393-394): div(h_{P,Q}) = (P) + (Q) - (P+Q) - (O)",
				"algebraic/multi_place_generators.go: Miller generator construction self-verifies div(g_j) = n_j*C_j over all places",
			},
		},
	}, nil
}

// MultiPlaceDivisorStatusConstructed is the CombinationDivisorStatus recorded on a certificate whose
// divisors were built place by place over K_c rather than by Phase D's single-place construction.
const MultiPlaceDivisorStatusConstructed = "multi_place_residue_divisors_constructed"

// emitMultiPlaceLogTerms emits the generators built over ALL the places as log terms.
//
// For K_c = Q the standard emission is used: its terms are rational and its gate is cheap. For
// [K_c : Q] > 1 the standard emission (one RootSum term per Miller factor) is NOT usable here, and
// this is measured, not assumed. On ∫ dx/((1+2x³)(1+x³)^(2/3)) (K_c of degree 6, residues at nine
// places) it yields 29 terms whose exact derivative gate, a Gauss-Jordan inversion in K_c(x)[y], did
// not finish a single line factor in 3 minutes: each Miller line pulls back to an element with
// K_c-valued x-coefficients, and the inversion swells with the degree of K_c.
//
// The reduced emission multiplies each generator's Miller chain out (Trager §6.1: the generator is
// one function, unique up to a constant; certifyReducedEqualsMillerProduct proves it equal to the
// Miller product by exact cross-multiplication) and emits ONE term per basis direction, i.e. one
// per element of the Q-basis for the residues (Trager Ch.6 p.281). Its terms also carry the
// factored Miller list as VerifyAs, which routes the gate back through the very lines above; that
// list is dropped here, so the gate differentiates the terms exactly as they are returned. The gate
// is unchanged and remains the arbiter: on the same terms it takes 0.3 s.
//
// If the reduced emission declines, so does this: the factored fallback would hand the gate the
// unaffordable form above.
func emitMultiPlaceLogTerms(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
	den *polynomial.PolyOverField,
) ([]LogTerm, string, bool, error) {
	if latticeBundle.Field.SF.Dim == 1 {
		return EmitElementaryGeneratorLogTerms(latticeBundle, elementaryBundle, basis, nil, den)
	}
	if elementaryBundle == nil || elementaryBundle.Certificate == nil ||
		!elementaryBundle.Certificate.NativePrimitiveEmissionSupported || model == nil {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	terms, status, ok, err := emitElementaryGeneratorLogTermsOverKReduced(latticeBundle, elementaryBundle, basis, model)
	if err != nil || !ok {
		return nil, status, false, err
	}
	out := make([]LogTerm, len(terms))
	copy(out, terms)
	for i := range out {
		out[i].VerifyAs = nil
	}
	return out, status, true, nil
}

// anyRoot returns ONE root in K_c of the polynomial q over Q, or ok=false when q has none there.
// roots() insists that q splits completely; the model only needs a single root of the radicand, so
// this keeps the same two searches (the tower search, then the primitive-element factorization) and
// the same exact re-verification against q, and stops at the first root found.
func (rf *multiPlaceRootFinder) anyRoot(q *polynomial.PolyOverField) ([]*big.Rat, bool) {
	if rs, ok, err := rf.sf.RootsOfPolynomialInField(q, rf.xVar); err == nil && ok && len(rs) > 0 {
		return rs[0], true
	}
	if !rf.primitive() {
		return nil, false
	}
	factors, err := polynomial.FactorOverNumberField(q, rf.minPoly, rf.zVar, rf.xVar)
	if err != nil {
		return nil, false
	}
	for _, lin := range factors {
		if lin == nil || lin.Degree() != 1 || lin.Const == nil || lin.LeadingCoeff() == nil {
			continue
		}
		c0, ok0 := rf.sf.EvalUnivariateRationalFuncAtRoot(lin.Const, rf.theta)
		c1, ok1 := rf.sf.EvalUnivariateRationalFuncAtRoot(lin.LeadingCoeff(), rf.theta)
		if !ok0 || !ok1 {
			continue
		}
		inv, okI := rf.sf.Inv(c1)
		if !okI {
			continue
		}
		root, okM := rf.sf.Mul(kVecScale(big.NewRat(-1, 1), c0), inv)
		if !okM {
			continue
		}
		if v, okV := rf.sf.EvalRationalPolyAtRoot(q, root); okV && rf.sf.IsZeroVec(v) {
			return root, true
		}
	}
	return nil, false
}

// liftResidueBundleToCubicModelField supplies the Weierstrass model when the curve y^3 = M(x),
// deg M = 3, has no Q-model (Ferratica-y7kl). The Q-model needs a RATIONAL simple root of M
// and a rational-cube leading coefficient; for 1/((1+x^3)(2+x^3)^(2/3)) neither holds (M = 2 + x^3).
//
// Mathematics. Over ANY field E ⊇ Q containing a simple root r of M the map of cubicModelOverK sends
// the curve onto Y^2 = X^3 + 16 a3^4 C^2 (B^2 − 4C) with (r, 0) → O, and the chord-tangent law and
// Miller's functions never use that constant (Silverman III.2.3, XI.8.1), so the construction of this
// file runs unchanged over E. By Trager Ch.5 (printed pp.273-274) an answer over an extension of the
// residue field exists iff one over K' does, and the norm/trace descends it, so generators and
// coefficients in E are correct; displaying the answer over the minimal field is a separate question
// (Ferratica-8nqp).
//
// E is chosen, cheapest first:
//  1. K_c itself, when M has a root in K_c (a rational root needs no extension at all: it only
//     replaces the Q-model's cube-leading-coefficient requirement, which this model does not have);
//  2. otherwise the splitting field of (the nonzero-residue part of R) · M, built as one tower so that
//     the residues keep exact coordinates in it. The residue roots are classified exactly as
//     BuildCommonResidueField does, the lattice is REBUILT on them, and a root of M is read off.
//
// dimension cap. multiPlaceDimCap bounds [E : Q] (CLAUDE.md §7 guardrail, see its comment): a larger
// E is a DECLINE with the reason, never a verdict.
func liftResidueBundleToCubicModelField(
	latticeBundle *CommonResidueLatticeCertification,
	basis *IntegralBasis,
	Rz *polynomial.PolyOverField,
) (*CommonResidueLatticeCertification, *genus1WeierstrassModel, bool, string) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Field.SF == nil || basis == nil ||
		basis.Extension == nil || Rz == nil {
		return nil, nil, false, "missing input"
	}
	crf := latticeBundle.Field
	if crf.Emb != nil {
		return nil, nil, false, "a nontrivial coefficient field K: the model of the integrand's field is not built over Q"
	}
	if crf.SF.Dim == 1 {
		// K_c = Q: the emission (emitMultiPlaceLogTerms) takes the rational path, which rebuilds the
		// Q-model itself and so cannot use a model built here. A decline keeps the behaviour of the
		// Q-model-only construction instead of ending in a typed "constructed but not emitted".
		return nil, nil, false, "the residue field is Q: the rational emission needs the Q-model"
	}
	ext := basis.Extension
	xVar := ext.BaseVar
	if _, ok := placeReductionCubicRadicand(ext); !ok {
		return nil, nil, false, "the curve is not y^3 = M(x) with deg M = 3"
	}
	M, okM := extensionRadicand(ext)
	if !okM {
		return nil, nil, false, "the extension is not a binomial radical"
	}
	mPoly, err := polynomial.PolyMVToPolyOverFieldByVar(M, xVar)
	if err != nil || mPoly == nil || mPoly.Degree() != 3 {
		return nil, nil, false, "the radicand is not a cubic over Q in x"
	}
	// M squarefree over Q (the curve is smooth): the Weierstrass map needs a SIMPLE root.
	dM, derr := mPoly.Differentiate()
	if derr != nil || dM == nil {
		return nil, nil, false, "could not differentiate the radicand"
	}
	if g, gerr := polynomial.PolyGCD(mPoly, dM); gerr != nil || g == nil || g.Degree() > 0 {
		return nil, nil, false, "the radicand is not squarefree"
	}
	factors, ferr := polynomial.FactorUnivariateQ(mPoly)
	if ferr != nil {
		return nil, nil, false, fmt.Sprintf("the radicand does not factor over Q: %v", ferr)
	}
	sf := crf.SF

	// (1a) a rational root: E = K_c, and the only thing the Q-model lacked was a cube leading
	// coefficient.
	for _, fa := range factors {
		if fa == nil || fa.Degree() != 1 {
			continue
		}
		roots, rerr := extractRootsOfFactor(fa)
		if rerr != nil || len(roots) == 0 {
			continue
		}
		if rr, okr := ratFromConstRationalFunc(roots[0]); okr {
			if model, okB := buildCubicModelOverK(sf, M, xVar, kConst(sf, rr)); okB {
				return latticeBundle, model, true, ""
			}
		}
	}
	// (1b) a root of the cubic in K_c.
	finder := &multiPlaceRootFinder{sf: sf, xVar: xVar, ext: ext}
	if root, okR := finder.anyRoot(mPoly); okR {
		if model, okB := buildCubicModelOverK(sf, M, xVar, root); okB {
			return latticeBundle, model, true, ""
		}
	}

	// (2) adjoin ONE root of M to K_c: E = K_c(r). Only a single root is needed for the model, and
	// adjoining the others would multiply the dimension for nothing.
	zVar := "z"
	if len(crf.Factors) > 0 && crf.Factors[0] != nil && crf.Factors[0].Var != "" {
		zVar = crf.Factors[0].Var
	}
	if zVar == xVar {
		return nil, nil, false, "the residue variable collides with the base variable"
	}
	coeffs, okc := polyCoeffsOverQ(M, xVar)
	if !okc {
		return nil, nil, false, "the radicand is not over Q"
	}
	mz := polynomial.NewPolyOverFieldZero()
	for i := 0; i <= 3; i++ {
		if c := coeffs[i]; c != nil && c.Sign() != 0 {
			mz = mz.Add(polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(c), i))
		}
	}
	carry := make([][]*big.Rat, len(crf.Roots))
	for k, r := range crf.Roots {
		carry[k] = r.Coords
	}
	sf2, carried, rootOfM, okA, aerr := polynomial.AdjoinRootOfPolynomial(mz, sf, carry, multiPlaceDimCap)
	if aerr != nil {
		return nil, nil, false, fmt.Sprintf("a root of the radicand could not be adjoined to the residue field: %v", aerr)
	}
	if !okA || sf2 == nil || rootOfM == nil {
		return nil, nil, false, fmt.Sprintf("the field E = K_c(root of the radicand) exceeds the dimension guard %d (K_c has dimension %d; cost guard)", multiPlaceDimCap, sf.Dim)
	}
	if sf2.Dim > elementaryTorsionDimCap || sf2.Dim > multiPlaceDimCap {
		return nil, nil, false, fmt.Sprintf("the field E has dimension %d > %d (cost guard)", sf2.Dim, multiPlaceDimCap)
	}
	crf2 := &CommonResidueField{
		SF:                sf2,
		Factors:           crf.Factors,
		OrbitMultiplicity: append([]int(nil), crf.OrbitMultiplicity...),
	}
	for k, r := range crf.Roots {
		crf2.Roots = append(crf2.Roots, CommonResidueRoot{
			OrbitIndex:  r.OrbitIndex,
			OrbitFactor: r.OrbitFactor,
			Coords:      carried[k],
		})
	}
	model, okB := buildCubicModelOverK(sf2, M, xVar, rootOfM)
	if !okB {
		return nil, nil, false, "the number-field cubic model could not be built at the root found"
	}
	// certifyFromCommonResidueField re-checks, exactly and in E, that every residue still satisfies
	// its orbit factor and that the lattice reconstructs every residue.
	lifted, _, okL, lerr := certifyFromCommonResidueField(crf2)
	if lerr != nil || !okL || lifted == nil {
		return nil, nil, false, fmt.Sprintf("the residue lattice over E could not be certified: %v", lerr)
	}
	return lifted, model, residueLatticesAgree(latticeBundle.Lattice, lifted.Lattice), ""
}

// residueLatticesAgree reports whether two residue lattices are the SAME lattice in the same
// labelling: equal rank, basis residues, scales and integer coordinates. The lattice depends only on
// the Q-linear relations among the residues and on their order, and a field extension changes
// neither, so a lattice rebuilt over E agrees with the one over K_c; the place-reduction orders
// recorded per DIRECTION over K_c are then directions of this lattice too. When it does not agree
// the caller rescans instead of assuming.
func residueLatticesAgree(a, b *ResidueLattice) bool {
	if a == nil || b == nil || a.Rank != b.Rank || len(a.BasisResidue) != len(b.BasisResidue) ||
		len(a.Scale) != len(b.Scale) || len(a.IntCoords) != len(b.IntCoords) {
		return false
	}
	for i := range a.BasisResidue {
		if a.BasisResidue[i] != b.BasisResidue[i] {
			return false
		}
	}
	for i := range a.Scale {
		if a.Scale[i] == nil || b.Scale[i] == nil || a.Scale[i].Cmp(b.Scale[i]) != 0 {
			return false
		}
	}
	for k := range a.IntCoords {
		if len(a.IntCoords[k]) != len(b.IntCoords[k]) {
			return false
		}
		for j := range a.IntCoords[k] {
			if a.IntCoords[k][j] == nil || b.IntCoords[k][j] == nil || a.IntCoords[k][j].Cmp(b.IntCoords[k][j]) != 0 {
				return false
			}
		}
	}
	return true
}

// poleFactorsMaySplitOverField is a cheap, SOUND, necessary test that every non-branch pole factor of
// degree >= 2 can split over the field of sf, run before the expensive root search over E
// (Ferratica-y7kl). If q splits over E then Q[x]/(q) embeds in E, so every prime p that splits
// completely in E (one compatible embedding of the whole tower, reduceTowerCompatibleModP) also
// splits completely in Q[x]/(q): for p not dividing disc(q)·lc(q), q has deg q distinct roots modulo p.
// One such prime with fewer roots PROVES q does not split over E. A prime that cannot be used is
// skipped, never counted, and no usable prime means "no objection" (true): the exact search decides.
// Without it, a hopeless field (1/((3+10x^3)(3+5x^3)^(2/3)): E of dimension 18 and a pole root
// (-3/10)^(1/3) outside it) cost ~2 s of primitive-element search per pipeline re-entry.
func poleFactorsMaySplitOverField(sf *polynomial.SplitField, den *polynomial.PolyOverField, ext *AlgebraicExtension) bool {
	M, okM := extensionRadicand(ext)
	if !okM || den == nil {
		return true
	}
	mPoly, err := polynomial.PolyMVToPolyOverFieldByVar(M, ext.BaseVar)
	if err != nil || mPoly == nil {
		return true
	}
	factors, err := polynomial.FactorUnivariateQ(den)
	if err != nil {
		return true
	}
	const wantUsable = 4
	const scanCap = 4000
	for _, q := range factors {
		if q == nil || q.Degree() < 2 {
			continue
		}
		if _, rem, derr := polynomial.PolyDivide(mPoly, q); derr == nil && rem != nil && rem.IsZero() {
			continue // a branch factor: skipped by the place search too
		}
		disc, derr := polynomial.Discriminant(q)
		if derr != nil || disc == nil {
			continue
		}
		discRat, okD := ratFromConstRationalFunc(disc)
		if !okD || discRat.Sign() == 0 {
			continue
		}
		lc := q.LeadingCoeff()
		lcRat, okL := ratFromConstRationalFunc(lc)
		if !okL || lcRat.Sign() == 0 {
			continue
		}
		usable := 0
		for p := int64(5); usable < wantUsable && p < scanCap; p = nextPrimeInt64(p + 1) {
			bad := new(big.Int).Mul(discRat.Num(), lcRat.Num())
			if new(big.Int).Mod(bad, big.NewInt(p)).Sign() == 0 {
				continue
			}
			if _, okT := reduceTowerCompatibleModP(sf, p); !okT {
				continue // p does not split completely in E
			}
			coeffs, okC := polyOverFieldCoeffsModP(q, nil, p)
			if !okC {
				continue
			}
			roots := 0
			for x := int64(0); x < p; x++ {
				if evalCoeffsModP(coeffs, x, p) == 0 {
					roots++
				}
			}
			usable++
			if roots != q.Degree() {
				mrlDebugf("pole factor %s has %d roots mod %d, a prime that splits completely in E: it cannot split over E", q.String(), roots, p)
				return false
			}
		}
	}
	return true
}

// tryMultiPlaceElementaryOutcome is the wiring point: when Phase D declined and the place-reduction
// scan found no non-torsion certificate, construct the generators over ALL the places and emit the
// log terms with the existing emission. handled=false is a decline, and the caller keeps its
// previous behavior. The emitted terms are NOT verified here; resolveMixedResidueLatticeOutcome runs
// the exact derivative gate on them.
//
// When the curve has no Q-model the construction runs over the number field E of
// liftResidueBundleToCubicModelField: the lattice is rebuilt over E, the place-reduction scan is run
// AGAIN on that bundle (its orders are indexed by the directions of THAT lattice), and everything
// after is the unchanged construction. A non-torsion certificate from that second scan is not
// reported here: the certificate path belongs to the caller's own scan, and this route only builds
// elementary generators.
func tryMultiPlaceElementaryOutcome(
	latticeBundle *CommonResidueLatticeCertification,
	attempt *placeReductionAttempt,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	Rz *polynomial.PolyOverField,
) (MixedResidueLatticeOutcome, bool) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Lattice == nil ||
		latticeBundle.Certificate == nil || attempt == nil {
		return MixedResidueLatticeOutcome{}, false
	}
	candidate, reason := multiPlaceCandidateOrders(attempt.Scan, latticeBundle.Lattice.Rank)
	if candidate == nil {
		mrlDebugf("multi-place construction not attempted: %s", reason)
		return MixedResidueLatticeOutcome{}, false
	}
	var model *genus1WeierstrassModel // nil: the Q-model
	if _, okQ := placeReductionModel(basis.Extension); !okQ {
		lifted, liftedModel, sameLattice, why := liftResidueBundleToCubicModelField(latticeBundle, basis, Rz)
		if lifted == nil {
			mrlDebugf("multi-place construction declined: no Q-model and no number-field model: %s", why)
			return MixedResidueLatticeOutcome{}, false
		}
		mrlDebugf("multi-place: number-field model over E of dimension %d (K_c has dimension %d)",
			lifted.Field.SF.Dim, latticeBundle.Field.SF.Dim)
		if lifted != latticeBundle && !poleFactorsMaySplitOverField(lifted.Field.SF, den, basis.Extension) {
			mrlDebugf("multi-place construction declined: the places over a pole factor are not rational over E")
			return MixedResidueLatticeOutcome{}, false
		}
		if lifted != latticeBundle && !sameLattice {
			attempt = &placeReductionAttempt{
				Scan:         scanResidueDivisorReduction(lifted.Field, lifted.Lattice, A, DPrime, den, basis, Rz, attempt.InfinityZero),
				InfinityZero: attempt.InfinityZero,
			}
			candidate, reason = multiPlaceCandidateOrders(attempt.Scan, lifted.Lattice.Rank)
			if candidate == nil {
				mrlDebugf("multi-place construction over E not attempted: %s", reason)
				return MixedResidueLatticeOutcome{}, false
			}
		}
		latticeBundle, model = lifted, liftedModel
	}
	crf, lat := latticeBundle.Field, latticeBundle.Lattice
	places, reason := buildMultiPlaceResiduePointsOnModel(crf, lat, A, DPrime, den, basis, Rz, attempt.InfinityZero, model)
	if places == nil {
		mrlDebugf("multi-place construction declined: %s", reason)
		return MixedResidueLatticeOutcome{}, false
	}
	counts := make([]int, len(places.Points))
	for k, pts := range places.Points {
		counts[k] = len(pts)
	}
	mrlDebugf("multi-place residue places found: per-root place counts %v, candidate orders %v", counts, candidate)
	gens, reason := constructMultiPlaceElementaryGenerators(crf, lat, places, candidate)
	if gens == nil {
		mrlDebugf("multi-place construction declined: %s", reason)
		return MixedResidueLatticeOutcome{}, false
	}
	elementaryBundle, err := multiPlaceElementaryCertification(latticeBundle, gens, basis, places.Model)
	if err != nil || elementaryBundle == nil {
		mrlDebugf("multi-place certification declined: %v", err)
		return MixedResidueLatticeOutcome{}, false
	}
	terms, emittedStatus, emitted, emitErr := emitMultiPlaceLogTerms(latticeBundle, elementaryBundle, basis, places.Model, den)
	mrlDebugf("multi-place emission emitted=%v status=%q err=%v n=%d", emitted, emittedStatus, emitErr, len(terms))
	if emitErr != nil {
		return MixedResidueLatticeOutcome{}, false
	}
	if emitted {
		return MixedResidueLatticeOutcome{
			EmittedTerms:          terms,
			ElementaryCertificate: elementaryBundle.Certificate,
			Status:                emittedStatus,
			OK:                    true,
		}, true
	}
	// Constructed but not representable natively: the typed elementary decline, as Phase G's.
	return MixedResidueLatticeOutcome{
		ElementaryCertificate: elementaryBundle.Certificate,
		Status:                ElementaryGeneratorStatusCertified,
	}, true
}
