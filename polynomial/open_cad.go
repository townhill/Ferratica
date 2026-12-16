package polynomial

// An OPEN cylindrical algebraic decomposition (CAD) over Q, restricted to full-dimensional
// cells (Ferratica-81g2, stage 1). Stage 2 (elsewhere) uses this to decide which
// components of a function algebra occur as regions of C.
//
// Sources (see file bottom for how each is used):
//   - G. E. Collins, "Quantifier Elimination for Real Closed Fields by Cylindrical Algebraic
//     Decomposition", LNCS 33 (1975) 134-183,
//     pdf/Collins_Quantifier_Elimination_by_Cylindrical_Algebraic_Decomposition_LNCS33_1975.pdf
//   - S. McCallum, A. Parusinski, L. Paunescu, "Validity proof of Lazard's method for CAD
//     construction", JSC 92 (2019) 52-69,
//     pdf/McCallum_Parusinski_Paunescu_Validity_Proof_of_Lazards_Method_for_CAD_JSC_2019.pdf
//     (cited here as "MPP").
//
// WHY AN OPEN CAD WITH THE SMALL PROJECTION IS CORRECT
//
// An open CAD is the set of full-dimensional cells of a CAD; that is all stage 2 ever needs.
//
// Claim: let A subset Q[x_1..x_r] and let B be a squarefree basis (pairwise coprime, squarefree,
// primitive in x_r, positive degree in x_r) of the primitive parts of A (Collins p.147, Loos'
// coarsest squarefree basis by repeated gcds). Let
//
//	P = contents(A) U {ldcf(B)} U {res(B, dB/dx_r) : deg B >= 2} U {res(B1,B2) : B1 != B2}.
//
// Let S be a connected OPEN subset of R^{r-1} on which every element of P is sign-invariant.
// Then every element of P is NONZERO at every point of S: a polynomial that vanishes on a
// nonempty open set is the zero polynomial, and every element of P is checked nonzero at
// runtime below (never assumed). Hence on S:
//   - ldcf(B) != 0 and res(B, B') = +-ldcf(B)*discr(B) != 0, so B(a, .) has exactly deg B
//     distinct complex roots. Collins Thm 1 (p.139-140: if ldcf(A) != 0 on a connected S and the
//     number of distinct COMPLEX roots of A is invariant on S, the roots of A are delineable on
//     S) then says the roots of B are delineable on S.
//   - res(B1,B2) != 0, so B1(a,.) and B2(a,.) share no root (Collins Thm 2, p.140-141: deg
//     gcd(A,B) is the least j with psc_j(A,B) != 0, so res != 0 means no common root, applied
//     with j = 0), and the root functions of different basis elements never meet (the argument
//     of Collins Thm 5, p.143: the roots of a SET are delineable when those of each element are
//     and distinct elements' root functions never meet).
//   - Every content is nonzero (MPP Algorithm 1 step (2), p.56: P <- cont(A) U P_L(B); Collins'
//     1975 projection drops contents, keeping only reducta of degree >= 1, and MPP p.64 note
//     that this is a real bug: Im((u+iv)^2) = 2uv has content 2u in v, and that content IS the
//     imaginary-axis branch cut), so no element of A vanishes identically on a vertical line
//     over S.
//
// So the cylinder S x R splits into sections (graphs of continuous functions) and open connected
// SECTORS. Every element of A is sign-invariant on each sector (Collins p.148-149: "every cell of
// a c.a.d. is a connected set"). Induction on r gives open cells that are connected and
// A-sign-invariant.
//
// Their union is R^r minus a nowhere-dense set: a point outside the zero set of the product of
// all projection polynomials at every level lies in some open cell. So every nonempty open set
// meets an open cell.
//
// Sample points are rational at every level (Collins p.151, DECOMP step (2): sector sample
// points are rational). Only SECTIONS would need Q(alpha) arithmetic, and we never build
// sections.
//
// GUARDRAILS, NOT TIMEOUTS (CLAUDE.md Sec.7)
//
// This file has NO wall-clock timeouts: they flake under the parallel shard gate (the repo has
// been bitten by this before). Instead every stage is bounded by openCADLimits (variable count,
// polynomials per level, degree, coefficient BIT length -- degree budgets alone do not bound
// work, only bit growth does -- and total cell count). Any guardrail tripping, any input outside
// `vars`, or any runtime validation failing returns ok=false and NEVER a partial answer; the
// caller is expected to fall back to its non-CAD behaviour.

import (
	"fmt"
	"math/big"
)

// openCADCell is one full-dimensional cell of an open CAD of R^r (variables in `vars` order,
// vars[r-1] the main variable, projected first). Every point (sample[0..r-2], t) with t in
// [gapLo, gapHi] lies in this same open cell (gapLo <= sample[r-1] <= gapHi, both rational,
// verified root-free). gapLo/gapHi are a verified CERTIFICATE window around the sample, not
// necessarily the full (possibly unbounded) extent of the cell.
type openCADCell struct {
	sample       []*big.Rat
	gapLo, gapHi *big.Rat
}

// openCADLimits bounds every stage of the computation (CLAUDE.md Sec.7 guardrails, not
// wall-clock timeouts). maxCoeffBits bounds the BIT length of any big.Rat numerator or
// denominator appearing anywhere in the computation: the repo has learned that degree budgets
// do not bound work, coefficient bit growth does (memory: "Degree budgets don't bound work").
type openCADLimits struct {
	maxVars, maxPolysPerLevel, maxDegree, maxCoeffBits, maxCells int
}

var defaultOpenCADLimits = openCADLimits{maxVars: 4, maxPolysPerLevel: 64, maxDegree: 48, maxCoeffBits: 4096, maxCells: 20000}

// basisElem is one element of the squarefree basis B at a level (Collins p.147): poly is
// primitive in v, squarefree, and (after the pairwise-gcd refinement) coprime to every other
// basis element at the same level. coeffs/deg are its ascending-order coefficients in v
// (coeffs[i] a v-free PolyMV over the lower variables) and its degree in v, cached here because
// the lift step (Sec. "Lift" below) needs both again per lower cell.
type basisElem struct {
	poly   *PolyMV
	coeffs []*PolyMV
	deg    int
}

// openCAD computes the open cells of a CAD of R^r for the polynomials in `polys`, over the
// variables `vars` (vars[r-1] is the main/projected-first variable). ok=false means a guardrail
// tripped, an input referenced a variable outside `vars`, or a runtime validation failed --
// NEVER a partial answer (see file header).
func openCAD(polys []*PolyMV, vars []string, lim openCADLimits) ([]openCADCell, bool) {
	// Guardrail: bounded variable count.
	if len(vars) == 0 || len(vars) > lim.maxVars {
		return nil, false
	}
	allowed := make(map[string]bool, len(vars))
	for _, name := range vars {
		if name == "" || allowed[name] {
			return nil, false // malformed vars list
		}
		allowed[name] = true
	}
	// "an input is out of scope (a variable outside vars)".
	for _, p := range polys {
		if p == nil {
			continue
		}
		if !polyMVVarsSubset(p, allowed) {
			return nil, false
		}
	}

	v := vars[len(vars)-1]
	if len(vars) == 1 {
		return openCADLevel1(polys, v, lim)
	}
	return openCADLevelR(polys, vars, lim)
}

// ================================================================================
// Level r >= 2: main variable v = vars[r-1], lower = vars[:r-1].
// ================================================================================

func openCADLevelR(polys []*PolyMV, vars []string, lim openCADLimits) ([]openCADCell, bool) {
	r := len(vars)
	v := vars[r-1]
	lower := vars[:r-1]

	// Guardrail: polynomials per level (the raw input count at this level).
	if len(polys) > lim.maxPolysPerLevel {
		return nil, false
	}

	var projection []*PolyMV // P: accumulates contents, ldcf's and resultants (all v-free).
	var primitiveParts []*PolyMV

	// --- Step 1: Contents (MPP Algorithm 1 step (2), p.56). ---
	for _, p := range polys {
		if p == nil || p.IsZero() || p.IsConstant() {
			continue // "nonzero, nonconstant input"
		}
		coeffs, deg, ok := coeffsByVarVerified(p, v)
		if !ok {
			return nil, false
		}
		if deg > lim.maxDegree { // Guardrail: degree in v.
			return nil, false
		}
		for _, c := range coeffs {
			if polyMVMaxCoeffBits(c) > lim.maxCoeffBits { // Guardrail: coefficient bits.
				return nil, false
			}
		}
		if deg == 0 {
			// p is a polynomial in the lower variables only; put it in the projection
			// set as it is (do NOT run it through content/pp extraction below).
			projection = append(projection, p)
			continue
		}
		// content = gcd of the coefficients in v, computed iteratively (NOT via
		// polyMVContentInVar, which silently returns 1 on an internal conversion error --
		// the repo rule is to never default an uncomputed value).
		content := coeffs[0]
		for i := 1; i <= deg; i++ {
			content = PolyMVGCD(content, coeffs[i])
		}
		if content == nil || content.IsZero() {
			return nil, false // impossible: coeffs[deg] != 0, so gcd(...) != 0
		}
		pp, err := PolyMVExactDiv(p, content)
		if err != nil {
			return nil, false
		}
		if !pp.Mul(content).Sub(p).IsZero() { // VERIFY pp*content == p by multiplying back.
			return nil, false
		}
		if polyMVMaxCoeffBits(pp) > lim.maxCoeffBits || polyMVMaxCoeffBits(content) > lim.maxCoeffBits {
			return nil, false
		}
		if !content.IsConstant() {
			projection = append(projection, content)
		}
		// Also project the ORIGINAL leading coefficient. content | ldcf(p), so this keeps every
		// content's zero set in the projection even if PolyMVGCD bailed out to 1 above (it does
		// that silently when its budget trips). In that case the content would stay inside pp,
		// then be absorbed by gcd(pp, d pp/dv) below, and none of the zero-resultant checks would
		// notice it had gone. Extra projection polynomials only refine the decomposition, so
		// this costs correctness nothing.
		if ldcfP := coeffs[deg]; !ldcfP.IsConstant() {
			projection = append(projection, ldcfP)
		}
		primitiveParts = append(primitiveParts, pp)
	}

	// --- Step 2: Squarefree basis (Collins p.147, Loos). ---
	sqfList := make([]*PolyMV, 0, len(primitiveParts))
	for _, pp := range primitiveParts {
		dpp, ok := derivativeInVar(pp, v)
		if !ok {
			return nil, false
		}
		g := PolyMVGCD(pp, dpp)
		if g == nil || g.IsZero() {
			return nil, false // impossible over Q, char 0: pp has posdeg_v, so dpp != 0
		}
		sqf, err := PolyMVExactDiv(pp, g)
		if err != nil {
			return nil, false
		}
		if !sqf.Mul(g).Sub(pp).IsZero() { // VERIFY sqf*g == pp by multiplying back.
			return nil, false
		}
		if polyMVMaxCoeffBits(sqf) > lim.maxCoeffBits {
			return nil, false
		}
		sqfList = append(sqfList, sqf)
	}

	// Refine by pairwise gcds until the elements are pairwise coprime (Loos' coarsest
	// squarefree basis by repeated gcds, Collins p.147): replace A, B with a nontrivial
	// C = gcd(A, B) by C, A/C, B/C, dropping units. Termination: each nontrivial split
	// strictly decreases the total v-degree of the list (deg C >= 1, and
	// deg(A/C) + deg(B/C) = deg A + deg B - 2*deg C < deg A + deg B - deg C), so this
	// provably terminates without a wall-clock timeout (CLAUDE.md Sec.7).
	list := sqfList
	for {
		changed := false
		for i := 0; i < len(list) && !changed; i++ {
			for j := i + 1; j < len(list); j++ {
				A, B := list[i], list[j]
				c := PolyMVGCD(A, B)
				if c == nil || c.IsConstant() {
					continue // already coprime up to a unit
				}
				aq, errA := PolyMVExactDiv(A, c)
				bq, errB := PolyMVExactDiv(B, c)
				if errA != nil || errB != nil {
					return nil, false
				}
				if !aq.Mul(c).Sub(A).IsZero() || !bq.Mul(c).Sub(B).IsZero() {
					return nil, false // VERIFY both cofactor reconstructions.
				}
				next := make([]*PolyMV, 0, len(list)+1)
				for k, elem := range list {
					if k == i || k == j {
						continue
					}
					next = append(next, elem)
				}
				for _, cand := range []*PolyMV{c, aq, bq} {
					if !cand.IsConstant() {
						next = append(next, cand)
					}
				}
				list = next
				changed = true
				break
			}
		}
		if len(list) > lim.maxPolysPerLevel { // Guardrail: polynomials per level.
			return nil, false
		}
		if !changed {
			break
		}
	}

	// Normalize each element to a canonical associate (primitive in v, positive overall
	// sign via PolyMV.Sign() -- the same convention RationalFunc.Simplify uses) and
	// deduplicate via the canonical String() (the package's existing associate-key
	// technique; see bivariate_factorization.go's denseAssociateKey).
	seen := make(map[string]bool, len(list))
	basis := make([]*basisElem, 0, len(list))
	for _, elem := range list {
		coeffs, deg, ok := coeffsByVarVerified(elem, v)
		if !ok || deg < 1 {
			return nil, false // every basis element must have positive degree in v
		}
		content := coeffs[0]
		for i := 1; i <= deg; i++ {
			content = PolyMVGCD(content, coeffs[i])
		}
		if content == nil || !content.IsConstant() {
			// Gauss's-lemma argument (content is multiplicative over the divisor pairs
			// produced above) says this cannot happen for elements built purely from
			// primitive pp's by gcd/exact-division. Treat it as an internal
			// inconsistency (never default an uncomputed value) rather than silently
			// re-extracting content here.
			return nil, false
		}
		normalized, err := PolyMVExactDiv(elem, content)
		if err != nil {
			return nil, false
		}
		if !normalized.Mul(content).Sub(elem).IsZero() {
			return nil, false
		}
		if normalized.Sign() < 0 {
			normalized = normalized.Neg()
		}
		key := normalized.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		ncoeffs, ndeg, ok2 := coeffsByVarVerified(normalized, v)
		if !ok2 {
			return nil, false
		}
		if polyMVMaxCoeffBits(normalized) > lim.maxCoeffBits {
			return nil, false
		}
		basis = append(basis, &basisElem{poly: normalized, coeffs: ncoeffs, deg: ndeg})
	}
	if len(basis) > lim.maxPolysPerLevel { // Guardrail: polynomials per level.
		return nil, false
	}

	// --- Step 3: Projection. ---
	for _, be := range basis {
		ldcf := be.coeffs[be.deg]
		if !ldcf.IsConstant() {
			projection = append(projection, ldcf)
		}
		if be.deg >= 2 {
			dB, ok := derivativeInVar(be.poly, v)
			if !ok {
				return nil, false
			}
			res, ok := resultantInVar(be.poly, dB, v)
			if !ok {
				return nil, false
			}
			// RUNTIME VALIDATION: every resultant must be a NONZERO polynomial.
			// PolyMVGCD returns 1 (a lie) when its internal budget/term-size bailout
			// trips, silently claiming "coprime"; a zero resultant/discriminant here
			// is exactly how that lie would show up (see file header, Collins Thm 1).
			if res == nil || res.IsZero() {
				return nil, false
			}
			if polyMVMaxCoeffBits(res) > lim.maxCoeffBits {
				return nil, false
			}
			if !res.IsConstant() {
				projection = append(projection, res)
			}
		}
	}
	for i := 0; i < len(basis); i++ {
		for j := i + 1; j < len(basis); j++ {
			res, ok := resultantInVar(basis[i].poly, basis[j].poly, v)
			if !ok {
				return nil, false
			}
			if res == nil || res.IsZero() { // RUNTIME VALIDATION, same as above.
				return nil, false
			}
			if polyMVMaxCoeffBits(res) > lim.maxCoeffBits {
				return nil, false
			}
			if !res.IsConstant() {
				projection = append(projection, res)
			}
		}
	}

	// Dedupe the projection set (harmless duplicates, e.g. a content coinciding with a
	// resultant, would otherwise waste the maxPolysPerLevel budget for no reason).
	projSeen := make(map[string]bool, len(projection))
	dedupedProjection := make([]*PolyMV, 0, len(projection))
	for _, q := range projection {
		norm := q
		if norm.Sign() < 0 {
			norm = norm.Neg()
		}
		key := norm.String()
		if projSeen[key] {
			continue
		}
		projSeen[key] = true
		dedupedProjection = append(dedupedProjection, norm)
	}
	projection = dedupedProjection
	if len(projection) > lim.maxPolysPerLevel { // Guardrail: polynomials per level.
		return nil, false
	}

	// --- Step 4: Recurse. Drop constants first (they carry no sign-invariance content). ---
	var recurseInput []*PolyMV
	for _, q := range projection {
		if q == nil || q.IsZero() || q.IsConstant() {
			continue
		}
		recurseInput = append(recurseInput, q)
	}
	lowerCells, ok := openCAD(recurseInput, lower, lim)
	if !ok {
		return nil, false
	}

	// --- Step 5: Lift. ---
	var cells []openCADCell
	for _, lc := range lowerCells {
		if len(lc.sample) != len(lower) {
			return nil, false
		}
		subs := make(map[string]*RationalFunc, len(lower))
		for i, lv := range lower {
			subs[lv] = NewRationalConst(lc.sample[i])
		}

		specialized := make([]*PolyMV, 0, len(basis))
		totalExpectedDeg := 0
		for _, be := range basis {
			rf, err := substitutePolyMV(be.poly, subs)
			if err != nil {
				return nil, false
			}
			if rf.Den == nil || !rf.Den.IsOne() {
				return nil, false // substitution of a pure polynomial cannot introduce a denominator
			}
			specBe := rf.Num
			if !polyMVOnlyVar(specBe, v) { // "Check that the result has no remaining variables."
				return nil, false
			}
			coeffsSpec, degSpec, okSpec := coeffsByVarVerified(specBe, v)
			if !okSpec {
				return nil, false
			}
			// ASSERT its degree == deg_v(B), since ldcf(s') != 0 (ldcf(B) is part of the
			// projection set P, hence sign-invariant and nonzero on the lower cell).
			// Otherwise ok=false: the argument in the file header makes this
			// impossible, so it signals a bug, not a special case.
			if degSpec != be.deg {
				return nil, false
			}
			for _, c := range coeffsSpec {
				if !c.IsConstant() {
					return nil, false
				}
				if polyMVMaxCoeffBits(c) > lim.maxCoeffBits {
					return nil, false
				}
			}
			totalExpectedDeg += degSpec
			specialized = append(specialized, specBe)
		}

		// ASSERT the product of all B(s', .) is squarefree. Otherwise ok=false.
		if len(specialized) > 0 {
			product := specialized[0]
			for _, p := range specialized[1:] {
				product = product.Mul(p)
			}
			coeffsQ, degQ, okQ := coeffsByVarVerified(product, v)
			if !okQ {
				return nil, false
			}
			if degQ != totalExpectedDeg {
				return nil, false
			}
			ratCoeffs := make([]*big.Rat, degQ+1)
			for i := 0; i <= degQ; i++ {
				if !coeffsQ[i].IsConstant() {
					return nil, false
				}
				if coeffsQ[i].IsZero() {
					ratCoeffs[i] = big.NewRat(0, 1)
				} else {
					ratCoeffs[i] = new(big.Rat).Set(coeffsQ[i].Const)
				}
			}
			pField := polyOverFieldFromRatCoeffs(ratCoeffs, v)
			if !pField.IsZero() && !polyOverFieldIsConstant(pField) {
				_, sqf, err := buildSturmSequenceSquarefree(pField)
				if err != nil {
					return nil, false
				}
				if sqf.Degree() != pField.Degree() {
					return nil, false // the product was NOT squarefree: internal inconsistency
				}
			}
		}

		// Run the r == 1 routine on the specialized basis (it forms the product itself
		// and, if `specialized` is empty, emits the "A' is empty" default cell).
		subCells, okSub := openCADLevel1(specialized, v, lim)
		if !okSub {
			return nil, false
		}
		for _, sc := range subCells {
			newSample := make([]*big.Rat, 0, r)
			newSample = append(newSample, lc.sample...)
			newSample = append(newSample, sc.sample[0])
			cells = append(cells, openCADCell{sample: newSample, gapLo: sc.gapLo, gapHi: sc.gapHi})
		}
	}

	if len(cells) > lim.maxCells { // Guardrail: total cell count.
		return nil, false
	}
	return cells, true
}

// ================================================================================
// Level r == 1: univariate in v = vars[0].
// ================================================================================

func openCADLevel1(polys []*PolyMV, v string, lim openCADLimits) ([]openCADCell, bool) {
	if len(polys) > lim.maxPolysPerLevel { // Guardrail: polynomials per level.
		return nil, false
	}

	defaultCell := []openCADCell{{sample: []*big.Rat{big.NewRat(0, 1)}, gapLo: big.NewRat(-1, 1), gapHi: big.NewRat(1, 1)}}

	var nonconst []*PolyMV
	for _, p := range polys {
		if p == nil || p.IsZero() || p.IsConstant() {
			continue
		}
		nonconst = append(nonconst, p)
	}
	if len(nonconst) == 0 {
		return defaultCell, true // "No roots, or no polynomials"
	}

	product := nonconst[0]
	for _, p := range nonconst[1:] {
		product = product.Mul(p)
	}
	coeffs, deg, ok := coeffsByVarVerified(product, v)
	if !ok {
		return nil, false
	}
	if deg > lim.maxDegree { // Guardrail: degree.
		return nil, false
	}
	ratCoeffs := make([]*big.Rat, deg+1)
	for i := 0; i <= deg; i++ {
		if polyMVMaxCoeffBits(coeffs[i]) > lim.maxCoeffBits { // Guardrail: coefficient bits.
			return nil, false
		}
		if !coeffs[i].IsConstant() {
			// At r == 1 there are no lower variables: every coefficient of a genuine
			// univariate PolyMV in v must be a bare rational number. A non-constant
			// coefficient here is a structural impossibility, not a case to special-case
			// around (never default an uncomputed value) -- it signals a bug upstream.
			return nil, false
		}
		if coeffs[i].IsZero() {
			ratCoeffs[i] = big.NewRat(0, 1)
		} else {
			ratCoeffs[i] = new(big.Rat).Set(coeffs[i].Const)
		}
	}

	pField := polyOverFieldFromRatCoeffs(ratCoeffs, v)
	if pField.IsZero() || polyOverFieldIsConstant(pField) {
		return defaultCell, true
	}
	seq, sqf, err := buildSturmSequenceSquarefree(pField)
	if err != nil {
		return nil, false
	}
	if polyOverFieldIsConstant(sqf) {
		return defaultCell, true
	}

	bound, err := cauchyBoundRational(sqf)
	if err != nil || bound == nil || bound.Sign() <= 0 {
		return nil, false
	}
	searchLo := new(big.Rat).Neg(new(big.Rat).Add(bound, big.NewRat(1, 1)))
	searchHi := new(big.Rat).Add(bound, big.NewRat(1, 1))
	signLo, err := evalPolyOverFieldAtRatSign(sqf, searchLo)
	if err != nil || signLo == 0 {
		return nil, false
	}
	signHi, err := evalPolyOverFieldAtRatSign(sqf, searchHi)
	if err != nil || signHi == 0 {
		return nil, false
	}

	n, err := sturmCountOnInterval(seq, searchLo, searchHi)
	if err != nil {
		return nil, false
	}
	if n == 0 {
		return defaultCell, true
	}
	if n+1 > lim.maxCells { // Guardrail: total cell count.
		return nil, false
	}

	intervals, err := isolateRootsVerified(sqf, seq, searchLo, searchHi, n)
	if err != nil || len(intervals) != n {
		return nil, false
	}
	for i := 0; i < len(intervals)-1; i++ {
		if intervals[i].Hi.Cmp(intervals[i+1].Lo) > 0 {
			return nil, false // ordering assertion: isolating intervals must be ascending
		}
	}
	// Shrink every isolating interval around its root a few times. Bisection leaves adjacent
	// intervals sharing their split point, which would give the sector between them the
	// degenerate gap [mid, mid]. Callers use the gap to place several points in the SAME open
	// cell, e.g. witness points in component_realization.go. Each step keeps the half that
	// Sturm says holds the root. Split points are verified non-roots, so the invariants the
	// final verification below re-checks still hold.
	for i := range intervals {
		for step := 0; step < 3; step++ {
			mid, err := nonRootMidpoint(sqf, intervals[i].Lo, intervals[i].Hi)
			if err != nil {
				return nil, false
			}
			leftCount, err := sturmCountOnInterval(seq, intervals[i].Lo, mid)
			if err != nil {
				return nil, false
			}
			switch leftCount {
			case 1:
				intervals[i].Hi = mid
			case 0:
				intervals[i].Lo = mid
			default:
				return nil, false // an isolating interval holds exactly one root
			}
		}
	}

	cells := make([]openCADCell, 0, n+1)

	// Unbounded leftmost sector: gap = [q-1, q], q below the first root (first isolating
	// interval's lower end minus 1, per the spec).
	q := new(big.Rat).Sub(intervals[0].Lo, big.NewRat(1, 1))
	gapLo := new(big.Rat).Sub(q, big.NewRat(1, 1))
	gapHi := new(big.Rat).Set(q)
	cells = append(cells, openCADCell{sample: []*big.Rat{rationalMidpoint(gapLo, gapHi)}, gapLo: gapLo, gapHi: gapHi})

	// Middle sectors, one strictly between each pair of consecutive roots.
	for i := 0; i < n-1; i++ {
		gLo := new(big.Rat).Set(intervals[i].Hi)
		gHi := new(big.Rat).Set(intervals[i+1].Lo)
		if gLo.Cmp(gHi) > 0 {
			return nil, false
		}
		cells = append(cells, openCADCell{sample: []*big.Rat{rationalMidpoint(gLo, gHi)}, gapLo: gLo, gapHi: gHi})
	}

	// Unbounded rightmost sector: mirror image of the leftmost.
	q2 := new(big.Rat).Add(intervals[n-1].Hi, big.NewRat(1, 1))
	gapLo2 := new(big.Rat).Set(q2)
	gapHi2 := new(big.Rat).Add(q2, big.NewRat(1, 1))
	cells = append(cells, openCADCell{sample: []*big.Rat{rationalMidpoint(gapLo2, gapHi2)}, gapLo: gapLo2, gapHi: gapHi2})

	if len(cells) != n+1 {
		return nil, false
	}

	// VERIFY what is returned, independently of how the intervals were found.
	for _, c := range cells {
		for _, q := range []*big.Rat{c.sample[0], c.gapLo, c.gapHi} {
			sign, err := evalPolyOverFieldAtRatSign(sqf, q)
			if err != nil || sign == 0 {
				return nil, false
			}
		}
		cnt, err := sturmCountOnInterval(seq, c.gapLo, c.gapHi)
		if err != nil || cnt != 0 {
			return nil, false
		}
		if c.gapLo.Cmp(c.sample[0]) > 0 || c.sample[0].Cmp(c.gapHi) > 0 {
			return nil, false
		}
	}
	for i := 0; i < len(cells)-1; i++ {
		cnt, err := sturmCountOnInterval(seq, cells[i].sample[0], cells[i+1].sample[0])
		if err != nil || cnt != 1 {
			return nil, false // consecutive samples must have exactly one root between them
		}
	}
	belowCnt, err := sturmCountOnInterval(seq, searchLo, cells[0].sample[0])
	if err != nil || belowCnt != 0 {
		return nil, false // no roots below the first sample
	}
	aboveCnt, err := sturmCountOnInterval(seq, cells[len(cells)-1].sample[0], searchHi)
	if err != nil || aboveCnt != 0 {
		return nil, false // no roots above the last sample
	}

	if len(cells) > lim.maxCells { // Guardrail: total cell count.
		return nil, false
	}
	return cells, true
}

// isolateRootsVerified isolates the `count` distinct real roots of the squarefree PolyOverField
// sqf known to lie in the OPEN interval (lo,hi), given a Sturm sequence `seq` for sqf and that
// sqf(lo) != 0, sqf(hi) != 0 are already verified by the caller. It returns `count` disjoint,
// ascending isolating intervals whose endpoints are ALL verified non-roots (by construction: an
// endpoint is either one of the caller-supplied lo/hi, or a split point produced by
// nonRootMidpoint, which only ever returns a verified non-root). This is deliberately NOT the
// package's own isolateDistinctRealRootsSturm (numerical_root_sturm.go): that helper's raw
// bisection midpoints are not checked against the polynomial, so two adjacent intervals could
// share a boundary that happens to BE a rational root, silently corrupting a gap certificate
// built from that boundary. Guaranteeing verified endpoints here removes that failure mode
// instead of papering over it downstream.
func isolateRootsVerified(sqf *PolyOverField, seq []*PolyOverField, lo, hi *big.Rat, count int) ([]rationalInterval, error) {
	if count <= 0 {
		return nil, nil
	}
	if count == 1 {
		return []rationalInterval{{Lo: new(big.Rat).Set(lo), Hi: new(big.Rat).Set(hi)}}, nil
	}
	mid, err := nonRootMidpoint(sqf, lo, hi)
	if err != nil {
		return nil, err
	}
	leftCount, err := sturmCountOnInterval(seq, lo, mid)
	if err != nil {
		return nil, err
	}
	rightCount := count - leftCount
	if leftCount < 0 || rightCount < 0 {
		return nil, fmt.Errorf("openCAD: inconsistent root count during isolation")
	}
	out := make([]rationalInterval, 0, count)
	if leftCount > 0 {
		left, err := isolateRootsVerified(sqf, seq, lo, mid, leftCount)
		if err != nil {
			return nil, err
		}
		out = append(out, left...)
	}
	if rightCount > 0 {
		right, err := isolateRootsVerified(sqf, seq, mid, hi, rightCount)
		if err != nil {
			return nil, err
		}
		out = append(out, right...)
	}
	return out, nil
}

// nonRootMidpoint returns a rational strictly between lo and hi at which sqf is verified
// nonzero, searching the dyadic rationals of (lo,hi) in order of increasing denominator. Since
// sqf has finitely many roots (bounded by maxDegree via the caller's guardrails), this always
// succeeds well within the 30-level cap (2^6 = 64 already exceeds the guardrail's maxDegree=48
// default), so the cap is a guardrail, not a wall-clock timeout.
func nonRootMidpoint(sqf *PolyOverField, lo, hi *big.Rat) (*big.Rat, error) {
	span := new(big.Rat).Sub(hi, lo)
	for level := 1; level <= 30; level++ {
		denom := int64(1) << uint(level)
		for numer := int64(1); numer < denom; numer += 2 {
			frac := big.NewRat(numer, denom)
			cand := new(big.Rat).Mul(span, frac)
			cand.Add(cand, lo)
			sign, err := evalPolyOverFieldAtRatSign(sqf, cand)
			if err != nil {
				return nil, err
			}
			if sign != 0 {
				return cand, nil
			}
		}
	}
	return nil, fmt.Errorf("openCAD: exhausted dyadic search for a root-free split point in (%s, %s)", lo.RatString(), hi.RatString())
}

func rationalMidpoint(a, b *big.Rat) *big.Rat {
	sum := new(big.Rat).Add(a, b)
	return sum.Quo(sum, big.NewRat(2, 1))
}

// ================================================================================
// Resultants in an ARBITRARY variable v (never the PolyMV main-var trap).
// ================================================================================

// derivativeInVar computes dp/dv for an arbitrary variable v, NOT necessarily p's own canonical
// main variable. PolyMV.Differentiate() differentiates w.r.t. p.Var, which PolyMV canonicalises
// to the LEXICOGRAPHICALLY SMALLEST variable present -- not necessarily v (repo trap: "PolyMV
// main var is not baseVar"). This rebuilds the derivative directly from the coefficient array,
// sidestepping that trap entirely.
func derivativeInVar(p *PolyMV, v string) (*PolyMV, bool) {
	coeffs, deg, ok := coeffsByVarVerified(p, v)
	if !ok {
		return nil, false
	}
	if deg < 1 {
		return NewPolyZero(), true
	}
	res := NewPolyZero()
	vVar := NewPolyVar(v)
	for i := 1; i <= deg; i++ {
		if coeffs[i] == nil || coeffs[i].IsZero() {
			continue
		}
		term := coeffs[i].Mul(NewPolyConst(big.NewRat(int64(i), 1)))
		if i > 1 {
			vPow := NewPolyConst(big.NewRat(1, 1))
			for k := 0; k < i-1; k++ {
				vPow = vPow.Mul(vVar)
			}
			term = term.Mul(vPow)
		}
		res = res.Add(term)
	}
	return res, true
}

// resultantInVar computes Res_v(A, B) (up to sign) for an arbitrary variable v, via the
// Sylvester matrix determinant computed by fraction-free Bareiss elimination -- NOT
// ResultantPolyMV, which resultants in the PolyMV's own canonical main variable (the
// lexicographically smallest variable present), not necessarily v (repo trap, see
// derivativeInVar). A and B must each have positive degree in v; ok=false otherwise or on any
// internal inconsistency.
func resultantInVar(A, B *PolyMV, v string) (*PolyMV, bool) {
	coeffsA, dA, okA := coeffsByVarVerified(A, v)
	if !okA {
		return nil, false
	}
	coeffsB, dB, okB := coeffsByVarVerified(B, v)
	if !okB {
		return nil, false
	}
	if dA < 1 || dB < 1 {
		return nil, false
	}
	n := dA + dB
	mat := make([][]*PolyMV, n)
	for i := range mat {
		mat[i] = make([]*PolyMV, n)
		for j := range mat[i] {
			mat[i][j] = NewPolyZero()
		}
	}
	// Classical Sylvester layout: dB rows shifting A's descending coefficients, then dA
	// rows shifting B's descending coefficients (coeffsX is ascending, so descending
	// coefficient j is coeffsX[deg-j]).
	for i := 0; i < dB; i++ {
		for j := 0; j <= dA; j++ {
			mat[i][i+j] = coeffsA[dA-j]
		}
	}
	for i := 0; i < dA; i++ {
		for j := 0; j <= dB; j++ {
			mat[dB+i][i+j] = coeffsB[dB-j]
		}
	}
	return bareissDeterminant(mat, n)
}

// bareissDeterminant computes det(M) for an n x n matrix of PolyMV entries over the polynomial
// ring Q[lower variables], using fraction-free (Bareiss 1968) Gaussian elimination. Every
// intermediate division is by the PREVIOUS pivot and is exact by Bareiss's theorem when the
// ring is an integral domain (which Q[lower variables] is); this code verifies each division by
// multiplying back rather than trusting the theorem blindly. ok=false only on an internal
// inconsistency (a division that does not multiply back) -- never on a legitimate zero
// determinant, which is returned as the zero PolyMV with ok=true, left for the caller's own
// runtime validation (a nonzero-resultant check) to reject.
func bareissDeterminant(m [][]*PolyMV, n int) (*PolyMV, bool) {
	if n == 0 {
		return NewPolyConst(big.NewRat(1, 1)), true
	}
	M := make([][]*PolyMV, n)
	for i := range M {
		M[i] = make([]*PolyMV, n)
		copy(M[i], m[i])
	}
	sign := 1
	prevPivot := NewPolyConst(big.NewRat(1, 1))
	for k := 0; k < n-1; k++ {
		if M[k][k].IsZero() {
			swapped := -1
			for i := k + 1; i < n; i++ {
				if !M[i][k].IsZero() {
					swapped = i
					break
				}
			}
			if swapped == -1 {
				// The entire trailing column is zero: the matrix is singular in this
				// submatrix, so det = 0. This is a legitimate zero determinant, not a
				// bug -- see the doc comment above.
				return NewPolyZero(), true
			}
			M[k], M[swapped] = M[swapped], M[k]
			sign = -sign
		}
		for i := k + 1; i < n; i++ {
			for j := k + 1; j < n; j++ {
				num := M[k][k].Mul(M[i][j]).Sub(M[i][k].Mul(M[k][j]))
				if prevPivot.IsOne() {
					M[i][j] = num
					continue
				}
				quo, err := PolyMVExactDiv(num, prevPivot)
				if err != nil {
					return nil, false
				}
				if !quo.Mul(prevPivot).Sub(num).IsZero() { // VERIFY the exact division.
					return nil, false
				}
				M[i][j] = quo
			}
		}
		prevPivot = M[k][k]
	}
	det := M[n-1][n-1]
	if sign < 0 {
		det = det.Neg()
	}
	return det, true
}

// ================================================================================
// Small guardrail/validation helpers.
// ================================================================================

// coeffsByVarVerified wraps polyMVCoeffsByVar with an independent structural check, because
// polyMVCoeffsByVar's own internal conversion (convertPolyMVToPolyOverField ->
// polyMVToPolyOverFieldByVar in trager.go) has a silent fallback: when the recursive conversion
// hits a malformed-structure error (a coefficient of v^k that itself still depends on v), the
// caller (integrate.go's convertPolyMVToPolyOverField) swallows the error and reports the WHOLE
// polynomial as a bare degree-0 constant coefficient -- i.e. exactly the "default an uncomputed
// value" failure this repo has been bitten by before (polyMVContentInVar has the same shape of
// bug, which is why the spec forbids using it directly). A consistent, well-formed *PolyMV built
// purely through this package's Add/Sub/Mul should never hit that branch, so
// polyMVDegreeInVarDirect (a plain structural walk, unable to hit the same fallback) should
// always agree with polyMVCoeffsByVar's reported degree; this check costs little and catches it
// if it ever does not.
func coeffsByVarVerified(p *PolyMV, v string) ([]*PolyMV, int, bool) {
	coeffs, deg, ok := polyMVCoeffsByVar(p, v)
	if !ok {
		return nil, 0, false
	}
	if polyMVDegreeInVarDirect(p, v) != deg {
		return nil, 0, false
	}
	return coeffs, deg, true
}

// polyMVDegreeInVarDirect computes the degree of p in v by a direct structural walk of the
// PolyMV tree (summing exponents along the path to any nested occurrence of v), independent of
// polyMVCoeffsByVar's PolyOverField-conversion route. Returns -1 for the zero polynomial.
func polyMVDegreeInVarDirect(p *PolyMV, v string) int {
	if p == nil || p.IsZero() {
		return -1
	}
	if p.Var == "" {
		return 0
	}
	best := -1
	for t := p.Head; t != nil; t = t.Next {
		sub := polyMVDegreeInVarDirect(t.Coeff, v)
		d := sub
		if p.Var == v {
			if sub < 0 {
				d = t.Exp
			} else {
				d = t.Exp + sub
			}
		}
		if d > best {
			best = d
		}
	}
	return best
}

// polyMVMaxCoeffBits returns the maximum bit length of any big.Rat numerator or denominator
// appearing anywhere in p (recursively). Used for the maxCoeffBits guardrail: the repo has
// learned that degree budgets do not bound work, coefficient BIT growth does (memory:
// "Degree budgets don't bound work").
func polyMVMaxCoeffBits(p *PolyMV) int {
	if p == nil || p.IsZero() {
		return 0
	}
	if p.Var == "" {
		if p.Const == nil {
			return 0
		}
		nb := p.Const.Num().BitLen()
		db := p.Const.Denom().BitLen()
		if nb > db {
			return nb
		}
		return db
	}
	max := 0
	for t := p.Head; t != nil; t = t.Next {
		if b := polyMVMaxCoeffBits(t.Coeff); b > max {
			max = b
		}
	}
	return max
}

// polyMVVarsSubset reports whether every variable appearing in p (recursively) is in `allowed`.
func polyMVVarsSubset(p *PolyMV, allowed map[string]bool) bool {
	if p == nil || p.IsZero() || p.Var == "" {
		return true
	}
	if !allowed[p.Var] {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !polyMVVarsSubset(t.Coeff, allowed) {
			return false
		}
	}
	return true
}

// polyMVOnlyVar reports whether p depends on no variable other than v (used after substituting
// away every lower variable in the lift step, to check "the result has no remaining variables").
func polyMVOnlyVar(p *PolyMV, v string) bool {
	if p == nil || p.IsZero() || p.Var == "" {
		return true
	}
	if p.Var != v {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !t.Coeff.IsConstant() {
			return false
		}
	}
	return true
}
