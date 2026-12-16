package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxSignFlipNormRadicals caps the number of degree-2 radicals for which the sum-of-radicals
// denominator is rationalized by the real sign-flip norm (Phase 2). The norm is a product over
// the 2^n sign vectors (Z/2)^n, so n is bounded to keep that finite product small.
const maxSignFlipNormRadicals = 3

// maxReformedCrossRadicalDegree bounds the polynomial degree of a REFORMED cross-term
// radical sqrt(∏_{i∈S} g_i) (|S| ≥ 2) that the radical-compositum decomposition will hand
// to the single-radical integrator. Above it the candidate declines (degrading to the
// generic algebraic integrator) rather than entering the slow high-genus single-radical
// path on a radical that was never in the input. Degree-4 reforms are fast and bounded
// (e.g. sqrt((1+x^2)(2+x^2)) ≈ 0.8s → non-elementary); degree-8 reforms are far too slow.
// See implementation_plan_fully_general_radical_compositum.md §4 Phase A option (a).
const maxReformedCrossRadicalDegree = 4

// monomialRadical describes a pure radical algebraic extension y, with y^d = g(x) (a binomial
// minimal polynomial y^d − g). d = 2 is the degree-2 (square-root) case; d ≥ 3 is the
// higher-degree monomial tower handled by the y^d=g generalization (Ferratica-u84t).
type monomialRadical struct {
	v string
	g *PolyMV
	d int
}

type kummerRouteDiagnostic struct {
	Status            string
	Reason            string
	RadicalDegrees    []int
	BasisDimension    int
	DenominatorKind   string
	DenominatorTerms  int
	HasHigherDegree   bool
	UsedKummerInverse bool
	Norm              string
}

const (
	kummerRouteStatusNotApplicable = "not_applicable"
	kummerRouteStatusAccepted      = "accepted"
	kummerRouteStatusDeclined      = "declined"
	// kummerRouteStatusCandidate: the rationalization succeeded and every decomposed piece
	// passed the cheap budgets, but the diagnostic did not attempt the per-piece integrations
	// (a diagnostic must be bounded; the real route decides acceptance).
	kummerRouteStatusCandidate = "candidate_pieces_not_attempted"
)

func monomialRadicalsFromField(field *DifferentialField) ([]monomialRadical, []string, string, bool) {
	if field == nil {
		return nil, nil, kummerReasonFieldBuildFailed, false
	}
	var rads []monomialRadical
	var radNames []string
	for _, ext := range field.Extensions {
		// Every extension must be a pure radical y^d = g(x) (binomial minimal polynomial
		// y^d - g, d >= 2). d = 2 is the square-root case; d >= 3 the higher-degree tower.
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.Var == "" || ext.MinimalPoly == nil {
			return nil, nil, kummerReasonUnsupportedRadicalTower, false
		}
		mpMV, okMP := ext.MinimalPoly.ToPolyMVOK()
		if !okMP {
			return nil, nil, kummerReasonUnsupportedRadicalTower, false
		}
		coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
		if !ok || deg < 2 || len(coeffs) != deg+1 {
			return nil, nil, kummerReasonUnsupportedRadicalTower, false
		}
		if coeffs[deg] == nil || !coeffs[deg].IsOne() {
			return nil, nil, kummerReasonUnsupportedRadicalTower, false
		}
		for k := 1; k < deg; k++ {
			if coeffs[k] != nil && !coeffs[k].IsZero() {
				return nil, nil, kummerReasonUnsupportedRadicalTower, false
			}
		}
		radicand := coeffs[0].Neg()

		// EXPERIMENTAL (hypothesis test, not yet frozen): an extension whose derivative is
		// identically zero is an algebraic CONSTANT, not a radical of the integration variable.
		//
		// This routine's contract (see the doc comment above) is a sum over "distinct, pure-x
		// radicands": it rationalises the compositum by summing over the sign-flip group
		// (Z/2)^n, which is the right move for radicals that genuinely vary with x. Applying it
		// to a constant radical such as sqrt(1+s^2) eliminates that constant from the field by
		// multiplying through by its conjugate -- turning a degree-1 pole denominator (x-a+c)
		// into the degree-2 norm (x-a)^2-(1+s^2), and thereby inflating everything downstream
		// that eliminates against the pole denominator. Constants belong in the coefficient
		// field, where D(c)=0 makes them inert, not in the radical-graded decomposition.
		//
		// The two tests are cross-checked against each other rather than either being trusted
		// alone: a zero derivative and an x-free radicand must agree. If they disagree the field
		// is not what this routine assumes, so it declines instead of guessing.
		zeroDeriv := false
		if field.DerivOp != nil {
			d := field.DerivOp.VarDeriv[ext.Var]
			zeroDeriv = d == nil || d.IsZero()
		}
		radicandUsesBase := field.BaseVar != "" && polyMVDependsOnVar(radicand, field.BaseVar)
		if zeroDeriv != !radicandUsesBase {
			return nil, nil, kummerReasonUnsupportedRadicalTower, false
		}
		if zeroDeriv {
			// Algebraic constant: leave it in the tower for the coefficient field to carry.
			continue
		}

		rads = append(rads, monomialRadical{v: ext.Var, g: radicand, d: deg})
		radNames = append(radNames, ext.Var)
	}
	for _, r := range rads {
		for _, name := range radNames {
			if polyMVDependsOnVar(r.g, name) {
				return nil, nil, kummerReasonRadicandDependsOnRadical, false
			}
		}
	}
	return rads, radNames, "", true
}

func diagnoseKummerRouteString(expr, variable string) kummerRouteDiagnostic {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return kummerRouteDiagnostic{Status: kummerRouteStatusNotApplicable, Reason: kummerReasonInvalidInput}
	}
	// Apply the same AST normalization the integration service applies before the pre-exact
	// candidates (tryStructuredPreExactOutcome), so the diagnosis reflects the decomposition
	// the REAL route sees. Without it, e.g. 1/((-1)/x^(1/3)+sqrt(x)) diagnoses as a
	// certificate-budget decline while the actual route (on the normalized form) integrates it.
	return diagnoseKummerRoute(normalizeIntegrationServiceAST(parsed, variable), variable)
}

func diagnoseKummerRoute(expr ast.Expr, variable string) kummerRouteDiagnostic {
	diag := kummerRouteDiagnostic{Status: kummerRouteStatusNotApplicable, Reason: kummerReasonInvalidInput}
	if expr == nil || variable == "" {
		return diag
	}
	if countRadicalOccurrences(expr) < 2 {
		diag.Reason = kummerReasonRadicalCountBelowThreshold
		return diag
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		diag.Reason = kummerReasonFieldBuildFailed
		return diag
	}
	rads, _, reason, ok := monomialRadicalsFromField(builder.Field)
	if !ok {
		diag.Reason = reason
		return diag
	}
	diag.RadicalDegrees = make([]int, len(rads))
	diag.BasisDimension = 1
	for i, r := range rads {
		diag.RadicalDegrees[i] = r.d
		diag.BasisDimension *= r.d
		if r.d != 2 {
			diag.HasHigherDegree = true
		}
	}
	if len(rads) < 2 {
		diag.Reason = kummerReasonRadicalCountBelowThreshold
		return diag
	}
	if rf.Num == nil || rf.Den == nil || rf.Den.IsZero() {
		diag.Status = kummerRouteStatusDeclined
		diag.Reason = kummerReasonZeroDenominator
		return diag
	}

	num := reduceRadicalsModTower(rf.Num, rads)
	den := reduceRadicalsModTower(rf.Den, rads)
	denBasis, ok := radicalTowerBasis(den, rads)
	if !ok {
		diag.Status = kummerRouteStatusDeclined
		diag.Reason = kummerReasonUnsupportedKummerBasisDecomposition
		return diag
	}
	var denTerms []radicalBasisComponent
	for _, c := range denBasis {
		if c.coeff != nil && !c.coeff.IsZero() {
			denTerms = append(denTerms, c)
		}
	}
	diag.DenominatorTerms = len(denTerms)
	switch {
	case len(denTerms) == 0:
		diag.Status = kummerRouteStatusDeclined
		diag.Reason = kummerReasonNoDenominatorTerms
		return diag
	case len(denTerms) == 1:
		diag.DenominatorKind = "monomial"
		if allPowersZero(denTerms[0].powers) {
			diag.DenominatorKind = "radical_free"
		}
		diag.Reason = kummerReasonMonomialDenominator
		return diag
	default:
		diag.DenominatorKind = "sum"
	}
	if !diag.HasHigherDegree {
		diag.Reason = kummerReasonDegree2SignFlipPath
		return diag
	}

	diag.UsedKummerInverse = true
	ratElem, norm, reason, ok := kummerRationalizeByInverseWithNorm(num, den, rads, variable)
	if norm != nil {
		diag.Norm = norm.String()
	}
	if !ok {
		diag.Status = kummerRouteStatusDeclined
		diag.Reason = reason
		return diag
	}
	reason, ok = classifyKummerElementPiecesDiagnostic(ratElem, rads, variable)
	if !ok {
		diag.Status = kummerRouteStatusDeclined
		diag.Reason = reason
		return diag
	}
	// Cheap budgets all passed. The diagnostic does NOT attempt the per-piece integrations
	// (that recursion is unbounded and hung ordinary trace-collecting calls); whether the
	// pieces integrate and certify is decided only on the real route.
	diag.Status = kummerRouteStatusCandidate
	diag.Reason = ""
	return diag
}

// tryIntegrateSeparableRadicalSum integrates rational combinations of several independent
// square-root radicals sqrt(g_1(x)), ..., sqrt(g_n(x)) (distinct, pure-x radicands) when
// the integrand decomposes additively as
//
//	a_0(x) + Σ_i a_i(x)·sqrt(g_i(x))
//
// with NO cross terms sqrt(g_i)·sqrt(g_j) (i≠j). Each sqrt(g_i) generates a distinct
// algebraic extension of Q(x), so by linearity of integration each single-radical piece is
// integrated in its own degree-2 field Q(x)(sqrt(g_i)) and the rational part in Q(x); the
// results are summed.
//
// This is the additive (radical-graded) decomposition of an integrand over a compositum of
// independent quadratic extensions. It avoids constructing and integrating over the full
// degree-2^n compositum curve (Riemann-Roch on a high-genus model), which is astronomically
// expensive and effectively hangs — e.g. the constructed integrand
// 1/2*(-2*sqrt(1+x^3)+5*x^4*sqrt(1+x^3)-3*x^2*sqrt(1-2*x+x^5))/(sqrt(1+x^3)*sqrt(1-2*x+x^5)),
// whose primitive is sqrt(1-2*x+x^5) - sqrt(1+x^3).
//
// If the integrand genuinely mixes two radicals (a nonzero sqrt(g_i)·sqrt(g_j) component),
// the decomposition is not valid and the routine declines, leaving the compositum to the
// general algebraic integrator.
func tryIntegrateSeparableRadicalSum(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	// Cheap syntactic gate: need at least two radical occurrences before building a field.
	if countRadicalOccurrences(expr) < 2 {
		return "", false
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		return "", false
	}
	field := builder.Field

	rads, radNames, _, okRadicals := monomialRadicalsFromField(field)
	if !okRadicals {
		return "", false
	}
	if len(rads) < 2 {
		return "", false
	}

	num := rf.Num
	den := rf.Den
	if num == nil || den == nil || den.IsZero() {
		return "", false
	}

	// Rationalize the denominator so it becomes radical-free, reducing modulo the tower y_i^{d_i}=g_i.
	num = reduceRadicalsModTower(num, rads)
	den = reduceRadicalsModTower(den, rads)
	denBasis, okd := radicalTowerBasis(den, rads)
	if !okd {
		return "", false
	}
	denTerms := make([]radicalBasisComponent, 0, len(denBasis))
	for _, c := range denBasis {
		if c.coeff != nil && !c.coeff.IsZero() {
			denTerms = append(denTerms, c)
		}
	}
	switch {
	case len(denTerms) == 0:
		return "", false
	case len(denTerms) == 1:
		// Monomial denominator c(x)·∏_i y_i^{k_i}: multiply num/den by ∏_i y_i^{d_i−k_i} so each
		// y_i reaches a full power d_i and reduces to g_i; den becomes c(x)·∏ g_i^{...} (radical-free).
		clear := polyOne
		for i, k := range denTerms[0].powers {
			if k > 0 {
				clear = clear.Mul(NewPolyMVTerm(rads[i].v, rads[i].d-k))
			}
		}
		num = reduceRadicalsModTower(num.Mul(clear), rads)
		den = reduceRadicalsModTower(den.Mul(clear), rads)
	default:
		// Sum-of-radicals denominator. For an all-degree-2 tower this rationalizes by the REAL
		// sign-flip norm (Phase 2). If any degree ≥ 3 radical is present, first try the Q(x)-only
		// Kummer basis inverse D*E=1 (Ferratica-gyl2 A2): this avoids cyclotomic roots of
		// unity and accepts only after exact in-basis inverse certification. If any decomposed piece
		// fails to integrate/certify, decline so the existing never-hang guard remains authoritative.
		hasHigherDegreeRadical := false
		for _, r := range rads {
			if r.d != 2 {
				hasHigherDegreeRadical = true
				break
			}
		}
		if hasHigherDegreeRadical {
			// The Kummer basis route is Q(x)-only by design (ARCHITECTURE.md, kummer_compositum.go).
			// Over K = Q(params) its per-piece integrations (Euler substitution into rational Hermite
			// reduction) have no bound: once Brown's gcd let the independence check pass for
			// 1/(((a+b*x)^(1/3)+sqrt(c+d*x))*sqrt(e+f*x)), the route ran for minutes where it used to
			// decline at once (Ferratica-vz4t). Enforce the documented scope; symbolic
			// coefficients go on to the Trager App. A.1 compositum routes.
			if kummerInputsHaveSymbolicCoefficients(num, den, rads, variable) {
				return "", false
			}
			ratElem, _, ok := kummerRationalizeByInverse(num, den, rads, variable)
			if !ok {
				return "", false
			}
			return integrateKummerElementPieces(ratElem, rads, expr, variable)
		}
		if len(rads) > maxSignFlipNormRadicals {
			return "", false
		}
		mult := signFlipNormMultiplier(den, rads, radNames)
		if mult == nil || mult.IsZero() {
			return "", false
		}
		num = reduceRadicalsModTower(num.Mul(mult), rads)
		den = reduceRadicalsModTower(den.Mul(mult), rads)
	}
	for _, r := range rads {
		if polyMVDependsOnVar(den, r.v) {
			return "", false
		}
	}
	if den.IsZero() {
		return "", false
	}

	// Full radical-graded basis decomposition: num = Σ a_K(x)·∏_i y_i^{k_i} over all power vectors
	// K with 0 ≤ k_i < d_i. Each basis monomial reforms to a single radical M^{1/D}, integrated in
	// its own single-radical field by Q(x)-linearity (Ferratica-u84t, generalizing the
	// degree-2 sign-graded basis).
	basis, ok := radicalTowerBasis(num, rads)
	if !ok {
		return "", false
	}

	denRF := NewRationalFunc(den, polyOne)
	var pieces []string
	var pieceIntegrands, pieceResults []string
	integratePiece := func(integrandStr string) bool {
		res, ierr := integrateStringSentinel(integrandStr, variable, NoOpTracer{})
		if ierr != nil {
			return false
		}
		if strings.TrimSpace(res) == "" || strings.Contains(strings.ToLower(res), "non-elementary") {
			return false
		}
		pieces = append(pieces, "("+res+")")
		pieceIntegrands = append(pieceIntegrands, integrandStr)
		pieceResults = append(pieceResults, res)
		return true
	}

	for _, comp := range basis {
		if comp.coeff == nil || comp.coeff.IsZero() {
			continue
		}
		coeff := NewRationalFunc(comp.coeff, polyOne).Div(denRF).Simplify()
		// Active radicals and their degree lcm D.
		active := 0
		D := 1
		for i, k := range comp.powers {
			if k > 0 {
				active++
				D = lcmInt(D, rads[i].d)
			}
		}
		if active == 0 {
			// Radical-free (rational) part.
			if !integratePiece("(" + coeff.String() + ")") {
				return "", false
			}
			continue
		}
		if active >= 2 {
			// A cross term ∏ y_i^{k_i} with two or more radicals: re-forming it as the single
			// radical M^{1/D}, M = ∏ g_i^{k_i·D/d_i}, moves the branch (sqrt(x)*sqrt(x+1) is
			// -sqrt(x^2+x) for x < -1; sqrt(2x)*sqrt(x) = sqrt(2)*x but sqrt(2x^2) = sqrt(2)*|x|),
			// and each piece is then certified against the re-formed radical, not the original
			// product. Decline: the exact core's compositum split (Trager App. A.1) integrates
			// the same monomial term in an isomorphic simple radical field and pushes the result
			// forward as the product of the ORIGINAL generators.
			return "", false
		}
		// Reform ∏_i y_i^{k_i} (with y_i = g_i^{1/d_i}) into the single radical M^{1/D},
		// M = ∏_i g_i^{k_i·D/d_i}, so y_i^{k_i} = g_i^{k_i/d_i} = (g_i^{k_i·D/d_i})^{1/D}.
		mk := polyOne
		for i, k := range comp.powers {
			if k > 0 {
				mk = mk.Mul(polyMVPow(rads[i].g, k*D/rads[i].d))
			}
		}
		// Genus/degree gate on REFORMED cross-term radicals (≥ 2 active). The product radical
		// M^{1/D} is NOT present in the input; for high genus it is astronomically slow in the
		// single-radical integrator and these cross terms are essentially always non-elementary —
		// decline so the candidate degrades to the generic integrator rather than stalling. Single
		// active radicals (the user's ORIGINAL radicals, to a power) are not gated.
		if active >= 2 && polyMVDegreeInVar(mk, variable) > maxReformedCrossRadicalDegree {
			return "", false
		}
		radStr := reformedPieceRadicalString(mk, D, variable)
		if !integratePiece("(" + coeff.String() + ")*" + radStr) {
			return "", false
		}
	}
	if len(pieces) == 0 {
		return "0", true
	}

	answer := strings.Join(pieces, " + ")
	// Certify the assembled primitive. The radical-graded decomposition is an EXACT algebraic
	// identity by construction — radicalTowerBasis exactly splits num, and the rationalization
	// multiplies num and den by the same nonzero factor so num/den equals the original integrand in
	// the field — therefore Σ (piece integrands) = original integrand exactly. So it suffices to
	// certify each piece F_k = ∫ a_k·M_k^{1/D}. Prefer an EXACT per-piece in-field check
	// (Ferratica-0sh1): each piece is a SINGLE radical, so its VerifyByDifferentiation is
	// bounded (no degree-2^n compositum blow-up — that is why the compositum-level symbolic verifier
	// must be avoided, not the per-piece one). Fall back to the branch-safe numeric finite difference
	// only when a piece is in the 0965 inverse-trig/log-over-degree-≥3-radical hang regime or the
	// symbolic verifier skips it.
	if !separableRadicalPiecesExactlyVerify(pieceIntegrands, pieceResults, variable) {
		if !separableRadicalNumericallyVerifies(answer, expr, variable) {
			return "", false
		}
	}
	return answer, true
}

func integrateKummerElementPieces(elem *kummerElement, rads []monomialRadical, expr ast.Expr, variable string) (string, bool) {
	answer, _, ok := integrateKummerElementPiecesWithReason(elem, rads, expr, variable)
	return answer, ok
}

func integrateKummerElementPiecesWithReason(elem *kummerElement, rads []monomialRadical, expr ast.Expr, variable string) (string, string, bool) {
	return integrateKummerElementPiecesCore(elem, rads, expr, variable, true)
}

// classifyKummerElementPiecesDiagnostic is the DRY-RUN used by the trace diagnostic
// (diagnoseKummerRoute): it runs only the cheap shape/budget classification of the decomposed
// pieces (cross-radical degree budget, single-radical certificate budget) and NEVER recursively
// invokes IntegrateString. The diagnostic previously shared the real piece integrator, which
// recursed into the full pipeline per piece — on 1/(-x^(-1/3)+sqrt(x)) that sub-integration hung
// in the Phase-4 dense solve, so an ordinary (trace-collecting) call never returned. A diagnostic
// must be bounded; whether the pieces actually integrate is only decided on the real route.
func classifyKummerElementPiecesDiagnostic(elem *kummerElement, rads []monomialRadical, variable string) (string, bool) {
	_, reason, ok := integrateKummerElementPiecesCore(elem, rads, nil, variable, false)
	return reason, ok
}

func integrateKummerElementPiecesCore(elem *kummerElement, rads []monomialRadical, expr ast.Expr, variable string, attempt bool) (string, string, bool) {
	if elem == nil || len(elem.terms) == 0 {
		return "", kummerReasonEmptyKummerDecomposition, false
	}
	var pieces []string
	var pieceIntegrands, pieceResults []string
	var pieceTheoremCertified []bool
	integratePiece := func(integrandStr string) bool {
		if !attempt {
			// Dry run (diagnostic): the piece passed every cheap budget; do not recurse.
			return true
		}
		out, ierr := IntegrateExpr(integrandStr, variable, nil)
		if ierr != nil || out == nil {
			return false
		}
		res := out.Formatted
		if strings.TrimSpace(res) == "" || strings.Contains(strings.ToLower(res), "non-elementary") {
			return false
		}
		// A piece is theorem-certified when it came back from a COMPLETE decision procedure:
		// the exact rational core, or the lcm-radical-basevar route (an exact rational
		// substitution + the rational core, Trager Appendix A.1). Such results may be in the
		// compact root-sum form Σ_{z:P(z)=0}(...), which neither the string differentiation
		// verifier nor the numeric evaluator can read — the certificate IS the acceptance
		// basis, exactly as when the service returns those forms at top level.
		certified := out.Certificate != nil &&
			(out.Certificate.Method == "lcm-radical-basevar" || out.Certificate.Method == "rational-base-case")
		pieces = append(pieces, "("+res+")")
		pieceIntegrands = append(pieceIntegrands, integrandStr)
		pieceResults = append(pieceResults, res)
		pieceTheoremCertified = append(pieceTheoremCertified, certified)
		return true
	}

	for _, powers := range kummerBasisPowers(rads) {
		coeff := elem.coeff(powers).Simplify()
		if coeff == nil || coeff.IsZero() {
			continue
		}
		active := 0
		D := 1
		for i, k := range powers {
			if k > 0 {
				active++
				D = lcmInt(D, rads[i].d)
			}
		}
		if active == 0 {
			if !integratePiece("(" + coeff.String() + ")") {
				return "", kummerReasonRationalPieceNotIntegrated, false
			}
			continue
		}
		mk := polyOne
		for i, k := range powers {
			if k > 0 {
				mk = mk.Mul(polyMVPow(rads[i].g, k*D/rads[i].d))
			}
		}
		// Complete-certificate radicands are exempt from the piece budgets below: pure
		// powers x^m (lcm-radical-basevar route, Trager A.1) and shifted linear powers
		// (x-a)^m (the genus-0 shifted-linear-power route, plan R1.2) both reduce the piece
		// to a RATIONAL integral by an exact substitution, so the recursion is a bounded
		// complete decision procedure, not the expensive algebraic integrator.
		mkHasCompleteCertificate := polyMVIsPureVarPower(mk, variable)
		if !mkHasCompleteCertificate {
			if _, _, okShift := polyMVIsShiftedLinearPower(mk, variable); okShift {
				mkHasCompleteCertificate = true
			}
		}
		if active >= 2 && polyMVDegreeInVar(mk, variable) > maxReformedCrossRadicalDegree &&
			!mkHasCompleteCertificate {
			// The cross-radical degree gate protects against high-genus single-radical
			// integration of radicals that were never in the input.
			return "", kummerReasonCrossRadicalDegreeBudget, false
		}
		if D >= 3 && coeff.Den != nil && !coeff.Den.IsOne() && !mkHasCompleteCertificate {
			// A3 certified-decline budget: after Kummer rationalization, pieces like
			// R(x)*(g(x))^(1/3) with nontrivial rational denominator routinely route into the
			// expensive single-radical algebraic integrator. Until the single-radical side has a
			// theorem certificate for this shape, decline before calling it. The exact inverse is
			// still available to diagnostics/tests; integration acceptance remains certificate-only.
			//
			// EXCEPTION (monomial radicands): when the reformed radicand M is a pure power x^m,
			// the piece R(x)*(x^m)^(1/D) is exactly the family the lcm-radical-basevar route
			// (Trager Appendix A.1) decides COMPLETELY via the rational substitution u=x^(1/D'),
			// so the recursion below is a bounded theorem-certified path, not the expensive
			// algebraic integrator (Ferratica-gyl2 A3 expansion).
			return "", kummerReasonSingleRadicalDenominatorCertBudget, false
		}
		radStr := reformedPieceRadicalString(mk, D, variable)
		if !integratePiece("(" + coeff.String() + ")*" + radStr) {
			return "", kummerReasonSingleRadicalPieceNotIntegrated, false
		}
	}
	if !attempt {
		// Dry run: every piece passed the cheap budgets; nothing was integrated or verified.
		return "", "", true
	}
	if len(pieces) == 0 {
		return "0", "", true
	}
	answer := strings.Join(pieces, " + ")
	// Pieces from complete decision procedures carry their own certificate; every remaining
	// piece must be verified individually — exactly by differentiation when the result is small
	// enough for the symbolic verifier (large explicit root expansions make it grind for
	// minutes), otherwise by the branch-safe per-piece numeric finite difference. The
	// decomposition identity is exact by construction, so per-piece certificates certify the
	// sum. (A whole-answer numeric fallback is useless here: certified pieces may be in the
	// compact root-sum form the numeric evaluator cannot read.)
	for i := range pieceResults {
		if i < len(pieceTheoremCertified) && pieceTheoremCertified[i] {
			continue
		}
		if len(pieceResults[i]) <= 1000 {
			if ver := VerifyByDifferentiation(pieceIntegrands[i], pieceResults[i], variable); ver.AcceptsUnskipped() {
				continue
			}
		}
		parsedPiece, errs := parser.Parse(pieceIntegrands[i])
		if len(errs) > 0 || parsedPiece == nil {
			return "", kummerReasonKummerPieceCertificationFailed, false
		}
		if !separableRadicalNumericallyVerifies(pieceResults[i], parsedPiece, variable) {
			return "", kummerReasonKummerPieceCertificationFailed, false
		}
	}
	return answer, "", true
}

// separableRadicalPiecesExactlyVerify exactly certifies each decomposed piece F_k = ∫ a_k·M_k^{1/D}
// by symbolic differentiation in its own SINGLE-radical field (Ferratica-0sh1): it requires
// VerifyByDifferentiation(integrand_k, F_k) to return a non-skipped Valid result for every piece.
// Because each piece lives in one radical extension Q(x)(M_k^{1/D}), this differentiate-and-reduce
// is bounded (unlike the degree-2^n compositum the service verifier skips on). Pieces whose
// primitive is in the inverse-trig/log-over-degree-≥3-radical hang regime (Ferratica-0965)
// are NOT symbolically verified here (that path blows up); the caller certifies those by the
// branch-safe numeric finite difference instead. Returns true only if EVERY piece is exactly
// certified; false otherwise (the caller then falls back to numeric verification).
func separableRadicalPiecesExactlyVerify(integrands, results []string, variable string) bool {
	if len(integrands) != len(results) || len(results) == 0 {
		return false
	}
	for i := range results {
		resAST, errs := parser.Parse(results[i])
		if len(errs) > 0 || resAST == nil {
			return false
		}
		if resultHasTranscendentalOverHighDegreeRadical(resAST, variable) {
			return false // 0965 hang regime: defer to the numeric fallback
		}
		ver := VerifyByDifferentiation(integrands[i], results[i], variable)
		if !ver.AcceptsUnskipped() {
			return false
		}
	}
	return true
}

// polyMVCoeffsByVar returns the coefficients of p as a polynomial in v (index = power of v),
// correctly handling the case where v is not p's outermost variable. Each coefficient is a
// PolyMV; ok is false if any coefficient carries a genuine denominator in v (not a polynomial).
func polyMVCoeffsByVar(p *PolyMV, v string) ([]*PolyMV, int, bool) {
	pof := convertPolyMVToPolyOverField(p, v)
	if pof == nil {
		return []*PolyMV{polyZero}, 0, true
	}
	deg := pof.Degree()
	if deg < 0 {
		return []*PolyMV{polyZero}, 0, true
	}
	coeffs := make([]*PolyMV, deg+1)
	for i := range coeffs {
		coeffs[i] = polyZero
	}
	asPoly := func(c *RationalFunc) (*PolyMV, bool) {
		if c == nil || c.IsZero() {
			return polyZero, true
		}
		if c.Den == nil || !c.Den.IsOne() {
			return nil, false
		}
		return c.Num, true
	}
	if c, ok := asPoly(pof.Const); ok {
		coeffs[0] = c
	} else {
		return nil, 0, false
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, 0, false
		}
		c, ok := asPoly(t.Coeff)
		if !ok {
			return nil, 0, false
		}
		coeffs[t.Exp] = c
	}
	return coeffs, deg, true
}

// polyMVIsPureVarPower reports whether p is exactly x^m (unit coefficient) for the given
// variable and some m >= 1 — the monomial-radicand shape for which the reformed Kummer piece
// R(x)*(x^m)^(1/D) has a complete decision procedure via the lcm-radical-basevar substitution.
// Coefficients other than 1 are excluded because that route only recognizes pure powers of the
// bare variable.
func polyMVIsPureVarPower(p *PolyMV, variable string) bool {
	if p == nil || p.IsZero() || variable == "" {
		return false
	}
	deg := polyMVDegreeInVar(p, variable)
	if deg < 1 {
		return false
	}
	return p.Sub(NewPolyMVTerm(variable, deg)).IsZero()
}

// reduceRadicalsModTower reduces p modulo y_i^{d_i} = g_i for every radical, leaving each radical
// variable to degree at most d_i − 1 (the canonical basis range 0 ≤ k_i < d_i).
func reduceRadicalsModTower(p *PolyMV, rads []monomialRadical) *PolyMV {
	res := p
	for _, r := range rads {
		res = reduceModRadicalPower(res, r.v, r.g, r.d)
	}
	return res
}

// flipRadicalSign returns σ(p) where σ is the field automorphism y_var -> -y_var (it
// multiplies every odd power of y_var by -1). Used to build the real sign-flip conjugates
// for the degree-2 denominator norm (Phase 2).
func flipRadicalSign(p *PolyMV, yVar string) *PolyMV {
	coeffs, deg, ok := polyMVCoeffsByVar(p, yVar)
	if !ok || deg < 1 {
		return p
	}
	res := polyZero
	for k, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		term := c
		if k > 0 {
			term = term.Mul(NewPolyMVTerm(yVar, k))
		}
		if k%2 == 1 {
			term = term.Neg()
		}
		res = res.Add(term)
	}
	return res
}

// signFlipNormMultiplier returns the product over all NONTRIVIAL sign vectors s ∈ {±1}^n
// (s ≠ all-+1) of σ_s(den), where σ_s flips y_i -> -y_i wherever s_i = -1. Multiplying num/den
// by this turns den into the full field norm ∏_{all s} σ_s(den), which is invariant under every
// sign flip and therefore radical-free in Q(x). It reduces mod y_i^2 - g_i at each step to stay
// multilinear. n is small (≤ maxSignFlipNormRadicals), so the 2^n - 1 product is bounded.
func signFlipNormMultiplier(den *PolyMV, rads []monomialRadical, radNames []string) *PolyMV {
	n := len(radNames)
	if n == 0 {
		return polyOne
	}
	result := polyOne
	for mask := 1; mask < (1 << n); mask++ {
		conj := den
		for i := 0; i < n; i++ {
			if mask&(1<<uint(i)) != 0 {
				conj = flipRadicalSign(conj, radNames[i])
			}
		}
		result = reduceRadicalsModTower(result.Mul(conj), rads)
	}
	return result
}

// reduceModQuadraticRadical reduces p modulo y^2 = g (the degree-2 special case of
// reduceModRadicalPower); retained for the Euler quadratic-radical candidate.
func reduceModQuadraticRadical(p *PolyMV, yVar string, g *PolyMV) *PolyMV {
	return reduceModRadicalPower(p, yVar, g, 2)
}

// reduceModRadicalPower reduces p modulo y^d = g: every power y^k (k ≥ d) is rewritten as
// g^{k/d}·y^{k mod d}, leaving y to degree < d. (For d = 2 this is the y^2 = g reduction.)
func reduceModRadicalPower(p *PolyMV, yVar string, g *PolyMV, d int) *PolyMV {
	coeffs, deg, ok := polyMVCoeffsByVar(p, yVar)
	if !ok || deg < d || d < 1 {
		return p
	}
	// Accumulate reduced coefficients per residue class r = k mod d.
	residue := make([]*PolyMV, d)
	for r := range residue {
		residue[r] = polyZero
	}
	for k, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		term := c.Mul(polyMVPow(g, k/d))
		r := k % d
		residue[r] = residue[r].Add(term)
	}
	res := residue[0]
	for r := 1; r < d; r++ {
		if residue[r] != nil && !residue[r].IsZero() {
			res = res.Add(residue[r].Mul(NewPolyMVTerm(yVar, r)))
		}
	}
	return res
}

// radicalBasisComponent is one term of the radical-graded decomposition: a base-field
// coefficient a(x) multiplying the basis monomial ∏_i y_i^{powers[i]} (0 ≤ powers[i] < d_i),
// where powers is indexed parallel to the rads slice.
type radicalBasisComponent struct {
	powers []int
	coeff  *PolyMV
}

// radicalTowerBasis decomposes a polynomial that has been reduced modulo the radical tower
// (each y_i to degree < d_i) into its full radical-graded basis: a list of
// (powers, coefficient) components, one per distinct basis monomial ∏ y_i^{k_i}. Each component's
// coefficient lies in the base field Q(x). The all-zero-powers component is the radical-free
// (rational) part. ok=false if any coefficient still depends on a radical (input was not actually
// reduced mod the tower). This generalizes the degree-2 sign-graded basis to mixed/higher degrees
// (Ferratica-u84t): each basis monomial reforms to a single radical M^{1/D}, integrated by
// Q(x)-linearity.
func radicalTowerBasis(p *PolyMV, rads []monomialRadical) ([]radicalBasisComponent, bool) {
	bykey := map[string]*radicalBasisComponent{}
	order := []string{}
	var rec func(cur *PolyMV, idx int, powers []int) bool
	rec = func(cur *PolyMV, idx int, powers []int) bool {
		if cur == nil || cur.IsZero() {
			return true
		}
		if idx == len(rads) {
			for _, r := range rads {
				if polyMVDependsOnVar(cur, r.v) {
					return false
				}
			}
			key := powersKey(powers)
			if c, ok := bykey[key]; ok {
				c.coeff = c.coeff.Add(cur)
			} else {
				cp := append([]int(nil), powers...)
				bykey[key] = &radicalBasisComponent{powers: cp, coeff: cur}
				order = append(order, key)
			}
			return true
		}
		r := rads[idx]
		coeffs, deg, ok := polyMVCoeffsByVar(cur, r.v)
		if !ok || deg >= r.d {
			return false // not reduced mod y^d−g for this radical
		}
		for k := 0; k <= deg && k < len(coeffs); k++ {
			if coeffs[k] == nil || coeffs[k].IsZero() {
				continue
			}
			powers[idx] = k
			if !rec(coeffs[k], idx+1, powers) {
				return false
			}
		}
		powers[idx] = 0
		return true
	}
	if !rec(p, 0, make([]int, len(rads))) {
		return nil, false
	}
	// Deterministic order (sorted by key).
	sort.Strings(order)
	out := make([]radicalBasisComponent, 0, len(order))
	for _, k := range order {
		out = append(out, *bykey[k])
	}
	return out, true
}

// powersKey renders a powers vector as a deterministic, sortable string key.
func powersKey(powers []int) string {
	parts := make([]string, len(powers))
	for i, p := range powers {
		parts[i] = strconv.Itoa(p)
	}
	return strings.Join(parts, ",")
}

// countRadicalOccurrences counts sqrt(...) calls and fractional (non-integer) powers.
func countRadicalOccurrences(expr ast.Expr) int {
	n := 0
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch t := e.(type) {
		case *ast.CallExpr:
			if t != nil && t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") {
				n++
			}
			if t != nil {
				for _, a := range t.Args {
					walk(a)
				}
			}
		case *ast.BinaryExpr:
			if t != nil {
				if t.Op == ast.BinaryPow {
					if r, ok := evalNumericRationalConstant(t.Right); ok && r != nil && !r.IsInt() {
						n++
					}
				}
				walk(t.Left)
				walk(t.Right)
			}
		case *ast.UnaryExpr:
			if t != nil {
				walk(t.Expr)
			}
		}
	}
	walk(expr)
	return n
}

// separableRadicalNumericallyVerifies checks d/dx(answer) ≈ integrand by centered finite
// differences at sample points, binding non-integration symbols to fixed constants and
// skipping points where a radicand is negative (the form is real only where g_i ≥ 0).
func separableRadicalNumericallyVerifies(answer string, integrand ast.Expr, variable string) bool {
	ansAST, errs := parser.Parse(answer)
	if len(errs) > 0 || ansAST == nil {
		return false
	}
	consts := map[string]float64{"a": 1.3, "b": 0.7, "c": 2.1, "d": 1.9}
	const h = 1e-6
	samples := []float64{0.3, -0.5, 0.1, -0.8}
	checked := 0
	for _, x0 := range samples {
		bp := cloneFloatBindings(consts)
		bm := cloneFloatBindings(consts)
		bz := cloneFloatBindings(consts)
		bp[variable] = x0 + h
		bm[variable] = x0 - h
		bz[variable] = x0
		fp, e1 := evalNumericExprFloat64(ansAST, bp)
		fm, e2 := evalNumericExprFloat64(ansAST, bm)
		g, e3 := evalNumericExprFloat64(integrand, bz)
		if e1 != nil || e2 != nil || e3 != nil {
			continue
		}
		deriv := (fp - fm) / (2 * h)
		if math.IsNaN(deriv) || math.IsNaN(g) {
			continue
		}
		if math.Abs(deriv-g) > 1e-3*(1+math.Abs(g)) {
			return false
		}
		checked++
	}
	if checked > 0 {
		return true
	}
	// Real-valued sampling was inconclusive at every point: the assembled primitive of a
	// rationalized sum-of-radicals integrand routinely contains log((sqrt-1)/(sqrt+1))-style
	// sub-terms whose ARGUMENT is negative on part of the real domain — the total primitive is
	// real, but a real-only evaluator returns NaN there. Fall back to a complex finite
	// difference on the principal branch (consistent across x±h), which checks the identity
	// d/dx(answer) = integrand without tripping on the branch cuts of the individual logs.
	return radicalSumComplexFDVerifies(ansAST, integrand)
}

// cevalRadicalSum evaluates an AST over the complex plane (x bound to a complex value),
// covering the operators and elementary functions that appear in primitives of rationalized
// sum-of-radical integrands (sqrt, log, the inverse-trig family). Principal branches are used
// consistently so a centered finite difference is valid wherever the perturbation x±h does not
// straddle a branch cut. An exactly-zero imaginary part is read as +0 at every node
// (Ferratica-6vntl, rsCanon), so a negated constant on the cut takes its principal value:
// float64 negation gives -1 as (-1, -0), and math/cmplx would read Sqrt(-1-0i) = -i.
func cevalRadicalSum(e ast.Expr, x complex128) (complex128, bool) {
	v, ok := cevalRadicalSumNode(e, x)
	return rsCanon(v), ok
}

func cevalRadicalSumNode(e ast.Expr, x complex128) (complex128, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return complex(f, 0), true
	case *ast.ComplexLiteral:
		if n == nil {
			return 0, false
		}
		realPart, imagPart := 0.0, 0.0
		if n.Real != nil {
			realPart, _ = n.Real.Float64()
		}
		if n.Imag != nil {
			imagPart, _ = n.Imag.Float64()
		}
		return complex(realPart, imagPart), true
	case *ast.Symbol:
		switch n.Name {
		case "x":
			return x, true
		case "i", "I":
			return complex(0, 1), true
		case "pi":
			return complex(math.Pi, 0), true
		case "e":
			return complex(math.E, 0), true
		}
		return 0, false
	case *ast.UnaryExpr:
		v, ok := cevalRadicalSum(n.Expr, x)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	case *ast.BinaryExpr:
		l, o1 := cevalRadicalSum(n.Left, x)
		r, o2 := cevalRadicalSum(n.Right, x)
		if !o1 || !o2 {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l + r, true
		case ast.BinarySub:
			return l - r, true
		case ast.BinaryMul:
			return l * r, true
		case ast.BinaryDiv:
			return l / r, true
		case ast.BinaryPow:
			return cmplxPowExactPhase(l, r), true
		}
		return 0, false
	case *ast.CallExpr:
		if len(n.Args) != 1 || n.Callee == nil {
			return 0, false
		}
		a, ok := cevalRadicalSum(n.Args[0], x)
		if !ok {
			return 0, false
		}
		switch n.Callee.Name {
		case "sqrt":
			return cmplx.Sqrt(a), true
		case "cbrt":
			return cmplx.Pow(a, complex(1.0/3.0, 0)), true
		case "exp":
			return cmplx.Exp(a), true
		case "log", "ln":
			return cmplx.Log(a), true
		case "arctan", "atan":
			return cmplxInverseValue("atan", a), true
		case "arcsin", "asin":
			return cmplxInverseValue("asin", a), true
		case "arccos", "acos":
			return cmplxInverseValue("acos", a), true
		case "arctanh", "atanh":
			return cmplxInverseValue("atanh", a), true
		case "sin":
			return cmplx.Sin(a), true
		case "cos":
			return cmplx.Cos(a), true
		case "tan":
			c := cmplx.Cos(a)
			if c == 0 {
				return 0, false
			}
			return cmplx.Sin(a) / c, true
		case "cot":
			s := cmplx.Sin(a)
			if s == 0 {
				return 0, false
			}
			return cmplx.Cos(a) / s, true
		case "sec":
			c := cmplx.Cos(a)
			if c == 0 {
				return 0, false
			}
			return 1 / c, true
		case "csc":
			s := cmplx.Sin(a)
			if s == 0 {
				return 0, false
			}
			return 1 / s, true
		}
		return 0, false
	}
	return 0, false
}

// algebraicRadicalResultDefinitivelyWrong reports whether a formatted primitive provably fails
// to differentiate back to the integrand, using a branch-safe complex finite difference.
//
// Motivation (Ferratica-uukm Phase 3, the 2pjs doctrine): the generic algebraic
// Rothstein-Trager / parallel-Risch closure path can emit a WRONG closed form for a radical
// compositum — e.g. 1/((1+x)^(1/3)+x^(1/3)) ships a bogus sum of log(cbrt(x)+const) terms with
// no (1+x) dependence at all (it is non-elementary; the (x^2+x)^(1/3) cross-term is an abelian
// integral). The service-layer symbolic verifier SKIPS over the algebraic tower, so the wrong
// answer ships unflagged. This guard is the independent numeric check the doctrine requires.
//
// SAFETY — it must NEVER reject a correct primitive. The identity D(P)=f is a function-field
// identity that holds branch-independently when BOTH sides are evaluated on the same principal
// branch away from branch cuts; a correct P therefore matches f (≈1e-6) at essentially every
// sample. The guard rejects ONLY on a strong, unanimous signal: at least 4 sample points where
// both the integrand and the centered finite difference of P evaluate finitely, AND every such
// point shows a relative error above a large threshold (a correct answer never does). Results the
// limited evaluator cannot evaluate (Hypergeometric / RootSum / Σ / abs / unknown calls) yield
// too few evaluable points and are left alone. Only engages for the variable "x" (the evaluator's
// bound variable).
//
// It samples ONLY the real axis and requires a STRICT unanimous mismatch. Off-axis sampling was
// tried (Ferratica-sz0s) but is unsafe: a CORRECT primitive's branch convention (verified on
// the real line) can have a complex continuation that disagrees with the evaluator's principal branch
// off the real axis, so off-axis mismatch does not imply wrongness — it false-rejected correct trig
// and algebraic primitives.
//
// The sz0s family — where a wrong form (e.g. 2*sqrt(x+1)/cbrt(x^2+1) vs 1/((1+x^2)^(1/3)*(1+x)^(1/2)))
// near-matched the integrand at isolated points near a singularity (x≈−0.29, −0.66) and broke
// unanimity — is caught not by relaxing unanimity but by TIGHTENING the mismatch threshold from
// 0.25·(1+|g|) to 0.05·(1+|g|). Those near-matches only slipped under the lenient threshold because
// it grows with |g|, which is large near a pole; at 0.05 the wrong form misses unanimously. A correct
// primitive matches to ~1e-9 at every non-branch-cut real sample — orders of magnitude below 0.05 —
// so strict unanimity is never reached by a correct form (preserving the no-false-reject guarantee).
func algebraicRadicalResultDefinitivelyWrong(resultStr string, integrand ast.Expr, variable string) bool {
	if variable != "x" || integrand == nil {
		return false
	}
	// Scope: this is the RADICAL-compositum wrong-answer guard. Only engage for integrands that
	// actually contain a radical (sqrt / fractional power) — the family it was built for. This keeps
	// the tight 0.05 mismatch threshold (needed to catch wrong forms that near-match near a
	// singularity, e.g. sz0s) away from non-radical results, where unrelated engine inaccuracies the
	// authoritative symbolic verifier accepts (e.g. a cos((-4)*x)-sign trig product-to-sum) must not
	// be second-guessed by this numeric guard. Non-radical correctness is the symbolic verifier's job.
	if countRadicalOccurrences(integrand) == 0 {
		return false
	}
	ansAST, errs := parser.Parse(resultStr)
	if len(errs) > 0 || ansAST == nil {
		return false
	}
	const h = 1e-6
	samples := []complex128{0.37, 0.83, 1.41, 2.18, -0.29, 3.05, 0.61, 1.77, 0.13, 2.71, -0.66, 1.05}
	evaluable, wrong, severe := 0, 0, 0
	for _, x := range samples {
		fp, o1 := cevalRadicalSum(ansAST, x+complex(h, 0))
		fm, o2 := cevalRadicalSum(ansAST, x-complex(h, 0))
		g, o3 := cevalRadicalSum(integrand, x)
		if !o1 || !o2 || !o3 {
			continue
		}
		deriv := (fp - fm) / complex(2*h, 0)
		if cmplx.IsNaN(deriv) || cmplx.IsInf(deriv) || cmplx.IsNaN(g) || cmplx.IsInf(g) {
			continue
		}
		evaluable++
		// A correct primitive matches to ~1e-9; only a genuinely wrong closed form misses by this
		// much. The threshold stays well above centered-FD numerical noise yet far below the O(0.1–1)
		// error of a wrong form, even near a singularity where |g| is large.
		if cmplx.Abs(deriv-g) > 0.05*(1+cmplx.Abs(g)) {
			wrong++
			if cmplx.Abs(deriv-g) > 0.5*(1+cmplx.Abs(g)) {
				severe++
			}
		}
	}
	if evaluable < 6 {
		return false
	}
	if wrong == evaluable {
		return true
	}
	// MAJORITY + SEVERE, for PURELY ALGEBRAIC answers only: a wrong closed form can
	// asymptotically match the integrand on part of the domain (observed: the mixed-radical
	// answer for (2+x)^(3/2)/(3-x)^(5/2) matched to ~1e-8 relative near x→3 while missing by
	// 37–318% elsewhere — 7 of 12 samples wrong), defeating unanimity. A correct algebraic
	// primitive matches at EVERY evaluable point to ~1e-9 on the principal branch, so a strict
	// majority of ≥5% mismatches including at least TWO severe (>50% relative) ones is
	// conclusively wrong. Answers with transcendental heads (arcsin/log/…) are EXCLUDED from the
	// majority rule: their principal-branch numeric derivatives can legitimately disagree with
	// the integrand's formula branch on part of the complex samples (e.g. the correct
	// arcsin(exp(x)) for ∫exp(x)/√(1−exp(2x))dx mismatches wherever exp(2x)>1), so only the
	// unanimity rule above may reject them.
	if exprHasNonAlgebraicCall(ansAST) {
		return false
	}
	return wrong*2 > evaluable && severe >= 2
}

// radicalSumComplexFDVerifies checks d/dx(answer) ≈ integrand at several real abscissae via a
// complex finite difference on the principal branch (see cevalRadicalSum). It requires at least
// one successfully-evaluated point and every evaluated point to match.
func radicalSumComplexFDVerifies(ansAST, integrand ast.Expr) bool {
	const h = 1e-6
	checked := 0
	for _, xr := range []float64{0.3, -0.4, 0.15, -0.7, 0.62} {
		x := complex(xr, 0)
		fp, o1 := cevalRadicalSum(ansAST, x+complex(h, 0))
		fm, o2 := cevalRadicalSum(ansAST, x-complex(h, 0))
		g, o3 := cevalRadicalSum(integrand, x)
		if !o1 || !o2 || !o3 {
			continue
		}
		deriv := (fp - fm) / complex(2*h, 0)
		if cmplx.IsNaN(deriv) || cmplx.IsNaN(g) {
			continue
		}
		if cmplx.Abs(deriv-g) > 1e-3*(1+cmplx.Abs(g)) {
			return false
		}
		checked++
	}
	return checked > 0
}

// kummerInputsHaveSymbolicCoefficients reports whether the integrand or a radicand mentions any
// symbol other than the integration variable and the radical generators, i.e. whether its
// coefficient field is larger than Q.
func kummerInputsHaveSymbolicCoefficients(num, den *PolyMV, rads []monomialRadical, variable string) bool {
	allowed := map[string]bool{variable: true}
	for _, r := range rads {
		allowed[r.v] = true
	}
	check := func(p *PolyMV) bool {
		for _, v := range collectPolyVariables(p) {
			if !allowed[v] {
				return true
			}
		}
		return false
	}
	if check(num) || check(den) {
		return true
	}
	for _, r := range rads {
		if check(r.g) {
			return true
		}
	}
	return false
}

// reformedPieceRadicalString spells the reformed Kummer piece prod_i y_i^(k_i), y_i = g_i^(1/d_i)
// the integrand's own principal radicals, whose reformed radicand is M = prod_i g_i^(k_i*D/d_i).
//
// The single radical M^(1/D) denotes that product only on the clearcut region:
// (z^v)^w = z^(v*w)*exp(2*pi*i*w*K(v*ln z)) and z1^w*z2^w = (z1*z2)^w*exp(-2*pi*i*w*K(ln z1 + ln z2))
// (Corless-Jeffrey, The Unwinding Number, Thm 5), so it is a different function elsewhere on C.
// When M is a pure power x^m of the variable (every g_i is x itself), the product is EXACTLY
// x^(m/D): all factors share the one principal ln x, so exp(sum_i (k_i/d_i) ln x) =
// exp((m/D) ln x). That case is spelled x^(m/D), which is both branch-correct and the form the
// lcm-radical-basevar route certifies by its exact substitution (Ferratica-23vv; the old
// spelling (x^m)^(1/D) is refused by nestedPowerFlatteningIsBranchExact). Other radicands keep
// the M^(1/D) spelling; whether that is right on a region is decided downstream (the refuter and
// the final-answer veto), and a branch-correct form is tracked in Ferratica-4wco.
func reformedPieceRadicalString(mk *PolyMV, D int, variable string) string {
	if m := polyMVDegreeInVar(mk, variable); m >= 1 && polyMVIsPureVarPower(mk, variable) {
		g := new(big.Int).GCD(nil, nil, big.NewInt(int64(m)), big.NewInt(int64(D))).Int64()
		num, den := int64(m)/g, int64(D)/g
		if den == 1 {
			return "(" + variable + ")^" + strconv.FormatInt(num, 10)
		}
		return "(" + variable + ")^(" + strconv.FormatInt(num, 10) + "/" + strconv.FormatInt(den, 10) + ")"
	}
	if D == 2 {
		return "sqrt(" + mk.String() + ")"
	}
	return "(" + mk.String() + ")^(1/" + strconv.Itoa(D) + ")"
}
