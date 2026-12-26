package polynomial

import (
	"math/big"
	"sort"
	"time"

	"ferratica/ast"
)

type candidateColumn struct {
	phi  *RationalFunc
	dphi *RationalFunc
}

// tryParallelRischFromASTCandidates implements para.md Step C (and the minimal
// Step D/E machinery needed to make it useful):
// - generate AST candidates φᵢ,
// - map them into the current field tower,
// - form and solve the linear system f = Σ cᵢ·D(φᵢ) over ℚ,
// - return the antiderivative Σ cᵢ·φᵢ if verified by exact equality in-field.
//
// This is an internal building block and is intentionally conservative.
func tryParallelRischFromASTCandidates(expr ast.Expr, baseVar string) (*RationalFunc, bool) {
	if expr == nil || baseVar == "" {
		return nil, false
	}

	builder := NewFieldBuilder(baseVar)
	// Zero deadline means unbounded (integrationDeadlinePassed's convention): this
	// entry point has no cooperative TimeLimit to propagate.
	anti, _, ok := tryParallelRischFromASTCandidatesInBuilder(builder, expr, time.Time{})
	return anti, ok
}

// tryParallelRischFromASTCandidatesInBuilder builds and solves the Step C candidate
// system. deadline is the SAME cooperative absolute deadline IntegrateOptions.TimeLimit
// resolves at request entry (Ferratica-92v2; see opts.integrationDeadline()) —
// not a new budget — threaded down from tryParallelRischPipeline so the expensive
// candidate build and combination solve below can bail out under a bounded request
// instead of grinding past its window (Ferratica-xn9i). Zero deadline is
// unbounded and every checkpoint here is then a no-op, matching prior behavior exactly.
func tryParallelRischFromASTCandidatesInBuilder(builder *FieldBuilder, expr ast.Expr, deadline time.Time) (*RationalFunc, *RationalFunc, bool) {
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil || expr == nil {
		return nil, nil, false
	}
	// Put commensurate circular harmonics in one differential field before both
	// the integrand and the candidate columns are built. Otherwise sin(2*x) and
	// sin(x) become algebraically dependent but separately presented tangent
	// generators, and the exact linear solve cannot see identities such as
	// sin(2*x)=2*sin(x)*cos(x).
	if rewritten, changed := rewriteIntegerHarmonicTrigCalls(expr, builder.baseVar); changed {
		expr = rewritten
	}
	// Build the integrand in the tower.
	f, err := builder.BuildNormalized(expr)
	if err != nil || f == nil {
		return nil, nil, false
	}
	f = f.Simplify()
	if f.IsZero() {
		return rationalZero, f, true
	}
	field := builder.Field
	if field == nil || field.DerivOp == nil {
		return nil, nil, false
	}

	// Nested circular-trig towers are handled soundly by the exact Bronstein
	// pipeline, but the optional Step C candidate differentiation tends to blow
	// up on them because every candidate derivative expands through a composed
	// tan tower. This pass is heuristic only, so back off here.
	if fieldHasNestedCircularTrigTower(field) {
		return nil, f, false
	}
	// Radicals over a TOWER GENERATOR blow up the same way: every candidate derivative
	// expands through the tan tower AND the radical's minimal polynomial, and a single
	// dense-product derivative ran 20+ minutes on the Timofeev audit case
	// (1+2·cos⁹x)^(5/6)·tan(x) (Ferratica-wdwa). Base-variable radical towers
	// (sin(√x)-style) stay allowed — Step C legitimately rescues those.
	if parallelRischFieldHasRadicalOverTower(field) {
		return nil, f, false
	}

	// If the integrand uses hyperbolic placeholders (sinh/cosh/tanh/...), rewrite them
	// into a compatible exponential generator so derivatives are correct.
	if rewritten, newField, ok := rewriteHyperbolicForStepC(f, field); ok && rewritten != nil && newField != nil {
		f = rewritten.Simplify()
		field = newField
		builder.Field = newField
		seedExpDisplaySubstitutions(builder, newField)
	}

	// Generate AST candidates and build them into RationalFunc form using the same builder.
	// Use the broader generator for this pipeline pass so we can catch common logarithmic
	// results implied by denominators (e.g. 1/(x*log(x)) -> log(log(x))).
	cands := GenerateCandidatesForParallelRisch(expr, builder.baseVar)
	if len(cands) == 0 {
		return nil, f, false
	}

	// Guardrails: Step B defaults can be large; keep this optional pass fast.
	const maxCandidates = 180
	if len(cands) > maxCandidates {
		cands = cands[:maxCandidates]
	}

	seenPhi := make(map[string]bool, len(cands))
	cols := make([]candidateColumn, 0, len(cands))

	for _, c := range cands {
		// Cooperative checkpoint (Ferratica-92v2 / xn9i): top of the candidate
		// loop, so an abandoned bounded worker stops building further candidate columns
		// once its window has closed rather than grinding through all up to
		// maxCandidates AST candidates. No-op for unbounded (deadline.IsZero()) requests.
		if integrationDeadlinePassed(deadline) {
			return nil, f, false
		}
		if c.Expr == nil {
			continue
		}
		phi, err := builder.BuildNormalized(c.Expr)
		if err != nil || phi == nil {
			continue
		}
		phi = phi.Simplify()
		if phi.IsZero() {
			continue
		}

		// Keep candidates consistent with the (possibly rewritten) field.
		if rewritten, newField, ok := rewriteHyperbolicForStepC(phi, field); ok && rewritten != nil && newField != nil {
			phi = rewritten.Simplify()
			field = newField
			builder.Field = newField
			seedExpDisplaySubstitutions(builder, newField)
		}
		// A candidate still written over a hyperbolic placeholder (the rewrite refused, or the
		// placeholder is under a radical it does not reach) has no derivative in this field: D
		// reads cosh(x) as a constant, and exp(x)*sqrt(cosh(x)) was answered with itself
		// (Ferratica-ouwe9). Every column kept then has its true derivative, so the
		// identity f = sum c_i*D(phi_i) the solve finds is one between functions, whatever f is
		// written over. It stays true if a later candidate makes the rewrite replace the field:
		// the rewrite changes only generators defined over a placeholder, and the test follows
		// the definitions of phi's generators.
		if writtenOverHyperbolicPlaceholder(phi, field) {
			continue
		}

		key := phi.String()
		if seenPhi[key] {
			continue
		}
		seenPhi[key] = true

		dphi := field.DerivOp.DerivRationalFunc(phi).Simplify()
		if dphi == nil || dphi.IsZero() {
			continue
		}

		cols = append(cols, candidateColumn{phi: phi, dphi: dphi})
		if len(cols) >= maxCandidates {
			break
		}
	}
	if len(cols) == 0 {
		return nil, f, false
	}

	anti, ok := solveDerivativeCombinationForAntiderivative(f, field, cols, deadline)
	if !ok {
		return nil, f, false
	}
	return anti, f, true
}

func seedExpDisplaySubstitutions(builder *FieldBuilder, field *DifferentialField) {
	if builder == nil || field == nil || builder.VarToExpr == nil {
		return
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionExp || ext.Var == "" || ext.Operand == nil {
			continue
		}
		if _, ok := builder.VarToExpr[ext.Var]; ok {
			continue
		}
		builder.VarToExpr[ext.Var] = ExtensionInfo{
			FuncName: "exp",
			ArgStr:   ext.Operand.String(),
		}
	}
}

func rewriteHyperbolicForStepC(r *RationalFunc, field *DifferentialField) (*RationalFunc, *DifferentialField, bool) {
	if r == nil || field == nil {
		return r, field, false
	}

	// Fast check: only rewrite when we see actual hyperbolic placeholders.
	hyp := make(map[HyperbolicFunction]string)
	collectHyperbolicVarsFromRF(r, hyp)
	if len(hyp) == 0 {
		return r, field, false
	}

	// Convert to PolyOverField fraction and use the shared hyperbolic rewrite path.
	topVar := field.GetTopVariable()
	num := convertPolyMVToPolyOverField(r.Num, topVar)
	den := convertPolyMVToPolyOverField(r.Den, topVar)

	newNum, newDen, newField, err := RewriteHyperbolicToExponential(num, den, field)
	if err != nil || newField == nil {
		return r, field, false
	}
	rf, err := polyOverFieldFracToRationalFuncMultivariate(newNum, newDen)
	if err != nil || rf == nil {
		return r, newField, false
	}
	return rf, newField, true
}

// solveDerivativeCombinationForAntiderivative solves f = Σ cᵢ·D(φᵢ) over ℚ for the
// candidate columns cols. deadline is the SAME cooperative absolute deadline
// threaded from an explicit IntegrateOptions.TimeLimit (Ferratica-92v2),
// never an internal route-selection budget. Before Ferratica-xn9i this
// solver had no checkpoints of its own, so a caller-requested cooperative timeout
// could not stop the per-column search.
// The checkpoints below are placed at the top of each per-column (candidate /
// combination) loop iteration and, on expiry, abandon the solve exactly as any other
// decline (return nil, false): this makes the existing explicit cooperative limit
// effective here, not a new correctness gate — zero deadline
// (unbounded requests, the overwhelming majority of callers) makes every checkpoint
// a no-op via integrationDeadlinePassed, so behavior is unchanged for them.
func solveDerivativeCombinationForAntiderivative(f *RationalFunc, field *DifferentialField, cols []candidateColumn, deadline time.Time) (*RationalFunc, bool) {
	if f == nil || field == nil || field.DerivOp == nil || len(cols) == 0 {
		return nil, false
	}

	// Put f and every candidate derivative into tower normal form first
	// (Ferratica-j0pq): the denominator clearing below uses polyMVLCM, a plain
	// multivariate LCM that treats an algebraic generator y as an opaque indeterminate.
	// It therefore cannot see that two denominators involving y share a factor modulo
	// y's minimal polynomial, so the "lcm" degenerates into a product and the common
	// denominator's y-exponent grows without bound. Rationalizing y out of every
	// denominator up front (K(x)[y]/(m) is a field, so this is exact and always
	// available for an invertible denominator) leaves the LCM to run over K(x), where
	// it is an honest LCM. Normalization only — the values are unchanged — and any
	// column that declines is simply left as it was.
	if normalized, ok := rationalizeAlgebraicDenominators(f, field); ok && normalized != nil {
		f = normalized
	}
	normCols := make([]candidateColumn, len(cols))
	copy(normCols, cols)
	for i := range normCols {
		if integrationDeadlinePassed(deadline) {
			return nil, false
		}
		if normCols[i].dphi == nil || normCols[i].dphi.IsZero() {
			continue
		}
		if normalized, ok := rationalizeAlgebraicDenominators(normCols[i].dphi, field); ok && normalized != nil {
			normCols[i].dphi = normalized
		}
	}
	cols = normCols

	// Collect denominators for clearing.
	dens := make([]*PolyMV, 0, 1+len(cols))
	dens = append(dens, f.Den)
	for _, c := range cols {
		if integrationDeadlinePassed(deadline) {
			return nil, false
		}
		if c.dphi == nil || c.dphi.IsZero() {
			continue
		}
		if c.dphi.Den != nil && !c.dphi.Den.IsOne() {
			dens = append(dens, c.dphi.Den)
		}
	}

	// Compute commonDen = lcm(dens) with size guardrails.
	commonDen := polyOne
	for _, den := range dens {
		if den == nil || den.IsZero() {
			return nil, false
		}
		if den.IsOne() {
			continue
		}
		if countPolyMVTerms(den) > 250 {
			return nil, false
		}
		commonDen = polyMVLCM(commonDen, den)
		if countPolyMVTerms(commonDen) > 900 {
			return nil, false
		}
	}

	// Scale to integral polynomials (in the tower variables) robustly:
	// scaled(r) = (r.Num * (commonDen / r.Den)), reduced modulo algebraic extensions.
	scaleToDense := func(r *RationalFunc) (densePoly, bool) {
		if r == nil {
			return nil, false
		}
		den := r.Den
		if den == nil {
			den = polyOne
		}
		var scaledNum *PolyMV
		if den.IsOne() {
			scaledNum = r.Num.Mul(commonDen)
		} else {
			q, err := PolyMVExactDiv(commonDen, den)
			if err != nil || q == nil || q.IsZero() {
				return nil, false
			}
			scaledNum = r.Num.Mul(q)
		}
		// Never-hang guard: reducing scaledNum modulo the algebraic tower costs
		// roughly one polynomial division pass per (exponent / minpoly-degree) for
		// each algebraic variable, with the base-variable degree inflating on every
		// pass. When an integrand spawns several algebraic generators of the SAME
		// radicand (e.g. (x^5+3)^(1/5), (x^5+3)^(2/5), ... as independent 5th roots),
		// candidate derivatives accumulate astronomical per-variable exponents
		// (observed: y^236 across four degree-5 generators) and the reduction blows
		// up super-linearly. Step C is an optional heuristic accelerator, so abandon
		// the candidate cleanly rather than hang; the exact Bronstein pipeline remains
		// the authoritative path.
		if stepCReductionTooExpensive(scaledNum, field) {
			return nil, false
		}
		scaled := NewRationalFunc(scaledNum, polyOne)
		if reduced, err := ReduceRationalFuncModuloField(scaled, field); err == nil && reduced != nil {
			scaled = reduced
		}
		if scaled.Den == nil || !scaled.Den.IsOne() {
			return nil, false
		}
		dp := polyMVToDense(scaled.Num)
		if dp == nil && scaled.Num != nil && !scaled.Num.IsZero() {
			return nil, false
		}
		return dp, true
	}

	pf, ok := scaleToDense(f)
	if !ok {
		return nil, false
	}

	scaledCols := make([]densePoly, 0, len(cols))
	phis := make([]*RationalFunc, 0, len(cols))

	allKeys := make(map[string]int)
	for k := range pf {
		allKeys[k] = 0
	}
	for _, c := range cols {
		// Cooperative checkpoint: this is the combination loop's hot path —
		// scaleToDense's ReduceRationalFuncModuloField call is the observed grind
		// site (up to maxCandidates=180 columns, each a tower reduction pass) — so
		// check here, not just once before the loop.
		if integrationDeadlinePassed(deadline) {
			return nil, false
		}
		dp, ok := scaleToDense(c.dphi)
		if !ok {
			continue
		}
		scaledCols = append(scaledCols, dp)
		phis = append(phis, c.phi)
		for k := range dp {
			allKeys[k] = 0
		}
	}

	if len(scaledCols) == 0 {
		return nil, false
	}

	keys := make([]string, 0, len(allKeys))
	for k := range allKeys {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for i, k := range keys {
		allKeys[k] = i
	}

	m := len(keys)
	n := len(scaledCols)
	if m == 0 || n == 0 {
		return nil, false
	}

	// Guardrail: avoid large systems in this optional pass.
	const maxRows = 1400
	const maxCols = 220
	if m > maxRows || n > maxCols {
		return nil, false
	}

	A := make([][]*big.Rat, m)
	bvec := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		A[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			A[i][j] = new(big.Rat)
		}
		bvec[i] = new(big.Rat)
	}

	for k, coeff := range pf {
		row := allKeys[k]
		bvec[row].Set(coeff)
	}
	for j, col := range scaledCols {
		for k, coeff := range col {
			row := allKeys[k]
			A[row][j].Set(coeff)
		}
	}

	sol, ok := solveRationalMatrix(A, bvec)
	if !ok || len(sol) != n {
		return nil, false
	}

	anti := rationalZero
	for i := 0; i < n; i++ {
		c := sol[i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		anti = anti.Add(phis[i].Mul(NewRationalConst(new(big.Rat).Set(c)))).Simplify()
	}

	// Verify: D(anti) == f in the current field.
	if CertifyZeroInField(field.DerivOp.DerivRationalFunc(anti).Sub(f), field).Status != ZeroInFieldZero {
		return nil, false
	}
	return anti, true
}

// Step C reduction-cost guard tuning. Reducing a polynomial modulo an algebraic
// extension of minimal-polynomial degree d costs ~⌈e/d⌉ classical-division passes
// for a variable carried to exponent e, and every pass inflates the lower-tower
// (base-variable) degree by deg(minpoly). These bounds are deliberately generous:
// a legitimately-reduced element has each algebraic exponent < d, and even
// unreduced candidate derivatives over a single radical stay near the integrand's
// radical power. They exist solely to abandon the pathological case where multiple
// independent generators of the same radicand accumulate huge exponents.
const (
	// stepCMaxAlgVarExponent bounds any single algebraic variable's exponent.
	stepCMaxAlgVarExponent = 128
	// stepCMaxTotalAlgDegree bounds the summed exponents of all algebraic
	// variables (their joint contribution to the reduction blow-up).
	stepCMaxTotalAlgDegree = 256
)

// stepCReductionTooExpensive reports whether reducing p modulo the algebraic
// extensions of field would be pathologically expensive, so the optional Step C
// pass should abandon the candidate (returning a clean decline) rather than hang.
// It is a sound over-approximation: declining only forgoes a heuristic shortcut;
// it never yields a wrong answer because the exact pipeline remains authoritative.
// stepCReductionTooExpensive is a BACKSTOP, not a hot guard.
//
// MEASURED over a full 8-shard gate (Ferratica-nei4, item 2): 35,222 calls, ZERO
// activations. That matches the expectation recorded in j0pq -- its original trigger was a
// polyMVLCM defect rather than genuine cost, and rationalizeAlgebraicDenominators removed it for
// that family.
//
// It is nevertheless KEPT. nei4 permits retiring a guard only where a fix "provably subsumes" it,
// and "never fires on the current corpus" is not that proof: j0pq's evidence covers one family,
// not every input that can reach Step C. Retiring it would trade a measured-inert bound for an
// unbounded reduction on inputs the corpus does not contain.
//
// If this ever DOES fire, that is a signal worth investigating rather than routine behaviour --
// the observed rate is 0 in 35,222.
func stepCReductionTooExpensive(p *PolyMV, field *DifferentialField) bool {
	if p == nil || field == nil || len(field.Extensions) == 0 {
		return false
	}
	algVars := make(map[string]bool)
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		name := ext.Var
		if name == "" {
			name = ext.MinimalPoly.Var
		}
		if name != "" {
			algVars[name] = true
		}
	}
	if len(algVars) == 0 {
		return false
	}
	maxExps := make(map[string]int, len(algVars))
	collectAlgVarMaxExps(p, algVars, maxExps)
	total := 0
	for _, e := range maxExps {
		if e > stepCMaxAlgVarExponent {
			return true
		}
		total += e
	}
	return total > stepCMaxTotalAlgDegree
}

// collectAlgVarMaxExps walks the recursive PolyMV structure and records, for each
// algebraic variable in algVars, the maximum exponent it attains anywhere in p.
func collectAlgVarMaxExps(p *PolyMV, algVars map[string]bool, out map[string]int) {
	if p == nil {
		return
	}
	isAlg := algVars[p.Var]
	for t := p.Head; t != nil; t = t.Next {
		if isAlg && t.Exp > out[p.Var] {
			out[p.Var] = t.Exp
		}
		collectAlgVarMaxExps(t.Coeff, algVars, out)
	}
}
