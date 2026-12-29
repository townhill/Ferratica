package polynomial

import (
	"math/big"
	"strings"
	"time"

	"ferratica/ast"
)

type parallelRischPipelineMethod string

const (
	parallelRischPipelineHeuristic  parallelRischPipelineMethod = "Parallel Risch Heuristic"
	parallelRischPipelineCandidates parallelRischPipelineMethod = "Parallel Risch Candidates"
)

type parallelRischPipelineResult struct {
	Method   parallelRischPipelineMethod
	Builder  *FieldBuilder
	AntiRF   *RationalFunc
	LogTerms []parallelLogTerm

	// requestConstants is the request's constant field before the heuristic ran on it; nil when
	// the answer came from a builder of its own. See discard.
	requestConstants *fieldConstantsSnapshot
}

// discard is called when the caller rejects this result and goes on with the request's field: it
// takes out the algebraic constants the heuristic adjoined to that field for the rejected answer
// (Ferratica-11w7i). The result must not be formatted afterwards.
func (r *parallelRischPipelineResult) discard() {
	if r == nil {
		return
	}
	r.requestConstants.restore()
	r.requestConstants = nil
}

// normalizeExpMonomialDenForHyperbolic rescales r by a nonzero constant factor so that
// denominators of the form c*E^k become E^k, which makes hyperbolic postprocessing on
// the string form more reliable.
func normalizeExpMonomialDenForHyperbolic(r *RationalFunc) *RationalFunc {
	if r == nil || r.Den == nil || r.Den.IsZero() || r.Den.IsOne() {
		return r
	}
	dp := polyMVToDense(r.Den)
	if dp == nil || len(dp) != 1 {
		return r
	}
	for key, c := range dp {
		if c == nil || c.Sign() == 0 {
			return r
		}
		exp := decodeMonomial(key)
		if len(exp) != 1 || exp["E"] <= 0 {
			return r
		}
		inv := new(big.Rat).Inv(c)
		scale := NewPolyConst(inv)
		return NewRationalFunc(r.Num.Mul(scale), r.Den.Mul(scale)).Simplify()
	}
	return r
}

// convertParallelPipelineExpToHyperbolic is convertExpToHyperbolic for the pipeline's raw answer
// string. A bare E in it is the exponential generator only when the builder's field really has an
// exp extension named E (then E = exp(operand)); otherwise E is the user's own symbol
// (Ferratica-kopsa), which convertExpToHyperbolic leaves alone.
func convertParallelPipelineExpToHyperbolic(compact, variable string, builder *FieldBuilder) string {
	if builder != nil && builder.Field != nil {
		for _, ext := range builder.Field.Extensions {
			if ext != nil && ext.Type == ExtensionExp && ext.Var == "E" && ext.Operand != nil {
				if arg := strings.TrimSpace(ext.Operand.String()); arg != "" {
					return convertExpToHyperbolicGenerator(compact, arg)
				}
			}
		}
	}
	return convertExpToHyperbolic(compact, variable)
}

func formatParallelRischPipelineResult(res *parallelRischPipelineResult, variable string) (string, bool) {
	if res == nil || res.Builder == nil || res.Builder.Field == nil || res.AntiRF == nil || variable == "" {
		return "", false
	}

	switch res.Method {
	case parallelRischPipelineHeuristic:
		antiStr := normalizeExpMonomialDenForHyperbolic(res.AntiRF).String()
		raw := antiStr

		// If the antiderivative is a pure rational function in the Weierstrass variable
		// (top extension is tan), convert back to trig before printing. This keeps output
		// consistent with the main Integrate() pipeline (e.g. csc/cot forms).
		if len(res.LogTerms) == 0 && res.Builder.Field.GetTopExtension() != nil && res.Builder.Field.GetTopExtension().Type == ExtensionTan {
			topVar := res.Builder.Field.GetTopVariable()
			tmp := &IntegrationResult{
				RationalPartNum: convertPolyMVToPolyOverField(res.AntiRF.Num, topVar),
				RationalPartDen: convertPolyMVToPolyOverField(res.AntiRF.Den, topVar),
				IsElementary:    true,
			}
			if trigRat, ok := applyWeierstrassPostProcess(tmp, variable, res.Builder); ok && trigRat != "" && trigRat != "0" {
				raw = trigRat
			}
		}

		if len(res.LogTerms) > 0 {
			raw = joinParallelAnsatz(antiStr, res.LogTerms)
		}
		if compact := strings.ReplaceAll(raw, " ", ""); compact != "" {
			if pre := convertParallelPipelineExpToHyperbolic(compact, variable, res.Builder); pre != compact {
				raw = pre
			}
		}
		formatted := FinalizeOutput(raw, OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       res.Builder,
			ApplyLegacyTrigSimplification: true,
		})
		return formatted, true

	case parallelRischPipelineCandidates:
		raw := normalizeExpMonomialDenForHyperbolic(res.AntiRF).String()
		if compact := strings.ReplaceAll(raw, " ", ""); compact != "" {
			if pre := convertParallelPipelineExpToHyperbolic(compact, variable, res.Builder); pre != compact {
				raw = pre
			}
		}
		formatted := FinalizeOutput(raw, OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       res.Builder,
			ApplyLegacyTrigSimplification: true,
		})
		return formatted, true
	default:
		return "", false
	}
}

// tryParallelRischPipeline implements the “full plan” wiring from para.md: combine:
// - the tower-based Parallel Risch heuristic (Phases 1–4), and
// - the AST kernel/candidate solver (Step C),
// returning a formatted antiderivative only when verified by exact differentiation.
//
// NOTE: This is an internal helper for IntegrateString; it is intentionally conservative.
//
// deadline is the SAME cooperative absolute deadline IntegrateOptions.TimeLimit
// resolves at request entry (Ferratica-92v2) — integrateStringInternal
// already has it in scope at this call site but previously did not thread it any
// further, so the Step C candidate/combination solve below had no way to notice an
// abandoned bounded worker's expired window (Ferratica-xn9i). Zero deadline
// (unbounded requests) makes every checkpoint downstream a no-op.
func tryParallelRischPipeline(parsed ast.Expr, variable string, builder *FieldBuilder, rf *RationalFunc, deadline time.Time, finding coreFinding) (*parallelRischPipelineResult, bool) {
	if parsed == nil || variable == "" || builder == nil || builder.Field == nil || rf == nil {
		return nil, false
	}

	// Both searches build elementary extensions of the input field: rational
	// terms, logs and algebraic splitting constants (§10.2), or elementary
	// combinations of the harvested kernels. A proved Liouville obstruction
	// excludes every such candidate. An undecided core has no such implication.
	// Once the core has certified an answer only another spelling is left to find (core_finding.go).
	if !finding.leavesSearchOpen(rf, builder.Field) {
		return nil, false
	}
	// The tangent-chart certificate (or the same certificate read off an image in the variable) is such a
	// proof as well (integrate_trig_chart_nonelementary_skip.go, Ferratica-mjw0q).
	if tangentCertificateProvesNonElementary(parsed, variable, builder) {
		return nil, false
	}

	// Parametric multi-radical towers (e.g. (a-i*a*x)^(5/4)/(a+i*a*x)^(9/4)): the heuristic's
	// field construction and reductions run dense multivariate GCD over the parameter field and
	// spin (observed: RUBI 1.1.1 quarter-power binomials, >54min). These shapes are handled (or
	// correctly declined) by the radical-substitution handlers; never start an unbounded
	// parallel-Risch attempt on them.
	//
	// costlyRadicalTowerAcross alone only flags NUMERIC-coefficient radicands (its "record" gate
	// requires isRationalFunctionOfVar, pure Q(x)); the RUBI run 8 hang is reached recursively via
	// tryIntegrateSeparableRadicalSum's cross-radical reformation, which builds a SINGLE fractional
	// power of a degree>=2 polynomial radicand whose OWN coefficients are parametric (e.g.
	// ((-x^4*i^4-2*x^3*i^3+2*x*i+1)*a^4)^(1/4)) — costlyRadicalTowerAcross does not see this as
	// costly at all (one polynomial base, "isPoly" branch). parametricPolynomialRadicalTower closes
	// that gap.
	if (costlyRadicalTowerAcross(variable, parsed) && exprHasFreeParameters(parsed, variable)) ||
		parametricPolynomialRadicalTower(variable, parsed) {
		return nil, false
	}

	// The Parallel-Risch ansatz layer is intentionally heuristic. In mixed inverse-trig
	// towers that contain non-constant algebraic extensions (for example
	// arcsin/log compositions introducing sqrt(1-u^2)), the exact Bronstein
	// algebraic/primitive pipeline is the authoritative path. Letting the heuristic
	// enumerate and reduce polynomial/log bases over those towers has been the source
	// of pathological timeouts.
	if fieldHasInverseTrigAlgebraicTower(builder.Field) {
		return nil, false
	}
	if fieldHasNestedCircularTrigTower(builder.Field) {
		return nil, false
	}

	// 1) Try the tower-based heuristic (Phases 1–4). Skip pure-rational towers: the
	// dedicated rational pipeline tends to produce nicer/canonical output.
	//
	// A field that exists only because the exponentials of hyperbolic calls were joined over a finer
	// generator (refinedHyperbolicExponentials, Ferratica-ouwe9) is searched once every other
	// route has declined (hyperbolic_tower_search_route.go). Before, the build failed and this search
	// never ran; on cos(coth(x/3))*(-csch(x/3)^2/3) + (1 + tan(sinh(x/2) + x)^2)*(cosh(x/2)/2 + 1),
	// over exp(x/6), phase 4 spent 70 s on what the summands' requests answer in 0.3 s.
	if len(builder.Field.Extensions) > 0 && !builder.refinedHyperbolicExponentials {
		// The heuristic adjoins the roots it splits denominators with to builder.Field, which is the
		// request's field. An attempt that returns nothing takes them out again; one that returns
		// an answer keeps them, because the answer names them, until the caller rejects it
		// (discard). Ferratica-11w7i, field_constants_snapshot.go.
		constants := snapshotFieldConstants(builder.Field)
		if antiRF, logTerms, ok := tryParallelRischHeuristic(rf, builder.Field, deadline); ok && antiRF != nil {
			return &parallelRischPipelineResult{
				Method:           parallelRischPipelineHeuristic,
				Builder:          builder,
				AntiRF:           antiRF,
				LogTerms:         logTerms,
				requestConstants: constants,
			}, true
		}
		constants.restore()
	}

	// 2) Optional Step C pass: build candidates from the AST, map them into a field tower,
	// and solve f = Σ cᵢ·D(φᵢ) over ℚ. This is useful even when no extensions were created
	// (e.g., hyperbolic placeholder rewrite creates an exponential generator).
	if (len(builder.Field.Extensions) > 0 || rationalFuncHasSupportedCallVar(rf)) &&
		!rationalFuncContainsUnsupportedCallVar(rf) &&
		// Mixed circular trig (Weierstrass tan tower) + hyperbolic placeholders is still
		// handled by the main Integrate() pipeline; the Step C pass is not yet robust
		// enough to trust in that mixed setting.
		!(fieldHasExtensionType(builder.Field, ExtensionTan) && rationalFuncHasSupportedCallVar(rf)) {
		// IMPORTANT: run this pass with a fresh builder so that any tower rewrites it
		// performs (e.g., hyperbolic → exp) cannot perturb the main integrator when the
		// pass fails and we fall back to Integrate().
		candBuilder := NewFieldBuilder(variable)
		candBuilder.UseTanDirectExtension = builder.UseTanDirectExtension
		candBuilder.UseWeierstrassForTan = builder.UseWeierstrassForTan
		candBuilder.UseComplexExpTrig = builder.UseComplexExpTrig

		if antiRF, _, ok := tryParallelRischFromASTCandidatesInBuilder(candBuilder, parsed, deadline); ok && antiRF != nil {
			return &parallelRischPipelineResult{
				Method:  parallelRischPipelineCandidates,
				Builder: candBuilder,
				AntiRF:  antiRF,
			}, true
		}
	}

	return nil, false
}

// tryParallelRischOverHyperbolicRewrite is the tower search of tryParallelRischPipeline for an integrand
// with a function of a hyperbolic call in it, such as
// (1 - tanh(x)^2)*exp(x/2)*cos(tanh(x)) + exp(x/2)*sin(tanh(x))/2. The search declines an integrand
// written over a hyperbolic placeholder. Here the exponentials are in the field already
// (rewriteExpWithHyperbolicArguments), so the calls that stand outside the function are written through
// them, and the search runs as it does for the exponential spelling (Ferratica-ouwe9). builder
// is not changed by the rewrite, which returns a field of its own. An integrand with no call outside
// the function, cos(coth(x/3))*csch(x/3)^2 written through exp(x/6), is searched on builder's field,
// where the search may adjoin constants as it does in tryParallelRischPipeline.
func tryParallelRischOverHyperbolicRewrite(parsed ast.Expr, variable string, builder *FieldBuilder, rf *RationalFunc, deadline time.Time, finding coreFinding) (*parallelRischPipelineResult, bool) {
	if builder == nil || builder.Field == nil || rf == nil || !finding.leavesSearchOpen(rf, builder.Field) ||
		!exprHasFunctionOfHyperbolicCall(parsed, variable) || integrationDeadlinePassed(deadline) ||
		tangentCertificateProvesNonElementary(parsed, variable, builder) ||
		fieldHasExtensionType(builder.Field, ExtensionAlgebraic) || fieldHasNestedCircularTrigTower(builder.Field) {
		return nil, false
	}
	rewritten, field := rf, builder.Field
	if fieldHasHyperbolicPlaceholder(rf) {
		var ok bool
		rewritten, field, ok = rewriteHyperbolicForStepC(rf, builder.Field)
		if !ok || rewritten == nil || field == nil || len(field.Extensions) != len(builder.Field.Extensions) {
			return nil, false
		}
	}
	over := *builder
	over.Field = field
	constants := snapshotFieldConstants(field)
	antiRF, logTerms, ok := tryParallelRischHeuristic(rewritten.Simplify(), field, deadline)
	if !ok || antiRF == nil {
		constants.restore()
		return nil, false
	}
	return &parallelRischPipelineResult{
		Method:           parallelRischPipelineHeuristic,
		Builder:          &over,
		AntiRF:           antiRF,
		LogTerms:         logTerms,
		requestConstants: constants,
	}, true
}

// parametricPolynomialRadicalTower reports whether any expr contains a fractional power of a
// variable-dependent radicand that is itself a genuine polynomial in variable of degree >= 2 (or a
// non-polynomial rational-function radicand) whose OWN coefficients mention a free parameter.
// Building the exact differential field tower over such a radicand — and parallel-Risch's dense
// multivariate-GCD reductions over it — is the observed hang source (RUBI run 8, >54min); this is
// a parameter-aware sibling of costlyRadicalTowerAcross, which only counts NUMERIC-coefficient
// radicands and therefore misses this shape entirely.
func parametricPolynomialRadicalTower(variable string, exprs ...ast.Expr) bool {
	found := false
	check := func(base ast.Expr) {
		if found || base == nil || !containsVariable(base, variable) {
			return
		}
		if !exprHasFreeParameters(base, variable) {
			return
		}
		if !exprIsRationalInVar(base, variable) {
			return
		}
		params := extractSymbolicParams(base, variable)
		builder := NewFieldBuilderWithParams(variable, params)
		rf, err := builder.BuildNormalized(base)
		if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
			return
		}
		if rf.Den == nil || !rf.Den.IsConstant() {
			// Non-polynomial (quotient) parametric radicand: also costly.
			found = true
			return
		}
		if polyMVDegreeInVar(rf.Num, variable) >= 2 {
			found = true
		}
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if exp, ok := extractSimpleRationalLiteral(n.Right); ok && exp != nil && !exp.IsInt() {
					check(n.Left)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && (n.Callee.Name == "sqrt" || n.Callee.Name == "cbrt") && len(n.Args) == 1 {
				check(n.Args[0])
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	for _, expr := range exprs {
		walk(expr)
	}
	return found
}

func fieldHasInverseTrigAlgebraicTower(field *DifferentialField) bool {
	if field == nil {
		return false
	}
	hasInverseTrig := false
	hasNonConstantAlg := false
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		switch ext.Type {
		case ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc:
			hasInverseTrig = true
		case ExtensionAlgebraic:
			if ext.Deriv != nil && !ext.Deriv.IsZero() {
				hasNonConstantAlg = true
			}
		}
	}
	return hasInverseTrig && hasNonConstantAlg
}

// fieldHasHyperbolicPlaceholder reports whether r is written over a hyperbolic placeholder, a call such as
// cosh(x) standing in the field as a symbol of its own.
func fieldHasHyperbolicPlaceholder(r *RationalFunc) bool {
	hyp := make(map[HyperbolicFunction]string)
	collectHyperbolicVarsFromRF(r, hyp)
	return len(hyp) > 0
}
