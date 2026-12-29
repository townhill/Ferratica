package polynomial

// Integration on the components of a function algebra (Ferratica-8p61).
//
// Source: E. Schultz, "Trager's algorithm for integration of algebraic functions revisited"
// (repo: pdf/done/IntegrationOnCurves.md, lines ~592-666), §7. When an integrand's own square
// roots are Kummer-DEPENDENT over F = Q(params)(x) -- e.g. sqrt(x)*sqrt(x+1) + sqrt(x^2+x), since
// x*(x+1) = x^2+x -- the ring F[sqrt(P_1),...,sqrt(P_k)] the integrand actually lives in is not a
// FIELD: it has zero divisors (Def. 7.1: (sqrt(x)*sqrt(x+1) - sqrt(x^2+x)) * (sqrt(x)*sqrt(x+1) +
// sqrt(x^2+x)) = 0 without either factor being 0). radical_branch_transport.go's independence
// check (radical_square_class.go) DECLINES exactly this case, because no single choice of sign
// for the dependent radical is right on every region of C -- that is Corless-Jeffrey Thm 5
// (pdf/Corless_Jeffrey_The_Unwinding_Number...), which says sqrt(x)*sqrt(x+1) and sqrt(x^2+x)
// agree up to a LOCALLY CONSTANT sign that is +1 on some components of C and -1 on others.
//
// Lemma 7.4 (Schultz): a function algebra with no nilpotents is isomorphic to a DIRECT PRODUCT of
// function fields, its "components" -- and the algebra's own constants supply INDICATOR
// functions, each identically 1 on one component and 0 on every other. Concretely (Lang, Algebra
// II, GTM 211, Thm 2.1 / Cor 2.2, the Chinese Remainder Theorem, combined with Ch. VI §8, Kummer
// theory): if Z is a dependent radical with Z^2 = W^2 for W = c * prod sqrt(P_i)^{e_i} built from
// an independent basis (radical_square_class.go's squareClassSolver.express), then
//
//	L[Z]/((Z-W)(Z+W)) = L[Z]/(Z-W) x L[Z]/(Z+W) = L x L,
//
// one factor per choice of sign eps in {+1,-1} with Z = eps*W. With d independent dependent
// radicals there are 2^d components, indexed by eps in {+1,-1}^d, and the indicator of component
// eps is prod_j (1 + eps_j*Z_j/W_j)/2: it is a CONSTANT of the algebra (a rational function of the
// Z_j/W_j ratios, each identically +-1), so D(indicator) = 0, and
//
//	D(sum_eps indicator_eps * F_eps) = sum_eps indicator_eps * D(F_eps) = sum_eps indicator_eps * f_eps = f
//
// using ONLY the formal relation Z_j/W_j = eps_j on component eps (Schultz's worked example,
// (7.1)-(7.2)) -- exactly the identity this file implements and verifies.
//
// Exactly-signed dependencies need no split at all (Corless-Jeffrey Thm 5 again, with ln q real):
// when a dependency's radicand M equals q*P for a basis radical sqrt(P) and a POSITIVE RATIONAL
// NUMBER q, sqrt(M) = sqrt(q)*sqrt(P) on EVERY branch (q > 0 has one real positive root, so there
// is no unwinding-number ambiguity to resolve) -- or plainly r*sqrt(P) when q = r^2 is itself a
// rational square. Those are rewritten directly, never split into two components.
import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// sqrtDependency records one Kummer-DEPENDENT square root of the integrand: atom is the radical
// as it appears in the integrand (radicand + its RationalFunc value), W is an expression with
// W^2 == atom.rf identically in F (the positive-branch witness: on component eps, atom's own
// sqrt equals eps*W), and exact marks the Corless-Jeffrey Thm-5 case (a positive RATIONAL scale
// of one basis radical) where no branch split is needed at all -- W already denotes atom's sqrt
// on every branch, so it is used unsplit and unsigned.
type sqrtDependency struct {
	atom  sqrtRadicalAtom
	W     ast.Expr
	exact bool
}

// sqrtComponentSplit is the Kummer decomposition of one integrand's square roots: deps lists the
// dependent radicals IN THE ORDER they were discovered (needed only for a stable, deterministic
// component enumeration -- the mathematics does not depend on the order). params/variable are
// carried along so later calls (sqrtComponentIntegrand, sqrtComponentIndicator) do not need them
// threaded through separately.
type sqrtComponentSplit struct {
	deps     []sqrtDependency
	params   []string
	variable string
}

// splitDependsOnParameters reports a parameter in a dependency that splits into components: in its radicand, in the
// radicals that express it or in their factor.
func splitDependsOnParameters(split sqrtComponentSplit) bool {
	for _, d := range split.deps {
		if d.exact {
			continue
		}
		symbols := map[string]bool{}
		collectSymbolNames(d.atom.radicand, symbols)
		collectSymbolNames(d.W, symbols)
		for _, p := range split.params {
			if symbols[p] {
				return true
			}
		}
	}
	return false
}

// computeSqrtComponentSplit finds every Kummer-dependent square root of e over the independent
// basis built from its OTHER square roots (Lang, Algebra II, Ch. VI §8; radical_square_class.go).
// ok=false means "cannot decide" (a non-square-root algebraic power, a radicand that is not a
// rational function of x and params, or an internal solver failure) -- never "no dependencies";
// the caller must decline the whole route rather than guess. deps may legitimately be empty (an
// integrand whose square roots are already independent): that is not a failure, it just means this
// file has nothing to do and the existing pipeline (which already handles the independent case,
// including via radical_branch_transport.go) should run unchanged.
func computeSqrtComponentSplit(e ast.Expr, variable string, params []string) (sqrtComponentSplit, bool) {
	if e == nil || variable == "" {
		return sqrtComponentSplit{}, false
	}
	if containsNonSquareRootAlgebraicPower(e) {
		// Cube roots and other higher-exponent algebraic powers need a Kummer theory of
		// exponent > 2 that radical_square_class.go does not implement (see its header and
		// radical_branch_transport.go's identical exclusion). Decline rather than reason
		// unsoundly about only the square-root part.
		return sqrtComponentSplit{}, false
	}
	atoms := collectSqrtRadicalAtoms(e, variable, params, true)
	for _, a := range atoms {
		if a.rf == nil {
			// A nested radical or otherwise non-rational radicand: the GF(2) square-class
			// basis below has no way to represent it, so no Kummer analysis is possible.
			return sqrtComponentSplit{}, false
		}
	}

	// Fixed constant generators (numeric sqrt(n) and the imaginary unit) are never
	// rewritten -- there is nothing to transport them TO, they denote the same number on
	// every branch -- but they participate in the independence basis exactly as in
	// radical_branch_transport.go: sqrt(a) and sqrt(-a) are dependent only because -1 =
	// sqrt(-1)^2 is available to combine with them.
	fixedGens := radicalTransportFixedConstantGenerators(e)
	basisRFs := make([]*RationalFunc, 0, len(fixedGens)+len(atoms))
	basisExprs := make([]ast.Expr, 0, len(fixedGens)+len(atoms))
	for _, g := range fixedGens {
		val, okC := ratValueIfConstant(g)
		if !okC {
			return sqrtComponentSplit{}, false
		}
		basisRFs = append(basisRFs, g)
		basisExprs = append(basisExprs, ast.NewCall("sqrt", ast.NewNumberLiteral(val)))
	}
	fixedCount := len(basisRFs)

	solver := &squareClassSolver{}
	var deps []sqrtDependency
	for _, atom := range atoms {
		solver.gens = basisRFs
		eVec, c, found, okE := solver.express(atom.rf)
		if !okE {
			return sqrtComponentSplit{}, false
		}
		if !found {
			// A radicand that is a CONSTANT times a square in F, q*S^2 with q free of x
			// (Ferratica-uzrxh: RUBI 1.2.1.2 line 2406, 1/((d+e*x)*sqrt(b^2/(4c)+b*x+c*x^2))
			// with b^2/(4c)+b*x+c*x^2 = (b+2*c*x)^2/(4c)). Its square class is that of the constant
			// q, so it is Kummer-independent of the other radicals of x and the search above finds
			// no representation; but sqrt(q*S^2) = sqrt(q)*S holds only up to the locally constant
			// sign of Corless-Jeffrey Thm 5, exactly as for a perfect square (eVec all zero below),
			// with the constant radical sqrt(q) carried into the witness. Split into components
			// with W = sqrt(q)*S; the component integrands carry sqrt(q), which the pipeline
			// presents as a transcendental constant (integrate_parameter_radical_reparam.go).
			if w, isConstSquare := constantTimesSquareWitness(atom.rf, variable); isConstSquare {
				deps = append(deps, sqrtDependency{atom: atom, W: w, exact: false})
				continue
			}
			// Kummer-COMPLETE search found no representation: atom is a NEW, independent
			// generator (radical_square_class.go's completeness guarantee), not a search
			// failure. It joins the basis for later atoms and needs no dependency entry.
			basisRFs = append(basisRFs, atom.rf)
			basisExprs = append(basisExprs, ast.NewCall("sqrt", atom.radicand))
			continue
		}

		// Sign-normalize c to a positive leading coefficient (radical_branch_transport.go's
		// identical convention): both signs of W are available to the caller via eps, so
		// this only picks which one prints as "+1" without changing the mathematics.
		if c.Num != nil && c.Den != nil && c.Num.Sign()*c.Den.Sign() < 0 {
			c = c.Neg()
		}

		var radicals ast.Expr
		any := false
		nonFixedBit := -1
		nonFixedCount := 0
		for i, bit := range eVec {
			if !bit {
				continue
			}
			if !any {
				radicals = basisExprs[i]
				any = true
			} else {
				radicals = ast.NewMul(radicals, basisExprs[i])
			}
			if i >= fixedCount {
				nonFixedCount++
				nonFixedBit = i
			}
		}

		var w ast.Expr
		if !any {
			// eVec is all-zero: atom.rf is ITSELF a perfect square in F (c^2 == atom.rf),
			// so the "radical" is really just the rational function c -- e.g. sqrt(x^2),
			// where c = x. No basis radical is involved at all.
			cAST, errs := parser.Parse(c.String())
			if len(errs) > 0 || cAST == nil {
				return sqrtComponentSplit{}, false
			}
			w = cAST
		} else {
			scaled, okScale := scaleRadicalsByRoot(c, radicals)
			if !okScale {
				return sqrtComponentSplit{}, false
			}
			w = scaled
		}

		// Exactly-signed case (Corless-Jeffrey Thm 5, ln q real): atom's radicand divided
		// by ONE non-fixed basis radicand P is a positive RATIONAL NUMBER q (not merely a
		// positive element of F -- q must be a plain number, or sqrt(q) would itself carry
		// branch ambiguity). When it is, W denotes atom's own sqrt on EVERY branch, so no
		// split is needed for this dependency at all; that identity, not the generic
		// e/c witness above (which may go through a different combination of basis
		// elements, e.g. involving a fixed generator), is what makes it exact.
		exact := false
		if nonFixedCount == 1 {
			P := basisRFs[nonFixedBit]
			if P != nil && !P.IsZero() {
				if quotient := atom.rf.Div(P); quotient != nil {
					quotient = quotient.Simplify()
					if q, okQ := ratValueIfConstant(quotient); okQ && q != nil && q.Sign() > 0 {
						exact = true
						pExpr := basisExprs[nonFixedBit]
						numSqrt := intSqrtIfPerfectSquare(q.Num())
						denSqrt := intSqrtIfPerfectSquare(q.Denom())
						if numSqrt != nil && denSqrt != nil {
							// q is itself a rational square r^2: W = r*sqrt(P), the
							// simpler and equally exact presentation.
							r := new(big.Rat).SetFrac(numSqrt, denSqrt)
							scaled, okScale := scaleRadicalsByRoot(NewRationalConst(r), pExpr)
							if !okScale {
								return sqrtComponentSplit{}, false
							}
							w = scaled
						} else {
							w = ast.NewMul(ast.NewCall("sqrt", ast.NewNumberLiteral(q)), pExpr)
						}
					}
				}
			}
		}

		deps = append(deps, sqrtDependency{atom: atom, W: w, exact: exact})
	}

	return sqrtComponentSplit{deps: deps, params: params, variable: variable}, true
}

// constantTimesSquareWitness recognizes rf = q*S^2, rf depending on the variable, with q a
// nonconstant polynomial in the parameters only (free of variable) and S in F, and returns the
// witness W = sqrt(q')*m with
// W^2 == rf exactly: q' = c*q for the rational c and m in F with rf/q = c*m^2 (rationalSquareScale,
// certified by multiplying back). A perfect square (q constant) and a radicand whose odd part
// mentions the variable are not this case.
func constantTimesSquareWitness(rf *RationalFunc, variable string) (ast.Expr, bool) {
	if rf == nil || rf.IsZero() || !rationalFuncDependsOnVar(rf, variable) {
		// A constant radical sqrt(q) is its own generator (it is what the witness below carries),
		// never a dependency: treating it as one would make every component integrand that
		// carries sqrt(q) a dependent algebra again and trip the recursion guard.
		return nil, false
	}
	odd, ok := squareClassOddPart(rf)
	if !ok || odd == nil || odd.IsZero() || odd.IsConstant() || polyHasVariable(odd, variable) {
		return nil, false
	}
	m, c, ok := rationalSquareScale(rf.Div(NewRationalFunc(odd, polyOne)).Simplify())
	if !ok || m == nil || m.IsZero() || c == nil || c.Sign() == 0 {
		return nil, false
	}
	q := NewRationalFunc(odd, polyOne).Mul(NewRationalConst(c)).Simplify()
	qAST, errs := parser.Parse(q.String())
	if len(errs) > 0 || qAST == nil {
		return nil, false
	}
	mAST, errs := parser.Parse(m.String())
	if len(errs) > 0 || mAST == nil {
		return nil, false
	}
	w := ast.Expr(ast.NewMul(ast.NewCall("sqrt", qAST), mAST))
	// Certify W^2 == rf in F before trusting the bookkeeping (CLAUDE.md section 4).
	check := NewRationalFunc(odd, polyOne).Mul(NewRationalConst(c)).Mul(m).Mul(m).Sub(rf)
	if check == nil || !check.Simplify().IsZero() {
		return nil, false
	}
	return w, true
}

// sqrtComponentIntegrand substitutes every dependency's radical (matched by VALUE in F, not by
// spelling, via substituteSqrtRadicals + sqrtRadicandMatches -- exactly as
// transportAnswerRadicalsToIntegrandDetailed matches answer radicals to integrand radicals) by its
// witness W (an exact dependency) or eps_j*W_j (the j-th non-exact dependency, eps indexed in the
// order non-exact entries appear in split.deps), then applies cancelSameRadicandFactors as a
// display cleanup (exact: same-radicand powers combine with no unwinding number involved, see that
// function's header). eps may be nil or shorter than the number of non-exact dependencies; missing
// entries default to +1, which is what lets the all-exact caller pass eps=nil.
func sqrtComponentIntegrand(e ast.Expr, split sqrtComponentSplit, eps []int) ast.Expr {
	signFor := make([]int, len(split.deps))
	nonExactIdx := 0
	for i, d := range split.deps {
		if d.exact {
			signFor[i] = 1
			continue
		}
		sign := 1
		if nonExactIdx < len(eps) {
			sign = eps[nonExactIdx]
		}
		signFor[i] = sign
		nonExactIdx++
	}
	sub := substituteSqrtRadicals(e, split.variable, func(radicand ast.Expr) (ast.Expr, bool) {
		for i, d := range split.deps {
			if !sqrtRadicandMatches(radicand, d.atom, split.variable, split.params) {
				continue
			}
			if signFor[i] < 0 {
				return negateTransportExpr(d.W), true
			}
			return d.W, true
		}
		return nil, false
	})
	return cancelSameRadicandFactors(sub, split.variable, split.params)
}

// sqrtComponentIndicator builds the indicator of component eps (Schultz §7 Lemma 7.4): the
// product, over the NON-exact dependencies only, of (1 + eps_j*sqrt(Z_j)/W_j)/2, where sqrt(Z_j)
// is written as the integrand's OWN radical (dep.atom.radicand, as written -- not W_j and not any
// reduced form) so that the printed indicator visibly involves only radicals already present in
// the integrand. Exact dependencies contribute no factor: they are the same on every branch, so
// they have no component structure to indicate.
func sqrtComponentIndicator(split sqrtComponentSplit, eps []int) ast.Expr {
	var result ast.Expr
	nonExactIdx := 0
	for _, d := range split.deps {
		if d.exact {
			continue
		}
		sign := 1
		if nonExactIdx < len(eps) {
			sign = eps[nonExactIdx]
		}
		nonExactIdx++

		var ratio ast.Expr = ast.NewDiv(ast.NewCall("sqrt", d.atom.radicand), d.W)
		if sign < 0 {
			ratio = negateTransportExpr(ratio)
		}
		numerator := ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ratio)
		term := ast.NewDiv(numerator, ast.NewNumberLiteral(big.NewRat(2, 1)))
		if result == nil {
			result = term
		} else {
			result = ast.NewMul(result, term)
		}
	}
	if result == nil {
		// No non-exact dependencies at all: the (only) component's indicator is 1. Not
		// reached by integrateOverRadicalComponents's general branch (which requires at
		// least one non-exact dependency to enter it), but kept total for direct callers.
		result = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	return result
}

// --- wiring into IntegrateExpr --------------------------------------------------------------

// semanticElementaryRank orders IntegrationSemanticStatus from strongest (0) to weakest, so that
// combining several component outcomes can report the WEAKEST one: the combined answer is only as
// certain as its least-certain component (integrateOverRadicalComponents's Semantics rule).
func semanticElementaryRank(s IntegrationSemanticStatus) int {
	switch s {
	case IntegrationSemanticProvedElementary:
		return 0
	case IntegrationSemanticCertifiedSpecialFunction:
		return 1
	case IntegrationSemanticCertifiedAbelianIntegral:
		return 2
	case IntegrationSemanticElementaryPendingReview, IntegrationSemanticSpecialFunctionPendingReview:
		// Weaker than every CERTIFIED label (Ferratica-6mvdk): a pending-review answer shipped
		// without a check, so a combination with one is pending review. Stronger than a non-answer.
		return 3
	default:
		return 4
	}
}

// formatEpsSigns renders a sign vector as e.g. "(+1)" or "(+1,-1)" for the Certificate.Reason
// listing of components that lacked an exact field certificate.
func formatEpsSigns(eps []int) string {
	var b strings.Builder
	b.WriteByte('(')
	for i, s := range eps {
		if i > 0 {
			b.WriteByte(',')
		}
		if s < 0 {
			b.WriteString("-1")
		} else {
			b.WriteString("+1")
		}
	}
	b.WriteByte(')')
	return b.String()
}

// radicalComponentMaxNonExactDeps caps the number of non-exact (branch-splitting) dependencies
// this route will enumerate. CLAUDE.md §7 guardrail: the mathematically complete algorithm
// integrates ALL 2^d components and combines them with 2^d indicator functions (Schultz §7 Lemma
// 7.4); this is exactly what the code below does for d <= radicalComponentMaxNonExactDeps, so
// nothing about the MATH is truncated below the bound. Above it, integrating and re-verifying 32
// or more components (each itself a full IntegrateExpr call) is exponentially expensive for an
// integrand shape that does not arise from any test or regression in this repo, so the route
// declines and falls back to the pre-8p61 pipeline rather than silently doing a very large amount
// of work; it never drops a component's contribution, because it never starts building the answer
// at all above the bound.
const radicalComponentMaxNonExactDeps = 4

// integrateOverRadicalComponents integrates an integrand whose square roots are Kummer-dependent
// by splitting it into the components of its function algebra (Schultz §7 Lemma 7.4; Lang, Algebra
// II Cor 2.2 -- see the file header) and combining the per-component antiderivatives with the
// components' indicator functions. handled=false means "run the existing pipeline instead": either
// there is nothing here for this route (no dependent radicals), or a required step could not be
// completed to the exact standard CLAUDE.md §4 demands, in which case this function NEVER returns
// a guessed or partially-verified answer -- it declines outright.
func integrateOverRadicalComponents(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if strings.TrimSpace(expr) == "" || variable == "" {
		return nil, false
	}
	if opts == nil {
		opts = DefaultIntegrateOptions()
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return integrateRadicalComponentsOf(expr, parsed, variable, nil, opts, tracers...)
}

// integrateRadicalComponentsOf is integrateOverRadicalComponents for an integrand whose split is taken from image: expr with
// the numeric constants of values replaced by parameters (Ferratica-g9bqr; nil: image is expr). The dependencies are
// identities in those parameters, so they hold at the constants too. Everything that is integrated or checked has the
// constants written back. Which components occur is decided for free parameters only, so with values no verdict transfers.
func integrateRadicalComponentsOf(expr string, image ast.Expr, variable string, values map[string]ast.Expr, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	parsed := image
	writeBack := func(e ast.Expr) ast.Expr {
		for name, value := range values {
			e = substituteSymbolAST(e, name, value)
		}
		return e
	}
	splitParams := radicalTransportParams(variable, parsed)
	var params []string // without the names in values
	for _, p := range splitParams {
		if values[p] == nil {
			params = append(params, p)
		}
	}
	split, ok := computeSqrtComponentSplit(parsed, variable, splitParams)
	if !ok || len(split.deps) == 0 {
		return nil, false
	}

	allExact := true
	nonExactCount := 0
	for _, d := range split.deps {
		if !d.exact {
			allExact = false
			nonExactCount++
		}
	}

	if allExact {
		// Every dependency is exactly signed (Corless-Jeffrey Thm 5, ln q real): rewrite
		// through sqrt(q)*sqrt(P) and integrate the single resulting integrand directly,
		// with no branch split and no indicator functions at all.
		ci := writeBack(sqrtComponentIntegrand(parsed, split, nil))
		ciStr := strings.TrimSpace(formatExpr(ci))
		if ciStr == "" {
			return nil, false
		}
		outcome, err := IntegrateExpr(ciStr, variable, opts, tracers...)
		if err != nil || outcome == nil {
			return nil, false
		}
		outcome.Expr = expr
		note := "integrand rewritten through the exactly-signed radical identity sqrt(q)*sqrt(P) for a positive rational q (Corless-Jeffrey, \"The Unwinding Number\", Thm 5, ln q real: no branch split needed, function-algebra-components)"
		if outcome.Certificate != nil {
			if strings.TrimSpace(outcome.Certificate.Reason) == "" {
				outcome.Certificate.Reason = note
			} else {
				outcome.Certificate.Reason += "; " + note
			}
		}
		return outcome, true
	}

	if nonExactCount > radicalComponentMaxNonExactDeps {
		return nil, false
	}

	// Ferratica-81g2 stage 2: decide which of the 2^nonExactCount components actually
	// occur on a region of C (open CAD of the branch cuts, Collins 1975 /
	// McCallum-Parusiński-Paunescu 2019; component_realization.go). realizedOK=false means the
	// question could not be decided here (out of scope, a guardrail, or a validation failure):
	// every code below is then built and integrated exactly as before 81g2.
	nonExact := nonExactComponentDeps(split)
	realized, realizedOK := sampledSqrtComponents(split)
	if !realizedOK {
		realized, realizedOK = realizedSqrtComponents(split)
	}

	type componentResult struct {
		eps       []int
		zero      bool
		formatted string
		ciStr     string
		outcome   *IntegrationOutcome
		semantics IntegrationSemanticStatus
	}

	// Which component occurs can depend on the parameters: sqrt(a^2) is a for a > 0 and -a for a < 0, whatever x is. A
	// proof for one component then says nothing about the parameter values at which only another one occurs
	// (Ferratica-s180n): 1/(sqrt(a^2) - a + x*log(x)) has the integral log(log(x)) for a > 0. So with a parameter in
	// a dependency the verdict needs a proof on EVERY component that occurs.
	verdictNeedsAll := splitDependsOnParameters(split)
	var transferred *IntegrationOutcome

	total := 1 << uint(nonExactCount)
	components := make([]componentResult, 0, total)
	var omittedNames []string
	for code := 0; code < total; code++ {
		eps := make([]int, nonExactCount)
		for j := 0; j < nonExactCount; j++ {
			if code&(1<<uint(j)) != 0 {
				eps[j] = -1
			} else {
				eps[j] = 1
			}
		}
		if realizedOK {
			if cells, ok := realized[code]; !ok || len(cells) == 0 {
				// This component occurs on no region of C and on no real interval (k0co7): it need not be built, guarded
				// against recursion, or integrated at all -- its indicator vanishes off the
				// cuts, so it never contributes to the answer (Schultz's
				// int dx/(x+sqrt(x^2)) exclusion is exactly the case where the OTHER,
				// realized component is the one that is undefined, so this omission never
				// papers over that).
				omittedNames = append(omittedNames, componentIdentityString(nonExact, eps))
				continue
			}
		}
		ci := sqrtComponentIntegrand(parsed, split, eps)

		// Recursion guard: the substituted component integrand must ITSELF be free of
		// Kummer dependencies. If it is not, it is not yet a genuine field element and
		// recursing would either loop back into this same route or hand IntegrateExpr an
		// integrand that is still a zero-divisor-bearing algebra element -- decline.
		ciSplit, ciOK := computeSqrtComponentSplit(ci, variable, splitParams)
		if !ciOK || len(ciSplit.deps) != 0 {
			return nil, false
		}
		free := ci
		ci = writeBack(ci)

		fb := NewFieldBuilderWithParams(variable, params)
		rf, err := fb.BuildNormalized(ci)
		if err != nil || rf == nil {
			// Building the component failed -- most notably a division by zero, meaning
			// the integrand is genuinely undefined on this whole component (Schultz's
			// int dx/(x+sqrt(x^2)) exclusion: on the component where sqrt(x^2) = -x, the
			// denominator x+sqrt(x^2) vanishes identically). No single formula can then
			// be correct on every component, so decline the WHOLE combination rather than
			// silently drop this one and answer only for the others.
			return nil, false
		}
		if rf.IsZero() {
			components = append(components, componentResult{eps: eps, zero: true})
			continue
		}

		ciStr := strings.TrimSpace(formatExpr(ci))
		if ciStr == "" {
			return nil, false
		}
		if answer, sub, ok := componentAnswerForFreeConstants(free, ciStr, variable, values, params, opts, tracers); ok {
			components = append(components, componentResult{eps: eps, formatted: answer, ciStr: ciStr, outcome: sub, semantics: sub.Semantics})
			continue
		}
		outcomeEps, err := IntegrateExpr(ciStr, variable, opts, tracers...)
		if err != nil || outcomeEps == nil {
			return nil, false
		}

		// Non-elementary transfer (81g2 stage 2): this code is REALIZED (every code reaching
		// this point is, when realizedOK -- unrealized codes were skipped above), so if its own
		// integrand is proved non-elementary, that verdict transfers to the WHOLE integral: on
		// the region of C this component occurs, the integrand equals the component integrand
		// exactly, and the component integrand's field embeds as a differential field of
		// meromorphic functions there (Schultz §7 Lemma 7.4), so an elementary antiderivative of
		// the whole integrand would restrict to one of the component integrand, contradicting
		// its own non-elementarity. Any OTHER non-Success outcome (partial, unsupported, a
		// special-function answer) keeps today's decline below -- this transfer only fires for
		// a PROOF of non-elementarity, never a heuristic guess.
		//
		// Only the VERDICT transfers (review of PR #127): the transferred outcome is built
		// FRESH. The component's ExactResult (NonElementaryPart, Abelian classification and
		// certificate data), Formatted text, Trace, Assumptions, Extensions, Residuals and
		// Certificate all describe the COMPONENT integrand, so copying any of them would hand
		// IntegrateExpr callers data inconsistent with the original integrand (and, for the
		// Certificate pointer, would mutate the component's own certificate). For the same
		// reason IntegrationSemanticCertifiedAbelianIntegral is a component-local
		// classification: only "proved non-elementary" is a statement about the whole integrand.
		if realizedOK && len(values) == 0 && outcomeEps.Status == IntegrationStatusNonElementary &&
			(outcomeEps.Semantics == IntegrationSemanticProvedNonElementary ||
				outcomeEps.Semantics == IntegrationSemanticCertifiedAbelianIntegral) {
			// The region must meet the real line: sqrt((x^2+1)^2) = -(x^2+1) holds for complex x only.
			if !verdictNeedsAll && !agreeOnPartOfRealLine(parsed, ci, variable) {
				return nil, false
			}
			name := componentIdentityString(nonExact, eps)
			var sampleStr string
			if cells := realized[code]; len(cells) > 0 {
				uF, _ := cells[0].u.Float64()
				vF, _ := cells[0].v.Float64()
				sampleStr = formatComplexFloat(complex(uF, vF), 4)
			}
			note := fmt.Sprintf("; transferred from component %s, which occurs on a region of C "+
				"(sample x = %s): on that region the integrand equals the component "+
				"integrand, whose field embeds as a differential field of meromorphic functions "+
				"there (Schultz §7 Lemma 7.4), so an elementary antiderivative of the integrand "+
				"would restrict to one of the component integrand", name, sampleStr)
			verdict := transferComponentNonElementary(expr, variable, outcomeEps, note)
			if !verdictNeedsAll {
				return verdict, true
			}
			if transferred == nil {
				transferred = verdict
			}
			continue
		}

		got := strings.TrimSpace(outcomeEps.Formatted)
		expanded := false
		if explicit, isQuadratic := expandQuadraticRootSums(got); isQuadratic { // the indicators need a parseable answer
			if e, errs := parser.Parse(explicit); len(errs) == 0 && e != nil {
				got, expanded = strings.TrimSpace(formatExpr(simplifyOutputASTMode(e, variable, true))), true
			}
		}
		if got == "" || isNonElementaryOutputString(got) || containsNonParserDisplayNotation(got) {
			// A component that is non-elementary or undecided needs the region-
			// realization question of bead c3q0 (does this component's region actually
			// occur for real x, or only for complex/parametric values?) before any
			// verdict could transfer to the whole answer -- decline rather than guess.
			return nil, false
		}
		if _, errs := parser.Parse(got); len(errs) > 0 {
			return nil, false
		}
		semantics := outcomeEps.Semantics
		if outcomeEps.Status != IntegrationStatusSuccess || expanded {
			// Status alone is not a reliable proxy here: classifyIntegrationOutcome
			// (integration_service.go) marks an answer "unsupported" whenever its OWN
			// secondary re-verification was SKIPPED, and
			// skipHeuristicVerificationAfterExactAlgebraicCore skips exactly that for
			// every algebraic answer that prints both "sqrt(" and "log(" -- the common
			// shape of a quadratic-radical log part, and in particular the shape of
			// EVERY component of this file's own flagship example
			// (sqrt(x)*sqrt(x+1)+sqrt(x^2+x): its +1 component integrates to
			// (x+1/2)*sqrt(x^2+x)+(1/4)*log(...), Status=unsupported despite being an
			// exact-core answer). Falling back to the pre-8p61 pipeline there reproduces
			// the very defect this file exists to fix (confirmed by complex AD: the old
			// merged-radical answer is off by O(1) at x=-2.5+-0.1i and x=-0.5+-0.1i).
			// So when Status disagrees, fall through to an INDEPENDENT check using this
			// package's own established rigor (radical_branch_transport.go): an exact
			// field certificate first, then the principal-branch complex-AD identity
			// test also used as this whole route's final defence-in-depth. Never trust
			// Formatted text alone.
			exact := radicalTransportCertifiesExactly(got, ciStr, variable)
			if !exact && !radicalTransportVerifies(got, ciStr, variable, radicalTransportBindings(params)) {
				return nil, false
			}
			if exact && expanded && !answerHasSpecialFunction(got) {
				semantics = IntegrationSemanticProvedElementary // the root sum itself counted as unverified
			}
		}
		components = append(components, componentResult{eps: eps, formatted: got, ciStr: ciStr, outcome: outcomeEps, semantics: semantics})
	}

	if transferred != nil {
		if len(components) > 0 {
			return nil, false
		}
		return transferred, true
	}

	var answer ast.Expr
	var nonzero []componentResult
	// Exactly one component was built at all (81g2 stage 2: every OTHER code was omitted above
	// because the CAD found it occurs on no region of C): its indicator is identically 1 on C
	// minus the cuts (there is nothing else to distinguish it from), so the answer is just that
	// component's own F, with no indicator multiplied in at all.
	if len(components) == 1 {
		only := components[0]
		if only.zero {
			answer = ast.NewNumberLiteral(big.NewRat(0, 1))
		} else {
			fAST, errs := parser.Parse(only.formatted)
			if len(errs) > 0 || fAST == nil {
				return nil, false
			}
			answer = fAST
		}
		nonzero = append(nonzero, only)
	} else if nonExactCount == 1 && len(components) == 2 && !components[0].zero && !components[1].zero {
		// One dependency: the indicators are (1 +- s)/2 with s = sqrt(Z)/W, so
		// e_+ F_+ + e_- F_- = (F_+ + F_-)/2 + s (F_+ - F_-)/2. Equal component answers need no
		// indicator at all; opposite ones collapse to s*F_+. Equality is decided exactly in the
		// builder's field (the component answers carry only independent radicals, so that field
		// is a field); anything undecided keeps the general indicator form below. The single-
		// dependency shortcut applies only when BOTH components were built above, i.e. both are
		// realized whenever realizedOK (an unrealized one would have made len(components)==1,
		// already handled above).
		plus, minus := components[0], components[1] // code 0 is eps = +1
		if relation := componentAnswersRelation(plus.formatted, minus.formatted, variable, params); relation != 0 {
			fAST, errs := parser.Parse(plus.formatted)
			if len(errs) > 0 || fAST == nil {
				return nil, false
			}
			if relation > 0 {
				answer = fAST
			} else {
				answer = ast.NewMul(writeBack(sqrtComponentSign(split)), fAST)
			}
			nonzero = append(nonzero, plus, minus)
		}
	}
	for _, c := range components {
		if answer != nil && len(nonzero) == len(components) {
			break // already combined by the single-dependency shortcut above
		}
		if c.zero {
			continue
		}
		fAST, errs := parser.Parse(c.formatted)
		if len(errs) > 0 || fAST == nil {
			return nil, false
		}
		indicator := writeBack(sqrtComponentIndicator(split, c.eps))
		term := ast.NewMul(indicator, fAST)
		if answer == nil {
			answer = term
		} else {
			answer = ast.NewAdd(answer, term)
		}
		nonzero = append(nonzero, c)
	}
	if answer == nil {
		// Every component integrates to zero (the sum telescopes to 0 identically).
		answer = ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	answerStr := strings.TrimSpace(formatExpr(answer))
	if answerStr == "" {
		return nil, false
	}

	// Defence in depth (CLAUDE.md §4): even though the combination follows from an exact
	// algebraic identity, require the combined answer to verify by principal-branch
	// complex AD against the ORIGINAL integrand before accepting it.
	if !radicalTransportVerifies(answerStr, expr, variable, radicalTransportBindings(params)) {
		return nil, false
	}

	var notExact []string
	allComponentsExact := true
	for _, c := range nonzero {
		if !radicalTransportCertifiesExactly(c.formatted, c.ciStr, variable) {
			allComponentsExact = false
			notExact = append(notExact, formatEpsSigns(c.eps))
		}
	}

	var outcome *IntegrationOutcome
	semantics := IntegrationSemanticProvedElementary
	if len(nonzero) > 0 {
		base := nonzero[0].outcome
		outcome = &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			ExactResult:    base.ExactResult,
			Trace:          base.Trace,
			Assumptions:    base.Assumptions,
			Extensions:     base.Extensions,
			Residuals:      base.Residuals,
			UsedHeuristics: base.UsedHeuristics,
		}
		rank := -1
		for _, c := range nonzero {
			if r := semanticElementaryRank(c.semantics); r > rank {
				rank = r
				semantics = c.semantics
			}
		}
	} else {
		outcome = &IntegrationOutcome{Expr: expr, Variable: variable}
	}
	outcome.Formatted = answerStr
	outcome.Status = IntegrationStatusSuccess
	outcome.Semantics = semantics
	// A component answer that shipped as pending review (Ferratica-6mvdk) makes the combination
	// pending review: the complex-AD identity test above is a numeric defence in depth, and the exact
	// identity behind the combination is only as good as the component answers it combines. Accepted
	// exactly as before (the record stays Valid); only Verified and the label change.
	anyPending := false
	for _, c := range nonzero {
		if outcomeIsPendingReview(c.outcome) {
			anyPending = true
			break
		}
	}

	reason := "combined via the indicator functions of the function algebra's components " +
		"(Schultz, \"Trager's algorithm for integration of algebraic functions revisited\" " +
		"§7 Lemma 7.4; Lang, Algebra II, GTM 211, Cor 2.2): "
	if allComponentsExact {
		reason += "exact on every component"
	} else {
		reason += "exact field certificate unavailable on component(s) " + strings.Join(notExact, ", ") +
			"; accepted by the principal-branch complex-AD identity test"
	}
	if len(omittedNames) > 0 {
		reason += "; component(s) " + strings.Join(omittedNames, "; ") +
			" occur on no region of C and on no real interval (open CAD of the branch cuts in the x-plane and on the real axis, Collins 1975 / " +
			"McCallum-Parusiński-Paunescu 2019), so their indicators vanish off the cuts and they are omitted"
	}
	componentsVerification := newVerified("verified by principal-branch complex AD against the original integrand at samples straddling every dependent radical's cut (radicalTransportVerifies)")
	if anyPending {
		componentsVerification = pendingReviewRecord("combined from component answers of which at least one is pending review (unverified); " +
			"the combination passed the principal-branch complex AD identity test against the original integrand at samples straddling every dependent radical's cut (radicalTransportVerifies)")
	}
	if semanticElementaryRank(semantics) == semanticElementaryRank(IntegrationSemanticUnsupported) {
		// A component answer whose own check was skipped carries the label of a non-answer. The combination has
		// passed the check above, so it is labelled by that (Ferratica-g9bqr).
		switch {
		case !answerHasSpecialFunction(answerStr):
			outcome.Semantics = successSemantics(componentsVerification)
		case CertifiesSpecialFunctionAntiderivative(expr, answerStr, variable):
			outcome.Semantics = IntegrationSemanticCertifiedSpecialFunction
		}
	}
	outcome.Certificate = &IntegrationCertificate{
		Engine:       "function-algebra-components",
		Method:       "function-algebra-components",
		Verified:     componentsVerification.Certifies(),
		Verification: componentsVerification,
		Reason:       reason,
	}
	return outcome, true
}

// transferComponentNonElementary builds the outcome for the WHOLE integrand expr from a realized
// component whose own outcome (comp) is a proof of non-elementarity (81g2 stage 2). It is FRESH:
// nothing but the verdict, the component's stated reason (extended by note) and the
// UsedHeuristics flag is taken from comp, and no pointer of comp is shared with the result, so
// extending the reason cannot mutate the component's own certificate.
func transferComponentNonElementary(expr, variable string, comp *IntegrationOutcome, note string) *IntegrationOutcome {
	componentReason := ""
	if comp.ExactResult != nil {
		componentReason = strings.TrimSpace(comp.ExactResult.NonElementaryReason)
	}
	if componentReason == "" && comp.Certificate != nil {
		componentReason = strings.TrimSpace(comp.Certificate.Reason)
	}
	if componentReason == "" {
		componentReason = "the component integrand is proved non-elementary"
	}
	reason := componentReason + note
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Status:    IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary,
		Formatted: "Non-elementary integral",
		ExactResult: &IntegrationResult{
			IsElementary:        false,
			NonElementaryReason: reason,
		},
		Certificate: &IntegrationCertificate{
			Engine: "function-algebra-components",
			Method: "component non-elementary transfer",
			Reason: reason,
		},
		UsedHeuristics: comp.UsedHeuristics,
	}
}

// sqrtComponentSign returns s = sqrt(Z)/W for the single non-exact dependency of split: s is 1 on
// the component where sqrt(Z) = W and -1 where sqrt(Z) = -W, a locally constant function with
// s^2 = 1 and D(s) = 0 (it is 2*e_+ - 1 for the indicator e_+ of Schultz §7 Lemma 7.4).
func sqrtComponentSign(split sqrtComponentSplit) ast.Expr {
	for _, d := range split.deps {
		if !d.exact {
			return ast.NewDiv(ast.NewCall("sqrt", d.atom.radicand), d.W)
		}
	}
	return ast.NewNumberLiteral(big.NewRat(1, 1))
}

// containsSqrtOrPowNode reports whether e contains a sqrt(...) call or a `^` (BinaryPow) operator
// anywhere in the tree -- the cheapest possible necessary condition for a square root to exist at
// all in e, let alone a Kummer-DEPENDENT one. guardBranchBlindAnswer runs on EVERY IntegrateExpr
// call (task spec, Ferratica-g1ha), so this bails out before computeSqrtComponentSplit's
// heavier walk (collectSqrtRadicalAtoms, the GF(2) square-class solver) on the overwhelming
// majority of integrands, which contain no radical of any kind.
func containsSqrtOrPowNode(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			return true
		}
		return containsSqrtOrPowNode(t.Left) || containsSqrtOrPowNode(t.Right)
	case *ast.UnaryExpr:
		return containsSqrtOrPowNode(t.Expr)
	case *ast.CallExpr:
		if t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") {
			return true
		}
		for _, a := range t.Args {
			if containsSqrtOrPowNode(a) {
				return true
			}
		}
	}
	return false
}

// guardBranchBlindAnswer is IntegrateExpr's last defence against shipping a BRANCH-BLIND answer
// (Ferratica-g1ha) for an integrand whose own square roots are Kummer-dependent.
//
// integrateOverRadicalComponents above is tried FIRST (wired into IntegrateExpr before this
// function ever runs) and, when it succeeds, combines every realized component with its indicator
// (Schultz §7 Lemma 7.4) -- a formula valid on every region of C. But that route can DECLINE for
// perfectly good reasons that have nothing to do with whether a formula exists at all: the CAD
// guardrail, a component whose own IntegrateExpr call comes back special-function or partial, a
// verification step that could not certify the combination, and so on (see the "return nil, false"
// sites above). When it declines, IntegrateExpr falls through to integrateExprUntransported, the
// pre-8p61 pipeline, which knows nothing about components: it MERGES the dependent radicals
// (normalizeForVerification's rewriteSqrtProductForVar and friends) and integrates the single,
// merged-radical integrand. That merged integrand is only ONE component of the function algebra
// (Def. 7.1), so the formula it returns is correct on that component's region of C and WRONG
// wherever a different, realized component's sign pattern holds -- exactly the defect measured in
// this task's background table for sqrt(x)*sqrt(x^2+1) + sqrt(x^3+x) (twice the +1 component's
// answer, wrong wherever sqrt(x^3+x) = -sqrt(x)*sqrt(x^2+1)).
//
// This function does not try to fix or re-derive the answer: it only asks verifyAcrossRadicalComponents
// (verification_components.go) -- the SAME branch-aware machinery that already guards
// VerifyByDifferentiation -- whether that merged-radical answer is DECISIVELY refuted on some
// component that the open CAD (component_realization.go) proves occurs on a region of C. Only a
// decisive refutation (Valid==false, an Error, not Skipped, Details beginning "refuted:" --
// verifyAcrossRadicalComponents's own vocabulary for "a witness point disagreed") blocks the
// answer; every inconclusive verdict (numericRescueOrKeep's abstention, "verification
// inconclusive on component(s)...", "...but no sample point evaluated decisively") leaves outcome
// exactly as today, because those verdicts do not prove the answer wrong anywhere (CLAUDE.md §4:
// never manufacture a decline the mathematics does not support).
func guardBranchBlindAnswer(expr, variable string, outcome *IntegrationOutcome, err error) *IntegrationOutcome {
	if err != nil || outcome == nil {
		return outcome
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || variable == "" {
		return outcome
	}
	if !containsSqrtOrPowNode(parsed) {
		return outcome
	}

	params := radicalTransportParams(variable, parsed)
	split, ok := computeSqrtComponentSplit(parsed, variable, params)
	if !ok || len(nonExactComponentDeps(split)) == 0 {
		// No Kummer dependency in expr's OWN square roots at all (or the split could not be
		// decided): integrateOverRadicalComponents had no reason to run in the first place, so
		// there is no branch-blindness question here for THIS function to guard against.
		return outcome
	}

	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || formatted == UndecidedIntegralText ||
		containsNonParserDisplayNotation(formatted) {
		return outcome
	}
	answerAST, errs := parser.Parse(formatted)
	if len(errs) > 0 || answerAST == nil {
		return outcome
	}

	ver, handled := verifyAcrossRadicalComponents(expr, formatted, parsed, answerAST, variable)
	if !handled || ver == nil {
		return outcome
	}
	if !ver.Refuted() || !strings.HasPrefix(strings.TrimSpace(ver.Details), "refuted:") {
		// Inconclusive or skipped (undecided realization, no decisive sample point, the 2^d
		// guardrail, ...): never a proof the answer is wrong, so it must not block it (spec,
		// CLAUDE.md §4). Only a decisive COMPONENT witness vetoes the answer. A real-axis numeric
		// refutation (numericRescueOrKeep) is also a Refuted verdict, but it says nothing about a
		// branch component, and this veto's wording is about one, so it keeps declining to veto as
		// before; the "refuted:" prefix is the component witness's spelling.
		return outcome
	}

	reason := fmt.Sprintf(
		"the merged-radical answer %s is refuted on a component of the function algebra that occurs "+
			"on C (%s); the function-algebra route could not integrate every realized component, so no "+
			"answer valid on every region of C was found (Ferratica-g1ha)",
		formatted, ver.Details)
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: UndecidedIntegralText,
		Status:    IntegrationStatusUnsupported,
		Semantics: IntegrationSemanticUnsupported,
		Certificate: &IntegrationCertificate{
			Engine:       "function-algebra-components",
			Method:       "function-algebra-components",
			Verified:     false,
			Verification: ver,
			Reason:       reason,
		},
	}
}

// componentAnswersRelation reports +1 when the two component answers are equal, -1 when they are
// negatives of each other, and 0 when neither is certified. The test is exact: both differences
// are built in one field over the variable and parameters and checked for zero. A build failure
// or panic returns 0, which only keeps the general indicator form.
func componentAnswersRelation(a, b, variable string, params []string) (relation int) {
	defer func() {
		if recover() != nil {
			relation = 0
		}
	}()
	for _, candidate := range []struct {
		op  string
		rel int
	}{{"-", 1}, {"+", -1}} {
		e, errs := parser.Parse("(" + a + ")" + candidate.op + "(" + b + ")")
		if len(errs) > 0 || e == nil {
			return 0
		}
		rf, err := NewFieldBuilderWithParams(variable, params).BuildNormalized(e)
		if err == nil && rf != nil && rf.Simplify().IsZero() {
			return candidate.rel
		}
	}
	return 0
}
