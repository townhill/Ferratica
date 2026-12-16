package polynomial

// Branch-aware VerifyByDifferentiation over the components of a function algebra
// (Ferratica-c3q0).
//
// The defect: VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))",
// "log(x + sqrt(x^2 + 199*x + 9900) + 199/2)", "x") returned "verified" even though the answer is
// WRONG for x < -100. normalizeForVerification merges the integrand's product
// sqrt(x+100)*sqrt(x+99) into sqrt((x+100)*(x+99)) and the builder then treats that as the SAME
// generator as the answer's own sqrt(x^2+199*x+9900) -- exactly right when the two radicals are
// Kummer-independent, but here they are DEPENDENT (Corless-Jeffrey, "The Unwinding Number",
// SIGSAM Bulletin 30(2) 1996, Thm 5, pdf/Corless_Jeffrey_The_Unwinding_Number_SIGSAM_Bulletin_1996.pdf):
// the two sides agree up to a LOCALLY CONSTANT sign that is +1 on part of C and -1 elsewhere, so
// treating them as one field element certifies only the +1 part.
//
// Source: E. Schultz, "Trager's algorithm for integration of algebraic functions revisited"
// (repo: pdf/done/IntegrationOnCurves.md), §7, Def. 7.1 / Lemma 7.4: with dependent radicals the
// ring the two sides actually live in is not a field but a function ALGEBRA, isomorphic (Lang,
// Algebra II, GTM 211, Cor 2.2 -- the Chinese Remainder Theorem -- combined with Ch. VI §8, Kummer
// theory) to a direct product of 2^d function FIELDS, one per choice of sign eps in {+1,-1}^d for
// the d independent non-exact dependent radicals. D(answer) = integrand identically iff it holds
// in every factor; radical_components.go already builds exactly this decomposition to INTEGRATE
// such integrands (Ferratica-8p61) -- this file reuses computeSqrtComponentSplit and
// sqrtComponentIntegrand unchanged to VERIFY a candidate answer against it, splitting BOTH sides
// into their per-component substitutions and checking each factor on its own, where the radicals
// really are independent and the existing machinery (radicalTransportCertifiesExactly /
// verifyByComplexADAt, radical_branch_transport.go) is decisive.
//
// A component that fails the identity only refutes the whole answer if some region of C actually
// REALIZES it. A FAILING component first triggers a witness search (findComponentWitness): a
// point where the failing component's own branch condition sqrt(Z_j)/W_j = eps_j genuinely holds
// (principal branches, cdEval) AND the ORIGINAL, unsplit pair disagree there. Finding one is
// decisive and is never softened by numericRescueOrKeep.
//
// Ferratica-81g2 stage 2: whether a component occurs on C at all used to be the open
// problem of Corless-Jeffrey §7 (not finding a witness left it undecided and fell back to the
// ordinary numeric rescue). It is now DECIDED exactly, for generic real parameter values, whenever
// realizedSqrtComponents (component_realization.go) can compute it: the open CAD of the branch
// cuts (Collins 1975 / McCallum-Parusiński-Paunescu 2019) finds every region of C the split's
// radicands actually reach, so "no witness the fast search reaches" is replaced by "does the CAD
// say this component occurs at all" -- a FAILING component that the CAD says occurs nowhere no
// longer blocks the answer (its Details say so explicitly), and a FAILING component the CAD says
// does occur is searched again, over the CAD's own realizing cells this time, before falling back.
// The sample-based witness search above stays as a strictly cheaper fast path attempted first;
// realizedSqrtComponents is called only where that search comes up empty. When
// realizedSqrtComponents itself declines (ok=false: out of scope, a guardrail, or a validation
// failure), behaviour is exactly the pre-81g2 fallback, unchanged.
//
// normalizeForVerification is deliberately NEVER called on this path (it is what re-introduces the
// dependency in the first place -- see its callers in VerifyByDifferentiation): this file works
// from the RAW parsed ASTs throughout.
import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// verifyAcrossRadicalComponents is VerifyByDifferentiation's entry point for the function-algebra
// route. handled=false means "the ordinary pipeline should run instead": either the union of the
// integrand's and answer's square roots has no Kummer dependency at all (computeSqrtComponentSplit
// found nothing, or everything it found is exactly signed -- see radical_components.go's exact
// case, Corless-Jeffrey Thm 5 with ln q real, which needs no split), so there is nothing for this
// file to do, or the split could not be computed at all (!ok), in which case the caller must not
// guess and should fall through to the existing, non-component-aware verification.
//
// iAST is the integrand's own AST, aAST the candidate antiderivative's (VerifyByDifferentiation's
// "integral" argument) -- named to match sqrtComponentIntegrand's callers in radical_components.go.
func verifyAcrossRadicalComponents(integrand, integral string, iAST, aAST ast.Expr, variable string) (*VerificationResult, bool) {
	if iAST == nil || aAST == nil || variable == "" {
		return nil, false
	}
	// The union, integrand first, so a dependency discovered in the ANSWER (e.g. the merged
	// sqrt(x^2+199*x+9900)) is always expressed over a basis built from the INTEGRAND's own
	// radicals first (computeSqrtComponentSplit's atom-discovery order follows the AST walk,
	// which visits ast.NewAdd's Left child -- iAST -- before its Right -- aAST).
	params := radicalTransportParams(variable, iAST, aAST)
	// The radical sqrt(1-1/u^2) of D arcsec(u) = u'/(u^2*sqrt(1-1/u^2)) (builder_inverse_trig.go) is built
	// from the call, not written in either AST. It heads the atom walk, so a dependent sqrt(u^2-1) of the
	// answer is expressed over the very generator the derivative uses, and each component is decided
	// exactly instead of by a float sweep that a cancelling answer defeats (asec(x)^4/x^5 was "refuted"
	// at relative error 1.8e-6 while complex AD confirms it to 4e-14; Ferratica-egnyy).
	union := ast.Expr(ast.NewAdd(iAST, aAST))
	if extra := inverseSecantDerivativeRadicals(variable, iAST, aAST); extra != nil {
		union = ast.NewAdd(extra, union)
	}
	split, ok := computeSqrtComponentSplit(union, variable, params)
	if !ok {
		return nil, false
	}
	nonExact := nonExactComponentDeps(split)
	d := len(nonExact)
	if d == 0 {
		return nil, false
	}
	if d > radicalComponentMaxNonExactDeps {
		// CLAUDE.md §7 guardrail, same bound and same reasoning as
		// radical_components.go's integrateOverRadicalComponents: 2^d components for d > 4
		// non-exact dependencies does not arise from any test or regression here, and
		// enumerating dozens of components (each its own field build plus a complex-AD
		// sweep) would be exponential in a shape that never occurs -- decline outright
		// rather than silently truncate which components get checked.
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(nil,
			fmt.Sprintf("verification inconclusive: 2^%d branch components exceed the guardrail of 2^%d", d, radicalComponentMaxNonExactDeps))), true
	}

	bindings := radicalTransportBindings(params)
	total := 1 << uint(d)

	type componentVerdict struct {
		eps    []int
		status string // "exact", "numeric", "fail", "unknown"
	}
	verdicts := make([]componentVerdict, 0, total)
	for code := 0; code < total; code++ {
		eps := epsFromComponentCode(code, d)
		ci := sqrtComponentIntegrand(iAST, split, eps)
		ca := sqrtComponentIntegrand(aAST, split, eps)
		ciStr := strings.TrimSpace(formatExpr(ci))
		caStr := strings.TrimSpace(formatExpr(ca))
		if ciStr == "" || caStr == "" {
			verdicts = append(verdicts, componentVerdict{eps, "unknown"})
			continue
		}

		// PASS_EXACT: within one component every radical (the independent basis, plus
		// whichever exact dependencies were rewritten unsplit) is Kummer-independent, so
		// ci/ca live in an honest field and the exact core (raw ASTs, no
		// normalizeForVerification -- see radical_branch_transport.go's header) is
		// decisive on its own.
		if radicalTransportCertifiesExactly(caStr, ciStr, variable) {
			verdicts = append(verdicts, componentVerdict{eps, "exact"})
			continue
		}

		// Otherwise fall back to the principal-branch complex-AD identity test, which is
		// equally decisive here for the same reason (component radicals are independent),
		// at every generic parameter binding.
		allBindingsPass := true
		anyDecisiveFail := false
		for _, b := range bindings {
			v, err := verifyByComplexADAt(caStr, ciStr, variable, b, radicalTransportSamples)
			if err != nil {
				allBindingsPass = false
				continue
			}
			enoughChecked := v.checked*3 >= 2*len(radicalTransportSamples)
			if !(enoughChecked && v.worst <= 1e-7) {
				allBindingsPass = false
			}
			if enoughChecked && v.worst > 1e-6 {
				anyDecisiveFail = true
			}
		}
		switch {
		case allBindingsPass:
			verdicts = append(verdicts, componentVerdict{eps, "numeric"})
		case anyDecisiveFail:
			verdicts = append(verdicts, componentVerdict{eps, "fail"})
		default:
			verdicts = append(verdicts, componentVerdict{eps, "unknown"})
		}
	}

	exactCount, failCount, unknownCount := 0, 0, 0
	for _, v := range verdicts {
		switch v.status {
		case "exact":
			exactCount++
		case "fail":
			failCount++
		case "unknown":
			unknownCount++
		}
	}

	if failCount == 0 && unknownCount == 0 {
		details := fmt.Sprintf("✓ verified: D(integral) = integrand on all %d components of the function algebra (Schultz §7 Lemma 7.4)", total)
		if exactCount == total {
			details += " (exact)"
		} else {
			details += fmt.Sprintf(" (%d of %d exact; the rest by principal-branch complex AD, decisive per component because its radicals are independent)", exactCount, total)
		}
		return newVerified(details), true
	}

	if failCount > 0 {
		// A component that fails the algebraic identity refutes the WHOLE answer only if
		// some region of C realizes it (Corless-Jeffrey §7). Search every failing
		// component for a witness before concluding anything.
		for _, v := range verdicts {
			if v.status != "fail" {
				continue
			}
			if w, found := findComponentWitness(integrand, integral, variable, split, v.eps, bindings); found {
				name := componentIdentityString(nonExact, v.eps)
				details := fmt.Sprintf(
					"refuted: D(integral) != integrand on component %s; witness x = %s%s, relative error %.3e",
					name, formatComplexFloat(w.point, 4), formatComponentBinding(w.binding, params), w.relErr,
				)
				return newRefuted(fmt.Errorf("D(integral) != integrand on component %s at witness x = %s",
					name, formatComplexFloat(w.point, 4)), details), true
			}
		}
		// The fast, sample-based witness search above found nothing. Before falling back to
		// "whether they occur is undecided", decide the question exactly: the open CAD of the
		// branch cuts (Corless-Jeffrey p.28) computes exactly which components occur on C for
		// generic real parameters (component_realization.go). This settles the §7 open problem
		// whenever it can be computed at all.
	}

	realized, realizedOK := realizedSqrtComponents(split)
	if !realizedOK {
		// Existing (pre-81g2) fallback, unchanged: realization could not be decided.
		if failCount > 0 {
			var names []string
			for _, v := range verdicts {
				if v.status == "fail" {
					names = append(names, componentIdentityString(nonExact, v.eps))
				}
			}
			return numericRescueOrKeep(integrand, integral, variable, newInconclusive(nil,
				"D(integral) = integrand fails on component(s) "+strings.Join(names, "; ")+" that no test point realizes; whether they occur is undecided (Corless-Jeffrey §7)")), true
		}
		var unknownNames []string
		for _, v := range verdicts {
			if v.status == "unknown" {
				unknownNames = append(unknownNames, componentIdentityString(nonExact, v.eps))
			}
		}
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(nil,
			"verification inconclusive on component(s) "+strings.Join(unknownNames, "; "))), true
	}

	isRealized := func(eps []int) bool {
		cells, ok := realized[componentCodeFromEps(eps)]
		return ok && len(cells) > 0
	}

	// Some failing verdict's code is realized: search its cells for a decisive witness.
	var realizedFails []componentVerdict
	for _, v := range verdicts {
		if v.status == "fail" && isRealized(v.eps) {
			realizedFails = append(realizedFails, v)
		}
	}
	if len(realizedFails) > 0 {
		for _, v := range realizedFails {
			cells := realized[componentCodeFromEps(v.eps)]
			if w, found := componentRealizationWitness(cells, integral, integrand, variable, nonExact, v.eps); found {
				name := componentIdentityString(nonExact, v.eps)
				details := fmt.Sprintf(
					"refuted: D(integral) != integrand on component %s, which occurs on a region of C "+
						"(open CAD of the branch cuts, Collins 1975 / McCallum-Parusiński-Paunescu 2019); "+
						"witness x = %s%s, relative error %.3e",
					name, formatComplexFloat(w.point, 4), formatComponentBinding(w.binding, params), w.relErr,
				)
				return newRefuted(fmt.Errorf("D(integral) != integrand on component %s at witness x = %s",
					name, formatComplexFloat(w.point, 4)), details), true
			}
		}
		var names []string
		for _, v := range realizedFails {
			names = append(names, componentIdentityString(nonExact, v.eps))
		}
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(nil,
			"D(integral) = integrand fails on component(s) "+strings.Join(names, "; ")+
				", which occur on C (open CAD), but no sample point evaluated decisively")), true
	}

	// No failing code is realized. If some UNKNOWN code is realized, the identity on it could
	// not be settled either way, and it does occur -- inconclusive, not a pass.
	var realizedUnknownNames []string
	for _, v := range verdicts {
		if v.status == "unknown" && isRealized(v.eps) {
			realizedUnknownNames = append(realizedUnknownNames, componentIdentityString(nonExact, v.eps))
		}
	}
	if len(realizedUnknownNames) > 0 {
		return numericRescueOrKeep(integrand, integral, variable, newInconclusive(nil,
			"verification inconclusive on component(s) "+strings.Join(realizedUnknownNames, "; "))), true
	}

	// Every realized component passes (whether PASS_EXACT or the numeric complex-AD identity):
	// the answer is correct on every region of C for generic real parameters.
	totalRealized, exactRealized := 0, 0
	for _, v := range verdicts {
		if !isRealized(v.eps) {
			continue
		}
		totalRealized++
		if v.status == "exact" {
			exactRealized++
		}
	}
	details := fmt.Sprintf(
		"✓ verified: D(integral) = integrand on every component of the function algebra that occurs on C "+
			"(%d of %d; open CAD of the branch cuts, Collins 1975 / McCallum-Parusiński-Paunescu 2019)",
		totalRealized, total)
	if exactRealized == totalRealized {
		details += " (exact)"
	} else {
		details += fmt.Sprintf(" (%d of %d realized components exact; the rest by principal-branch complex AD, decisive per component)", exactRealized, totalRealized)
	}
	var unrealizedFailNames []string
	for _, v := range verdicts {
		if v.status == "fail" && !isRealized(v.eps) {
			unrealizedFailNames = append(unrealizedFailNames, componentIdentityString(nonExact, v.eps))
		}
	}
	if len(unrealizedFailNames) > 0 {
		details += "; component(s) " + strings.Join(unrealizedFailNames, "; ") + " fail but occur on no region of C and on no real interval (open CAD of the x-plane and of the real axis)"
	}
	if len(params) > 0 {
		details += fmt.Sprintf(" (for generic real values of %s)", strings.Join(params, ", "))
	}
	return newVerified(details), true
}

// nonExactComponentDeps returns split's non-exact (branch-splitting) dependencies in order --
// exactly the ones sqrtComponentIntegrand consumes eps entries for (radical_components.go).
func nonExactComponentDeps(split sqrtComponentSplit) []sqrtDependency {
	var out []sqrtDependency
	for _, d := range split.deps {
		if !d.exact {
			out = append(out, d)
		}
	}
	return out
}

// epsFromComponentCode decodes code in [0, 2^n) into a sign vector, bit j giving eps[j] = -1 when
// set and +1 otherwise -- the same encoding radical_components.go's integrateOverRadicalComponents
// uses, so a component computed here and one computed there for the same code agree.
func epsFromComponentCode(code, n int) []int {
	eps := make([]int, n)
	for j := 0; j < n; j++ {
		if code&(1<<uint(j)) != 0 {
			eps[j] = -1
		} else {
			eps[j] = 1
		}
	}
	return eps
}

// componentIdentityString names a component by its non-exact dependencies' signed identities,
// e.g. "sqrt(x^2 + 199*x + 9900) = -sqrt(x + 100)*sqrt(x + 99)" for eps = -1 -- used both in
// failure Details text and to label a component for the witness search.
func componentIdentityString(deps []sqrtDependency, eps []int) string {
	parts := make([]string, len(deps))
	for j, d := range deps {
		sign := ""
		if j < len(eps) && eps[j] < 0 {
			sign = "-"
		}
		parts[j] = fmt.Sprintf("sqrt(%s) = %s%s",
			strings.TrimSpace(formatExpr(d.atom.radicand)), sign, strings.TrimSpace(formatExpr(d.W)))
	}
	return strings.Join(parts, ", ")
}

// componentWitness records a point that DECIDES a failing component is realized: the original,
// unsplit (integral, integrand) pair disagree there, at a point where the failing component's own
// branch condition genuinely holds.
type componentWitness struct {
	point   complex128
	binding map[string]complex128
	relErr  float64
}

// findComponentWitness searches for a point where component eps (over split's non-exact
// dependencies) is REALIZED -- sqrt(Z_j)/W_j = eps_j on principal branches, for every j -- and
// where the ORIGINAL pair (integral vs integrand, not the per-component substitution) genuinely
// disagree. Only such a point refutes the answer outright; whether a failing component is ever
// realized is otherwise the open question of Corless-Jeffrey §7.
//
// bindings supplies every parameter value the caller is already checking
// (radicalTransportBindings: one generic positive value and one generic negative value per
// parameter), so a component realized only for one sign of a parameter (sqrt(a)*sqrt(a*x) needing
// a < 0) is still found by scanning every binding in turn.
func findComponentWitness(integrand, integral, variable string, split sqrtComponentSplit, eps []int, bindings []map[string]complex128) (*componentWitness, bool) {
	deps := nonExactComponentDeps(split)
	if len(deps) == 0 || len(eps) < len(deps) {
		return nil, false
	}
	for _, b := range bindings {
		candidates := append([]complex128{}, radicalTransportSamples...)
		candidates = append(candidates, componentWitnessRootCandidates(split, b, variable)...)
		for _, p := range candidates {
			if !componentPointRealizesEps(deps, eps, variable, b, p) {
				continue
			}
			v, err := verifyByComplexADAt(integral, integrand, variable, b, []complex128{p})
			if err != nil || v.checked == 0 {
				continue
			}
			if v.worst > 1e-6 {
				return &componentWitness{point: p, binding: b, relErr: v.worst}, true
			}
		}
	}
	return nil, false
}

// componentPointRealizesEps reports whether p, under binding, makes every non-exact dependency's
// principal-branch ratio sqrt(Z_j)/W_j match eps_j to within 1e-8 (cdEval, the same principal-
// branch evaluator complex_ad_verifier.go uses in production).
func componentPointRealizesEps(deps []sqrtDependency, eps []int, variable string, binding map[string]complex128, p complex128) bool {
	env := make(map[string]complex128, len(binding)+1)
	for k, v := range binding {
		env[strings.ToLower(k)] = v
	}
	env[strings.ToLower(variable)] = p
	// A witness must lie INSIDE an open cell of C minus the cuts: on a cut the principal value is
	// only the one-sided limit from above (Corless-Jeffrey p.28), and the sign pattern there is the
	// boundary's, not a region's. Reject a point where any radicand involved is on or next to the
	// negative real axis. Only radicands that depend on the variable define cells of the x-plane: a
	// parameter-only radicand (sqrt(a) at a real binding a < 0) is a fixed constant on the top of
	// its cut for every x, and that constant is exactly what the binding asks about.
	for _, d := range deps {
		radicands := append([]ast.Expr{d.atom.radicand}, sqrtRadicandASTs(d.W)...)
		for _, r := range radicands {
			if !containsVariable(r, variable) {
				continue
			}
			v, err := cdEval(r, variable, env)
			if err != nil || componentValueOnCut(v.v) {
				return false
			}
		}
	}
	for j, d := range deps {
		zVal, err := cdEval(ast.NewCall("sqrt", d.atom.radicand), variable, env)
		if err != nil {
			return false
		}
		wVal, err := cdEval(d.W, variable, env)
		if err != nil {
			return false
		}
		if cmplx.Abs(wVal.v) < 1e-12 {
			return false
		}
		ratio := zVal.v / wVal.v
		want := complex(float64(eps[j]), 0)
		if cmplx.Abs(ratio-want) >= 1e-8 {
			return false
		}
	}
	return true
}

// componentWitnessOffsets are the fixed neighborhood points around every candidate root (task
// spec, Ferratica-c3q0): close to the cut on both sides (r ± 0.5 ± 0.2i), far enough to be
// clearly off it (r ± 3 ± 0.1i), and directly above/below the root (r ± 0.2i).
var componentWitnessOffsets = []complex128{
	complex(0.5, 0.2), complex(0.5, -0.2), complex(-0.5, 0.2), complex(-0.5, -0.2),
	complex(3, 0.1), complex(3, -0.1), complex(-3, 0.1), complex(-3, -0.1),
	complex(0, 0.2), complex(0, -0.2),
}

// componentWitnessRootTol and componentWitnessRootMaxIter bound the Durand-Kerner search this file
// reuses from numerical_root.go (durandKernerRootsPolynomial) rather than implementing a new
// univariate root finder, per the task spec.
const componentWitnessRootTol = 1e-9
const componentWitnessRootMaxIter = 200

// componentWitnessRootCandidates collects candidate witness points around the complex roots of
// every radicand's numerator and denominator that appears in split -- both the dependency
// radicands themselves (d.atom.radicand) and the basis radicands used to build their witnesses
// (the sqrt(...) calls inside d.W, recovered via collectSqrtRadicalAtoms) -- with binding's
// parameter values substituted in first. A radicand whose parameters cannot be bound to real
// numbers, or whose polynomial roots cannot be computed, is skipped rather than aborting the whole
// search.
func componentWitnessRootCandidates(split sqrtComponentSplit, binding map[string]complex128, variable string) []complex128 {
	var radicands []ast.Expr
	seen := map[string]bool{}
	add := func(e ast.Expr) {
		if e == nil {
			return
		}
		key := formatExpr(e)
		if seen[key] {
			return
		}
		seen[key] = true
		radicands = append(radicands, e)
	}
	for _, d := range split.deps {
		add(d.atom.radicand)
		for _, basisAtom := range collectSqrtRadicalAtoms(d.W, split.variable, split.params, true) {
			add(basisAtom.radicand)
		}
	}

	var points []complex128
	for _, rad := range radicands {
		sub, ok := substituteNumericParams(rad, binding)
		if !ok {
			continue // parameters could not be bound to real numbers: skip this radicand
		}
		rf, err := NewFieldBuilderWithParams(variable, nil).BuildNormalized(sub)
		if err != nil || rf == nil {
			continue // roots cannot be computed for this radicand: skip it
		}
		points = append(points, rootCandidatePointsForPoly(rf.Num)...)
		points = append(points, rootCandidatePointsForPoly(rf.Den)...)
	}
	return points
}

// rootCandidatePointsForPoly finds p's complex roots (durandKernerRootsPolynomial,
// numerical_root.go) and returns componentWitnessOffsets around each. p must already be a plain
// polynomial in one variable with rational coefficients (no remaining parameters); a constant p,
// or one whose roots the solver cannot find, contributes no points.
func rootCandidatePointsForPoly(p *PolyMV) []complex128 {
	coeffsAsc, ok := polyMVUnivariateRatCoeffs(p)
	if !ok || len(coeffsAsc) < 2 {
		return nil
	}
	coeffsDesc := make([]float64, len(coeffsAsc))
	for i, c := range coeffsAsc {
		f, _ := c.Float64()
		coeffsDesc[len(coeffsAsc)-1-i] = f
	}
	for len(coeffsDesc) > 1 && coeffsDesc[0] == 0 {
		coeffsDesc = coeffsDesc[1:] // a degenerate leading coefficient after substitution
	}
	if len(coeffsDesc) < 2 {
		return nil
	}
	res, err := durandKernerRootsPolynomial(coeffsDesc, componentWitnessRootTol, componentWitnessRootMaxIter)
	if err != nil || res == nil {
		return nil
	}
	var points []complex128
	for _, r := range res.Roots {
		for _, off := range componentWitnessOffsets {
			points = append(points, r+off)
		}
	}
	return points
}

// substituteNumericParams replaces every symbol of e that binding names with its (real-valued)
// numeric literal, leaving every other node -- including the differentiation variable -- alone.
// ok=false when some bound symbol's value has a non-zero imaginary part (this file's root-finding
// use needs real polynomial coefficients) or is not finite.
func substituteNumericParams(e ast.Expr, binding map[string]complex128) (ast.Expr, bool) {
	if len(binding) == 0 {
		return e, true
	}
	values := make(map[string]complex128, len(binding))
	for k, v := range binding {
		values[strings.ToLower(k)] = v
	}
	ok := true
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		if !ok || n == nil {
			return n
		}
		switch t := n.(type) {
		case *ast.Symbol:
			v, found := values[strings.ToLower(t.Name)]
			if !found {
				return n
			}
			if imag(v) != 0 {
				ok = false
				return n
			}
			rat := new(big.Rat).SetFloat64(real(v))
			if rat == nil {
				ok = false
				return n
			}
			return ast.NewNumberLiteral(rat)
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: walk(t.Left), Right: walk(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: walk(t.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		default:
			return n
		}
	}
	out := walk(e)
	if !ok {
		return nil, false
	}
	return out, true
}

// formatComponentBinding renders the parameter values a witness was found at, e.g. " [a=-1.3]", or
// "" when there are no parameters at all.
func formatComponentBinding(b map[string]complex128, params []string) string {
	if len(b) == 0 {
		return ""
	}
	parts := make([]string, 0, len(params))
	for _, name := range params {
		if v, ok := b[name]; ok {
			parts = append(parts, name+"="+formatComplexFloat(v, 4))
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return " [" + strings.Join(parts, ", ") + "]"
}

// componentValueOnCut reports whether a radicand value lies on or within rounding of the principal
// square root's cut (-inf, 0], where the sign pattern of the radicals is not that of an open region.
func componentValueOnCut(v complex128) bool {
	scale := cmplx.Abs(v)
	if scale < 1e-12 {
		return true
	}
	return real(v) < 0 && math.Abs(imag(v)) <= 1e-9*math.Max(1, scale)
}

// sqrtRadicandASTs returns the radicands of the square roots written in e (sqrt(R) and R^(k/2)).
func sqrtRadicandASTs(e ast.Expr) []ast.Expr {
	var out []ast.Expr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.CallExpr:
			if radicand, ok := sqrtCallRadicand(t); ok {
				out = append(out, radicand)
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if radicand, _, ok := halfPowerRadicandOf(t); ok {
				out = append(out, radicand)
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return out
}

// inverseSecantDerivativeRadicals returns the sum of sqrt(1 - 1/u^2) over the distinct arcsec/arccsc
// calls of the expressions (u containing the variable), or nil when there are none.
func inverseSecantDerivativeRadicals(variable string, exprs ...ast.Expr) ast.Expr {
	seen := map[string]bool{}
	var out ast.Expr
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				switch invTrigCanonicalName(n.Callee.Name) {
				case "arcsec", "arccsc":
					key := strings.TrimSpace(formatExpr(n.Args[0]))
					if !seen[key] {
						seen[key] = true
						one := ast.NewNumberLiteral(big.NewRat(1, 1))
						r := ast.NewCall("sqrt", ast.NewSub(one, ast.NewDiv(cloneExprAST(one),
							ast.NewPower(cloneExprAST(n.Args[0]), ast.NewNumberLiteral(big.NewRat(2, 1))))))
						if out == nil {
							out = r
						} else {
							out = ast.NewAdd(out, r)
						}
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	for _, e := range exprs {
		walk(e)
	}
	return out
}
