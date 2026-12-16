package polynomial

// Integration of an integrand with BOTH sqrt(W) and sqrt(Z) for W*Z = 1 as functions, through the
// locally constant sign eps = sqrt(W)*sqrt(Z) (Ferratica-k0co7).
//
// The defect. The pipeline presents sqrt(1/Z) as 1/sqrt(Z) and sqrt(cot u) as 1/sqrt(tan u)
// (rewriteSqrtReciprocal) and undoes that presentation in the finished answer
// (radical_reciprocal_transport.go, Ferratica-jr29g). That transport cannot help when the
// integrand also holds the OTHER radical itself: in sqrt(cot x)*sqrt(tan x) the answer's sqrt(tan x)
// is an integrand radical, and the presentation has merged the two into 1/sqrt(tan x)*sqrt(tan x) = 1,
// so the pipeline returned arctan(tan(x)), whose derivative is 1 while the integrand is -1 wherever
// tan x < 0 (sqrt(cot x) = i/sqrt|tan x| and sqrt(tan x) = i sqrt|tan x| there). The two radicals
// are Kummer-DEPENDENT, and no single presentation is right on every real interval.
//
// The relating factor is a constant. Let s_W = sqrt(W) and s_Z = sqrt(Z) be principal square roots
// and eps = s_W*s_Z. Then eps^2 = W*Z = 1, so eps = +1 or -1 at every x where W and Z are finite and
// nonzero, and by Corless-Jeffrey (The Unwinding Number, SIGSAM Bulletin 30(2) 1996, p.32, Aslaksen
// test 3: sqrt(1/z) = exp(pi*i*K(-ln z))/sqrt(z)) eps = exp(pi*i*K(-ln Z)), which is -1 exactly when
// Z is a negative real and +1 otherwise. It is therefore locally constant: D(eps) = 0 at every x
// where it is differentiable at all (a real interval on which Z has one sign and no zero or pole, or
// any open set off the cut), and it is a plain +-1 there, not a function the integrator must carry.
//
// The route. Write s_W = eps/s_Z, an identity of FUNCTIONS (it is the definition of eps), so the
// integrand f(x, s_W, s_Z) is g(x, eps, s_Z) with g(x, e, s) = f(x, e/s, s). Integrate g with eps a
// fresh CONSTANT PARAMETER symbol e, through the ordinary pipeline, which now sees one radical
// sqrt(Z) and a parameter: G(x, e) with D_x G = g. Since e is a free constant, G is an antiderivative
// for EVERY value of e, in particular at e = eps(x); and then
//
//	D_x [G(x, eps(x))] = (dG/dx)(x, eps) + (dG/de)(x, eps) * D(eps) = g(x, eps, s_Z) = f,
//
// because D(eps) = 0. Specialising a constant parameter commutes with D (Bronstein, Symbolic
// Integration I, Thm 3.2.3 p.82 and Thm 3.2.4 p.85: D extends uniquely to the extension and commutes
// with its embeddings), so the answer is G(x, eps -> sqrt(W)*sqrt(Z)). Its radicals are the
// integrand's own, so it needs no further transport. Exactly as in radical_reciprocal_transport.go,
// acceptance is never this argument alone: the finished answer is compared with the ORIGINAL
// integrand by principal-branch complex AD at samples off the real axis (radicalTransportVerifies)
// AND on it, on both signs of every radicand (radicalTransportVerifiesOnRealAxis); a disagreement
// declines.
//
// The LABEL follows the evidence that proves the answer, not the sample sweep (a numeric sweep is
// evidence, never a certificate; Ferratica-x3lna). If the inner outcome (the integrand with
// eps generic) carries a certificate that Certifies(), the specialisation argument above transports
// it exactly and the answer ships Verified. Otherwise it ships with a pending-review record
// (reciprocalSignRecord): Certificate.Verified is false and successSemantics labels it pending
// review, so coverage is unchanged and nothing claims a check that was not made.
//
// What it does not do. A non-Success inner outcome is never transferred (a verdict about the
// integrand with e generic says nothing about e = +-1: f0 + e*f1 can be elementary for e = 1 only),
// so the route then declines. A decline leaves the old pipeline, whose answer may merge the two
// radicals; guardReciprocalRadicalPairAnswer withholds such an answer when the real-axis check
// refutes it, rather than shipping it.

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// reciprocalSignParamBase is the base of the name of the parameter standing for eps; the actual
// name avoids every symbol of the integrand, the variable and the declared parameters.
const reciprocalSignParamBase = "epsRecip"

// radicalRealAxisSamples are the real sample points of radicalTransportVerifiesOnRealAxis: 41
// points of step 0.487 from -9.83, off every small rational and every multiple of pi/2 that a
// pole of tan or cot sits on, covering both signs of the low-degree rational and trigonometric
// radicands the reciprocal-radical route sees.
var radicalRealAxisSamples = func() []complex128 {
	out := make([]complex128, 0, 41)
	for k := 0; k < 41; k++ {
		out = append(out, complex(-9.83+0.487*float64(k), 0))
	}
	return out
}()

// radicalTransportVerifiesOnRealAxis is radicalTransportVerifies for the real line: the answer's
// derivative is compared with the integrand at real x, with every negative real radicand read from
// above (verifyByComplexADAtRealAxis), at both parameter bindings. It rejects when too few samples
// evaluate or any disagrees beyond radicalTransportFloatTol: declining is never a proof, so a
// caller treats false as "not shown correct on R", not as "refuted".
func radicalTransportVerifiesOnRealAxis(answer, integrand, variable string, bindings []map[string]complex128) bool {
	for _, b := range bindings {
		v, err := verifyByComplexADAtRealAxis(answer, integrand, variable, b, radicalRealAxisSamples)
		if err != nil || v.checked*3 < len(radicalRealAxisSamples)*2 || v.worst > radicalTransportFloatTol {
			return false
		}
	}
	return true
}

// reciprocalSignGroup is one radicand Z whose reciprocal radicals sqrt(W) the integrand also holds:
// every sqrt(W) (W among wKeys, the printed forms of the radicands whose product with Z is 1) is
// replaced by sym/sqrt(Z), and sym is put back as sqrt(w)*sqrt(Z) in the answer.
type reciprocalSignGroup struct {
	z    ast.Expr
	w    ast.Expr        // the first spelling of the reciprocal radicand, for eps = sqrt(w)*sqrt(z)
	keys map[string]bool // printed forms of every spelling of the reciprocal radicand
	sym  string
}

// reciprocalSignPlan is the rewrite of one integrand.
type reciprocalSignPlan struct {
	groups    []*reciprocalSignGroup
	rewritten ast.Expr
	params    []string // the declared parameters with every group symbol appended; nil if none were declared
}

// radicandIsOneOver reports whether r is syntactically 1/Y.
func radicandIsOneOver(r ast.Expr) bool {
	div, ok := r.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		return false
	}
	num, isNum := div.Left.(*ast.NumberLiteral)
	return isNum && isNumberLiteralOne(num)
}

// radicandIsCot reports whether r is a call of cot.
func radicandIsCot(r ast.Expr) bool {
	c, ok := r.(*ast.CallExpr)
	return ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "cot")
}

// reciprocalSignOrientation orders a pair of reciprocal radicands as (w, z): sqrt(w) is the one the
// route rewrites (the presentation rewriteSqrtReciprocal would have made 1/sqrt(z)): 1/Y against Y,
// cot against tan; any other pair keeps the first as z.
func reciprocalSignOrientation(a, b ast.Expr) (w, z ast.Expr) {
	switch {
	case radicandIsOneOver(a) && !radicandIsOneOver(b):
		return a, b
	case radicandIsOneOver(b) && !radicandIsOneOver(a):
		return b, a
	case radicandIsCot(a) && !radicandIsCot(b):
		return a, b
	case radicandIsCot(b) && !radicandIsCot(a):
		return b, a
	}
	return b, a
}

// planReciprocalRadicalSign finds the pairs sqrt(W), sqrt(Z) of the integrand with W*Z = 1 and builds
// the rewrite sqrt(W) -> sym/sqrt(Z). It returns ok=false when there is no pair, when a radicand
// of a pair also occurs as a half-integer power (R^(k/2), which this rewrite would leave behind),
// when a radicand is both a W and a Z, or when a non-square-root algebraic power occurs. Only
// radicands that depend on the variable are paired: a parameter-only sqrt(a)*sqrt(1/a) is a
// constant of the integrand, not a relation among its x-dependent radicals.
func planReciprocalRadicalSign(parsed ast.Expr, variable string, declared []string) (*reciprocalSignPlan, bool) {
	if parsed == nil || variable == "" || containsNonSquareRootAlgebraicPower(parsed) {
		return nil, false
	}
	params := radicalTransportParams(variable, parsed)
	var atoms []sqrtRadicalAtom
	for _, a := range collectSqrtRadicalAtoms(parsed, variable, params, true) {
		if containsVariable(a.radicand, variable) {
			atoms = append(atoms, a)
		}
	}
	if len(atoms) < 2 {
		return nil, false
	}

	byZ := map[string]*reciprocalSignGroup{}
	var order []string
	isW := map[string]bool{}
	isZ := map[string]bool{}
	for i := range atoms {
		for j := i + 1; j < len(atoms); j++ {
			if !sqrtRadicandsAreReciprocal(atoms[i], atoms[j]) {
				continue
			}
			w, z := reciprocalSignOrientation(atoms[i].radicand, atoms[j].radicand)
			wKey, zKey := formatExpr(w), formatExpr(z)
			if isZ[wKey] || isW[zKey] {
				return nil, false
			}
			isW[wKey], isZ[zKey] = true, true
			g, have := byZ[zKey]
			if !have {
				g = &reciprocalSignGroup{z: z, w: w, keys: map[string]bool{}}
				byZ[zKey] = g
				order = append(order, zKey)
			}
			g.keys[wKey] = true
		}
	}
	if len(order) == 0 {
		return nil, false
	}

	// A half-integer power of a paired radicand cannot be rewritten by the sqrt-call substitution.
	for _, a := range atoms {
		key := formatExpr(a.radicand)
		if !isW[key] && !isZ[key] {
			continue
		}
		if radicandOccursAsHalfPower(parsed, key) {
			return nil, false
		}
	}

	taken := map[string]bool{strings.ToLower(variable): true}
	for _, p := range declared {
		taken[strings.ToLower(p)] = true
	}
	plan := &reciprocalSignPlan{}
	for _, zKey := range order {
		g := byZ[zKey]
		name := freshVariableName(reciprocalSignParamBase, parsed)
		for i := 1; taken[strings.ToLower(name)]; i++ {
			name = freshVariableName(fmt.Sprintf("%s%d", reciprocalSignParamBase, i), parsed)
		}
		taken[strings.ToLower(name)] = true
		g.sym = name
		plan.groups = append(plan.groups, g)
	}
	plan.rewritten = substituteReciprocalSign(parsed, plan.groups)
	if len(declared) > 0 {
		plan.params = append(plan.params, declared...)
		for _, g := range plan.groups {
			plan.params = append(plan.params, g.sym)
		}
	}
	return plan, true
}

// radicandOccursAsHalfPower reports whether the printed radicand key occurs as the base R of a
// half-integer power R^(k/2) of e.
func radicandOccursAsHalfPower(e ast.Expr, key string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if r, _, ok := halfPowerRadicandOf(t); ok && formatExpr(r) == key {
				found = true
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return found
}

// substituteReciprocalSign replaces every sqrt(W) of a group by sym/sqrt(Z).
func substituteReciprocalSign(e ast.Expr, groups []*reciprocalSignGroup) ast.Expr {
	switch t := e.(type) {
	case *ast.CallExpr:
		if radicand, ok := sqrtCallRadicand(t); ok {
			key := formatExpr(radicand)
			for _, g := range groups {
				if g.keys[key] {
					return ast.NewDiv(ast.NewVar(g.sym), ast.NewCall("sqrt", cloneExprAST(g.z)))
				}
			}
		}
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = substituteReciprocalSign(a, groups)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: substituteReciprocalSign(t.Left, groups), Right: substituteReciprocalSign(t.Right, groups)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: substituteReciprocalSign(t.Expr, groups)}
	}
	return e
}

// restoreReciprocalSign replaces each group symbol of the answer by sqrt(W)*sqrt(Z).
func restoreReciprocalSign(e ast.Expr, groups []*reciprocalSignGroup) ast.Expr {
	switch t := e.(type) {
	case *ast.Symbol:
		for _, g := range groups {
			if t.Name == g.sym {
				return ast.NewMul(ast.NewCall("sqrt", cloneExprAST(g.w)), ast.NewCall("sqrt", cloneExprAST(g.z)))
			}
		}
		return e
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = restoreReciprocalSign(a, groups)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: restoreReciprocalSign(t.Left, groups), Right: restoreReciprocalSign(t.Right, groups)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: restoreReciprocalSign(t.Expr, groups)}
	}
	return e
}

// describe words the plan for Certificate.Reason.
func (p *reciprocalSignPlan) describe() string {
	parts := make([]string, 0, len(p.groups))
	for _, g := range p.groups {
		parts = append(parts, fmt.Sprintf("%s = sqrt(%s)*sqrt(%s)", g.sym, strings.TrimSpace(formatExpr(g.w)), strings.TrimSpace(formatExpr(g.z))))
	}
	return strings.Join(parts, ", ")
}

// integrateOverReciprocalRadicalSign is the pipeline entry (integrateExprPipeline): an integrand with
// both sqrt(W) and sqrt(Z), W*Z = 1, is integrated with eps = sqrt(W)*sqrt(Z) a constant parameter
// and the answer is written back (file header). handled=false: no such pair, or a required step did
// not hold to the standard below, and the old pipeline runs (under guardReciprocalRadicalPairAnswer).
func integrateOverReciprocalRadicalSign(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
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
	plan, ok := planReciprocalRadicalSign(parsed, variable, opts.Params)
	if !ok {
		return nil, false
	}
	rewritten := strings.TrimSpace(formatExpr(plan.rewritten))
	if rewritten == "" || rewritten == strings.TrimSpace(formatExpr(parsed)) {
		return nil, false
	}

	inner := *opts
	inner.Params = plan.params
	outcome, err := IntegrateExpr(rewritten, variable, &inner, tracers...)
	if err != nil || outcome == nil {
		return nil, false
	}
	got := strings.TrimSpace(outcome.Formatted)
	if got == "" || isNonElementaryOutputString(got) || got == UndecidedIntegralText || containsNonParserDisplayNotation(got) {
		// A verdict about the integrand with eps generic is not one about eps = +-1: no transfer.
		return nil, false
	}
	gotAST, errs := parser.Parse(got)
	if len(errs) > 0 || gotAST == nil {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(restoreReciprocalSign(gotAST, plan.groups)))
	if answer == "" {
		return nil, false
	}

	// Defence in depth (CLAUDE.md section 4), the standard of integrateOverRadicalComponents: the
	// answer must agree with the ORIGINAL integrand off the real axis AND on it.
	params := radicalTransportParams(variable, parsed)
	bindings := radicalTransportBindings(params)
	if !radicalTransportVerifies(answer, expr, variable, bindings) ||
		!radicalTransportVerifiesOnRealAxis(answer, expr, variable, bindings) {
		return nil, false
	}

	verification, ok := reciprocalSignRecord(outcome)
	if !ok {
		return nil, false
	}
	reason := "integrand with square roots of reciprocal radicands (" + plan.describe() + "): sqrt(W) written as eps/sqrt(Z) " +
		"with eps = sqrt(W)*sqrt(Z) a locally constant sign (eps^2 = 1; eps = exp(pi*i*K(-ln Z)), Corless-Jeffrey, \"The Unwinding Number\", p.32), " +
		"integrated with eps a constant parameter, and eps put back (D(eps) = 0, so specialising the constant commutes with D, Bronstein Thm 3.2.3/3.2.4); " +
		"the substituted answer agrees with the original integrand under the principal-branch complex-AD test off the real axis and on it (Ferratica-k0co7)"
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      answer,
		Status:         IntegrationStatusSuccess,
		Semantics:      successSemantics(verification),
		ExactResult:    outcome.ExactResult,
		Trace:          outcome.Trace,
		Assumptions:    outcome.Assumptions,
		Extensions:     outcome.Extensions,
		Residuals:      outcome.Residuals,
		UsedHeuristics: outcome.UsedHeuristics,
	}
	result.Certificate = &IntegrationCertificate{
		Engine:       "reciprocal-radical-sign",
		Method:       "reciprocal-radical-sign",
		Verified:     verification.Certifies(),
		Verification: verification,
		Reason:       reason,
	}
	return result, true
}

// reciprocalSignInnerCertifies reports whether the inner outcome (the integrand with eps a generic
// constant) carries a certificate for ITS OWN answer: a record that Certifies(), not pending review,
// and not the record of a different string. recordTransportedAnswer keeps a valid record of the
// pre-transport string when the transported one has no exact certificate and says so in the Reason
// ("retained verification record"); that record certifies nothing about the string returned.
func reciprocalSignInnerCertifies(inner *IntegrationOutcome) bool {
	if inner == nil || inner.Certificate == nil {
		return false
	}
	c := inner.Certificate
	return c.Verified && c.Verification.Certifies() && !outcomeIsPendingReview(inner) &&
		!strings.Contains(c.Reason, "retained verification record")
}

// reciprocalSignRecord is the verification record of the substituted answer, by the inner outcome's
// evidence. ok=false when the inner record is a decisive refutation (declining is the only answer).
//
//   - The inner antiderivative is certified for a generic constant eps: the specialisation eps ->
//     sqrt(W)*sqrt(Z) is exact (D(eps) = 0, Bronstein Thm 3.2.3/3.2.4; Corless-Jeffrey p.32), so the
//     certificate transports and the record is newVerified.
//   - Otherwise the record is pendingReviewRecord, the constructor whose meaning fits: the answer
//     ships and is pending review because a sub-result it relies on (the inner answer) is not
//     certified. Certificate.Verified is false and successSemantics gives the pending-review label.
//     The inner verdict is quoted in the Details. newRouteRecomputation would claim that the answer
//     is the text of this package's own route, which a substituted string is not, and newSkipped
//     keeps the proved_elementary label, so neither fits.
//
// The two sample sweeps (radicalTransportVerifies, radicalTransportVerifiesOnRealAxis) are the
// acceptance gate in both cases and are named as evidence, never as the certificate.
func reciprocalSignRecord(inner *IntegrationOutcome) (*VerificationResult, bool) {
	const evidence = "principal-branch complex AD off the real axis and real-axis samples on both signs of every radicand agree with the original integrand"
	if reciprocalSignInnerCertifies(inner) {
		return newVerified("inner antiderivative certified for a generic constant eps (" +
			clipForRecord(inner.Certificate.Verification.Details) + "); eps = sqrt(W)*sqrt(Z) is locally constant, " +
			"so the specialisation is exact (Bronstein Thm 3.2.3/3.2.4, Corless-Jeffrey p.32); " + evidence), true
	}
	why := "the inner outcome has no verification record"
	if inner != nil && inner.Certificate != nil && inner.Certificate.Verification != nil {
		v := inner.Certificate.Verification
		if v.Refuted() {
			return nil, false
		}
		why = "the inner record is " + v.Kind().String()
		if d := clipForRecord(v.Details); d != "" {
			why += ": " + d
		}
	} else if outcomeIsPendingReview(inner) {
		why = "the inner outcome is pending review"
	}
	return pendingReviewRecord("the antiderivative of the integrand with eps a generic constant is not certified (" + why +
		"), so the substituted answer is pending review; " + evidence + " (evidence, not a certificate)"), true
}

// clipForRecord shortens a quoted record to 200 runes for a Details line.
func clipForRecord(details string) string {
	details = strings.TrimSpace(details)
	if r := []rune(details); len(r) > 200 {
		return string(r[:200]) + "..."
	}
	return details
}

// guardReciprocalRadicalPairAnswer is the last defence for an integrand with a pair of reciprocal
// radicals that are not both rational (sqrt(cot x) beside sqrt(tan x)): when the reciprocal-sign route
// declined, the old pipeline merged the pair, and a merged answer is wrong on the real intervals where
// the radicand is negative. The answer is compared with the integrand on the real line
// (radicalTransportVerifiesOnRealAxis) and withheld, as an undecided integral, if that fails. Rational
// pairs are guarded by guardBranchBlindAnswer, whose verifier decides realization on the real axis.
// An answer the real-axis evaluation cannot read (it does not parse, is a rendered root sum, or too
// few samples evaluate) is left alone: declining to check is not a refutation.
func guardReciprocalRadicalPairAnswer(expr, variable string, outcome *IntegrationOutcome, err error) *IntegrationOutcome {
	if err != nil || outcome == nil {
		return outcome
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || variable == "" || !containsSqrtOrPowNode(parsed) {
		return outcome
	}
	if !hasTranscendentalReciprocalRadicands(parsed) {
		return outcome
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || formatted == UndecidedIntegralText ||
		containsNonParserDisplayNotation(formatted) {
		return outcome
	}
	if _, errs := parser.Parse(formatted); len(errs) > 0 {
		return outcome
	}
	params := radicalTransportParams(variable, parsed)
	bindings := radicalTransportBindings(params)
	if !realAxisRefutes(formatted, expr, variable, bindings) {
		return outcome
	}
	reason := fmt.Sprintf(
		"the answer %s differs from the integrand at real x: the integrand has square roots of reciprocal radicands "+
			"(sqrt(Z) and sqrt(1/Z), which differ by the sign exp(pi*i*K(-ln Z)) = -1 where Z is a negative real, Corless-Jeffrey p.32), "+
			"and the reciprocal-sign route could not integrate it, so no answer valid on every real interval was found (Ferratica-k0co7)",
		formatted)
	ver := newRefuted(fmt.Errorf("D(answer) != integrand on the real line"), "refuted on the real axis: "+reason)
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: UndecidedIntegralText,
		Status:    IntegrationStatusUnsupported,
		Semantics: IntegrationSemanticUnsupported,
		Certificate: &IntegrationCertificate{
			Engine:       "reciprocal-radical-sign",
			Method:       "reciprocal-radical-sign",
			Verified:     false,
			Verification: ver,
			Reason:       reason,
		},
	}
}

// realAxisRefutes reports whether the real-axis AD finds a DECISIVE disagreement of answer with
// integrand: at least a third of the samples evaluate at some binding and the worst relative error
// exceeds 1e-6 (the witness bar of componentRealizationWitness). Anything weaker is not a refutation.
func realAxisRefutes(answer, integrand, variable string, bindings []map[string]complex128) bool {
	for _, b := range bindings {
		v, err := verifyByComplexADAtRealAxis(answer, integrand, variable, b, radicalRealAxisSamples)
		if err != nil || v.checked*3 < len(radicalRealAxisSamples) {
			continue
		}
		if v.worst > 1e-6 {
			return true
		}
	}
	return false
}
