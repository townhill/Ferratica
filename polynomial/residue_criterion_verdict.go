package polynomial

import (
	"maps"
	"slices"
	"sort"
	"strings"
)

// The residue criterion of the primitive case as a SHIPPED verdict (Ferratica-i4zj5).
//
// Bronstein, Theorem 5.6.1(ii), printed p.149 (Bronstein/Images/Chapter 5/page_165.png): for f in
// k(t) simple and t a monomial over k, if f + h has an elementary integral over k(t) for some
// h in k<t>, then r_n is in k. The box ResidueReduce (p.153, page_169.png) returns b = 0 exactly
// when r_n is not in k, which the code decides by deg_z(r_n) > 0 (residue_reduce.go). In
// IntegratePrimitive (p.160) the integrand is f = Dg_1 + h + r with r in k[t] = k<t>, so b = 0
// proves that f has no elementary integral over k(t). An elementary integral over the integrand's
// own field would give one over k(t) (adjoin the same generators to k(t)), so it proves that the
// integral is not elementary at all.
//
// Until this bead the certificate was shown by steps mode only (Ferratica-2tlmv, a
// display-only rule), and RUBI 3.2.1's 1/((f+g*x)^k*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2) printed
// "Undecided" although steps mode printed "Proved not elementary". Two things stand between the
// certificate and the verdict, and residueCriterionProofFor checks both.
//
//  1. The arithmetic. deg_z(r_n) > 0 is decided exactly by SplitFactor's gcd over k when k is a
//     purely transcendental tower over Q(params). Over an algebraic extension the coefficients are
//     not reduced modulo its minimal polynomial, so a special factor can look normal: there only a
//     certificate from the exact reduction counts (residue_reduce_function_field.go), and only when
//     the radicals are proved to define a field. Over Q(i) the builder accepts exp(i*arctan(a*x))
//     as a monomial although it is algebraic (Ferratica-j41ys). Such fields are not decided
//     here.
//
//  2. The constants. The proof holds for the integrand as an element of k(t), with every constant
//     symbol an indeterminate. The declared parameters are indeterminates by definition (generic
//     parameters, ParameterRegistry). The builder's constants are numbers, about which NOTHING is
//     assumed, so the proof covers their actual values only when one of them occurs and its
//     values are known:
//     - a dependent-log constant c = log(a) − Σ r_i t_i of the transcendental class takes values
//     transcendental over Q̄(params) (dependentLogConstantClass), so no nonzero polynomial
//     condition over Q(params) -- and every condition the computation depends on is one -- holds
//     there;
//     - one of the may-vanish class is 0 or transcendental, and at 0 the integrand can be
//     elementary although it is not for generic c: (1 + x*log(x^2))/(x*log(x)) builds as
//     (1 + x*t)/(x*(t/2 + c)) with t = log(x^2), whose residue (1 − 2*c*x)/... is not constant,
//     while at c = 0 (Re x > 0) the integral is log(log(x)) + 2*x. The criterion is therefore
//     run again on the integrand at c = 0, and the proof is kept only if it fails there too;
//     - two or more builder constants may be algebraically dependent (log 6 = log 2 + log 3),
//     and a constant of unknown class may be algebraic, so either declines.
//     A generator of the tower with derivative 0, tan(1) say, is a builder constant too, and several
//     tangents of independent functions of the parameters are independent (constant_generators.go,
//     Ferratica-s180n).
//
// A declined check leaves the outcome as it was: the certificate stays a display for steps mode and
// the public text stays "Undecided". Declining is not a proof of anything (CLAUDE.md, conventions).

// residueCriterionProofFor returns the verdict that the failed residue criterion cert proves for the
// integrand fNum/fDen of the primitive case over field, or "" when the proof is not known to hold
// at the values the integrand's constants take.
func residueCriterionProofFor(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField, cert *NoSolutionCertificate) string {
	if proof := residueCriterionProofAtConstants(fNum, fDen, D, field, cert, func(c string) bool {
		return residueCriterionFailsAtZero(fNum, fDen, D, field, c)
	}); proof != "" || cert == nil {
		return proof
	}
	// The generic criterion is not known to hold at the constants' values. A pole that does not
	// involve them may still prove the verdict (residue_criterion_pole_witness.go,
	// Ferratica-91xpl), and so may the criterion recomputed at the values when every
	// constant is the logarithm of a positive rational (residue_criterion_log_constants.go,
	// Ferratica-qt94p).
	if proof := residueCriterionProofAtConstantFreePole(fNum, fDen, D, field); proof != "" {
		return proof
	}
	return residueCriterionProofAtLogConstants(fNum, fDen, D, field)
}

// hyperexpResidueCriterionProofFor is residueCriterionProofFor for the hyperexponential case
// (Ferratica-5dyme). SOURCE: Theorem 5.6.1(ii), printed p.149, is stated for any monomial
// t over k and any h in k<t>. In IntegrateHyperexponential (printed p.163, Bronstein/Images/
// Chapter 5/page_179.png) the integrand is f = Dg_1 + h + r with h simple and r reduced; the code
// further splits the special pole t = 0 off h, and that part and r lie in k<t> = k[t, 1/t]. So
// ResidueReduce's b = 0 on the normal part proves that f has no elementary integral over k(t).
//
// The same two guards apply (arithmetic exact over a purely transcendental tower with no algebraic
// constant, which also excludes Q(i), where the builder's monomial test is incomplete,
// Ferratica-j41ys and -bili2; constants at their actual values), and t must be the
// field's top exponential monomial. A may-vanish constant declines: the check at c = 0 would have
// to rerun the hyperexponential reduction with its special-pole split, which is not implemented
// (CLAUDE.md section 7: the decline is safe, the verdict stays "Undecided").
func hyperexpResidueCriterionProofFor(fNum, fDen *PolyOverField, field *DifferentialField, cert *NoSolutionCertificate) string {
	if field == nil || field.DerivOp == nil {
		return ""
	}
	top := field.GetTopExtension()
	if top == nil || top.Type != ExtensionExp {
		return ""
	}
	return residueCriterionProofAtConstants(fNum, fDen, field.DerivOp, field, cert, nil)
}

// hyperexpPolynomialProofFor returns the verdict that a certified Theorem 5.9.1 obstruction proves
// for the integrand fNum/fDen of the hyperexponential case (Ferratica-37wae), or "" when it
// is not known to hold at the values of the integrand's constants. SOURCE: Bronstein, Theorem
// 5.9.1, printed pp.160-161, and IntegrateHyperexponential, p.163: p = h - Dg_2 + r lies in k<t>,
// and if Dv + i*(Dt/t)*v = a_i has no solution in k for one i != 0 then p, hence f, has no
// elementary integral over k(t). h - Dg_2 lies in k (integrateHyperexpLogResidual), so a_i is the
// coefficient of t^i in r alone and the certificate speaks about the whole integrand.
//
// The caller has checked hasProvedHyperexponentialObstruction: the coefficient equation carries
// its own recorded proof and the field has no algebraic constants. An algebraic GENERATOR below t
// is allowed here, unlike in the residue criterion: the equation's negative over k0(theta) is
// then the certified basis split (rde_quadratic_split_certificate.go), which checks its own
// hypotheses. What remains is the constants: the proof treats every constant symbol as an
// indeterminate, so it is shipped only when the integrand and the derivation carry no builder
// constant, or one whose values are transcendental (see the comment at the top of this file).
func hyperexpPolynomialProofFor(fNum, fDen *PolyOverField, field *DifferentialField, cert *NoSolutionCertificate) string {
	if cert == nil || cert.Step != hyperexpPolynomialStep || cert.Inner == nil || fNum == nil || fDen == nil ||
		fDen.IsZero() || field == nil || field.DerivOp == nil || field.FreeParameters == nil || field.HasAlgebraicConstants() {
		return ""
	}
	top := field.GetTopExtension()
	if top == nil || top.Type != ExtensionExp {
		return ""
	}
	// With a logarithm or another exponential below t the tower's constants can include the locally
	// constant differences of logarithms (log(x^2) - 2*log(x), Corless-Jeffrey eq. 5), which the core
	// identifies: x^x*(log(x^2)/2+1) has the antiderivative x^x for Re x > 0. Such a tower is accepted
	// only with NO builder constant at all. The core's certificate is then a statement about k itself:
	// every "no solution" of Chapters 6 and 7 is decided or reported as undecided
	// (Ferratica-cwp38, -3jlr, -uj1wd). Where a simple normal pole of a coefficient gives a
	// shorter proof (hyperexp_coefficient_normal_pole.go, Ferratica-s8fvi), that one is shown.
	//
	// CLAUDE.md §7 override (scope): a generator of any other kind below t (a special function) declines,
	// because the builder does not certify those to be independent monomials.
	transcendentalBelow := false
	constantBelow := constantGenerators(field, field.DerivOp)
	for _, ext := range field.Extensions {
		if ext == nil {
			return ""
		}
		if ext == top || ext.Type == ExtensionAlgebraic || constantBelow[ext.Var] != nil {
			continue
		}
		if !ext.Type.isElementaryMonomial() {
			return ""
		}
		transcendentalBelow = true
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	if !ok {
		return ""
	}
	if transcendentalBelow {
		if len(inIntegrand) > 0 || len(inDerivation) > 0 {
			return ""
		}
		if fieldHasAlgebraicExtension(field) {
			if proof := hyperexpMixedRadicalProof(fNum, fDen, field); proof != "" {
				return proof
			}
			if !RadicalTowerIsCertifiedField(field) {
				return ""
			}
		} else if proof := hyperexpCoefficientNormalPoleProof(fNum, fDen, field); proof != "" {
			return proof
		}
	}
	if !genericProofCoversBuilderConstants(inIntegrand, inDerivation, field) {
		return ""
	}
	return cert.String()
}

// mixedProofBlockedByConstants says why a non-elementary verdict proved on the curve may not be
// passed on for the integrand fNum/fDen of the calling field, or "" when it may.
//
// The mixed case treats every constant symbol as an indeterminate. A builder constant is a symbol for
// a locally constant expression such as log(x^2) - 2*log(x), which is 2*pi*i times an unwinding number
// (Corless-Jeffrey 1996, eq. 5, p.29) and is 0 for Re x > 0. There
//
//	D(x*sqrt(x*sqrt(x+log(x)))) + (log(x^2) - 2*log(x))*sqrt(x*sqrt(x+log(x)))
//
// is an exact derivative, while the proof with the symbol as an indeterminate says that no elementary
// integral exists (Ferratica-6nbz4 and -52pib). The rule is the one
// every generic proof follows (residue_criterion_verdict.go, point 2): no builder constant in the
// integrand, in the derivation or in a minimal polynomial, or exactly one whose values are
// transcendental. An elementary answer needs no such rule: its exact identity holds for every value
// of the symbol.
func mixedProofBlockedByConstants(field *DifferentialField, fNum, fDen *PolyOverField) string {
	if field == nil || field.DerivOp == nil || field.FreeParameters == nil {
		return "nothing is recorded about the constants of the tower"
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	if !ok {
		return "the integrand or the derivation has a symbol that is neither a generator, a declared parameter nor a registered constant"
	}
	if !genericProofCoversBuilderConstants(inIntegrand, inDerivation, field) {
		return "the proof treats every constant symbol as an indeterminate, and the tower carries builder constants (locally constant expressions such as log(x^2) - 2*log(x)) at whose values it need not hold"
	}
	return ""
}

// genericProofCoversBuilderConstants reports whether a proof that treats every constant symbol as an
// indeterminate holds at the actual values of the builder's constants (point 2 of the comment at
// the top of this file): none occurs in the integrand, in the derivation or in the defining
// polynomial of an algebraic generator, or the values of those that do are known to be algebraically
// independent (DifferentialField.indeterminatesAtTheirValues).
// inIntegrand and inDerivation come from residueCriterionBuilderConstants.
func genericProofCoversBuilderConstants(inIntegrand, inDerivation []string, field *DifferentialField) bool {
	if field == nil || field.DerivOp == nil || field.FreeParameters == nil {
		return false
	}
	constants := map[string]bool{}
	for _, c := range append(append([]string{}, inIntegrand...), inDerivation...) {
		constants[c] = true
	}
	// An algebraic generator's defining polynomial is part of the field too, and its constants
	// need not show in the generator's derivative: y^2 = a + b*(c1 + t) has Dy = b*Dt/(2*y).
	inRadicals, ok := radicalBuilderConstants(field)
	if !ok {
		return false
	}
	for _, c := range inRadicals {
		constants[c] = true
	}
	return field.indeterminatesAtTheirValues(slices.Collect(maps.Keys(constants)))
}

// residueCriterionProofAtConstants is the shared check. failsAtZero reruns the criterion with a
// may-vanish constant set to 0; nil declines that class.
func residueCriterionProofAtConstants(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField, cert *NoSolutionCertificate, failsAtZero func(c string) bool) string {
	if cert == nil || fNum == nil || fDen == nil || fDen.IsZero() || D == nil || field == nil ||
		field.FreeParameters == nil {
		return ""
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, D, field)
	if !ok {
		return ""
	}
	if fieldHasAlgebraicExtension(field) {
		// The certificate was decided by exact arithmetic modulo the radicals, or on an h that no
		// radical reaches (functionResidueReduce, residueCertificateInField). It is a statement about
		// k(t) when the radicals define a field.
		if field.HasAlgebraicConstants() || !RadicalTowerIsCertifiedField(field) || !genericProofCoversBuilderConstants(inIntegrand, inDerivation, field) {
			return ""
		}
		return cert.String()
	}
	constants := map[string]bool{}
	for _, c := range inIntegrand {
		constants[c] = true
	}
	for _, c := range inDerivation {
		constants[c] = true
	}
	names := slices.Collect(maps.Keys(constants))
	if field.indeterminatesAtTheirValues(names) {
		return cert.String()
	}
	if len(names) != 1 {
		return ""
	}
	c := names[0]
	if class, dependent := field.FreeParameters.dependentLogConstantClassOf(c); !dependent || class != dependentLogConstantMayVanish {
		return ""
	}
	// The derivation is not specialized below, so c must occur in the integrand only.
	if len(inDerivation) > 0 || failsAtZero == nil || !failsAtZero(c) {
		return ""
	}
	return cert.String() + "; it fails also where the locally constant term " + c + " is 0"
}

// residueCriterionBuilderConstants returns the builder constants (constant symbols that are not
// declared parameters, and generators of the tower with derivative 0, constant_generators.go)
// occurring in the integrand and in the derivatives of x and of the tower's generators. ok is false
// when a symbol is neither x, a generator, a declared parameter nor a registered constant: nothing
// is known about it.
func residueCriterionBuilderConstants(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField) (inIntegrand, inDerivation []string, ok bool) {
	tower := map[string]bool{field.BaseVar: true}
	for _, ext := range field.Extensions {
		if ext != nil {
			tower[ext.Var] = true
		}
	}
	generators := constantGenerators(field, D)
	classify := func(names map[string]bool) ([]string, bool) {
		var out []string
		for v := range names {
			switch {
			case generators[v] != nil:
				out = append(out, v)
			case tower[v] || field.FreeParameters.IsDeclared(v):
			case D.ConstantVars[v]:
				out = append(out, v)
			default:
				return nil, false
			}
		}
		sort.Strings(out)
		return out, true
	}
	integrandVars := map[string]bool{}
	for _, p := range []*PolyOverField{fNum, fDen} {
		addPolyOverFieldCoefficientVariables(p, integrandVars)
	}
	derivationVars := map[string]bool{}
	for v := range tower {
		if dv := D.VarDeriv[v]; dv != nil {
			addRationalFuncVariables(dv, derivationVars)
		}
	}
	if inIntegrand, ok = classify(integrandVars); !ok {
		return nil, nil, false
	}
	if inDerivation, ok = classify(derivationVars); !ok {
		return nil, nil, false
	}
	return inIntegrand, inDerivation, true
}

func addPolyOverFieldCoefficientVariables(p *PolyOverField, into map[string]bool) {
	if p == nil {
		return
	}
	if p.Const != nil {
		addRationalFuncVariables(p.Const, into)
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil {
			addRationalFuncVariables(term.Coeff, into)
		}
	}
}

func addRationalFuncVariables(r *RationalFunc, into map[string]bool) {
	for _, v := range collectPolyVariables(r.Num) {
		into[v] = true
	}
	for _, v := range collectPolyVariables(r.Den) {
		into[v] = true
	}
}

// residueCriterionFailsAtZero runs the first two steps of IntegratePrimitive (box p.160: HermiteReduce,
// then ResidueReduce) on the integrand with the constant c set to 0, and reports whether the residue
// criterion fails there too. The integrand must stay defined at c = 0. Nothing is recorded: this is a
// check of the shipped verdict, not a step of the derivation.
func residueCriterionFailsAtZero(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField, c string) bool {
	top := field.GetTopVariable()
	if top == "" || top == field.BaseVar {
		return false
	}
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil {
		return false
	}
	num0 := substituteVarInPolyMV(f.Num, c, rationalZero)
	den0 := substituteVarInPolyMV(f.Den, c, rationalZero)
	if num0 == nil || den0 == nil || den0.IsZero() {
		return false
	}
	f0 := num0.Div(den0).Simplify()
	if f0 == nil || f0.IsZero() {
		return false
	}
	n0, err := polyMVToPolyOverFieldInVar(f0.Num, top)
	if err != nil {
		return false
	}
	d0, err := polyMVToPolyOverFieldInVar(f0.Den, top)
	if err != nil || d0.IsZero() {
		return false
	}
	_, remainder, err := PolyDivide(n0, d0)
	if err != nil {
		return false
	}
	_, _, hNum, hDen, err := hermiteReduceStep(remainder, d0, D, nil)
	if err != nil {
		return false
	}
	if _, ok := tryLogarithmicDerivative(hNum, hDen, D); ok {
		return false
	}
	_, elementary, cert, err := residueReduceCertified(hNum, hDen, D, nil)
	return err == nil && !elementary && cert != nil
}

// WHEN THE VERDICT IS SHIPPED. The exact core records the proof for its integrand
// (recordResidueCriterionProof) and IntegrateExpr ships it only at the end of the request, when no
// route produced an antiderivative and no other verdict was decided
// (withRecordedResidueCriterionVerdict). Shipped by the core itself it would reach every post-core
// route as a proved verdict, and several decline over one on purpose: the derivative-divides and
// exp-Gamma routes keep a proof rather than an Ei answer (integrate_derivative_divides.go,
// expGammaFallbackOutcome). Their certified answers to x/log(x) (Ei(2*log(x))) and
// 1/(a+b*log(c*x^n)) were lost that way. Shipped last, the proof replaces only "Undecided".

// residueCriterionProofRecord is the exact core's result for one integrand of a request whose
// residue criterion proves the verdict (residueCriterionProofFor), and the core's method name.
type residueCriterionProofRecord struct {
	result *IntegrationResult
	method string
}

// residueCriterionProofKey names an integrand of a request: the text the exact core parsed, the
// variable, the declared parameters (the proof treats them as indeterminates) and the alias under
// which a declared e is integrated, which changes what the text means.
func residueCriterionProofKey(expr, variable string, opts *IntegrateOptions) string {
	var params []string
	alias := ""
	if opts != nil {
		params = append(params, opts.Params...)
		alias = opts.eulerAlias
	}
	sort.Strings(params)
	return expr + "\x00" + variable + "\x00" + strings.Join(params, ",") + "\x00" + alias
}

// recordResidueCriterionProof records the exact core's result for the integrand named key when it
// carries a residue-criterion proof. A result without one records nothing.
func (w *integrationRouteWork) recordResidueCriterionProof(key string, result *IntegrationResult, method string) {
	if w == nil || result == nil || result.IsElementary || result.residueCriterionProof == "" {
		return
	}
	copied := *result
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.residueCriterionProofs == nil {
		w.residueCriterionProofs = make(map[string]residueCriterionProofRecord)
	}
	w.residueCriterionProofs[key] = residueCriterionProofRecord{result: &copied, method: method}
}

func (w *integrationRouteWork) residueCriterionProofRecordFor(key string) (residueCriterionProofRecord, bool) {
	if w == nil {
		return residueCriterionProofRecord{}, false
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	rec, ok := w.residueCriterionProofs[key]
	return rec, ok
}

// withRecordedResidueCriterionVerdict returns the request's final outcome with the exact core's
// residue-criterion proof for integrand as the verdict, when the outcome has no antiderivative and
// decides nothing else. Any other outcome is returned unchanged, and the input is never modified.
// expr is the integrand as the caller wrote it, integrand the text the pipeline integrated.
func withRecordedResidueCriterionVerdict(expr, integrand, variable string, opts *IntegrateOptions, outcome *IntegrationOutcome) *IntegrationOutcome {
	if opts == nil || !outcomeHasNoAntiderivative(outcome) {
		return outcome
	}
	if outcome != nil && (outcome.Status == IntegrationStatusNonElementary || outcomeProvesNonElementary(outcome)) {
		return outcome
	}
	rec, ok := opts.routeWorkContext().residueCriterionProofRecordFor(residueCriterionProofKey(integrand, variable, opts))
	if !ok {
		return outcome
	}
	result := *rec.result
	result.NonElementaryReason = result.residueCriterionProof
	// The proof is about the whole integrand, so the pieces the core integrated on the way
	// (a Hermite part, logarithms) are not part of the verdict: with them the outcome would be
	// classified "partial" (Ferratica-37wae). The recorded result itself is not modified.
	result.RationalPartNum = NewPolyOverFieldZero()
	result.RationalPartDen = NewPolyOverFieldConst(rationalOne)
	result.LogParts, result.ExpLogParts, result.RealLogParts, result.ArctanParts = nil, nil, nil, nil
	out := &IntegrationOutcome{Expr: expr, Variable: variable}
	if outcome != nil {
		copied := *outcome
		out = &copied
	}
	out.Formatted = "Non-elementary integral"
	out.ExactResult = &result
	out.Residuals = nil
	out.Certificate = &IntegrationCertificate{Engine: "exact-core", Method: rec.method, Reason: result.NonElementaryReason}
	out.Status = classifyIntegrationOutcome(out)
	out.Semantics = classifyIntegrationOutcomeSemantics(out)
	return out
}
