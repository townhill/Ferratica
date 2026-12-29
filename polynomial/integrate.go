package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"sync"
	"sync/atomic"
)

// AlgebraicIntegrator is a function type for integrating over algebraic extensions.
// This is set by the algebraic package to avoid circular imports.
// Parameters:
//   - fNum, fDen: the integrand as numerator/denominator polynomials in the extension variable
//   - minimalPoly: the minimal polynomial defining the algebraic extension
//   - baseVar: the base field variable (e.g., "x")
//   - extVar: the algebraic extension variable (e.g., "y")
//   - D: the differential operator from the field tower (for proper derivation)
//   - field: the full differential field (for mixed-tower constant handling)
//
// Returns the integration result or an error.
type AlgebraicIntegrator func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error)

// algebraicIntegrator is the registered algebraic integration function.
// Set this from the algebraic package using RegisterAlgebraicIntegrator.
var algebraicIntegrator AlgebraicIntegrator
var algebraicIntegratorMu sync.RWMutex
var applyRiobooSimplificationFn = ApplyRiobooSimplification

// simpleRadicalFastPathDepths holds, per goroutine, how many times the calling stack is inside
// the simple-radical fast path of integrateAlgebraicWrapper (goroutine id -> *atomic.Int64). The
// depth is per call stack, not per process (integration_types.go: "package-global depth or work
// state makes concurrent integrations influence one another"; Ferratica-ww4p6): with one
// shared counter, any goroutine inside the fast path — including a worker abandoned by a
// timed-out caller — made every other request skip it. If the goroutine id cannot be read
// (goroutineID returns 0) all such callers share the entry for 0, the historic behaviour.
var simpleRadicalFastPathDepths sync.Map

// simpleRadicalFastPathEnter records that the calling goroutine entered the simple-radical fast
// path. The returned leave must run on the same goroutine when the fast path returns.
func simpleRadicalFastPathEnter() (leave func()) {
	id := goroutineID()
	v, _ := simpleRadicalFastPathDepths.LoadOrStore(id, new(atomic.Int64))
	depth := v.(*atomic.Int64)
	depth.Add(1)
	return func() {
		// Only its own goroutine touches a per-goroutine entry, so it can be dropped at depth 0.
		// The shared entry for id 0 stays: another goroutine may be about to increment it.
		if depth.Add(-1) == 0 && id != 0 {
			simpleRadicalFastPathDepths.Delete(id)
		}
	}
}

// simpleRadicalFastPathDepth reports how deep the calling goroutine is inside the fast path.
func simpleRadicalFastPathDepth() int64 {
	if v, ok := simpleRadicalFastPathDepths.Load(goroutineID()); ok {
		return v.(*atomic.Int64).Load()
	}
	return 0
}

// RegisterAlgebraicIntegrator registers the algebraic integration function.
// This should be called by the algebraic package during initialization.
func RegisterAlgebraicIntegrator(f AlgebraicIntegrator) {
	algebraicIntegratorMu.Lock()
	defer algebraicIntegratorMu.Unlock()
	algebraicIntegrator = f
}

func getAlgebraicIntegrator() AlgebraicIntegrator {
	algebraicIntegratorMu.RLock()
	defer algebraicIntegratorMu.RUnlock()
	return algebraicIntegrator
}

// IntegrationResult holds the unified result of integrating a rational function.
type IntegrationResult struct {
	// RationalPart is the rational part of the integral (g such that f - Dg is simpler)
	RationalPartNum *PolyOverField
	RationalPartDen *PolyOverField

	// Standard Risch Output (Complex Logs)
	// LogParts contains the logarithmic parts from Rothstein-Trager: sum of c_i * log(u_i)
	// where c_i may be complex algebraic numbers
	LogParts []LogPart

	// ExpLogParts are exponential-weighted log parts that arise from coupled
	// hyperexponential integration (e.g., exp(x)^n * log(u)).
	ExpLogParts []ExpLogPart

	// Refined "Real" Output (Populated by Rioboo Algorithm)
	// RealLogParts contains real logarithmic terms: sum of c_i * log(u_i) where c_i ∈ ℝ
	RealLogParts []*RealLogTerm

	// ArctanParts contains arctangent terms: sum of c_i * arctan(v_i)
	// These are produced by converting complex conjugate log pairs to real form
	ArctanParts []*RealLogTerm

	// IsElementary is true if the integral is elementary
	IsElementary bool

	// NonElementaryPart is the remaining non-elementary part (if any)
	NonElementaryPart *RationalFunc
	// NonElementaryReason carries the CERTIFIED reason when the algebraic core proved
	// non-elementarity (first/second-kind obstruction, infinity-divisor non-torsion, residue
	// non-torsion, ...). Empty for conservative/descriptive declines, so outcome
	// classification can distinguish proved verdicts from unsupported cases.
	NonElementaryReason string
	// NonElementaryCertificate is the structured proof behind IsElementary = false from a step of
	// the transcendental core whose theorem turns "no solution" into non-elementarity (today the
	// hypertangent reduced step, Theorem 5.10.3, with the coupled system's certificate inside;
	// Ferratica-nesgr; and the residue criterion of ResidueReduce, Theorem 5.6.1(ii), in
	// the primitive and hypertangent cases; Ferratica-2tlmv). It does not set
	// NonElementaryReason, so it does not change how the outcome is classified or printed; steps
	// mode reads it. The residue criterion's proof reaches the verdict separately, through
	// residueCriterionProof below (Ferratica-i4zj5). A complete limited-integration obstruction at a primitive
	// leading coefficient (Theorem 5.8.1) also selects the post-core fallback.
	NonElementaryCertificate *NoSolutionCertificate
	// NonElementarySemantics preserves the strongest certified classification
	// produced by the algebraic-function-field core. In particular, an Abelian
	// integral is non-elementary but structurally stronger than a bare proof of
	// non-elementarity, so the public integration service must not erase it.
	NonElementarySemantics IntegrationSemanticStatus
	// NonElementaryByMixedLogCase marks a NonElementaryReason proved by the logarithmic mixed case of
	// Bronstein 1990 (algebraic/mixed_log_case.go), set only by algebraicResultToPolynomial. The
	// special-function routes that decline after a core proof still answer after this one
	// (outcomeProofBlocksSpecialAnswers): user decision of 2026-12-11 (Ferratica-pasar), which
	// keeps the certified erf/erfi answers of RUBI rows such as x^3*sqrt(log(a*x^n)) that the mixed
	// case now also proves non-elementary. combineIntegrationResults drops it, so a sum blocks them.
	NonElementaryByMixedLogCase bool

	// TrigArg is the original trig argument (e.g., "3*x" for sin(3*x)).
	// Used for proper back-substitution from Weierstrass form.
	TrigArg string

	// CertifiedInFunctionField records that the algebraic core accepted exactly this result by
	// exact differentiation in the algebraic function field (algebraic.IntegrationResult.
	// VerifiedExactly; the parametric genus-0 completion, Ferratica-xxwqk, and the
	// y-degree split's assembled sum, Ferratica-hdq3o). The string
	// verifiers skip such results (parametric RootSums, sqrt/log display forms), so without it
	// a certified answer would be reported as unverified. Any code that builds a NEW result
	// from this one leaves the flag false.
	CertifiedInFunctionField bool

	// VarSubstitutions holds display replacements for internal variables that are
	// introduced during integration (e.g., E -> exp(4*x) for hyperbolic rewrites).
	VarSubstitutions map[string]string

	// WorkingNum/WorkingDen/WorkingField record the integrand the integrator ACTUALLY
	// operated on, when a preprocessing phase had to replace algebraically DEPENDENT
	// generators with a proper Risch monomial tower. They are nil when no such rewrite
	// happened, which is the common case.
	//
	// WHY A CALLER NEEDS THIS. Risch requires a tower in which every generator is
	// transcendental over the field below it. The parser cannot know that in advance, so
	// hyperbolic calls are built as opaque symbols and RewriteHyperbolicToExponential
	// later replaces them using the identity cosh(u) = (E + E^-1)/2 over E = exp(u).
	// cosh(u) is RATIONAL over Q(x)(E), so the pre-rewrite pair (fNum,fDen) — which
	// carries "cosh(x)" as an independent variable alongside E — does not denote the
	// integrand at all; it denotes a function of two unrelated variables. Differentiating
	// a correct answer and comparing it against that object reports a spurious mismatch,
	// which is how int e^x/(1-cosh(x)) dx was reported non-elementary despite the
	// integrator having produced the right primitive.
	//
	// So a verifier must compare against these, not against its own pre-rewrite inputs.
	// This is not a weakening of verification: the rewrite is an identity, so the
	// comparison is against the same function, expressed in the only field where both
	// sides are meaningful.
	WorkingNum   *PolyOverField
	WorkingDen   *PolyOverField
	WorkingField *DifferentialField

	// residueCriterionProof is the verdict a failed residue criterion of the primitive case proves for
	// exactly the integrand this result was computed for (and, set by integrateHyperexpWrapper, the
	// verdict of the hyperexponential case's residue criterion, Ferratica-5dyme, or of its
	// certified Theorem 5.9.1 obstruction, Ferratica-37wae), set by integratePrimitiveWrapper and by the
	// purely logarithmic fast path (IntegratePurelyLogarithmic) only after residueCriterionProofFor
	// checked that the proof holds at the values the integrand's constants take
	// (residue_criterion_verdict.go, Ferratica-i4zj5). The exact core records it for the
	// request's whole integrand, and IntegrateExpr ships it as the verdict only when no route found an
	// antiderivative (withRecordedResidueCriterionVerdict).
	//
	// It is deliberately NOT NonElementaryReason, which combineIntegrationResults carries into a
	// sum: a proof for one summand says nothing about the sum (the two non-elementary pieces of
	// integrateInSubfield's c + G(y) split can cancel). combineIntegrationResults and every route
	// that builds a new result leave it empty, so it survives only where the whole integrand was
	// integrated by the primitive case.
	residueCriterionProof string
}

// tryIntegrateXOverQuartic handles the rational pattern
// ∫ (k*x)/(k*(x⁴+1)) dx = (1/2)*(k/k)*arctan(x²).
func tryIntegrateXOverQuartic(fNum, fDen *PolyOverField, baseVar string) *IntegrationResult {
	if fNum == nil || fDen == nil {
		return nil
	}

	// Numerator must be linear with zero constant: c*x.
	if fNum.Var != baseVar || fNum.Degree() != 1 || fNum.Head == nil {
		return nil
	}
	if fNum.Const != nil && !fNum.Const.IsZero() {
		return nil
	}
	numCoeff := fNum.Head.Coeff
	if numCoeff == nil || numCoeff.IsZero() {
		return nil
	}

	// Denominator must be c*(x^4+1): degree 4 with matching leading/constant coeffs
	// and no intermediate terms.
	if fDen.Var != baseVar || fDen.Degree() != 4 || fDen.Head == nil {
		return nil
	}
	denLead := fDen.Head.Coeff
	if denLead == nil || denLead.IsZero() {
		return nil
	}
	denConst := fDen.Const
	if denConst == nil || denConst.IsZero() {
		return nil
	}
	if !denConst.Sub(denLead).IsZero() {
		return nil
	}
	for t := fDen.Head; t != nil; t = t.Next {
		if t.Exp != 4 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil
		}
	}

	// Build (numCoeff/(2*denLead))*arctan(x^2)
	x := NewPolyVar(baseVar)
	xSquared := x.Mul(x)
	arg := NewRationalFunc(xSquared, polyOne)
	coeff := numCoeff.Div(denLead).Mul(NewRationalConst(big.NewRat(1, 2))).Simplify()
	realTerm := &RealLogTerm{
		Coeff:    coeff,
		Arg:      arg,
		IsArctan: true,
	}

	return &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		ArctanParts:     []*RealLogTerm{realTerm},
		IsElementary:    true,
	}
}

// Integrate computes the integral of f = fNum/fDen with respect to the derivation D.
//
// This is the main entry point for symbolic integration using the Risch algorithm.
// It uses recursive descent through the tower of extensions:
//
//  1. If the integrand doesn't depend on the top extension variable, recurse to the subfield
//  2. Otherwise, analyze the monomial type and dispatch to the appropriate sub-algorithm:
//     - Primitive (t = log(f)): Uses IntegratePrimitive
//     - Hyperexponential (t = exp(f)): Uses IntegrateHyperexponential
//     - Hypertangent (t = tan(f)): Uses IntegrateHypertangent
//  3. Base case: Q(x) uses standard rational function integration
//
// The field parameter specifies the differential field tower.
// An optional Tracer can be passed to capture integration steps for educational purposes.
func Integrate(fNum, fDen *PolyOverField, field *DifferentialField, tracers ...Tracer) (integrateResult *IntegrationResult, integrateErr error) {
	// Record the integrand actually worked on whenever a preprocessing phase rewrites
	// dependent generators into a proper Risch tower, so callers can verify against the
	// real integrand rather than the pre-rewrite placeholder form. See the WorkingNum
	// comment on IntegrationResult. A deferred assignment covers every return path.
	var workingNum, workingDen *PolyOverField
	var workingField *DifferentialField
	defer func() {
		if integrateResult != nil && workingNum != nil && workingDen != nil && workingField != nil {
			integrateResult.WorkingNum = workingNum
			integrateResult.WorkingDen = workingDen
			integrateResult.WorkingField = workingField
		}
	}()

	// A result that depends on an open placeholder is not a result (Ferratica-ghs4w).
	defer func() {
		if integrateErr != nil {
			integrateErr = openPlaceholderFailure(integrateErr, field)
			return
		}
		if integrateResult == nil {
			return
		}
		if err := openPlaceholderDecline(integrateResult, field); err != nil {
			integrateResult, integrateErr = nil, err
		}
	}()

	// Resolve tracer
	var tracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
	}

	if field == nil {
		return nil, fmt.Errorf("Integrate: DifferentialField must not be nil")
	}
	if field.DerivOp == nil || field.DerivOp.VarDeriv == nil {
		return nil, fmt.Errorf("Integrate: DifferentialField.DerivOp must not be nil")
	}

	var displaySubs map[string]string
	attachSubstitutions := func(r *IntegrationResult) *IntegrationResult {
		if r == nil || len(displaySubs) == 0 {
			return r
		}
		if r.VarSubstitutions == nil {
			r.VarSubstitutions = make(map[string]string)
		}
		for key, value := range displaySubs {
			r.VarSubstitutions[key] = value
		}
		return r
	}
	var trigArg string // Set when Weierstrass substitution is used
	withTrigArg := func(r *IntegrationResult, e error) (*IntegrationResult, error) {
		if r != nil && trigArg != "" {
			r.TrigArg = trigArg
		}
		return r, e
	}

	// Choose appropriate section name based on what processing we'll do
	sectionTitle := fmt.Sprintf("Integrate (Field: %s)", field.displayTower())
	if hasTrigFunctions(fNum, fDen) {
		sectionTitle = "Integrate (Trig → Rational)"
	}
	tracer.PushSection(sectionTitle)
	defer tracer.PopSection()

	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)

	if fDen.IsZero() {
		return nil, fmt.Errorf("Integrate: denominator cannot be zero")
	}

	// Limitation: The current implementation is fundamentally univariate in the top
	// tower variable. Expressions that genuinely require multiple independent log
	// generators (e.g. log(x)/log(x+1)) would require a multivariate tower
	// representation; treat them as non-elementary/unsupported instead of erroring.
	multipleLogs, logCheckErr := usesMultipleLogExtensions(field, fNum, fDen)
	if logCheckErr != nil {
		return nil, fmt.Errorf("Integrate: unable to decide logarithmic dependency structure: %w", logCheckErr)
	}
	if multipleLogs {
		// Multiple independent logarithmic generators are a known hard case for some
		// subroutines, but rejecting up-front creates false non-elementary results for
		// integrands that are exact derivatives over the same tower.
		//
		// Keep this as a trace-only warning and continue with the general integrator.
		tracer.AddStep("Log Dependency",
			"Detected multiple independent logarithmic generators; continuing with full integration pipeline.",
			"Early non-elementary bailout disabled to avoid false negatives.")
	}

	// The hyperbolic phase comes before every route below, the fast logarithmic path included: until
	// it has run, cosh(x) is a symbol with derivative 0, and cosh(x)/(x*log(x)) went through the fast
	// path as a constant times 1/(x*log(x)) (Ferratica-ouwe9).
	//
	// 0a. Try direct hyperbolic integration for simple hyperbolic functions. A formula table, not
	// the book: a faithful run only rewrites the hyperbolics as exponentials (Ferratica-l49qj).
	hyperbolicIntegrand := hasHyperbolicFunctions(fNum, fDen)
	if hyperbolicIntegrand {
		if !field.isFaithful() {
			if earlyResult, done := integrateHyperbolicPhase(fNum, fDen, field, &displaySubs, tracer); done {
				return withTrigArg(attachSubstitutions(earlyResult), nil)
			}
		}
		fNum, fDen, field = rewriteHyperbolicPhase(fNum, fDen, field, &displaySubs, tracer)
		workingNum, workingDen, workingField = fNum, fDen, field
	}
	// A hyperbolic placeholder left after that phase, in the integrand or in the definition of a
	// generator, is a symbol with derivative 0 standing for a function of x. Nothing computed in
	// such a field is about the integrand: not an antiderivative, not a proof. This is a decline
	// (hyperbolic_placeholder_guard.go, Ferratica-ouwe9). An integrand that had no
	// hyperbolic symbol has none now, so only the generators are read for it.
	placeholderNum, placeholderDen := fNum, fDen
	if !hyperbolicIntegrand {
		placeholderNum, placeholderDen = nil, nil
	}
	if err := hyperbolicPlaceholderDecline(placeholderNum, placeholderDen, field); err != nil {
		tracer.AddStep("Hyperbolic Detection",
			"A hyperbolic function of the variable is left in the field as a symbol with derivative 0 (not handled, no verdict).",
			err.Error())
		return nil, err
	}

	// OPTIMIZATION: Fast path for purely logarithmic towers (Trager Chapter 5)
	// When the field tower contains only logarithmic extensions, we can use
	// a simplified algorithm that skips RDE solving.
	//
	// NOTE: Only use for PROPER rational functions (degree(num) < degree(den))
	// because the fast path uses Hermite + Residue which doesn't handle
	// polynomial integration (those need the full primitive integration path).
	//
	// A shortcut, not the book's IntegratePrimitive (§5.8): a faithful run skips it and takes the
	// case below, which records HermiteReduce and ResidueReduce (steps mode, Ferratica-2tlmv).
	if !field.isFaithful() && CanUseFastLogPath(field) && len(field.Extensions) > 0 {
		topVar := field.GetTopVariable()
		integrandHasTopVar := polyOverFieldDependsOnVar(fNum, topVar) ||
			polyOverFieldDependsOnVar(fDen, topVar)

		// Only use fast path for proper rational functions
		isProperRational := fDen.Degree() > 0 && fNum.Degree() < fDen.Degree()

		if integrandHasTopVar && isProperRational {
			// This path runs Hermite reduction too, so it needs the squarefree structure over K first.
			if splitRes, ok := tryIntegrateOverConstantField(fNum, fDen, field, topVar, tracer,
				func(num, den *PolyOverField) (*IntegrationResult, error) {
					return Integrate(num, den, field, tracer)
				}); ok {
				return withTrigArg(attachSubstitutions(splitRes), nil)
			}

			tracer.AddStep("Fast Log Path",
				"Field is purely logarithmic. Using optimized Trager Ch.5 algorithm.",
				fmt.Sprintf("Log depth: %d", field.LogDepth()))

			result, err := IntegratePurelyLogarithmic(fNum, fDen, field, topVar)
			if err == nil && result != nil {
				// Apply log simplification to the result
				if len(result.LogParts) > 0 {
					result.LogParts = SimplifyLogParts(result.LogParts)
				}
				return withTrigArg(attachSubstitutions(result), nil)
			}
			// Fall through to general algorithm if fast path fails
			tracer.AddStep("Fast Log Path",
				"Fast path returned error, falling back to general algorithm.", "")
		}
	}

	// 0b. Check for trigonometric functions and rewrite
	if hasTrigFunctions(fNum, fDen) {
		// The chain-rule match is a pattern, not the book; a faithful run skips it.
		if !field.isFaithful() {
			if chainResult, ok := tryTrigChainRuleIntegration(fNum, fDen, field, tracer); ok {
				return withTrigArg(attachSubstitutions(chainResult), nil)
			}
		}
		rw, earlyResult, earlyErr := rewriteTrigPhase(fNum, fDen, field, &trigArg, tracer)
		if earlyResult != nil || earlyErr != nil {
			return withTrigArg(earlyResult, earlyErr)
		}
		fNum, fDen, field = rw.Num, rw.Den, rw.Field
	}

	// 1. Identify the top extension in the field tower
	topExt := field.GetTopExtension()

	// BASE CASE: We are in Q(x) (no extensions)
	if topExt == nil {
		tracer.AddStep("Field Tower", "K = ℚ(x) (base field, no transcendental extensions)", "")
		tracer.AddStep("Method Selection", "Integrand is a rational function in x. Apply IntegrateRationalFunction: HermiteReduce, then the Lazard-Rioboo-Trager log part (Bronstein §2.2 and §2.5; box p.52).", "")

		// Special-case ∫ x/(x⁴+1) dx = (1/2)*arctan(x²); a faithful run takes the rational case.
		if !field.isFaithful() {
			if special := tryIntegrateXOverQuartic(fNum, fDen, field.BaseVar); special != nil {
				return withTrigArg(attachSubstitutions(special), nil)
			}
		}

		baseRes, baseErr := integrateBaseCase(fNum, fDen, field, tracer)
		return withTrigArg(attachSubstitutions(baseRes), baseErr)
	}

	topVar := topExt.Var

	// Describe the field tower
	describeFieldTower(field, tracer)

	// 2. Check if the integrand actually involves the top variable
	integrandHasTopVar := polyOverFieldDependsOnVar(fNum, topVar) ||
		polyOverFieldDependsOnVar(fDen, topVar)

	if !integrandHasTopVar {
		tracer.AddStep("Method Selection",
			fmt.Sprintf("Integrand does not depend on %s, recursing to subfield", topVar), "")
		subRes, subErr := integrateInSubfield(fNum, fDen, field, tracer)
		return withTrigArg(attachSubstitutions(subRes), subErr)
	}

	// Some special-function placeholder chains introduce tower variables with D(t)=0.
	// These are constants with respect to the integration variable and must be treated
	// as coefficient-level symbols, not as primitive monomials.
	if dtTop, ok := field.DerivOp.VarDeriv[topVar]; !ok || dtTop == nil || dtTop.IsZero() {
		tracer.AddStep("Method Selection",
			fmt.Sprintf("Top extension %s has D(%s)=0. Treating it as a constant-coefficient layer and recursing.", topVar, topVar), "")
		subRes, subErr := integrateWithConstantTopExtension(fNum, fDen, field, tracer)
		return withTrigArg(attachSubstitutions(subRes), subErr)
	}

	// Hermite reduction needs the squarefree factorization in k[t] (Bronstein Thm 5.3.1, printed
	// p.138). Over a constant field with an algebraic generator it can differ from the one the code
	// below computes with the generator free; such an integrand is split first, and each piece comes
	// back here with the two structures equal (integrate_constant_field_split.go).
	if topExt.Type != ExtensionAlgebraic {
		if splitRes, ok := tryIntegrateOverConstantField(fNum, fDen, field, topVar, tracer,
			func(num, den *PolyOverField) (*IntegrationResult, error) {
				return Integrate(num, den, field, tracer)
			}); ok {
			return withTrigArg(attachSubstitutions(splitRes), nil)
		}
	}

	// Integration by parts for a lone primitive generator t with Dt ∈ K (with a table of inverse
	// trig closed forms). Not the book's IntegratePrimitive (§5.8): a faithful run skips it.
	if field.isFaithful() {
		// skip the shortcut
	} else if specialResult, handled, err := integratePrimitiveGeneratorByParts(fNum, fDen, field, topExt, tracer); err != nil {
		return nil, err
	} else if handled {
		return withTrigArg(attachSubstitutions(specialResult), nil)
	}

	// Special case: tangent-style extensions where D(t) = α(1+t²) with α constant. A change of the
	// integration variable to t, not the book's hypertangent algorithm (§5.10, which keeps x): a
	// faithful run skips it.
	if field.isFaithful() {
		// skip the shortcut
	} else if tanResult, handled, tanErr := integrateTangentExtensionPhase(fNum, fDen, field, topExt, topVar, tracer); tanErr != nil {
		return nil, tanErr
	} else if handled {
		return withTrigArg(attachSubstitutions(tanResult), nil)
	}

	// 3. Check if this is an algebraic extension. A proof from any of its routes is checked at the values of the
	// builder's constants (algebraic_proof_constants.go).
	if topExt.Type == ExtensionAlgebraic {
		algRes, algErr := integrateAlgebraicCase(fNum, fDen, field, topExt, tracer)
		return withTrigArg(attachSubstitutions(proofAtConstantValues(algRes, fNum, fDen, field, tracer)), algErr)
	}

	// 3b. Quick check for exponential extensions: Is the integrand exactly D(t)?
	if topExt.Type == ExtensionExp && topExt.Deriv != nil {
		if integrandRat, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen); err == nil {
			DtSimplified := topExt.Deriv.Simplify()
			diff := integrandRat.Sub(DtSimplified).Simplify()
			if diff.IsZero() {
				tracer.AddStep("Method Selection",
					fmt.Sprintf("Integrand equals D(%s). By definition, ∫D(%s)dx = %s.", topVar, topVar, topVar), "")
				tPoly := NewPolyOverFieldVar(topVar)
				return withTrigArg(attachSubstitutions(&IntegrationResult{
					RationalPartNum: tPoly,
					RationalPartDen: NewPolyOverFieldConst(rationalOne),
					IsElementary:    true,
				}), nil)
			}
		}
	}

	// 4. Normal Risch step for transcendental extensions
	info, err := AnalyzeMonomial(field.DerivOp, topVar)
	if err != nil {
		return nil, fmt.Errorf("Integrate: failed to analyze monomial %s: %w", topVar, err)
	}

	tracer.AddStep("Monomial Classification",
		fmt.Sprintf("Extension %s is %s (δ = %d)", topVar, info.Type, info.Delta), "")

	// Steps mode: one root step per monomial case, closed on every return (steps_cases.go). Both
	// are nil outside a derivation run.
	caseRec := field.recorder()
	caseRoot := beginCaseRootStep(caseRec, info, field, topVar, fNum, fDen)
	defer caseRec.End(caseRoot)

	var result *IntegrationResult

	switch info.Type {
	case MonomialTypePrimitive:
		tracer.AddStep("Method Selection", "Primitive extension (logarithmic). Using IntegratePrimitive: HermiteReduce, ResidueReduce, then IntegratePrimitivePolynomial with limited integration (Bronstein §5.8, Thm 5.8.1-5.8.2, pp.157-160; box p.160).", "")
		result, err = integratePrimitiveWrapper(fNum, fDen, field.DerivOp, field, topVar)

	case MonomialTypeHyperexponential:
		tracer.AddStep("Method Selection", "Hyperexponential extension (δ=1). Using IntegrateHyperexponential: HermiteReduce, ResidueReduce, then one Risch differential equation per power of the monomial (Bronstein §5.9, Thm 5.9.1-5.9.2, pp.160-163; box p.163).", "")
		result, err = integrateHyperexpWrapper(fNum, fDen, field, topVar)

	case MonomialTypeHypertangent:
		if constantFieldContainsImaginaryUnit(field) {
			// sqrt(-1) is in k, so t^2+1 splits and IntegrateHypertangent's hypothesis (Bronstein
			// p.172) fails. Bronstein section 5.10, printed p.166: k(t) = k(theta) with theta =
			// (sqrt(-1) - t)/(sqrt(-1) + t) hyperexponential over k, so the hyperexponential
			// algorithm applies. The Rioboo step below still runs on the mapped-back result.
			tracer.AddStep("Method Selection",
				"Hypertangent extension over a constant field containing sqrt(-1). Changing monomial to theta = (i-t)/(i+t), hyperexponential over k (Bronstein §5.10, printed p.166).", "")
			result, err = integrateHypertangentOverImaginaryUnit(fNum, fDen, field, topVar, tracer)
			if err != nil || result == nil || !result.IsElementary {
				// A rational function of t with constant coefficients is always elementary (integrate
				// f(t)/(alpha(1+t^2)) in K(t)), so an error or a non-elementary verdict here is the
				// hyperexponential route giving up (for example a residue-resultant coefficient-work
				// budget), not a fact about the integrand. Fall back to the tangent substitution over
				// K with squarefree partial fractions modulo i^2+1 (Ferratica-klwpd); if that
				// declines too, the original outcome stands unchanged.
				if alt, ok := integrateTangentPhaseOverImaginaryUnit(fNum, fDen, field, topExt, topVar, tracer); ok {
					result, err = alt, nil
				}
			}
			break
		}
		// The shortcut is tried first and announced as such; the method line names
		// IntegrateHypertangent only when it actually runs (steps-mode spec, Ferratica-ducgu).
		// "Trig Polynomial Match" is a pattern; a faithful run goes to IntegrateHypertangent.
		if field.isFaithful() {
			// skip the pattern
		} else if special, handled, specialErr := tryIntegrateTrigPolyMultiplier(fNum, fDen, field, topVar); specialErr != nil {
			return nil, specialErr
		} else if handled {
			tracer.AddStep("Method Selection", "Hypertangent extension (δ=2). Answered by a shortcut before IntegrateHypertangent (Bronstein §5.10) ran.", "")
			tracer.AddStep("Trig Polynomial Match",
				"Shortcut, not a step of Bronstein's algorithm: detected a polynomial multiple of sin/cos in Weierstrass form.",
				"Solved for A, B in g = A·sin(arg) + B·cos(arg).")
			return withTrigArg(attachSubstitutions(special), nil)
		}
		tracer.AddStep("Method Selection", "Hypertangent extension (δ=2). Using IntegrateHypertangent: HermiteReduce, ResidueReduce, the reduced part through the coupled differential system (5.20), then the polynomial part (Bronstein §5.10, Thm 5.10.2-5.10.4, pp.164-172; box p.172).", "")
		result, err = integrateHypertanWrapper(fNum, fDen, field, topVar)

	case MonomialTypeNonlinear:
		tracer.AddStep("Method Selection", "Nonlinear extension (δ≥2). Using IntegrateNonlinear (Bronstein §5.11, pp.172-173; declines when special polynomials may exist).", "")
		result, err = integrateNonlinearWrapper(fNum, fDen, field, topVar)

	default:
		return nil, fmt.Errorf("Integrate: unknown monomial type for %s", topVar)
	}

	if err != nil {
		return nil, err
	}
	if result != nil {
		result.LogParts = reduceLogPartsModuloConstants(result.LogParts, field)
	}
	recordCaseOutcome(caseRoot, result, topVar)

	// Apply Rioboo simplification
	if result != nil && result.IsElementary && len(result.LogParts) > 0 {
		if err := applyRiobooSimplificationFn(result, topVar); err != nil {
			return nil, fmt.Errorf("Integrate: Rioboo simplification failed: %w", err)
		}
	}

	return withTrigArg(attachSubstitutions(result), nil)
}

type rewriteResult struct {
	Num, Den *PolyOverField
	Field    *DifferentialField
}

func integrateHyperbolicPhase(fNum, fDen *PolyOverField, field *DifferentialField, displaySubs *map[string]string, tracer Tracer) (*IntegrationResult, bool) {
	result, ok := IntegrateHyperbolic(fNum, fDen, field)
	if ok {
		tracer.AddStep("Hyperbolic Integration",
			"Using known antiderivative formula for simple hyperbolic integrand", "")
		return result, true
	}
	return nil, false
}

func rewriteHyperbolicPhase(fNum, fDen *PolyOverField, field *DifferentialField, displaySubs *map[string]string, tracer Tracer) (*PolyOverField, *PolyOverField, *DifferentialField) {
	rewrittenNum, rewrittenDen, newField, err := RewriteHyperbolicToExponential(fNum, fDen, field)
	if err != nil || newField == nil || newField == field {
		// Not rewritten: the rewrite refused (the caller declines if a placeholder is left), or the
		// integrand's hyperbolic calls are constants.
		return fNum, fDen, field
	}
	// The rewrite returns a field of its own in both cases; a new generator shows in the count.
	if len(newField.Extensions) > len(field.Extensions) {
		if newField.Extensions[0] == nil {
			return fNum, fDen, field
		}
		expExt := newField.Extensions[0]
		if expExt != nil && expExt.Operand != nil {
			if *displaySubs == nil {
				*displaySubs = make(map[string]string)
			}
			(*displaySubs)[expExt.Var] = fmt.Sprintf("exp(%s)", expExt.Operand.String())
		}
		operand := "?"
		if expExt.Operand != nil {
			operand = expExt.Operand.String()
		}
		deriv := "?"
		if expExt.Deriv != nil {
			deriv = expExt.Deriv.String()
		}
		tracer.AddStep("Hyperbolic Detection",
			fmt.Sprintf("Detected hyperbolic functions. Adjoining E = exp(%s)", operand),
			fmt.Sprintf("D(E) = %s", deriv))
	} else {
		tracer.AddStep("Hyperbolic Detection",
			"Detected hyperbolic functions. Rewriting using existing exponential generator.", "")
	}
	return rewrittenNum, rewrittenDen, newField
}

func rewriteTrigPhase(fNum, fDen *PolyOverField, field *DifferentialField, trigArg *string, tracer Tracer) (*rewriteResult, *IntegrationResult, error) {
	rewrittenNum, rewrittenDen, newField, err := RewriteTrigToRational(fNum, fDen, field)
	if err != nil {
		var nonLinearErr *NonLinearTrigArgError
		if errors.As(err, &nonLinearErr) {
			// A DECLINE, not a verdict (Ferratica-egnyy). This branch used to return
			// IsElementary=false with an "elementary obstruction": D(tan(arg/2)) has the non-constant
			// factor D(arg). That proves nothing -- int 2*x*cos(x^2) = sin(x^2) -- and the arguments
			// reaching it were not even non-affine: detectTrigArgScale accepts k*x only, so a+b*x and
			// 2+3*x landed here, and (c+d*x)^2*sinh(a+b*x) was reported proved non-elementary.
			tracer.AddStep("Weierstrass Substitution",
				fmt.Sprintf("Trig argument %s is not a rational multiple of %s; the tangent half-angle substitution does not apply (not handled, no verdict).", nonLinearErr.Arg, nonLinearErr.BaseVar), "")
			return nil, nil, err
		}
		return nil, nil, err
	}
	if newField != field {
		traceTrigRewrite(newField, trigArg, tracer)
	}
	return &rewriteResult{Num: rewrittenNum, Den: rewrittenDen, Field: newField}, nil, nil
}

// integrateTangentExtensionPhase handles the special case where the top extension
// is a tangent with constant α, allowing change of variables dx -> dt.
// Only valid when integrand coefficients are constants and no algebraic extensions.
func integrateTangentExtensionPhase(fNum, fDen *PolyOverField, field *DifferentialField, topExt *Extension, topVar string, tracer Tracer) (*IntegrationResult, bool, error) {
	if topExt.Type != ExtensionTan {
		return nil, false, nil
	}
	if integrandContainsAlgebraicExtension(fNum, fDen, field) {
		return nil, false, nil
	}
	// An algebraic CONSTANT in the coefficients puts f in K(t) for K a proper extension of Q,
	// not in Q(t) — and this phase's whole construction, down to the trace step below that
	// states "Since f in Q(t), integrate in Q(t)", assumes the latter (Ferratica-7fec).
	//
	// Neither guard above sees it. integrandContainsAlgebraicExtension looks at the tower's
	// algebraic EXTENSIONS, and an algebraic constant is not one; polyOverFieldCoeffsAreConstant
	// only asks whether the coefficients are constants, which i and sqrt(2) certainly are. So
	// 1/(tan(x)-i) reached integrateTangentWithAlpha, which works over Q and carries i as an
	// ordinary free symbol. Measured output:
	//
	//	Sum_{z: (4i^4+8i^2+4)z^3 + (i^2-3)z - 1 = 0} z*log((2zi^2-6z-3)tan(x) + (8z+1)i)
	//
	// Under i^2 = -1 the leading coefficient is 4(i^2+1)^2 = 0 and i^2-3 = -4, so the "cubic"
	// indexing the RootSum is really -4z-1 = 0: a degenerate answer for an integrand that is
	// plainly elementary (t = tan x gives int dt/((t-i)^2 (t+i))). Verification did not catch it
	// because this phase reports elementary without one.
	//
	// DECLINE ONLY WHEN THE CONSTANT IS ACTUALLY USED. The test is on the integrand, not on the
	// field: field.HasAlgebraicConstants() is true whenever the tower merely carries such a
	// constant, and declining on that would drop cases whose coefficients never mention it.
	if integrandContainsAlgebraicConstant(fNum, fDen, field) {
		// Declines exactly as before (7fec). For the imaginary unit alone, the tangent substitution over
		// K = Q(i)(params) with squarefree partial fractions taken modulo i^2+1
		// (integrateTangentPhaseOverImaginaryUnit, Ferratica-klwpd) is the FALLBACK of the
		// hypertangent dispatch in Integrate: it runs when the change of monomial to the
		// hyperexponential theta = (i-t)/(i+t) fails, never before it, because that route is much
		// faster on the integrands it does finish.
		return nil, false, nil
	}
	if !polyOverFieldCoeffsAreConstant(fNum, field.DerivOp) || !polyOverFieldCoeffsAreConstant(fDen, field.DerivOp) {
		return nil, false, nil
	}
	alpha, ok := tangentConstantAlpha(topExt)
	if !ok {
		return nil, false, nil
	}

	tracer.PushSection("Rational Function Integration (in t)")

	tracer.AddStep("Working Field",
		fmt.Sprintf("K₁ = ℚ(%s) with induced derivation from %s = tan(%s).", topVar, topVar, formatTangentArg(topExt.Operand, field.BaseVar)), "")

	integrandStr := formatIntegrandForTrace(fNum, fDen, topVar)
	tracer.AddStep("Transformed Integrand",
		"After substituting trig functions into t (this is F(t) with respect to x):",
		fmt.Sprintf("F(%s) = %s", topVar, integrandStr))
	dtIntegrandStr := formatIntegrandForTrace(
		fNum.Mul(NewPolyOverFieldConst(alpha.Inv())),
		fDen.Mul(createTSquaredPlusOne(topVar)),
		topVar,
	)
	tracer.AddStep("dx / dt",
		fmt.Sprintf("Since D(%s) = α·(1+%s²) with α constant, dx = dt/(α·(1+%s²)).", topVar, topVar, topVar),
		fmt.Sprintf("∫ F(%s) dx = ∫ %s dt", topVar, dtIntegrandStr))

	tracer.AddStep("Liouville Form",
		"Since f ∈ ℚ(t), integrate in ℚ(t).",
		"Result may include rational terms and logs of rational factors.")

	result, err := integrateTangentWithAlpha(fNum, fDen, topVar, alpha)
	if err != nil {
		tracer.PopSection()
		return nil, false, err
	}

	if result != nil && result.IsElementary {
		formatted := FormatIntegrationResult(result, topVar)
		tracer.AddStep("Result in t",
			"Integrated in ℚ(t) using Weierstrass substitution.",
			fmt.Sprintf("g(%s) = %s", topVar, formatted))
		tracer.AddStep("Elementary Check",
			"✓ No Liouville obstructions - integral is elementary.", "")
	}

	tracer.PopSection()
	return result, true, nil
}

func traceTrigRewrite(newField *DifferentialField, trigArg *string, tracer Tracer) {
	var firstExt *Extension
	if len(newField.Extensions) > 0 {
		firstExt = newField.Extensions[0]
	}

	if firstExt != nil && firstExt.Type == ExtensionTan {
		tanExt := firstExt
		tanVar := "t"
		operandStr := "x/2"
		dxdtStr := "2/(1+t²)"
		if tanExt.Operand != nil && tanExt.Deriv != nil {
			tanVar = tanExt.Var
			operandStr = tanExt.Operand.String()
			dxdtStr = tanExt.Deriv.Inv().String()
		}
		var angleStr string
		if tanExt.Operand != nil {
			twoOperand := tanExt.Operand.Mul(NewRationalConst(big.NewRat(2, 1)))
			angleStr = twoOperand.String()
		} else {
			angleStr = fmt.Sprintf("2*(%s)", operandStr)
		}
		*trigArg = angleStr

		tracer.AddStep("Method Decision",
			"Detected trig monomial. Using Weierstrass substitution (no trig-field linear solve implemented).", "")
		tracer.AddStep("Weierstrass Substitution",
			fmt.Sprintf("Let %s = tan(%s). Then:", tanVar, operandStr),
			fmt.Sprintf("sin(%s) = 2%s/(1+%s²), cos(%s) = (1-%s²)/(1+%s²), dx = %s d%s",
				angleStr, tanVar, tanVar, angleStr, tanVar, tanVar, dxdtStr, tanVar))
	} else if firstExt != nil && firstExt.Type == ExtensionExp {
		arg := "x"
		if firstExt.Operand != nil {
			arg = firstExt.Operand.String()
		}
		tracer.AddStep("Method Decision",
			"Detected hyperbolic trig functions. Rewriting using exponential substitution.", "")
		tracer.AddStep("Exponential Rewrite",
			fmt.Sprintf("Let %s = exp(%s). Then:", firstExt.Var, arg),
			"sinh = (E^2-1)/(2E), cosh = (E^2+1)/(2E), tanh = (E^2-1)/(E^2+1)")
	}
}

func usesMultipleLogExtensions(field *DifferentialField, fNum, fDen *PolyOverField) (bool, error) {
	if field == nil || len(field.Extensions) == 0 {
		return false, nil
	}

	usedLogs := make(map[string]*Extension)
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionLog || ext.Var == "" {
			continue
		}
		if polyOverFieldDependsOnVar(fNum, ext.Var) || polyOverFieldDependsOnVar(fDen, ext.Var) {
			usedLogs[ext.Var] = ext
		}
	}

	if len(usedLogs) < 2 {
		return false, nil
	}

	// Structure-theorem-based check: count how many used log extensions are
	// algebraically independent over the prefix field at their introduction point.
	//
	// We avoid graph-shape heuristics and call CheckLogDependency directly.
	prefix := NewDifferentialField(field.BaseVar)
	independentUsed := 0
	seenUsedLogs := make(map[string]struct{}, len(usedLogs))
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		if ext.Type == ExtensionLog && usedLogs[ext.Var] != nil {
			dependsOnUsedLog := false
			for u := range seenUsedLogs {
				if rationalFuncDependsOnVar(ext.Operand, u) {
					dependsOnUsedLog = true
					break
				}
			}
			if !dependsOnUsedLog {
				deps, err := CheckLogDependency(ext.Operand, prefix)
				if err != nil {
					return false, fmt.Errorf("CheckLogDependency(%s) failed: %w", ext.Var, err)
				}
				if deps == nil {
					independentUsed++
				}
			}
			seenUsedLogs[ext.Var] = struct{}{}
		}

		// Mirror the existing tower into the prefix field so later checks use
		// the same derivation context. Keep dependent extensions too (exact copy
		// semantics), but only independent used logs contribute to the count.
		prefix.Extensions = append(prefix.Extensions, ext)
		if prefix.DerivOp == nil {
			prefix.DerivOp = &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
		}
		if prefix.DerivOp.VarDeriv == nil {
			prefix.DerivOp.VarDeriv = map[string]*RationalFunc{}
		}
		prefix.DerivOp.VarDeriv[ext.Var] = ext.Deriv

		if independentUsed >= 2 {
			return true, nil
		}
	}

	return false, nil
}

// integrandContainsAlgebraicExtension checks if fNum or fDen contain any algebraic
// extension variable from the field tower. This is used to reject the "pure ℚ(t)"
// tangent integration path when the integrand has algebraic parts like sqrt(x).
func integrandContainsAlgebraicExtension(fNum, fDen *PolyOverField, field *DifferentialField) bool {
	if field == nil || len(field.Extensions) == 0 {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.Var == "" {
			continue
		}
		if polyOverFieldDependsOnVar(fNum, ext.Var) || polyOverFieldDependsOnVar(fDen, ext.Var) {
			return true
		}
	}
	return false
}

// integrandContainsAlgebraicConstant reports whether fNum or fDen actually mentions one of the
// constant field's algebraic constants (i, sqrt(2), ...). It is the exact sibling of
// integrandContainsAlgebraicExtension above: that one asks about the tower's algebraic EXTENSION
// generators, this one about algebraic CONSTANTS, which are the case that guard cannot see.
//
// Deliberately a test on the INTEGRAND rather than on the field. A tower can carry an algebraic
// constant that a particular integrand never uses, and declining on the field's mere possession of
// one would give up those cases for nothing.
func integrandContainsAlgebraicConstant(fNum, fDen *PolyOverField, field *DifferentialField) bool {
	if field == nil || field.ConstField == nil {
		return false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.Var == "" {
			continue
		}
		v := ac.MinimalPoly.Var
		if polyOverFieldDependsOnVar(fNum, v) || polyOverFieldDependsOnVar(fDen, v) {
			return true
		}
	}
	return false
}

// describeFieldTower adds trace information about the current field tower.
func describeFieldTower(field *DifferentialField, tracer Tracer) {
	if field == nil {
		return
	}

	var towerDesc strings.Builder
	towerDesc.WriteString(fmt.Sprintf("K₀ = ℚ(%s)", field.BaseVar))

	for i := range field.Extensions {
		towerDesc.WriteString(fmt.Sprintf(" → K%d", i+1))
	}

	tracer.AddStep("Field Tower", towerDesc.String(), "")

	for _, ext := range field.Extensions {
		switch ext.Type {
		case ExtensionExp:
			tracer.AddStep("", fmt.Sprintf("  %s = exp(%s), D(%s) = %s (exponential)", ext.Var, formatOperandForDisplay(ext.Operand), ext.Var, formatDerivForDisplay(ext.Deriv)), "")
		case ExtensionLog:
			tracer.AddStep("", fmt.Sprintf("  %s = log(%s), D(%s) = %s (primitive)", ext.Var, formatOperandForDisplay(ext.Operand), ext.Var, formatDerivForDisplay(ext.Deriv)), "")
		case ExtensionTan:
			// Show the actual tangent argument
			argStr := "x/2"
			if ext.Operand != nil {
				argStr = formatTangentArg(ext.Operand, field.BaseVar)
			}
			// Simplify D(arg) when arg is x (D(x)=1)
			if argStr == field.BaseVar {
				tracer.AddStep("", fmt.Sprintf("  %s = tan(%s), D(%s) = 1+%s² (tangent)",
					ext.Var, argStr, ext.Var, ext.Var), "")
			} else if argStr == field.BaseVar+"/2" {
				tracer.AddStep("", fmt.Sprintf("  %s = tan(%s), D(%s) = (1/2)(1+%s²) (tangent)",
					ext.Var, argStr, ext.Var, ext.Var), "")
			} else {
				tracer.AddStep("", fmt.Sprintf("  %s = tan(%s), D(%s) = (1+%s²)·D(%s) (tangent)",
					ext.Var, argStr, ext.Var, ext.Var, argStr), "")
			}
		case ExtensionAlgebraic:
			// Show minimal polynomial and induced derivative.
			// NOTE: Do not assume a quadratic form y² - f; algebraic extensions may have any degree.
			if ext.MinimalPoly != nil {
				if ext.Deriv != nil {
					tracer.AddStep("", fmt.Sprintf("  Minimal polynomial: P(%s) = %s", ext.Var, ext.MinimalPoly.String()), "")
					tracer.AddStep("", fmt.Sprintf("    → D(%s) = %s", ext.Var, ext.Deriv.String()), "")
				} else {
					tracer.AddStep("", fmt.Sprintf("  Minimal polynomial: P(%s) = %s", ext.Var, ext.MinimalPoly.String()), "")
				}
			} else {
				tracer.AddStep("", fmt.Sprintf("  %s: algebraic over K", ext.Var), "")
			}
		default:
			tracer.AddStep("", fmt.Sprintf("  %s: transcendental extension", ext.Var), "")
		}
	}
}

// formatTangentArg formats the tangent argument for display.
// Detects patterns like x, x/2 from the stored operand.
func formatTangentArg(op *RationalFunc, baseVar string) string {
	if op == nil {
		return "?"
	}
	// The operand is stored with Den=1 (normalized by NewRationalFunc).
	// Check Num for patterns: x (coefficient 1) or x/2 (coefficient 1/2).
	num := op.Num
	if num == nil || num.Var != baseVar || num.Degree() != 1 {
		return op.String()
	}

	// Get the coefficient of x^1 term
	if num.Head == nil || num.Head.Exp != 1 {
		return op.String()
	}

	coeff := num.Head.Coeff
	if coeff == nil {
		return op.String()
	}

	// Check if coefficient is 1 (plain x)
	if coeff.Var == "" && coeff.Head == nil && coeff.Const != nil {
		if coeff.Const.Cmp(big.NewRat(1, 1)) == 0 {
			return baseVar
		}
		if coeff.Const.Cmp(big.NewRat(1, 2)) == 0 {
			return baseVar + "/2"
		}
	}

	return op.String()
}

// getRadicandFromMinPolyTower extracts the radicand from y² - f = 0 form.
func getRadicandFromMinPolyTower(minPoly *PolyOverField) string {
	if minPoly == nil || minPoly.Const == nil {
		return "f"
	}
	// MinPoly is y² + Const, so radicand is -Const
	radicand := minPoly.Const.Neg()
	if radicand == nil {
		return "f"
	}
	return radicand.String()
}

// formatIntegrandForTrace formats fNum/fDen as a displayable integrand string.
// It uses the superscript ² notation for clarity.
func formatIntegrandForTrace(fNum, fDen *PolyOverField, topVar string) string {
	if fNum == nil || fNum.IsZero() {
		return "0"
	}

	numStr := fNum.String()
	numStr = strings.ReplaceAll(numStr, "^2", "²")
	numStr = strings.ReplaceAll(numStr, "^3", "³")
	numStr = strings.ReplaceAll(numStr, "^4", "⁴")
	numStr = strings.ReplaceAll(numStr, "^5", "⁵")
	numStr = strings.ReplaceAll(numStr, "^6", "⁶")
	numStr = strings.ReplaceAll(numStr, "^7", "⁷")
	numStr = strings.ReplaceAll(numStr, "^8", "⁸")

	if fDen == nil || fDen.IsOne() {
		return numStr
	}

	denStr := fDen.String()
	denStr = strings.ReplaceAll(denStr, "^2", "²")
	denStr = strings.ReplaceAll(denStr, "^3", "³")
	denStr = strings.ReplaceAll(denStr, "^4", "⁴")
	denStr = strings.ReplaceAll(denStr, "^5", "⁵")
	denStr = strings.ReplaceAll(denStr, "^6", "⁶")
	denStr = strings.ReplaceAll(denStr, "^7", "⁷")
	denStr = strings.ReplaceAll(denStr, "^8", "⁸")

	return fmt.Sprintf("(%s)/(%s)", numStr, denStr)
}

// addAlgebraicReductionTrace adds trace information showing the reduction to rational integral.
// For sqrt(tan(x)): x → t=tan(x) → y=√t, showing each substitution step.
func addAlgebraicReductionTrace(field *DifferentialField, algExt *Extension, tracer Tracer) {
	if algExt == nil || algExt.MinimalPoly == nil {
		return
	}

	// Check if this is a sqrt over a tangent extension (sqrt(tan(x)) pattern)
	radicand := getRadicandFromMinPolyTower(algExt.MinimalPoly)

	// Find the tangent extension (if any)
	var tanExt *Extension
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionTan {
			tanExt = ext
			break
		}
	}

	if tanExt != nil && radicand == tanExt.Var {
		// sqrt(tan(x)) case
		tracer.PushSection("Reduction to Rational")
		tracer.AddStep("Variable Chain",
			fmt.Sprintf("%s → %s = tan(%s) → %s = √%s",
				field.BaseVar, tanExt.Var, field.BaseVar, algExt.Var, tanExt.Var), "")

		tracer.AddStep("Substitution",
			fmt.Sprintf("d%s = d%s/(1+%s²), %s=%s² ⇒ d%s=2%s·d%s",
				field.BaseVar, tanExt.Var, tanExt.Var, tanExt.Var, algExt.Var, tanExt.Var, algExt.Var, algExt.Var),
			fmt.Sprintf("∫ 2%s²/(1+%s⁴) d%s", algExt.Var, algExt.Var, algExt.Var))

		// Add constant extension explanation
		tracer.AddStep("Constant Extension",
			fmt.Sprintf("1+%s⁴ has no rational quadratic factors. Adjoin √2:", algExt.Var),
			fmt.Sprintf("1+%s⁴ = (%s²+√2·%s+1)(%s²-√2·%s+1)", algExt.Var, algExt.Var, algExt.Var, algExt.Var, algExt.Var))

		tracer.AddStep("Rational Integration",
			"Partial fractions over ℚ(√2) → logs + arctan", "")

		tracer.PopSection()
	}
}

func cloneFieldWithoutTopExtension(field *DifferentialField) *DifferentialField {
	if field == nil {
		return nil
	}
	subField := cloneDifferentialField(field)
	if subField == nil {
		return nil
	}
	if len(subField.Extensions) == 0 {
		return subField
	}
	topExt := subField.Extensions[len(subField.Extensions)-1]
	subField.Extensions = append([]*Extension(nil), subField.Extensions[:len(subField.Extensions)-1]...)
	if topExt != nil && subField.DerivOp != nil && subField.DerivOp.VarDeriv != nil && topExt.Var != "" {
		delete(subField.DerivOp.VarDeriv, topExt.Var)
	}
	return subField
}

// integrateWithConstantTopExtension strips a top extension t with D(t)=0 and
// recurses in the subfield while preserving t as a symbolic coefficient.
func integrateWithConstantTopExtension(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
	if len(field.Extensions) == 0 {
		return integrateBaseCase(fNum, fDen, field, tracer)
	}

	subField := cloneFieldWithoutTopExtension(field)
	if subField == nil {
		return nil, fmt.Errorf("integrateWithConstantTopExtension: failed to create subfield")
	}

	newTopVar := subField.BaseVar
	if top := subField.GetTopExtension(); top != nil && top.Var != "" {
		newTopVar = top.Var
	}

	numMV, okNum := fNum.ToPolyMVOK()
	denMV, okDen := fDen.ToPolyMVOK()
	if !okNum || !okDen {
		// Integrand carries non-polynomial (rational-function) coefficients in the
		// top extension variable; the PolyMV re-split below cannot represent it.
		return nil, fmt.Errorf("integrateWithConstantTopExtension: non-polynomial coefficients in top extension; cannot re-split by %q", newTopVar)
	}

	newFNum, err := polyMVToPolyOverFieldInVar(numMV, newTopVar)
	if err != nil {
		return nil, fmt.Errorf("integrateWithConstantTopExtension: failed to convert numerator: %w", err)
	}
	newFDen, err := polyMVToPolyOverFieldInVar(denMV, newTopVar)
	if err != nil {
		return nil, fmt.Errorf("integrateWithConstantTopExtension: failed to convert denominator: %w", err)
	}

	return Integrate(newFNum, newFDen, subField, tracer)
}

// integrateInSubfield handles the recursive case where the integrand doesn't
// depend on the top extension variable. We strip the top extension and recurse.
func integrateInSubfield(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
	if len(field.Extensions) == 0 {
		// Already at base case - this shouldn't happen if called correctly
		return integrateBaseCase(fNum, fDen, field, tracer)
	}

	// Create an isolated subfield by removing the top extension.
	// This must not share extension slice or derivation maps with the parent field.
	subField := cloneFieldWithoutTopExtension(field)
	if subField == nil {
		return nil, fmt.Errorf("integrateInSubfield: failed to create subfield")
	}

	// Determine the new "top" variable for the subfield
	var newTopVar string
	if len(subField.Extensions) > 0 {
		newTopVar = subField.Extensions[len(subField.Extensions)-1].Var
	} else {
		newTopVar = subField.BaseVar
	}

	// Preserve the full rational expression. The integrand is independent of the
	// removed top variable, but it may still contain lower/base variables in the
	// polynomial heads. Extracting only Const would silently drop those terms.
	rf, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nil, fmt.Errorf("integrateInSubfield: failed to convert fraction: %w", err)
	}
	if rf == nil || rf.Den == nil || rf.Den.IsZero() {
		return nil, fmt.Errorf("integrateInSubfield: zero denominator")
	}

	// Convert these PolyMV to PolyOverField in the subfield's top variable
	newFNum, err := polyMVToPolyOverFieldInVar(rf.Num, newTopVar)
	if err != nil {
		return nil, fmt.Errorf("integrateInSubfield: failed to convert numerator: %w", err)
	}

	newFDen, err := polyMVToPolyOverFieldInVar(rf.Den, newTopVar)
	if err != nil {
		return nil, fmt.Errorf("integrateInSubfield: failed to convert denominator: %w", err)
	}

	// Algebraic subfields can drop top-variable-free constant quotient terms in some
	// mixed cases (e.g., symbolic constants like π/2). Split those out explicitly:
	//   F(top) = c + G(top), where c is independent of top.
	// Recurse on c first, then integrate G(top) in the current subfield.
	if topExt := subField.GetTopExtension(); topExt != nil && topExt.Type == ExtensionAlgebraic {
		constPart, depNum, depDen, ok, splitErr := splitTopIndependentQuotient(newFNum, newFDen, newTopVar)
		if splitErr != nil {
			return nil, splitErr
		}
		if ok && constPart != nil && !constPart.IsZero() {
			constRes, err := Integrate(constPart, NewPolyOverFieldConst(rationalOne), subField, tracer)
			if err != nil {
				return nil, err
			}
			if depNum == nil || depNum.IsZero() {
				return constRes, nil
			}
			depRes, err := Integrate(depNum, depDen, subField, tracer)
			if err != nil {
				return nil, err
			}
			if constRes != nil && depRes != nil && constRes.IsElementary && depRes.IsElementary ||
				summandsAreIndependent(depNum, depDen, subField) {
				return combineIntegrationResults(constRes, depRes), nil
			}
			// The two parts can cancel, so nothing found for one of them is a statement about the sum.
		}
	}

	// Recurse into the subfield
	return Integrate(newFNum, newFDen, subField, tracer)
}

// splitTopIndependentQuotient extracts a top-variable-independent constant quotient c
// from num/den when possible:
//
//	num/den = c + dep(topVar)
//
// It returns c as a constant PolyOverField, the dependent numerator/denominator, and ok=true
// only when a non-zero constant quotient was extracted.
func splitTopIndependentQuotient(num, den *PolyOverField, topVar string) (*PolyOverField, *PolyOverField, *PolyOverField, bool, error) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if num.IsZero() || den.IsZero() || topVar == "" {
		return nil, nil, nil, false, nil
	}
	if den.Degree() <= 0 || num.Degree() < den.Degree() {
		return nil, nil, nil, false, nil
	}

	q, _, err := PolyDivide(num, den)
	if err != nil || q == nil || q.Const == nil || q.Const.IsZero() {
		return nil, nil, nil, false, nil
	}

	allRF, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return nil, nil, nil, false, fmt.Errorf("splitTopIndependentQuotient: cannot convert fraction: %w", err)
	}
	constRF := q.Const.Simplify()
	depRF := allRF.Sub(constRF).Simplify()

	depNum, err := polyMVToPolyOverFieldInVar(depRF.Num, topVar)
	if err != nil {
		return nil, nil, nil, false, fmt.Errorf("splitTopIndependentQuotient: cannot convert dependent numerator: %w", err)
	}
	depDen, err := polyMVToPolyOverFieldInVar(depRF.Den, topVar)
	if err != nil {
		return nil, nil, nil, false, fmt.Errorf("splitTopIndependentQuotient: cannot convert dependent denominator: %w", err)
	}

	return NewPolyOverFieldConst(constRF), depNum, depDen, true, nil
}

// polyMVToPolyOverFieldInVar converts a PolyMV to a PolyOverField with the given variable.
// This properly handles the conversion without losing rational function structure.
func polyMVToPolyOverFieldInVar(p *PolyMV, mainVar string) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	return polyMVToPolyOverFieldByVar(p, mainVar)
}

// integrateBaseCase handles integration in the base field Q(x).
// This uses standard rational function integration: Hermite reduction + Rothstein-Trager.
func integrateBaseCase(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
	return integrateBaseCaseOpt(fNum, fDen, field, tracer, true)
}

// integrateBaseCaseOpt is integrateBaseCase with the squarefree/partial-fraction step over
// K = Q(i)(params) (integrate_imaginary_partial_fractions.go, Ferratica-klwpd) switchable:
// the pieces of that step are integrated with imaginarySplit = false, so a piece is never split
// again (its squarefree structure over K already agrees with the free-i one by construction).
func integrateBaseCaseOpt(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer, imaginarySplit bool) (*IntegrationResult, error) {
	tracer.PushSection("Rational Function Integration (Q(x))")
	defer tracer.PopSection()

	baseVar := field.BaseVar
	if baseVar == "" {
		return nil, fmt.Errorf("integrateBaseCase: no base variable defined")
	}

	// Ensure both polynomials are in terms of the base variable
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)

	// Special case: if denominator is 1, we're integrating a polynomial
	if fDen.IsOne() {
		tracer.AddStep("Polynomial Integration", "Denominator is 1, integrating polynomial directly", "")
		res, err := integratePolynomial(fNum, baseVar, field.DerivOp)
		if rec := field.recorder(); rec != nil && err == nil {
			s := rec.Begin("rat", StepAlgorithm{Name: "IntegrateRationalFunction", Box: "Bronstein p.52"})
			s.AddInput("f", FieldValue{Tower: fNum.String()})
			s.AddWork("the denominator is 1, so g = 0, h = f, and ∫f dx = ∫Q dx with Q = f", "")
			s.AddOutput("∫f dx", FieldValue{Tower: strings.TrimSpace(stepsFormatResult(res, baseVar))})
			rec.End(s)
		}
		return res, err
	}

	// Over a constant field containing sqrt(-1): the squarefree factorization and the lowest-terms
	// reduction of the integrand over K = Q(i)(params) (gcds modulo i^2+1) can differ from the one
	// computed with i as an indeterminate, which makes Hermite reduction miss a pole multiplicity and
	// Rothstein-Trager return a root sum that is degenerate at i^2 = -1. Decline-and-continue: when
	// the step does not apply (or fails) the ordinary code below runs unchanged.
	if imaginarySplit {
		rec := field.recorder()
		var split *DerivationStep
		if rec != nil {
			split = rec.Begin("rat.split.i", StepAlgorithm{Name: "Squarefree and partial fractions over K = Q(i)"})
			split.Why = "the constant field contains sqrt(-1), so the squarefree factorization is taken over K, with gcds modulo i^2 + 1"
			split.Deviation = "not a box of the book: the pieces below are each integrated by IntegrateRationalFunction"
		}
		if res, ok := tryIntegrateRationalOverImaginaryUnit(fNum, fDen, field, tracer,
			func(num, den *PolyOverField) (*IntegrationResult, error) {
				return integrateBaseCaseOpt(num, den, field, tracer, false)
			}); ok {
			rec.End(split)
			return res, nil
		}
		rec.Discard(split)

		// The same step over a constant field with any other algebraic generator, a promoted sqrt(2)
		// or sqrt(b^2-c^2) (integrate_constant_field_split.go).
		var splitK *DerivationStep
		if rec != nil {
			splitK = rec.Begin("rat.split.K", StepAlgorithm{Name: "Squarefree and partial fractions over K"})
			splitK.Why = "the constant field has an algebraic generator, so the squarefree factorization is taken over K, with gcds modulo its defining relations"
			splitK.Deviation = "not a box of the book: the pieces below are each integrated by IntegrateRationalFunction"
		}
		if res, ok := tryIntegrateOverConstantField(fNum, fDen, field, baseVar, tracer,
			func(num, den *PolyOverField) (*IntegrationResult, error) {
				return integrateBaseCaseOpt(num, den, field, tracer, false)
			}); ok {
			rec.End(splitK)
			return res, nil
		}
		rec.Discard(splitK)
	}

	// A faithful run (steps mode) follows the book's order (steps_rational.go).
	if field.isFaithful() {
		rec := field.recorder()
		if rec == nil {
			rec = newStepRecorder() // Faithful without steps mode: the record is discarded
		}
		return integrateRationalFunctionFaithful(fNum, fDen, field, tracer, rec)
	}

	// Step 0: If deg(fNum) >= deg(fDen), perform polynomial division first.
	// This splits the integral into: ∫(quotient) + ∫(remainder/fDen)
	// where deg(remainder) < deg(fDen) (proper fraction).
	var polyPartResult *IntegrationResult
	if fNum.Degree() >= fDen.Degree() {
		quotient, remainder, err := PolyDivide(fNum, fDen)
		if err != nil {
			return nil, fmt.Errorf("integrateBaseCase: polynomial division failed: %w", err)
		}

		tracer.AddStep("Polynomial Division", "Split into polynomial and proper fraction",
			fmt.Sprintf("Quotient: %s, Remainder: %s", quotient, remainder))

		// Integrate the polynomial part
		if !quotient.IsZero() {
			polyPartResult, err = integratePolynomial(quotient, baseVar, field.DerivOp)
			if err != nil {
				return nil, fmt.Errorf("integrateBaseCase: polynomial integration failed: %w", err)
			}
		}

		// Continue with the proper fraction part
		fNum = remainder
	}

	// If remainder is zero, we're done with just the polynomial part
	if fNum.IsZero() {
		if polyPartResult != nil {
			return polyPartResult, nil
		}
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    true,
		}, nil
	}

	// Optional fast path: if denominator factors into at least two coprime powered factors,
	// use CRT partial fractions first, then integrate each summand. This avoids a denser
	// single-shot reduction on repeated-pole inputs.
	if crtRes, ok, crtErr := tryIntegrateBaseCaseViaCRTPartialFractions(fNum, fDen, field, tracer); crtErr != nil {
		return nil, fmt.Errorf("integrateBaseCase: CRT partial fractions failed: %w", crtErr)
	} else if ok {
		if polyPartResult != nil {
			crtRes = combineIntegrationResults(polyPartResult, crtRes)
		}
		return crtRes, nil
	}

	// General case: use Hermite reduction for rational functions
	// HermiteReduce returns (g_num, g_den, h_num, h_den, err) where:
	// - g = g_num/g_den is the rational part of the integral
	// - h = h_num/h_den is the remaining part with square-free denominator
	tracer.AddStep("Hermite Reduction", "Decomposing rational function using HermiteReduce, quadratic version (Bronstein §2.2, pp.39-41; box p.41).", "")
	gNum, gDen, hNum, hDen, err := HermiteReduce(fNum, fDen, field.DerivOp, tracer)
	if err != nil {
		return nil, fmt.Errorf("integrateBaseCase: Hermite reduction failed: %w", err)
	}

	tracer.AddStep("Hermite Result", "Rational part g and remainder h",
		fmt.Sprintf("g = (%s)/(%s), h = (%s)/(%s)", gNum, gDen, hNum, hDen))

	// If h is zero, we're done with just g (plus any polynomial part)
	if hNum.IsZero() {
		result := &IntegrationResult{
			RationalPartNum: gNum,
			RationalPartDen: gDen,
			LogParts:        nil,
			IsElementary:    true,
		}
		// Combine with polynomial part if present
		if polyPartResult != nil {
			result = combineIntegrationResults(polyPartResult, result)
		}
		return result, nil
	}

	// Apply residue reduction to the remaining part h
	// Fast path: handle simple square-free quadratics directly (including arctan cases),
	// avoiding Rothstein–Trager when possible.
	if quadRes, ok := integrateSquareFreeQuadraticRemainder(hNum, hDen, baseVar); ok && quadRes != nil {
		result := &IntegrationResult{
			RationalPartNum: gNum,
			RationalPartDen: gDen,
			IsElementary:    true,
		}
		result = combineIntegrationResults(result, quadRes)
		if polyPartResult != nil {
			result = combineIntegrationResults(polyPartResult, result)
		}
		return result, nil
	}

	// Trager Ch.5 quick failure tests before expensive Rothstein–Trager resultant.
	if check := CheckResidueIntegrability(hNum, hDen, field.DerivOp); !check.Integrable {
		tracer.AddStep("Quick Failure", "Pre-ResidueReduce check failed: "+check.Reason, "")
	}

	tracer.AddStep("Residue Reduction", "Computing logarithmic part using the Lazard-Rioboo-Trager subresultant method (Bronstein Thm 2.5.1, p.49; box p.51), run as ResidueReduce with D = d/dx (Thm 5.6.1, p.149; box p.153).", "")
	logParts, isElementary, err := ResidueReduceWithField(hNum, hDen, field.DerivOp, field, tracer)
	if err != nil {
		if errors.Is(err, errPolynomialCoefficientWorkBudget) {
			if splitParts, splitErr := logPartByParameterContentSplit(hNum, hDen, field, tracer); splitErr == nil {
				tracer.AddStep("Partial Fractions by Parameters", "Coefficient-work budget exceeded in residue elimination; ResidueReduce for each summand of the partial fraction over the coprime factors that contain different parameters (Bronstein Sec 1.3, pp.14-15).", "")
				logParts, isElementary, err = splitParts, true, nil
			} else if poleParts, poleErr := rationalLogPartByPoleRoots(hNum, hDen, field); poleErr == nil {
				tracer.AddStep("Pole-root Logarithms", "Coefficient-work budget exceeded in residue elimination; using the exact squarefree pole-root sum (Bronstein Theorem 2.7.1, pp.54-55).", "Certified H*D' = A modulo D.")
				logParts, isElementary, err = poleParts, true, nil
			} else {
				tracer.AddStep("Pole-root Logarithms Declined", "Could not certify the alternative logarithmic representation.", poleErr.Error())
				// Last resort: ResidueReduce once more on the content-normalized pair with the
				// escalated work budget (Ferratica-1e4im).
				logParts, isElementary, err = residueReduceEscalated(hNum, hDen, field.DerivOp, field, err, tracer)
			}
		}
		if err != nil {
			return nil, fmt.Errorf("integrateBaseCase: ResidueReduce failed: %w", err)
		}
	}

	result := &IntegrationResult{
		RationalPartNum: gNum,
		RationalPartDen: gDen,
		LogParts:        logParts,
		IsElementary:    isElementary,
	}

	// Combine with polynomial part if present
	if polyPartResult != nil {
		result = combineIntegrationResults(polyPartResult, result)
	}

	// Apply Rioboo simplification to convert complex logs to real form
	if result.IsElementary && len(result.LogParts) > 0 {
		if err := applyRiobooSimplificationFn(result, baseVar); err != nil {
			return nil, fmt.Errorf("integrateBaseCase: Rioboo simplification failed: %w", err)
		}
	}

	return result, nil
}

func tryIntegrateBaseCaseViaCRTPartialFractions(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	tracer Tracer,
) (*IntegrationResult, bool, error) {
	// Limit to moderate denominator sizes to keep factoring overhead bounded.
	const maxCRTDenDegree = 16
	if fDen == nil || fDen.IsZero() || fDen.Degree() <= 1 || fDen.Degree() > maxCRTDenDegree {
		return nil, false, nil
	}

	mainVar := ""
	if field != nil && field.BaseVar != "" {
		mainVar = field.BaseVar
	} else if fDen != nil && fDen.Var != "" {
		mainVar = fDen.Var
	}
	if mainVar == "" {
		return nil, false, nil
	}

	rat, ok := polyOverFieldFractionToRationalFuncCleared(fNum, fDen)
	if !ok {
		return nil, false, nil
	}
	pf, err := FullPartialFraction(rat, mainVar)
	if err != nil {
		return nil, false, nil
	}
	if pf == nil || len(pf.Terms) <= 1 {
		return nil, false, nil
	}
	tracer.AddStep(
		"CRT Partial Fractions",
		"Decomposed proper fraction into coprime powered factors before Hermite reduction. This pre-split is not a step of IntegrateRationalFunction (Bronstein box p.52); each summand then runs that algorithm.",
		fmt.Sprintf("f = q + Σ aᵢⱼ / dᵢ^ⱼ, factors=%d", len(pf.Terms)),
	)

	var result *IntegrationResult

	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		polyRes, polyErr := integratePolynomial(pf.PolynomialPart, field.BaseVar, field.DerivOp)
		if polyErr != nil {
			return nil, false, polyErr
		}
		result = polyRes
	}

	for _, term := range pf.Terms {
		if term.Denominator == nil || term.Denominator.IsZero() {
			continue
		}
		denPow := NewPolyOverFieldConst(rationalOne)
		for j := 0; j < len(term.Numerators); j++ {
			denPow = denPow.Mul(term.Denominator)
			numPart := term.Numerators[j]
			if numPart == nil || numPart.IsZero() {
				continue
			}
			termRes, termErr := integrateBaseCase(numPart, denPow, field, tracer)
			if termErr != nil {
				return nil, false, termErr
			}
			if result == nil {
				result = termRes
			} else {
				result = combineIntegrationResults(result, termRes)
			}
		}
	}

	if result == nil {
		result = &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    true,
		}
	}
	return result, true, nil
}

func extractCRTPartialFractionFactors(fDen *PolyOverField) ([]*PolyOverField, []int, *RationalFunc, error) {
	sqFactors, err := Squarefree(fDen)
	if err != nil {
		return nil, nil, nil, err
	}
	var denominators []*PolyOverField
	var exponents []int
	for i := 1; i < len(sqFactors); i++ {
		f := sqFactors[i]
		if f == nil || f.Degree() <= 0 {
			continue
		}
		irr, ferr := FactorUnivariateQ(f)
		if ferr != nil {
			return nil, nil, nil, ferr
		}
		for _, g := range irr {
			if g == nil || g.Degree() <= 0 {
				continue
			}
			denominators = append(denominators, g)
			exponents = append(exponents, i)
		}
	}
	if len(denominators) == 0 {
		return nil, nil, rationalOne, nil
	}

	product := NewPolyOverFieldConst(rationalOne)
	for i, d := range denominators {
		pow, perr := polyPow(d, exponents[i])
		if perr != nil {
			return nil, nil, nil, perr
		}
		product = product.Mul(pow)
	}
	contentPoly, rem, derr := PolyDivide(fDen, product)
	if derr != nil || !rem.IsZero() || contentPoly == nil || contentPoly.Degree() > 0 {
		return nil, nil, nil, fmt.Errorf("failed to recover constant denominator content")
	}
	content := contentPoly.Const
	if content == nil || content.IsZero() {
		return nil, nil, nil, fmt.Errorf("invalid denominator content in CRT decomposition")
	}
	return denominators, exponents, content, nil
}

// integrateSquareFreeQuadraticRemainder integrates a proper fraction num/den where den is
// a square-free quadratic in baseVar with constant rational coefficients.
//
// It returns a result consisting of:
// - A·log(den) (from matching the derivative of den), and
// - B·arctan((2a·x + b)/sqrt(-disc)) when the discriminant is negative with rational sqrt.
func integrateSquareFreeQuadraticRemainder(num, den *PolyOverField, baseVar string) (*IntegrationResult, bool) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if num.IsZero() || den.IsZero() {
		return nil, false
	}
	if baseVar == "" {
		baseVar = den.Var
	}
	if den.Var != baseVar || den.Degree() != 2 {
		return nil, false
	}
	// Only support numerator degree <= 1.
	if num.Degree() > 1 {
		return nil, false
	}

	// Extract quadratic coefficients a*x^2 + b*x + c.
	aRF := coeffAtPolyOverField(den, 2)
	bRF := coeffAtPolyOverField(den, 1)
	cRF := coeffAtPolyOverField(den, 0)
	if aRF == nil || aRF.IsZero() || !aRF.IsConstant() || !bRF.IsConstant() || !cRF.IsConstant() {
		return nil, false
	}
	a, okA := constBigRat(aRF)
	b, okB := constBigRat(bRF)
	c, okC := constBigRat(cRF)
	if !okA || !okB || !okC {
		return nil, false
	}
	if a.Sign() == 0 {
		return nil, false
	}

	// Extract numerator coefficients p*x + q.
	pRF := coeffAtPolyOverField(num, 1)
	qRF := coeffAtPolyOverField(num, 0)
	if pRF == nil {
		pRF = rationalZero
	}
	if qRF == nil {
		qRF = rationalZero
	}
	if !pRF.IsConstant() || !qRF.IsConstant() {
		return nil, false
	}
	p, okP := constBigRat(pRF)
	q, okQ := constBigRat(qRF)
	if !okP || !okQ {
		return nil, false
	}

	// A = p/(2a), B = q - b*A.
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	A := new(big.Rat).Quo(p, twoA)
	B := new(big.Rat).Sub(q, new(big.Rat).Mul(b, A))

	var logParts []LogPart
	if A.Sign() != 0 {
		logParts = append(logParts, LogPart{
			CoeffPoly: NewPolyOverFieldConst(NewRationalConst(A)),
			ArgPoly:   den,
		})
	}

	// Discriminant Δ = b^2 - 4ac.
	disc := new(big.Rat).Mul(b, b)
	fourAC := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c))
	disc.Sub(disc, fourAC)
	if disc.Sign() >= 0 {
		// Real roots (log-only) path is handled elsewhere.
		return nil, false
	}

	// We can only emit a real arctan term if sqrt(-disc) is rational.
	minusDisc := new(big.Rat).Neg(disc)
	s, ok := sqrtRational(minusDisc)
	if !ok || s.Sign() == 0 {
		return nil, false
	}
	if B.Sign() == 0 {
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			LogParts:        logParts,
			IsElementary:    true,
		}, true
	}

	// coeff = 2B/s
	coeff := new(big.Rat).Quo(new(big.Rat).Mul(big.NewRat(2, 1), B), s)
	coeffRF := NewRationalConst(coeff)

	// arg = (2a*x + b)/s
	xRF := NewRationalFunc(NewPolyVar(baseVar), polyOne)
	numArg := NewRationalConst(new(big.Rat).Mul(big.NewRat(2, 1), a)).Mul(xRF).Add(NewRationalConst(b))
	arg := numArg.Div(NewRationalConst(s)).Simplify()

	return &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		LogParts:        logParts,
		ArctanParts: []*RealLogTerm{{
			Coeff:    coeffRF,
			Arg:      arg,
			IsArctan: true,
		}},
		IsElementary: true,
	}, true
}

func sqrtRational(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	if r.Sign() == 0 {
		return big.NewRat(0, 1), true
	}
	num := r.Num()
	den := r.Denom()
	if num.Sign() < 0 || den.Sign() <= 0 {
		return nil, false
	}
	sqrtNum := new(big.Int).Sqrt(new(big.Int).Abs(num))
	if new(big.Int).Mul(sqrtNum, sqrtNum).Cmp(new(big.Int).Abs(num)) != 0 {
		return nil, false
	}
	sqrtDen := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sqrtDen, sqrtDen).Cmp(den) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sqrtNum, sqrtDen), true
}

func constBigRat(r *RationalFunc) (*big.Rat, bool) {
	if r == nil {
		return big.NewRat(0, 1), true
	}
	if !r.IsConstant() {
		return nil, false
	}
	// Interpret missing Const as 0 for the canonical zero polynomial.
	num := big.NewRat(0, 1)
	if r.Num != nil && r.Num.Const != nil {
		num = new(big.Rat).Set(r.Num.Const)
	}
	den := big.NewRat(1, 1)
	if r.Den != nil && r.Den.Const != nil {
		den = new(big.Rat).Set(r.Den.Const)
	}
	if den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

// combineIntegrationResults combines two IntegrationResults by adding their rational parts
// and concatenating their log parts.
func combineIntegrationResults(a, b *IntegrationResult) *IntegrationResult {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}

	// Combine rational parts: a_num/a_den + b_num/b_den = (a_num*b_den + b_num*a_den) / (a_den*b_den)
	aNum := a.RationalPartNum
	aDen := a.RationalPartDen
	bNum := b.RationalPartNum
	bDen := b.RationalPartDen
	// The part slices are fresh (append(a.X, b.X...) can write into a's backing array). Real log,
	// arctan and arcsin terms with an identical argument are collected into one term, and plain
	// RootSum LogParts that are rational multiples of one another are collected by the exact
	// re-indexing identity of mergeLikeLogParts (Ferratica-aszb9). ExpLogParts are only
	// concatenated: their coefficient is the root of CoeffPoly, not a field element to be summed.
	mergedMeta := func(num, den *PolyOverField) *IntegrationResult {
		return &IntegrationResult{
			RationalPartNum:   num,
			RationalPartDen:   den,
			LogParts:          concatLogParts(a.LogParts, b.LogParts),
			RealLogParts:      concatRealLogTerms(a.RealLogParts, b.RealLogParts),
			ArctanParts:       concatRealLogTerms(a.ArctanParts, b.ArctanParts),
			ExpLogParts:       concatExpLogParts(a.ExpLogParts, b.ExpLogParts),
			IsElementary:      a.IsElementary && b.IsElementary,
			NonElementaryPart: combineNonElementaryParts(a.NonElementaryPart, b.NonElementaryPart),
			NonElementaryReason: func() string {
				if a.NonElementaryReason != "" {
					return a.NonElementaryReason
				}
				return b.NonElementaryReason
			}(),
			NonElementarySemantics: combineNonElementarySemantics(
				a.NonElementarySemantics,
				b.NonElementarySemantics,
			),
			TrigArg:          combineTrigArgMetadata(a.TrigArg, b.TrigArg),
			VarSubstitutions: combineVarSubstitutions(a.VarSubstitutions, b.VarSubstitutions),
		}
	}

	// Handle nil/zero cases
	if aNum == nil || aNum.IsZero() {
		return mergedMeta(bNum, bDen)
	}
	if bNum == nil || bNum.IsZero() {
		return mergedMeta(aNum, aDen)
	}

	// Default denominators to 1 if nil
	if aDen == nil || aDen.IsZero() {
		aDen = NewPolyOverFieldConst(rationalOne)
	}
	if bDen == nil || bDen.IsZero() {
		bDen = NewPolyOverFieldConst(rationalOne)
	}

	// Prefer a multivariate rational-function combine to avoid variable-carrier loss
	// when a and b are expressed over different main variables (e.g., x vs y1).
	aRF, errA := polyOverFieldFracToRationalFuncMultivariate(aNum, aDen)
	bRF, errB := polyOverFieldFracToRationalFuncMultivariate(bNum, bDen)
	if errA == nil && errB == nil && aRF != nil && bRF != nil {
		sumRF := aRF.Add(bRF).Simplify()
		carrier := chooseCombineCarrierVar(sumRF, aNum, aDen, bNum, bDen)
		if carrier == "" {
			return mergedMeta(NewPolyOverFieldConst(sumRF), NewPolyOverFieldConst(rationalOne))
		}
		sumNum, errNum := polyMVToPolyOverFieldInVar(sumRF.Num, carrier)
		sumDen, errDen := polyMVToPolyOverFieldInVar(sumRF.Den, carrier)
		if errNum == nil && errDen == nil {
			return mergedMeta(sumNum, sumDen)
		}
	}

	// Fallback to direct polynomial-over-field arithmetic when conversion fails.
	combinedNum := aNum.Mul(bDen).Add(bNum.Mul(aDen))
	combinedDen := aDen.Mul(bDen)

	return mergedMeta(combinedNum, combinedDen)
}

func combineNonElementarySemantics(a, b IntegrationSemanticStatus) IntegrationSemanticStatus {
	if a == "" {
		return b
	}
	if b == "" || a == b {
		return a
	}
	// Different non-elementary certificate classes do not jointly reconstruct
	// the whole sum as one certified Abelian decomposition. Keep the sound common
	// statement rather than promoting from only one summand's certificate.
	return IntegrationSemanticProvedNonElementary
}

func combineNonElementaryParts(a, b *RationalFunc) *RationalFunc {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	return a.Add(b).Simplify()
}

func combineTrigArgMetadata(a, b string) string {
	if a == "" {
		return b
	}
	if b == "" || a == b {
		return a
	}
	// Combined results are expected to come from a single trig rewrite context. If both
	// sides carry different non-empty annotations, preserve the first rather than dropping
	// metadata entirely.
	return a
}

func combineVarSubstitutions(a, b map[string]string) map[string]string {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	merged := make(map[string]string, len(a)+len(b))
	for k, v := range a {
		merged[k] = v
	}
	for k, v := range b {
		merged[k] = v
	}
	return merged
}

func chooseCombineCarrierVar(sumRF *RationalFunc, polys ...*PolyOverField) string {
	if sumRF == nil {
		return ""
	}
	vars := make(map[string]bool)
	for v := range collectAllVariablesPolyMV(sumRF.Num) {
		vars[v] = true
	}
	for v := range collectAllVariablesPolyMV(sumRF.Den) {
		vars[v] = true
	}
	if len(vars) == 0 {
		return ""
	}

	for _, p := range polys {
		if p == nil || p.Var == "" {
			continue
		}
		if vars[p.Var] {
			return p.Var
		}
	}

	choice := ""
	for v := range vars {
		if choice == "" || v < choice {
			choice = v
		}
	}
	return choice
}

// integratePolynomial integrates a polynomial in the base variable.
//
// For a primitive base variable x with D(x) = η ∈ k:
// - ∫ x^n dx = x^(n+1) / ((n+1) * η) when η is constant
// - When η = 1, this reduces to the standard power rule: ∫ x^n dx = x^(n+1)/(n+1)
//
// The derivation D is used to determine how to integrate.
func integratePolynomial(p *PolyOverField, baseVar string, D *DiffOperator) (*IntegrationResult, error) {
	p = normalizePolyOverFieldInput(p)

	// polyOne represents 1 as PolyOverField
	polyFieldOne := NewPolyOverFieldConst(rationalOne)

	if p.IsZero() {
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: polyFieldOne,
			IsElementary:    true,
		}, nil
	}

	// Get D(baseVar) - typically this is 1 for the standard case
	var Dx *RationalFunc
	if D != nil && D.VarDeriv != nil {
		if dx, ok := D.VarDeriv[baseVar]; ok {
			Dx = dx
		}
	}
	if Dx == nil {
		// Default to D(x) = 1 if not specified
		Dx = rationalOne
	}

	// Check that D(baseVar) is a constant (doesn't depend on baseVar)
	// This is required for the base case (x is primitive over Q)
	if rationalFuncDependsOnVar(Dx, baseVar) {
		return nil, fmt.Errorf("integratePolynomial: D(%s) = %v depends on %s, expected constant", baseVar, Dx, baseVar)
	}

	// If p is a constant (no variable), integral is c*x / Dx
	if p.Var == "" {
		// p = c (constant)
		// Since D(q) = Dq/Dx * Dx for q = q(x), we need ∫ c dx = c*x/Dx
		// Actually for primitive x: D(x) = η, so D(c*x) = c*D(x) = c*η
		// Thus ∫ c dx = c*x/η when η = D(x)
		cOverDx := p.Const
		if cOverDx == nil {
			cOverDx = rationalZero
		}
		cOverDx = cOverDx.Div(Dx)
		cTimesX := NewPolyOverFieldMonomial(baseVar, cOverDx, 1)
		return &IntegrationResult{
			RationalPartNum: cTimesX,
			RationalPartDen: polyFieldOne,
			IsElementary:    true,
		}, nil
	}

	// p is a polynomial in baseVar
	// For primitive x with D(x) = η:
	// D(x^(n+1)) = (n+1) * x^n * D(x) = (n+1) * η * x^n
	// So ∫ x^n dx = x^(n+1) / ((n+1) * η)
	result := NewPolyOverFieldZero()

	// Process each term: coefficient * x^exp
	for t := p.Head; t != nil; t = t.Next {
		// ∫ c*x^n dx = c / ((n+1) * η) * x^(n+1)
		newExp := t.Exp + 1
		nPlusOne := NewRationalConst(big.NewRat(int64(newExp), 1))
		divisor := nPlusOne.Mul(Dx) // (n+1) * η
		newCoeff := t.Coeff.Div(divisor)
		term := NewPolyOverFieldMonomial(baseVar, newCoeff, newExp)
		result = result.Add(term)
	}

	// Process constant term: ∫ c dx = c*x/η
	if p.Const != nil && !p.Const.IsZero() {
		constCoeff := p.Const.Div(Dx)
		constTerm := NewPolyOverFieldMonomial(baseVar, constCoeff, 1)
		result = result.Add(constTerm)
	}

	return &IntegrationResult{
		RationalPartNum: result,
		RationalPartDen: polyFieldOne,
		IsElementary:    true,
	}, nil
}

// ================================================================================
// Type Conversion and Reinterpretation
// ================================================================================

// RationalFuncToPolyOverField converts a RationalFunc to a PolyOverField
// with the given main variable.
//
// If the RationalFunc involves the given variable, it becomes the main variable
// of the resulting PolyOverField. Otherwise, it becomes a constant coefficient.
func RationalFuncToPolyOverField(r *RationalFunc, mainVar string) *PolyOverField {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero()
	}

	// Check if the RationalFunc involves mainVar
	numHasVar := polyMVDependsOnVar(r.Num, mainVar)
	denHasVar := polyMVDependsOnVar(r.Den, mainVar)

	if !numHasVar && !denHasVar {
		// r is constant w.r.t. mainVar - return as constant PolyOverField
		return NewPolyOverFieldConst(r)
	}

	// r involves mainVar - we need to express it as a polynomial in mainVar
	// This is more complex: we need to view r.Num and r.Den as polynomials in mainVar
	// with RationalFunc coefficients
	return rationalFuncToPolyOverFieldWithVar(r, mainVar)
}

// rationalFuncToPolyOverFieldWithVar converts a RationalFunc to PolyOverField
// when the RationalFunc contains the given variable.
func rationalFuncToPolyOverFieldWithVar(r *RationalFunc, mainVar string) *PolyOverField {
	// Convert numerator PolyMV to PolyOverField in mainVar
	numPoly := convertPolyMVToPolyOverField(r.Num, mainVar)

	// Convert denominator PolyMV to PolyOverField in mainVar
	denPoly := convertPolyMVToPolyOverField(r.Den, mainVar)

	// If denominator is 1, just return numerator
	if denPoly.IsOne() {
		return numPoly
	}

	// General case: return num/den as a constant if both are constants in mainVar
	if numPoly.Var == "" && denPoly.Var == "" {
		// Both are constants - compute the ratio
		if numPoly.Const != nil && denPoly.Const != nil {
			ratio := numPoly.Const.Div(denPoly.Const)
			return NewPolyOverFieldConst(ratio)
		}
	}

	// If denominator has degree 0 (is constant in mainVar), we can divide
	if denPoly.Head == nil && denPoly.Const != nil && !denPoly.Const.IsZero() {
		// numPoly / constant = scale each coefficient of numPoly by 1/constant
		return scalePolyOverField(numPoly, denPoly.Const.Inv())
	}

	// If den has positive degree in mainVar, we have a rational function that
	// cannot be represented as a polynomial. Try polynomial division.
	if numPoly.Head != nil && denPoly.Head != nil {
		// Attempt polynomial division
		quot, rem, err := PolyDivide(numPoly, denPoly)
		if err == nil && rem.IsZero() {
			// Exact division succeeded
			return quot
		}
	}

	// Cannot convert rational function to polynomial - return the original as constant
	// This preserves the RationalFunc structure in the coefficient
	return NewPolyOverFieldConst(r)
}

// scalePolyOverField multiplies all coefficients of p by the RationalFunc scalar.
func scalePolyOverField(p *PolyOverField, scalar *RationalFunc) *PolyOverField {
	if p.IsZero() || scalar.IsZero() {
		return NewPolyOverFieldZero()
	}
	if scalar.IsOne() {
		return p
	}

	// Scale each term
	var newHead *TermOverField
	var tail *TermOverField
	for t := p.Head; t != nil; t = t.Next {
		newCoeff := t.Coeff.Mul(scalar)
		newTerm := &TermOverField{Coeff: newCoeff, Exp: t.Exp}
		if newHead == nil {
			newHead = newTerm
			tail = newTerm
		} else {
			tail.Next = newTerm
			tail = newTerm
		}
	}

	// Scale constant
	var newConst *RationalFunc
	if p.Const != nil {
		newConst = p.Const.Mul(scalar)
	}

	if newHead == nil && (newConst == nil || newConst.IsZero()) {
		return NewPolyOverFieldZero()
	}

	return &PolyOverField{
		Var:   p.Var,
		Head:  newHead,
		Const: newConst,
	}
}

// PolyMVToPolyOverField converts a PolyMV to a PolyOverField with the given main variable.
// This is an exported wrapper for the internal conversion function.
func PolyMVToPolyOverField(p *PolyMV, mainVar string) *PolyOverField {
	return convertPolyMVToPolyOverField(p, mainVar)
}

// PolyMVToPolyOverFieldSafe converts a PolyMV to a PolyOverField with the given
// main variable and returns an error instead of panicking on conversion failure.
func PolyMVToPolyOverFieldSafe(p *PolyMV, mainVar string) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	return polyMVToPolyOverFieldByVar(p, mainVar)
}

// convertPolyMVToPolyOverField converts a PolyMV to a PolyOverField with the given main variable.
// This differs from polyMVToPolyOverField in residue_reduce.go as it handles nested variables.
func convertPolyMVToPolyOverField(p *PolyMV, mainVar string) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	// Use the safe conversion to avoid panicking on malformed internal PolyMV
	// structures. If conversion fails, preserve the value as a constant
	// coefficient RationalFunc and let higher-level algorithms decide.
	res, err := PolyMVToPolyOverFieldSafe(p, mainVar)
	if err != nil {
		return NewPolyOverFieldConst(NewRationalFunc(p, polyOne))
	}
	return res
}

// convertPolyMVToPolyOverFieldDirect converts a PolyMV directly when its variable matches.
func convertPolyMVToPolyOverFieldDirect(p *PolyMV) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	// Build result by accumulating terms (don't modify the zero singleton!)
	var result *PolyOverField = nil

	for t := p.Head; t != nil; t = t.Next {
		// Convert coefficient PolyMV to RationalFunc
		coeff := NewRationalFunc(t.Coeff, polyOne)
		term := NewPolyOverFieldMonomial(p.Var, coeff, t.Exp)
		if result == nil {
			result = term
		} else {
			result = result.Add(term)
		}
	}

	// Handle constant term
	if p.Const != nil && p.Const.Sign() != 0 {
		constTerm := NewPolyOverFieldConst(NewRationalConst(p.Const))
		if result == nil {
			result = constTerm
		} else {
			result = result.Add(constTerm)
		}
	}

	if result == nil {
		return NewPolyOverFieldZero()
	}
	return result
}

// ================================================================================
// Dependency Checking
// ================================================================================

// polyOverFieldDependsOnVar checks if a PolyOverField depends on a given variable.
func polyOverFieldDependsOnVar(p *PolyOverField, varName string) bool {
	if p == nil {
		return false
	}

	// Check if this polynomial's variable matches
	if p.Var == varName {
		// Dependence comes from positive-degree terms.
		// A constant polynomial may still carry a stale Var label from intermediate
		// operations; in that case only the constant coefficient can introduce dependence.
		if p.Head != nil {
			return true
		}
	}

	// Check coefficients (which are RationalFuncs)
	for t := p.Head; t != nil; t = t.Next {
		if rationalFuncDependsOnVar(t.Coeff, varName) {
			return true
		}
	}

	// Check constant term
	if p.Const != nil && rationalFuncDependsOnVar(p.Const, varName) {
		return true
	}

	return false
}

// ================================================================================
// Wrapper Functions for Sub-algorithms
// ================================================================================

func (r *IntegrationResult) hasPrimitiveLimitedIntegrationObstruction() bool {
	return r != nil && !r.IsElementary && r.NonElementaryCertificate != nil && r.NonElementaryCertificate.Step == primitiveLimitedIntegrationStep
}

// hasProvedHyperexponentialObstruction reports a Theorem 5.9.1 obstruction (Bronstein pp.160-161,
// IntegrateHyperexponentialPolynomial p.162) whose coefficient Risch DE carries its OWN recorded
// proof: "if (5.16) has no solution for some i, then (5.15) has no solution so p has no elementary
// integral over k(t)" (p.161), for any differential field k. The Inner certificate is required
// because RischDEGeneral's algebraic branch also reports a failed search as "no solution" without
// one (rde_quadratic_split_certificate.go, Ferratica-resle); Chapter 6 negatives and
// certified algebraic negatives carry one. Like the primitive obstruction it proves that no
// elementary antiderivative exists, so the parallel-Risch searches may be skipped; unlike it, it
// does not select the polylogarithm fallback, which is for logarithmic towers.
//
// field is the core's field, and it must have NO algebraic constants. The theorem also needs t to
// be a monomial (Dt/t not a logarithmic derivative of a k-radical, p.160), which the builder's
// structure check decides, and over Q(i) it misses arctan(u) = (1/(2i))*log((1+i*u)/(1-i*u)): it
// accepts exp(i*arctan(a*x)) = (1+i*a*x)/sqrt(1+a^2*x^2) as a monomial, and the certificate then
// "proves" 165 elementary RUBI 5.3.6 rows non-elementary (Ferratica-j41ys).
func (r *IntegrationResult) hasProvedHyperexponentialObstruction(field *DifferentialField) bool {
	if r == nil || r.IsElementary || r.NonElementaryCertificate == nil {
		return false
	}
	if field == nil || field.HasAlgebraicConstants() {
		return false
	}
	c := r.NonElementaryCertificate
	return c.Step == hyperexpPolynomialStep && c.Inner != nil
}

// integratePrimitiveWrapper wraps IntegratePrimitive to return unified IntegrationResult
func integratePrimitiveWrapper(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField, topVar string) (*IntegrationResult, error) {
	_ = topVar // Reserved for future use when IntegratePrimitive needs the variable name
	result, err := IntegratePrimitiveWithField(fNum, fDen, D, field)
	if err != nil {
		if errors.Is(err, ErrRischDEUndecided) && errors.Is(err, errPolynomialCoefficientWorkBudget) {
			// The full residue box ran out of work, but one pole free of the builder's constants
			// may still prove the verdict by a much smaller computation
			// (residue_criterion_pole_witness.go, Ferratica-91xpl). Nothing was integrated.
			if proof := residueCriterionProofAtConstantFreePole(fNum, fDen, D, field); proof != "" {
				return &IntegrationResult{
					RationalPartNum:       NewPolyOverFieldZero(),
					RationalPartDen:       NewPolyOverFieldConst(rationalOne),
					IsElementary:          false,
					residueCriterionProof: proof,
				}, nil
			}
		}
		return nil, err
	}

	mainRes := &IntegrationResult{
		RationalPartNum: result.GNum,
		RationalPartDen: result.GDen,
		LogParts:        result.LogParts,
		IsElementary:    result.Elementary,
		// A DECIDED negative of the leading coefficient's limited integration (the residue
		// obstruction over an algebraic coefficient field, Ferratica-3x01z) is a proof;
		// classifyIntegrationOutcome reads the reason as the certified verdict.
		NonElementaryReason: result.NonElementaryReason,
	}
	if !result.Elementary {
		// Preserve the step which proved the obstruction across the primitive wrapper.
		mainRes.NonElementaryCertificate = result.Certificate
		if result.residueCriterionFailed {
			mainRes.residueCriterionProof = residueCriterionProofFor(fNum, fDen, D, field, result.Certificate)
		} else {
			mainRes.residueCriterionProof = liftedCoefficientFieldProof(result.coefficientFieldProof, fNum, fDen, field)
		}
	}

	if result.BaseResult != nil {
		lifted := liftIntegrationResultAsConstant(result.BaseResult)
		mainRes = combineIntegrationResults(mainRes, lifted)
	}

	return mainRes, nil
}

// integrateHyperexpWrapper wraps IntegrateHyperexponential to return unified IntegrationResult
func integrateHyperexpWrapper(fNum, fDen *PolyOverField, field *DifferentialField, topVar string) (*IntegrationResult, error) {
	result, err := IntegrateHyperexponential(fNum, fDen, field, topVar)
	if err != nil {
		return nil, err
	}

	// Combine polynomial part with rational part
	// Total rational part = polyPart + gNum/gDen
	// = (polyPart * gDen + gNum) / gDen
	combinedNum := result.PolyPart.Mul(result.GDen).Add(result.GNum)
	combinedDen := result.GDen

	mainRes := &IntegrationResult{
		RationalPartNum: combinedNum,
		RationalPartDen: combinedDen,
		LogParts:        result.LogParts,
		ExpLogParts:     result.ExpLogParts,
		IsElementary:    result.IsElementary,
	}
	if !result.IsElementary {
		mainRes.NonElementaryCertificate = result.Certificate
		if result.residueCriterionCert != nil {
			mainRes.residueCriterionProof = hyperexpResidueCriterionProofFor(fNum, fDen, field, result.residueCriterionCert)
		} else if mainRes.hasProvedHyperexponentialObstruction(field) {
			mainRes.residueCriterionProof = hyperexpPolynomialProofFor(fNum, fDen, field, result.Certificate)
		} else if result.Certificate != nil {
			mainRes.residueCriterionProof = liftedCoefficientFieldProof(result.Certificate.coefficientFieldProof, fNum, fDen, field)
		}
	}
	return mainRes, nil
}

// integratePrimitiveGeneratorByParts handles ∫t dx where t is the primitive generator
// and Dt ∈ K. Using integration by parts:
//
//	∫ t dx = x·t - ∫ x·Dt dx
func integratePrimitiveGeneratorByParts(fNum, fDen *PolyOverField, field *DifferentialField, topExt *Extension, tracer Tracer) (*IntegrationResult, bool, error) {
	if topExt == nil || topExt.Deriv == nil {
		return nil, false, nil
	}

	// Closed forms for inverse trig primitives with base variable argument.
	if knownResult, ok := tryKnownInverseTrigIntegral(fNum, fDen, field, topExt); ok {
		return knownResult, true, nil
	}

	if specialResult, ok, err := tryIntegrateSpecialPrimitiveByArgument(fNum, fDen, field, topExt, tracer); ok || err != nil {
		return specialResult, ok, err
	}

	topVar := topExt.Var
	if rationalFuncDependsOnVar(topExt.Deriv, topVar) {
		return nil, false, nil
	}
	if !isPureTopVariable(fNum, topVar) || !fDen.IsOne() {
		return nil, false, nil
	}
	baseDeriv := field.DerivOp.VarDeriv[field.BaseVar]
	if baseDeriv == nil || !baseDeriv.Sub(rationalOne).IsZero() {
		// Require D(x) = 1 for integration variable x
		return nil, false, nil
	}

	tracer.AddStep("Method Selection",
		fmt.Sprintf("Primitive generator integral: ∫%s dx = %s·%s - ∫%s·D(%s) dx (integration by parts)",
			topVar, field.BaseVar, topVar, field.BaseVar, topVar), "")

	restRF := topExt.Deriv.Mul(NewRationalFunc(NewPolyVar(field.BaseVar), polyOne))
	restNum := RationalFuncToPolyOverField(restRF, field.GetTopVariable())
	restDen := NewPolyOverFieldConst(rationalOne)
	restResult, err := integrateInSubfield(restNum, restDen, field, tracer)
	if err != nil {
		return nil, false, err
	}
	if restResult == nil || !restResult.IsElementary {
		return nil, false, nil
	}

	baseCoeff := NewRationalFunc(NewPolyVar(field.BaseVar), polyOne)
	baseTerm := NewPolyOverFieldMonomial(topVar, baseCoeff, 1)

	negateLogParts := func(parts []LogPart) []LogPart {
		if len(parts) == 0 {
			return nil
		}
		out := make([]LogPart, len(parts))
		for i, lp := range parts {
			out[i] = negateIntegrationLogPart(lp)
		}
		return out
	}

	negateExpLogParts := func(parts []ExpLogPart) []ExpLogPart {
		if len(parts) == 0 {
			return nil
		}
		out := make([]ExpLogPart, len(parts))
		for i, ep := range parts {
			out[i] = ep
			out[i].LogPart = negateIntegrationLogPart(ep.LogPart)
		}
		return out
	}

	negateRealLogTerms := func(terms []*RealLogTerm) []*RealLogTerm {
		if len(terms) == 0 {
			return nil
		}
		out := make([]*RealLogTerm, len(terms))
		for i, term := range terms {
			if term == nil {
				continue
			}
			var negCoeff *RationalFunc
			if term.Coeff != nil {
				negCoeff = term.Coeff.Neg()
			}
			out[i] = &RealLogTerm{
				Coeff:    negCoeff,
				Arg:      term.Arg,
				IsArctan: term.IsArctan,
				IsArcsin: term.IsArcsin,
			}
		}
		return out
	}

	rNum := normalizePolyOverFieldInput(restResult.RationalPartNum)
	if rNum == nil {
		rNum = NewPolyOverFieldZero()
	}
	rDen := normalizePolyOverFieldInput(restResult.RationalPartDen)
	if rDen == nil || rDen.IsZero() {
		rDen = NewPolyOverFieldConst(rationalOne)
	}
	rNumRF, err := PolyOverFieldToRationalFuncMultivariate(rNum)
	if err != nil {
		return nil, false, fmt.Errorf("primitive generator by-parts: exact rational embedding of remainder numerator failed: %w", err)
	}
	rDenRF, err := PolyOverFieldToRationalFuncMultivariate(rDen)
	if err != nil {
		return nil, false, fmt.Errorf("primitive generator by-parts: exact rational embedding of remainder denominator failed: %w", err)
	}
	restRat := rNumRF.Div(rDenRF).Simplify()
	combinedNum := baseTerm.Sub(NewPolyOverFieldConst(restRat))

	return &IntegrationResult{
		RationalPartNum: combinedNum,
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		LogParts:        negateLogParts(restResult.LogParts),
		ExpLogParts:     negateExpLogParts(restResult.ExpLogParts),
		RealLogParts:    negateRealLogTerms(restResult.RealLogParts),
		ArctanParts:     negateRealLogTerms(restResult.ArctanParts),
		IsElementary:    true,
	}, true, nil
}

// tryIntegrateSpecialPrimitiveByArgument handles primitive-generator integrals
// whose natural integration-by-parts coefficient is the stored argument a of the
// special function, rather than the base variable x. For Si(a) and Ci(a) with
// constant D(a)=alpha, using
//
//	∫ t dx = (a/alpha)t - ∫ (a/alpha)D(t) dx
//
// normalizes the remainder to sin(a) or cos(a), which stays in the same
// subfield and integrates exactly for affine arguments.
func tryIntegrateSpecialPrimitiveByArgument(fNum, fDen *PolyOverField, field *DifferentialField, topExt *Extension, tracer Tracer) (*IntegrationResult, bool, error) {
	if topExt == nil || field == nil || topExt.Operand == nil || topExt.Deriv == nil {
		return nil, false, nil
	}
	switch topExt.Type {
	case ExtensionSi, ExtensionCi:
	default:
		return nil, false, nil
	}

	topVar := topExt.Var
	if rationalFuncDependsOnVar(topExt.Deriv, topVar) {
		return nil, false, nil
	}
	if !isPureTopVariable(fNum, topVar) || !fDen.IsOne() {
		return nil, false, nil
	}

	argDeriv := field.DerivOp.DerivRationalFunc(topExt.Operand).Simplify()
	if argDeriv == nil || argDeriv.IsZero() || !IsConstantInField(argDeriv, field) {
		return nil, false, nil
	}

	tracer.AddStep("Method Selection",
		fmt.Sprintf("Primitive generator integral with stored argument: ∫%s dx = (%s/D(%s))·%s - ∫(%s/D(%s))·D(%s) dx",
			topVar, topExt.Operand, topExt.Operand, topVar, topExt.Operand, topExt.Operand, topVar), "")

	restRF := topExt.Deriv.Mul(topExt.Operand).Div(argDeriv).Simplify()
	restNum := RationalFuncToPolyOverField(restRF, field.GetTopVariable())
	restDen := NewPolyOverFieldConst(rationalOne)
	restResult, err := integrateInSubfield(restNum, restDen, field, tracer)
	if err != nil {
		return nil, false, err
	}
	if restResult == nil || !restResult.IsElementary {
		return nil, false, nil
	}

	coeff := topExt.Operand.Div(argDeriv).Simplify()
	baseTerm := NewPolyOverFieldMonomial(topVar, coeff, 1)

	negateLogParts := func(parts []LogPart) []LogPart {
		if len(parts) == 0 {
			return nil
		}
		out := make([]LogPart, len(parts))
		for i, lp := range parts {
			out[i] = negateIntegrationLogPart(lp)
		}
		return out
	}

	negateExpLogParts := func(parts []ExpLogPart) []ExpLogPart {
		if len(parts) == 0 {
			return nil
		}
		out := make([]ExpLogPart, len(parts))
		for i, ep := range parts {
			out[i] = ep
			out[i].LogPart = negateIntegrationLogPart(ep.LogPart)
		}
		return out
	}

	negateRealLogTerms := func(terms []*RealLogTerm) []*RealLogTerm {
		if len(terms) == 0 {
			return nil
		}
		out := make([]*RealLogTerm, len(terms))
		for i, term := range terms {
			if term == nil {
				continue
			}
			var negCoeff *RationalFunc
			if term.Coeff != nil {
				negCoeff = term.Coeff.Neg()
			}
			out[i] = &RealLogTerm{
				Coeff:    negCoeff,
				Arg:      term.Arg,
				IsArctan: term.IsArctan,
				IsArcsin: term.IsArcsin,
			}
		}
		return out
	}

	rNum := normalizePolyOverFieldInput(restResult.RationalPartNum)
	if rNum == nil {
		rNum = NewPolyOverFieldZero()
	}
	rDen := normalizePolyOverFieldInput(restResult.RationalPartDen)
	if rDen == nil || rDen.IsZero() {
		rDen = NewPolyOverFieldConst(rationalOne)
	}
	rNumRF, err := PolyOverFieldToRationalFuncMultivariate(rNum)
	if err != nil {
		return nil, false, fmt.Errorf("special primitive by-argument: exact rational embedding of remainder numerator failed: %w", err)
	}
	rDenRF, err := PolyOverFieldToRationalFuncMultivariate(rDen)
	if err != nil {
		return nil, false, fmt.Errorf("special primitive by-argument: exact rational embedding of remainder denominator failed: %w", err)
	}
	restRat := rNumRF.Div(rDenRF).Simplify()
	combinedNum := baseTerm.Sub(NewPolyOverFieldConst(restRat))

	return &IntegrationResult{
		RationalPartNum: combinedNum,
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		LogParts:        negateLogParts(restResult.LogParts),
		ExpLogParts:     negateExpLogParts(restResult.ExpLogParts),
		RealLogParts:    negateRealLogTerms(restResult.RealLogParts),
		ArctanParts:     negateRealLogTerms(restResult.ArctanParts),
		IsElementary:    true,
	}, true, nil
}

// negateResiduePoly returns a polynomial whose roots are the negations of the roots of p.
// For p(z) with roots α, this returns p(-z), which has roots -α.
//
// This is needed because Rothstein–Trager LogParts encode residues as roots of CoeffPoly.
func negateResiduePoly(p *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	// Constant "CoeffPoly" encodes a literal coefficient c, not a root set. Negation is ordinary.
	if p.Degree() <= 0 {
		return p.Neg()
	}

	// Substitute z -> -z: flip sign of coefficients on odd powers.
	return substituteNegVarInPolyOverField(p, p.Var)
}

func substituteNegVarInPolyOverField(p *PolyOverField, varName string) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() || varName == "" {
		return p
	}

	// Rebuild in the same main variable.
	out := &PolyOverField{
		Var:   p.Var,
		Head:  nil,
		Const: NewRationalZero(),
	}

	// Constant term.
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(NewPolyOverFieldConst(substituteNegVarInRationalFunc(p.Const, varName)))
	}

	// Non-constant terms.
	for t := p.Head; t != nil; t = t.Next {
		coeff := substituteNegVarInRationalFunc(t.Coeff, varName)
		// If this polynomial is actually in varName, apply (-1)^exp to match p(-varName).
		if p.Var == varName && t.Exp%2 != 0 {
			coeff = coeff.Neg()
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, coeff, t.Exp))
	}

	return out
}

func substituteNegVarInRationalFunc(r *RationalFunc, varName string) *RationalFunc {
	if r == nil || r.IsZero() || varName == "" {
		return r
	}
	num := substituteNegVarInPolyMV(r.Num, varName)
	den := substituteNegVarInPolyMV(r.Den, varName)
	return NewRationalFunc(num, den)
}

func substituteNegVarInPolyMV(p *PolyMV, varName string) *PolyMV {
	if p == nil || p.IsZero() || varName == "" {
		return p
	}
	dp := polyMVToDense(p)
	if len(dp) == 0 {
		return polyZero
	}
	out := make(densePoly, len(dp))
	for key, coeff := range dp {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		c := new(big.Rat).Set(coeff)
		if key != "" {
			exps := decodeMonomial(key)
			if exps[varName]%2 != 0 {
				c.Neg(c)
			}
		}
		out[key] = c
	}
	return densePolyToPolyMV(out)
}

// isPureTopVariable checks if p is exactly the monomial 1*varName with no constant term.
func isPureTopVariable(p *PolyOverField, varName string) bool {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return false
	}
	if p.Var != varName || p.Head == nil || p.Head.Next != nil {
		return false
	}
	if p.Head.Exp != 1 || !p.Head.Coeff.Sub(rationalOne).IsZero() {
		return false
	}
	if p.Const != nil && !p.Const.IsZero() {
		return false
	}
	return true
}

// tryKnownInverseTrigIntegral returns closed-form integrals for inverse trig generators
// when the argument is exactly the base variable x.
func tryKnownInverseTrigIntegral(fNum, fDen *PolyOverField, field *DifferentialField, topExt *Extension) (*IntegrationResult, bool) {
	if topExt == nil || topExt.Operand == nil || !isPureTopVariable(fNum, topExt.Var) || !fDen.IsOne() {
		return nil, false
	}

	baseCoeff := NewRationalFunc(NewPolyVar(field.BaseVar), polyOne)
	baseTerm := NewPolyOverFieldMonomial(topExt.Var, baseCoeff, 1)
	onePoly := NewPolyOverFieldConst(rationalOne)

	xRat := NewRationalFunc(NewPolyVar(field.BaseVar), polyOne)
	// Support inverse trig primitives with affine scaling in the base variable:
	// operand = c*x where c ∈ ℚ\{0}. (Translation terms aren't handled here.)
	scale, ok := operandIsConstantMultipleOfBaseVar(topExt.Operand, field.BaseVar)
	if !ok {
		return nil, false
	}
	if scale.Sign() == 0 {
		return nil, false
	}
	scaleConst := NewRationalConst(scale)
	scaledX := xRat.Mul(scaleConst)
	xSquared := scaledX.Mul(scaledX)

	switch topExt.Type {
	case ExtensionArctan:
		logArg := RationalFuncToPolyOverField(xSquared.Add(rationalOne), field.GetTopVariable())
		// ∫ arctan(c*x) dx = x*arctan(c*x) - (1/(2c))*log(1+c^2*x^2)
		coeffRat := new(big.Rat).Quo(big.NewRat(-1, 2), scale)
		logCoeff := NewPolyOverFieldConst(NewRationalConst(coeffRat))
		return &IntegrationResult{
			RationalPartNum: baseTerm,
			RationalPartDen: onePoly,
			LogParts: []LogPart{{
				CoeffPoly: logCoeff,
				ArgPoly:   logArg,
			}},
			IsElementary: true,
		}, true
	case ExtensionArccot:
		logArg := RationalFuncToPolyOverField(xSquared.Add(rationalOne), field.GetTopVariable())
		// ∫ arccot(c*x) dx = x*arccot(c*x) + (1/(2c))*log(1+c^2*x^2)
		coeffRat := new(big.Rat).Quo(big.NewRat(1, 2), scale)
		logCoeff := NewPolyOverFieldConst(NewRationalConst(coeffRat))
		return &IntegrationResult{
			RationalPartNum: baseTerm,
			RationalPartDen: onePoly,
			LogParts: []LogPart{{
				CoeffPoly: logCoeff,
				ArgPoly:   logArg,
			}},
			IsElementary: true,
		}, true
	case ExtensionArcsin, ExtensionArccos:
		sqrtRat := topExt.Deriv.Inv()
		if sqrtRat == nil {
			return nil, false
		}
		sqrtPoly := NewPolyOverFieldConst(sqrtRat)
		return &IntegrationResult{
			RationalPartNum: baseTerm.Add(sqrtPoly),
			RationalPartDen: onePoly,
			IsElementary:    true,
		}, true
	case ExtensionArcsec, ExtensionArccsc:
		sqrtRat := topExt.Deriv.Inv()
		if sqrtRat == nil {
			return nil, false
		}
		// sqrtRat currently represents x*sqrt(x^2-1) (possibly negated).
		if xRat.IsZero() || sqrtRat.IsZero() {
			return nil, false
		}
		sqrtOnly := sqrtRat.Div(xRat)
		if topExt.Type == ExtensionArccsc {
			sqrtOnly = sqrtOnly.Neg()
		}
		// review 2026-10-29: with s = sqrt(c^2 x^2 - 1) (= sqrtOnly),
		// ∫ arcsec(c*x) dx = x*arcsec(c*x) - (1/c)*log(c*x + s) and
		// ∫ arccsc(c*x) dx = x*arccsc(c*x) + (1/c)*log(c*x + s); the old code
		// used log(x + s) with coefficient ±1, which is right only for c = ±1.
		logArg := RationalFuncToPolyOverField(scaledX.Add(sqrtOnly), field.GetTopVariable())
		logCoeffSign := -1
		if topExt.Type == ExtensionArccsc {
			logCoeffSign = 1
		}
		logCoeffRat := new(big.Rat).Quo(big.NewRat(int64(logCoeffSign), 1), scale)
		return &IntegrationResult{
			RationalPartNum: baseTerm,
			RationalPartDen: onePoly,
			LogParts: []LogPart{{
				CoeffPoly: NewPolyOverFieldConst(NewRationalConst(logCoeffRat)),
				ArgPoly:   logArg,
			}},
			IsElementary: true,
		}, true
	default:
		return nil, false
	}
}

// operandIsBaseVar reports whether op is exactly the variable `baseVar`.
//
// IMPORTANT: PolyMV represents multivariate polynomials recursively. If op.Num.Var == baseVar
// but op.Num has additional terms (e.g., an Exp=0 term whose coefficient depends on lower
// variables), then op is NOT exactly the variable baseVar.
func operandIsBaseVar(op *RationalFunc, baseVar string) bool {
	if op == nil || op.Den == nil || op.Num == nil {
		return false
	}
	if !op.Den.IsOne() {
		return false
	}
	if op.Num.Var != baseVar || op.Num.Head == nil {
		return false
	}
	// Must be a single monomial: 1*baseVar^1 (no additional terms like Exp=0).
	if op.Num.Head.Next != nil {
		return false
	}
	if op.Num.Head.Exp != 1 {
		return false
	}
	if op.Num.Head.Coeff == nil || !op.Num.Head.Coeff.IsOne() {
		return false
	}
	return true
}

// operandIsConstantMultipleOfBaseVar reports whether op is exactly c*x with c ∈ ℚ
// (no constant offset), returning c.
func operandIsConstantMultipleOfBaseVar(op *RationalFunc, baseVar string) (*big.Rat, bool) {
	if op == nil || op.Num == nil || op.Den == nil {
		return nil, false
	}
	// Require a constant denominator.
	if op.Den.Var != "" || op.Den.Head != nil || op.Den.Const == nil || op.Den.Const.Sign() == 0 {
		return nil, false
	}
	denConst := op.Den.Const

	// Numerator must be linear in baseVar with no constant term: k*x.
	if op.Num.Var != baseVar || op.Num.Head == nil || op.Num.Head.Next != nil || op.Num.Head.Exp != 1 {
		return nil, false
	}
	if op.Num.Const != nil && op.Num.Const.Sign() != 0 {
		return nil, false
	}
	if op.Num.Head.Coeff == nil || !op.Num.Head.Coeff.IsConstant() || op.Num.Head.Coeff.Const == nil {
		return nil, false
	}
	numCoeff := op.Num.Head.Coeff.Const

	// c = numCoeff / denConst
	return new(big.Rat).Quo(numCoeff, denConst), true
}

// integrateHypertanWrapper wraps IntegrateHypertangent to return unified IntegrationResult
func integrateHypertanWrapper(fNum, fDen *PolyOverField, field *DifferentialField, topVar string) (*IntegrationResult, error) {
	result, err := IntegrateHypertangent(fNum, fDen, field, topVar)
	if errors.Is(err, errHypertangentDeclined) {
		// A sub-step of the hypertangent algorithm could not be completed. That decides nothing,
		// so it is returned in the IntegrationResult encoding of an UNDECIDED outcome:
		// IsElementary=false with no NonElementaryPart and no NonElementaryReason (see the
		// NonElementaryReason contract), which the service classifies as unsupported, never as
		// proved. Returning the error instead would abort the string cascade (additive
		// decomposition, special-function fallbacks), which a decline must not do.
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    false,
		}, nil
	}
	if err != nil {
		return nil, err
	}

	// The integral is g1 + g2 + q1 + q2 + c·log(t²+1) (Bronstein p.172). g2 is the
	// ResidueReduce output, carried in result.LogParts; dropping it returned 0 for
	// (2+tan(x)^2)/(x+tan(x)) (Ferratica-rhzgu T1).
	logParts := append([]LogPart(nil), result.LogParts...)
	if result.LogCoeff != nil && !result.LogCoeff.IsZero() {
		// Create t² + 1 as argument
		tSquaredPlusOne := createTSquaredPlusOne(topVar)
		// LogPart uses CoeffPoly (polynomial defining algebraic numbers) and ArgPoly
		// For simple case c*log(t²+1), we represent c as constant polynomial
		coeffPoly := NewPolyOverFieldConst(result.LogCoeff)
		logParts = append(logParts, LogPart{
			CoeffPoly: coeffPoly,
			ArgPoly:   tSquaredPlusOne,
		})
	}

	mainRes := &IntegrationResult{
		RationalPartNum: result.GNum,
		RationalPartDen: result.GDen,
		LogParts:        logParts,
		IsElementary:    result.IsElementary,
	}
	if !result.IsElementary {
		mainRes.NonElementaryCertificate = result.Certificate
	}

	if result.BaseResult != nil {
		lifted := liftIntegrationResultAsConstant(result.BaseResult)
		mainRes = combineIntegrationResults(mainRes, lifted)
	} else if !result.IsElementary {
		mainRes.residueCriterionProof = liftedCoefficientFieldProof(result.coefficientFieldProof, fNum, fDen, field)
	}

	return mainRes, nil
}

func liftIntegrationResultAsConstant(res *IntegrationResult) *IntegrationResult {
	if res == nil {
		return nil
	}

	rf, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
	var liftedNum *PolyOverField
	var liftedDen *PolyOverField
	if err == nil && rf != nil && !rf.IsZero() {
		liftedNum = NewPolyOverFieldConst(rf)
		liftedDen = NewPolyOverFieldConst(rationalOne)
	} else {
		liftedNum = NewPolyOverFieldZero()
		liftedDen = NewPolyOverFieldConst(rationalOne)
	}

	return &IntegrationResult{
		RationalPartNum:   liftedNum,
		RationalPartDen:   liftedDen,
		LogParts:          res.LogParts,
		ExpLogParts:       res.ExpLogParts,
		RealLogParts:      res.RealLogParts,
		ArctanParts:       res.ArctanParts,
		IsElementary:      res.IsElementary,
		NonElementaryPart: res.NonElementaryPart,
		TrigArg:           res.TrigArg,
		VarSubstitutions:  res.VarSubstitutions,
	}
}

// integrateTangentWithAlpha handles tan-style extensions where Dt = α·(1+t²)
// with α ∈ k constant. Then dx = dt / (α·(1+t²)), so we integrate
// F(t) dx = ∫ F(t)/(α·(1+t²)) dt as a rational function in t with D(t)=1.
func integrateTangentWithAlpha(fNum, fDen *PolyOverField, topVar string, alpha *RationalFunc) (*IntegrationResult, error) {
	tSquaredPlusOne := createTSquaredPlusOne(topVar)
	if alpha == nil || alpha.IsZero() {
		return nil, fmt.Errorf("integrateTangentWithAlpha: alpha must be non-zero")
	}

	alphaInv := alpha.Inv()

	// Scale numerator and denominator
	// The transformation is: ∫ F(t) dx = ∫ F(t) · dt/(α(1+t²)) = (1/α) · ∫ F(t)/(1+t²) dt
	newNum := fNum.Mul(NewPolyOverFieldConst(alphaInv))
	newDen := fDen.Mul(tSquaredPlusOne)

	// Simplify the rational function before integrating to avoid spurious
	// factors. Coefficients may be rational functions in symbolic parameters
	// after the tangent substitution, so clear coefficient denominators before
	// converting to PolyMV. If conversion is still not polynomial, skip this
	// optional simplification rather than panicking.
	if rat, ok := polyOverFieldFractionToRationalFuncCleared(newNum, newDen); ok {
		rat = rat.Simplify()
		newNum = convertPolyMVToPolyOverField(rat.Num, topVar)
		newDen = convertPolyMVToPolyOverField(rat.Den, topVar)
	}

	// Simple partial fraction for split quadratic denominators (e.g., 1 - t^2)
	if res, ok := integrateSimpleQuadraticLog(newNum, newDen, topVar); ok {
		if res != nil && res.IsElementary && len(res.LogParts) > 0 {
			_ = ApplyRiobooSimplification(res, topVar)
		}
		return res, nil
	}

	// Integrate as a plain rational function in t
	fieldT := NewDifferentialField(topVar)
	baseRes, err := integrateBaseCase(newNum, newDen, fieldT, NoOpTracer{})
	if err != nil {
		return nil, err
	}
	if baseRes != nil && baseRes.IsElementary && len(baseRes.LogParts) > 0 {
		_ = ApplyRiobooSimplification(baseRes, topVar)
	}
	return baseRes, nil
}

func polyOverFieldFractionToRationalFuncCleared(num, den *PolyOverField) (*RationalFunc, bool) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return nil, false
	}

	_, numLCM := clearPolyDenominators(num)
	_, denLCM := clearPolyDenominators(den)
	scale := polyOne
	if numLCM != nil && !numLCM.IsOne() {
		scale = scale.Mul(numLCM)
	}
	if denLCM != nil && !denLCM.IsOne() {
		scale = scale.Mul(denLCM)
	}
	if scale != nil && !scale.IsOne() {
		num = makeIntegralPoly(num, scale)
		den = makeIntegralPoly(den, scale)
	}

	numMV, ok := polyOverFieldToPolyMVIfPolynomial(num)
	if !ok {
		return nil, false
	}
	denMV, ok := polyOverFieldToPolyMVIfPolynomial(den)
	if !ok || denMV == nil || denMV.IsZero() {
		return nil, false
	}
	return NewRationalFunc(numMV, denMV), true
}

func polyOverFieldToPolyMVIfPolynomial(p *PolyOverField) (*PolyMV, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return polyZero, true
	}

	res := polyZero
	if p.Const != nil && !p.Const.IsZero() {
		constPoly, ok := rationalFuncAsPolyMVForToPolyMV(p.Const)
		if !ok {
			return nil, false
		}
		res = res.Add(constPoly)
	}
	if p.Var == "" {
		return res, true
	}

	x := NewPolyVar(p.Var)
	for t := p.Head; t != nil; t = t.Next {
		coeffPoly, ok := rationalFuncAsPolyMVForToPolyMV(t.Coeff)
		if !ok {
			return nil, false
		}
		termPoly := polyOne
		for k := 0; k < t.Exp; k++ {
			termPoly = termPoly.Mul(x)
		}
		res = res.Add(termPoly.Mul(coeffPoly))
	}
	return res, true
}

// tangentConstantAlpha returns α if Dt = α·(1+t²) with α constant in k.
func tangentConstantAlpha(ext *Extension) (*RationalFunc, bool) {
	if ext == nil || ext.Type != ExtensionTan || ext.Deriv == nil {
		return nil, false
	}

	tSqPlusOne := createTSquaredPlusOnePolyMV(ext.Var)
	alpha := ext.Deriv.Div(NewRationalFunc(tSqPlusOne, polyOne)).Simplify()

	// α should be constant = 1/2
	if rationalFuncDependsOnVar(alpha, ext.Var) || !alpha.IsConstant() {
		return nil, false
	}

	if alpha.Num == nil || alpha.Num.Const == nil || alpha.Den == nil || alpha.Den.Const == nil {
		return nil, false
	}

	return alpha, true
}

// integrateSimpleQuadraticLog handles rational functions with a split quadratic
// denominator and constant numerator: A/(t - r1) + B/(t - r2) integration.
// Returns (IntegrationResult, true) if handled.
func integrateSimpleQuadraticLog(num, den *PolyOverField, varName string) (*IntegrationResult, bool) {
	if den == nil || den.Var != varName || den.Head == nil || den.Head.Exp != 2 {
		return nil, false
	}
	// Only handle constant numerator
	if num == nil || num.Var != "" || num.Head != nil {
		return nil, false
	}

	// Extract coefficients a*t^2 + b*t + c
	a := den.LeadingCoeff()
	// b term
	var b *RationalFunc = rationalZero
	for t := den.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			b = t.Coeff
			break
		}
	}
	c := den.Const
	if a == nil || c == nil {
		return nil, false
	}

	// discriminant
	disc := b.Mul(b).Sub(a.Mul(c).Mul(NewRationalConst(big.NewRat(4, 1))))
	if disc == nil || disc.IsZero() || !disc.IsConstant() {
		return nil, false
	}

	// sqrt discriminant if perfect square rational
	discNum := disc.Num.Const
	discDen := disc.Den.Const
	if discNum == nil || discDen == nil {
		return nil, false
	}

	// Check for negative discriminant (complex roots) - we can't handle this
	if discNum.Sign() < 0 {
		return nil, false // Complex roots require different handling via Rioboo
	}

	sqrtNum := new(big.Int).Sqrt(discNum.Num())
	if sqrtNum == nil || new(big.Int).Mul(sqrtNum, sqrtNum).Cmp(discNum.Num()) != 0 {
		return nil, false
	}
	sqrtDen := new(big.Int).Sqrt(discDen.Num())
	if sqrtDen == nil || new(big.Int).Mul(sqrtDen, sqrtDen).Cmp(discDen.Num()) != 0 {
		return nil, false
	}
	sqrtRat := big.NewRat(1, 1).SetFrac(sqrtNum, sqrtDen)

	// roots: (-b ± sqrt)/ (2a)
	twoA := a.Mul(NewRationalConst(big.NewRat(2, 1)))
	root1 := b.Neg().Add(NewRationalConst(sqrtRat)).Div(twoA)
	root2 := b.Neg().Sub(NewRationalConst(sqrtRat)).Div(twoA)

	// derivative of den: 2a*t + b; evaluate at roots
	denPrimeCoeff := a.Mul(NewRationalConst(big.NewRat(2, 1)))

	evalDenPrime := func(root *RationalFunc) *RationalFunc {
		// 2a*root + b
		return denPrimeCoeff.Mul(root).Add(b)
	}

	nc := num.Const
	if nc == nil {
		return nil, false
	}
	A := nc.Div(evalDenPrime(root1))
	B := nc.Div(evalDenPrime(root2))

	makeLinear := func(root *RationalFunc, sign int) *PolyOverField {
		coeff := NewRationalConst(big.NewRat(int64(sign), 1))
		// sign*(t - root) -> sign*t + (-sign*root)
		term := NewPolyOverFieldMonomial(varName, coeff, 1)
		rootCoeff := coeff.Mul(root).Neg()
		return term.Add(NewPolyOverFieldConst(rootCoeff))
	}

	logs := []LogPart{
		{CoeffPoly: NewPolyOverFieldConst(A), ArgPoly: makeLinear(root1, 1)},
		{CoeffPoly: NewPolyOverFieldConst(B), ArgPoly: makeLinear(root2, 1)},
	}

	return &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		LogParts:        logs,
		IsElementary:    true,
	}, true
}

// integrateNonlinearWrapper wraps IntegrateNonlinear to return unified IntegrationResult.
// Handles monomials where Dt is a polynomial in t of degree δ(t) ≥ 2 that doesn't match the
// hypertangent pattern (t²+1).
//
// IntegrateNonlinear returns g with f - D(g) = s ∈ k (Bronstein p.173, beta = 1). s is
// integrated in k. A non-elementary verdict for s over k is NOT lifted to f: that lifting is
// Corollary 5.11.1's argument, which needs S^irr = ∅ (with special polynomials, an s ∈ k can have
// an elementary integral over k(t) only: Dt = -(t² + t)/log(x) over Q(x, log x) has
// ∫ 1/log(x) = log(1 + 1/t)). So it is a decline (Ferratica-0y53q.3).
func integrateNonlinearWrapper(fNum, fDen *PolyOverField, field *DifferentialField, topVar string) (*IntegrationResult, error) {
	result, err := IntegrateNonlinear(fNum, fDen, field.DerivOp, topVar)
	if err != nil {
		return nil, err
	}

	mainRes := &IntegrationResult{
		RationalPartNum: result.GNum,
		RationalPartDen: result.GDen,
		LogParts:        result.LogParts,
		IsElementary:    result.IsElementary,
	}
	if !result.IsElementary || result.Residual == nil || result.Residual.IsZero() {
		return mainRes, nil
	}
	if len(field.Extensions) == 0 {
		return nil, rdeUndecidedError("IntegrateNonlinear: no coefficient field to integrate the residual %v in", result.Residual)
	}
	baseResult, err := integrateInSubfield(NewPolyOverFieldConst(result.Residual), NewPolyOverFieldConst(rationalOne), field, NoOpTracer{})
	if err != nil {
		return nil, err
	}
	if baseResult == nil || !baseResult.IsElementary {
		return nil, fmt.Errorf("%w: %w: IntegrateNonlinear: the residual %v ∈ k has no elementary integral over k; lifting that to k(%s) needs S^irr = ∅ (Corollary 5.11.1)", ErrRischDEUndecided, ErrNonlinearSpecialsUndecided, result.Residual, topVar)
	}
	return combineIntegrationResults(mainRes, liftIntegrationResultAsConstant(baseResult)), nil
}

// maxCompositumRadicalModel bounds the combined model size — sum over the independent radical
// extensions of (extension degree d_i × radicand degree in the base variable) — above which a
// multi-radical compositum is declined rather than handed to the generic algebraic integrator
// (see compositumRadicalModelTooLarge / integrateAlgebraicWrapper, Ferratica-uukm Phase 4).
// Calibrated to decline the hanging x*sqrt(1+x^3)*sqrt(1-2x+x^5) family (model 6+10=16) while
// leaving small composita (e.g. sqrt(1+x^2)*sqrt(2+x^2), model 4+4=8) on the bounded generic path.
const maxCompositumRadicalModel = 12

// maxCompositumExtensionDegree bounds the compositum EXTENSION degree ∏ d_i above which a
// multi-radical compositum is declined regardless of its (small) sum-model. The generic
// integrator's residue Norm/resultant is computed over the degree-∏d_i compositum curve, so its
// cost is driven by ∏ d_i more than by Σ d_i·deg(g_i): degree-2 composita (∏=4) stay cheap, but a
// degree-3×degree-3 compositum (∏=9) blows up even at a small sum-model — e.g.
// 1/((1+x)^(1/3)+(1+x^2)^(1/3)) (model 3+6=9 < 12) hangs in computeResiduePolynomialFromNormInterpolation.
// This is the Phase-6 (Ferratica-z8bf) "decline cleanly, never hang" safety mandate for
// higher-degree non-monomial radical composita, which need a cyclotomic/Kummer norm + Galois
// descent not yet implemented. ∏ d_i = 4 (two square roots) is allowed; ≥ 6 (any degree-≥3 radical
// joined with another radical, e.g. 2×3, 3×3, or three square roots 2×2×2=8) is declined.
const maxCompositumExtensionDegree = 5

// compositumRadicalModelTooLarge inspects a differential field and, when it contains >= 2
// independent radical extensions (algebraic extensions whose minimal polynomial is a binomial
// y^d - g(baseVar)), returns the radical count, the combined model size (Σ d_i · deg_baseVar(g_i)),
// and whether the compositum is too large to hand to the generic integrator — either by combined
// model (> maxCompositumRadicalModel) OR by extension degree ∏ d_i (> maxCompositumExtensionDegree,
// the dominant cost of the residue Norm). Fields with fewer than two radical extensions are never
// flagged (single-radical model bounds live in the algebraic package).
func compositumRadicalModelTooLarge(field *DifferentialField) (numRadicals int, model int, tooLarge bool) {
	if field == nil {
		return 0, 0, false
	}
	extDegProduct := 1
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		d := ext.MinimalPoly.Degree()
		if d < 2 {
			continue
		}
		radicandDeg := radicalMinimalPolynomialDependencyDegree(ext.MinimalPoly, field, ext.Var, make(map[string]bool))
		if radicandDeg < 1 {
			// Minimal polynomial does not depend on the base variable: this is an algebraic
			// CONSTANT (e.g. a²−2 for a=√2), not a radical FUNCTION of x. It is not part of the
			// compositum-of-radicals this guard bounds — skip it (otherwise a single radical of x
			// over an algebraic-constant coefficient field would be miscounted as a 2-radical
			// compositum and wrongly declined).
			continue
		}
		numRadicals++
		model += d * radicandDeg
		extDegProduct *= d
	}
	if numRadicals < 2 {
		return numRadicals, model, false
	}
	return numRadicals, model, model > maxCompositumRadicalModel || extDegProduct > maxCompositumExtensionDegree
}

func radicalMinimalPolynomialDependencyDegree(p *PolyOverField, field *DifferentialField, radicalVar string, seen map[string]bool) int {
	if p == nil || p.IsZero() || field == nil {
		return -1
	}
	best := -1
	if w := rationalFuncDependencyWeightExcept(p.Const, field, radicalVar, seen); w > best {
		best = w
	}
	for t := p.Head; t != nil; t = t.Next {
		if w := rationalFuncDependencyWeightExcept(t.Coeff, field, radicalVar, seen); w > best {
			best = w
		}
	}
	return best
}

func extensionDependencyWeight(field *DifferentialField, varName string, seen map[string]bool) int {
	if field == nil || varName == "" {
		return 0
	}
	if varName == field.BaseVar {
		return 1
	}
	if !varHasNonzeroDeriv(field, varName) {
		return 0
	}
	if seen[varName] {
		return 1
	}
	seen[varName] = true
	ext := field.GetExtension(varName)
	if ext == nil {
		return 1
	}
	best := rationalFuncDependencyWeight(ext.Operand, field, seen)
	if ext.MinimalPoly != nil {
		if w := radicalMinimalPolynomialDependencyDegree(ext.MinimalPoly, field, ext.Var, seen); w > best {
			best = w
		}
	}
	if best < 1 {
		return 1
	}
	return best
}

func rationalFuncDependencyWeight(r *RationalFunc, field *DifferentialField, seen map[string]bool) int {
	return rationalFuncDependencyWeightExcept(r, field, "", seen)
}

func rationalFuncDependencyWeightExcept(r *RationalFunc, field *DifferentialField, skipVar string, seen map[string]bool) int {
	if r == nil || field == nil {
		return 0
	}
	best := polyMVDependencyWeightExcept(r.Num, field, skipVar, seen)
	if den := polyMVDependencyWeightExcept(r.Den, field, skipVar, seen); den > best {
		best = den
	}
	return best
}

func polyMVDependencyWeightExcept(p *PolyMV, field *DifferentialField, skipVar string, seen map[string]bool) int {
	if p == nil || p.IsZero() || field == nil {
		return 0
	}
	best := 0
	for _, v := range collectPolyVariables(p) {
		if v == "" || v == skipVar {
			continue
		}
		deg := polyMVDegreeInVar(p, v)
		if deg < 1 {
			continue
		}
		weight := extensionDependencyWeight(field, v, seen)
		if weight < 1 {
			continue
		}
		if score := deg * weight; score > best {
			best = score
		}
	}
	return best
}

// integrateAlgebraicCase integrates fNum/fDen when the top generator topExt is algebraic: the routes that split a
// field of several radicals first, then the algebraic core, then the routes for a radical over a transcendental tower.
func integrateAlgebraicCase(fNum, fDen *PolyOverField, field *DifferentialField, topExt *Extension, tracer Tracer) (*IntegrationResult, error) {
	topVar := topExt.Var
	tracer.AddStep("Method Selection",
		fmt.Sprintf("Algebraic extension %s. Use algebraic integration techniques.", topVar), "")

	// Add reduction-to-rational trace for sqrt(tan(x)) case
	addAlgebraicReductionTrace(field, topExt, tracer)

	// A radical compositum over a transcendental monomial u (tan, exp), D(u) = h(u) != 1:
	// Trager App. A.1 over F = K(u), integrating f/h with d/du (Ferratica-s3bey).
	// The two splits below require D(baseVar) = 1 and every extension algebraic.
	if monoRes, handled, monoErr := integrateRadicalCompositumOverMonomialBase(fNum, fDen, field, tracer); handled {
		return monoRes, monoErr
	}

	if isoRes, handled, isoErr := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, tracer); handled {
		return isoRes, isoErr
	}

	if isoRes, handled, isoErr := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, tracer); handled {
		return isoRes, isoErr
	}

	// Radicals over a transcendental tower: monomial terms that are exact inside their own
	// isotypic component (integrate_radical_tower_exact_terms.go, Ferratica-2w6kl).
	if exactRes, handled, exactErr := integrateRadicalTowerExactTerms(fNum, fDen, field, tracer); handled {
		return exactRes, exactErr
	}

	// Over any other tower: the powers of the top radical that are exact in the field itself
	// (integrate_top_radical_exact.go, Ferratica-uj1wd).
	exactFirst := radicalCurveNeedsRischDE(field)
	if exactFirst {
		if exactRes, handled := integrateTopRadicalExactly(fNum, fDen, field, tracer); handled {
			return exactRes, nil
		}
	}

	algRes, algErr := integrateAlgebraicWrapper(fNum, fDen, topExt, field, tracer)
	// The core neither integrated nor proved: when the algebraic generator does not depend on
	// the exponential below it, F(t)(y) = F(y)(t) and the hyperexponential case decides
	// (integrate_radical_below_monomial.go, Ferratica-aw8mu).
	if algErr != nil || algRes == nil || (!algRes.IsElementary && algRes.NonElementaryCertificate == nil &&
		strings.TrimSpace(algRes.NonElementaryReason) == "") {
		if below, handled := integrateRadicalBelowTopMonomial(fNum, fDen, field, tracer); handled {
			return below, nil
		}
		// Several radicals over the tower: one simple radical field per term
		// (integrate_radical_tower_components.go, Ferratica-uj1wd).
		if split, handled := integrateRadicalTowerByComponents(fNum, fDen, field, tracer); handled {
			return split, nil
		}
		if !exactFirst {
			if exactRes, handled := integrateTopRadicalExactly(fNum, fDen, field, tracer); handled {
				return exactRes, nil
			}
		}
	}
	return algRes, algErr
}

// integrateAlgebraicWrapper handles integration over algebraic extensions.
// It delegates to the registered algebraic integrator (from the algebraic package).
func integrateAlgebraicWrapper(fNum, fDen *PolyOverField, ext *Extension, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	algIntegrator := getAlgebraicIntegrator()
	if algIntegrator == nil {
		return nil, fmt.Errorf("algebraic integration not available: no integrator registered. Import the algebraic package to enable algebraic integration")
	}

	// Generic-compositum hang decline-guard (Ferratica-uukm Phase 4). When the field is a
	// compositum of >=2 independent radical extensions and its combined model is large, the generic
	// algebraic integrator does super-polynomial PolyMV-GCD/derivation work over the high-genus
	// degree-prod_i d_i compositum curve and effectively hangs — e.g. x*sqrt(1+x^3)*sqrt(1-2x+x^5)
	// (>30s, never returns). Elementary composita are already captured upstream by the pre-exact
	// separable-radical-sum candidate (radical-graded additive decomposition), so by the time a
	// >=2-radical compositum reaches here it is essentially always non-elementary; declining now
	// returns that correct verdict in bounded time instead of hanging. Single radicals are NOT
	// gated here (numRadicals < 2): their model bound is the algebraic package's
	// maxIntegralBasisModelSize (Ferratica-v8p4/4bd4).
	// UNCERTIFIED (Ferratica-50fh): this verdict carries no NonElementaryReason on purpose.
	// classifyIntegrationOutcome maps an exact-core algebraic non-elementary result without a
	// reason to IntegrationStatusUnsupported, so publicIntegrationText prints UndecidedIntegralText
	// for it, never "Non-elementary integral" (pinned by TestAs7dFamilyPublicVerdicts). Certified
	// verdicts for composita come from the Trager App. A.1 routes above: the single-term descent
	// with a certified reason, including the zero-residue certificate of
	// quadratic_zero_residue_certificate.go. Give this result a reason only with a proof.
	if numRadicals, model, tooLarge := compositumRadicalModelTooLarge(field); tooLarge {
		// A nested tower over a log or exp monomial (Ferratica-6nbz4). The guard is calibrated
		// for the generic integrator on the compositum curve; the tower stage below runs a different
		// algorithm (the mixed case on ONE curve over the monomial), so a tower of small degree goes to
		// it first. Only a decided result returns; otherwise the guard declines as before, and the
		// trace says whether the stage ran (nested_tower_hook.go, decideNestedTowerAheadOfHangGuard).
		if res, ok := decideNestedTowerAheadOfHangGuard(fNum, fDen, ext, field, numRadicals, model, tracer); ok {
			return res, nil
		}
		// A radical over an exponential of an algebraic function, (x^3+exp(sqrt(x^2+1)))^(1/3)
		// (Ferratica-dg5h2): the logarithm constructions need no work on the compositum.
		if res, ok := decideFibreLogsAheadOfHangGuard(fNum, fDen, ext, field, tracer); ok {
			return res, nil
		}
		// Decline by returning a reasonless NON-ELEMENTARY result (not a Go error): an error here
		// propagates out of the exact core as an empty string and lets slower routes run into the
		// hang this guard exists for, whereas IsElementary=false with no NonElementaryReason is
		// classified Unsupported and printed as UndecidedIntegralText (see above).
		// NonElementaryPart carries the integrand.
		var nonElem *RationalFunc
		if rf, convErr := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen); convErr == nil {
			nonElem = rf
		}
		return &IntegrationResult{IsElementary: false, NonElementaryPart: nonElem}, nil
	}

	if ext.MinimalPoly == nil {
		return nil, fmt.Errorf("algebraic extension %s has no minimal polynomial", ext.Var)
	}

	// Determine the correct base variable for the algebraic extension.
	// For mixed field towers like Q(x)(t)(y) where y² = f(t), the base variable
	// is the topmost transcendental variable (t), not the original variable (x).
	baseVar := algebraicWrapperBaseVar(ext, field)

	// Over a constant field containing sqrt(-1), present the integrand in lowest terms over
	// K = Q(i)(params) before any algebraic route sees it (integrate_imaginary_constant_cancel.go,
	// Ferratica-klwpd).
	if nNum, nDen, did := NormalizeIntegrandOverImaginaryUnit(fNum, fDen, ext.Var, baseVar, field, tracer); did {
		fNum, fDen = nNum, nDen
	}

	// A nested radical tower over a log or exp monomial (Ferratica-6nbz4). When the base
	// variable just chosen is itself ALGEBRAIC (sqrt(x+sqrt(x+log(x))): the curve y3^2 = x + y2 over
	// K(y2)), neither Trager nor the mixed case applies to the top curve alone. The whole algebraic
	// part is re-presented as one curve k(theta)[Y]/(F) over the monomial theta and the mixed case runs
	// on it FIRST (nested_tower_hook.go). Only a decided result returns here: an antiderivative
	// verified exactly on the curve, or a proved non-elementary verdict, transported back to the
	// tower's own generators. Everything else falls through to the code below, unchanged.
	//
	// A tower that the compositum hang guard above stops (its degrees multiply to more than
	// maxCompositumExtensionDegree: a cube root over a square root, three nested square roots) does
	// not reach this point. The guard branch itself runs the same stage first for a tower of degree at
	// most nestedTowerMaxDegreeAheadOfHangGuard and declines the rest, saying so in the trace.
	// The simple-radical fast path below needs D(baseVar) = 1, which a radical generator y^n = g
	// does not have (D(y) = D(g)*y/(n*g)), so it does not run over an algebraic base variable and
	// its result is not given the tower-ring certificate.
	towerRep := nestedTowerForIntegrand(fNum, fDen, field, baseVar, tracer)
	if towerRep != nil {
		if res, ok := decideNestedTowerInWrapper(towerRep, fNum, fDen, ext, baseVar, field, tracer); ok {
			return res, nil
		}
	}

	// Prefer the simple-radical algorithm for genuine quadratic radicals y^2 = f.
	// Source: Trager/images/Appendix/page_286.png (Appendix A, simple radical extensions).
	// If the path does not produce an elementary result, we fall back to the
	// registered algebraic integrator.
	if canUseSimpleRadicalFastPath(field, baseVar) && simpleRadicalFastPathDepth() == 0 {
		if radExt, ok := buildQuadraticRadicalExtensionFromMinimalPoly(ext); ok {
			radExt.routeWork = field.routeWork // same request (Ferratica-e5gy2)
			rf, convErr := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
			if convErr == nil && rf != nil && rationalFuncDependsOnVar(rf, ext.Var) {
				sres, serr := func() (*RadicalIntegrationResult, error) {
					defer simpleRadicalFastPathEnter()()
					return integrateSimpleRadicalInternal(rf, field.DerivOp, radExt, baseVar, false)
				}()
				if serr == nil && sres != nil && sres.Elementary {
					intRF := sres.Integral
					if intRF == nil {
						intRF = rationalZero
					}
					numPOF, errNum := polyMVToPolyOverFieldByVar(intRF.Num, ext.Var)
					denPOF, errDen := polyMVToPolyOverFieldByVar(intRF.Den, ext.Var)
					if errNum == nil && errDen == nil {
						if numPOF == nil {
							numPOF = NewPolyOverFieldZero()
						}
						if denPOF == nil || denPOF.IsZero() {
							denPOF = NewPolyOverFieldConst(rationalOne)
						}
						return &IntegrationResult{
							RationalPartNum: numPOF,
							RationalPartDen: denPOF,
							LogParts:        sres.LogParts,
							IsElementary:    true,
						}, nil
					}
				}
			}
		}
	}

	// Delegate to the registered algebraic integrator
	// Pass the differential operator for proper derivation in mixed fields
	// callAlgebraicIntegrator reuses the outcome of an identical earlier call in this request
	// (the exact core and the heuristic string cascade both arrive here on the same integrand
	// when the core's verdict is not shipped; Ferratica-vas6, algebraic_core_memo.go).
	// It returns a private copy, so the in-place Rioboo step below cannot touch the memo.
	result, err := callAlgebraicIntegrator(algIntegrator, fNum, fDen, ext, baseVar, field, tracer)

	// A curve over exponentials that the builder wrote as a product of generators, or whose
	// generator is not integral over the monomial below it (exp(x*log(x) - x) under a radical,
	// Ferratica-kxyhr). When the call above left the integrand undecided, the same integrand
	// is integrated in a second presentation of its field (curve_presentation_hook.go). Only a
	// decided result returns here; otherwise the result and the error above stand as they are.
	if algebraicCallUndecided(result, err) {
		if res, ok := decideOnSecondPresentation(fNum, fDen, ext, field, tracer); ok {
			return res, nil
		}
	}
	if err != nil {
		return nil, err
	}

	// A mixed-case obstruction over indeterminate constants can disappear at
	// their actual values (52pib). Check the caller's field even on a memo hit.
	// This covers the resultant criterion and both mixed drivers, including
	// their Risch equations. An elementary identity needs no such restriction.
	if result != nil && !result.IsElementary && result.NonElementaryReason != "" {
		if base := field.GetExtension(baseVar); base != nil && (base.Type == ExtensionLog || base.Type == ExtensionExp) {
			if why := mixedProofBlockedByConstants(field, fNum, fDen); why != "" {
				tracer.AddStep("Mixed case", "Withholding the non-elementarity proof because "+why+".", "")
				return &IntegrationResult{IsElementary: false}, nil
			}
		}
	}

	// On a nested tower the core's own answer is checked exactly in the tower ring, on every
	// component (nested_tower_ring_check.go, Ferratica-6nbz4). The check can only add the
	// certificate; a result it does not prove is returned exactly as before.
	certifyLegacyResultInTowerRing(towerRep, result, fNum, fDen, tracer)

	// Apply Rioboo simplification to convert complex logs to real form
	if result != nil && result.IsElementary && len(result.LogParts) > 0 {
		if err := applyRiobooSimplificationFn(result, ext.Var); err != nil {
			return nil, fmt.Errorf("integrateAlgebraicWrapper: Rioboo simplification failed: %w", err)
		}
	}

	markNonElementaryForHypertangentResidues(result, field, ext.Var)

	return result, nil
}

func canUseSimpleRadicalFastPath(field *DifferentialField, baseVar string) bool {
	if field == nil || field.DerivOp == nil || baseVar == "" {
		return false
	}
	// The radical helpers take no field and calculate with an algebraic constant as if it were transcendental.
	if field.HasAlgebraicConstants() {
		return false
	}
	baseDeriv := field.DerivOp.VarDeriv[baseVar]
	if baseDeriv == nil {
		return false
	}
	// Restrict fast path to base-variable derivation D(baseVar)=1.
	// This keeps the simple-radical path on the Appendix A setting where the
	// coefficient field derivation is over the selected base variable.
	return baseDeriv.Sub(rationalOne).Simplify().IsZero()
}

// markNonElementaryForHypertangentResidues flags non-elementary integrals when residues
// depend on a hypertangent monomial.
// Source: Trager/images/Chapter 5/page_270.png (Section 5.1: for df/f, residues are constants;
// non-constant residues indicate obstructions).
func markNonElementaryForHypertangentResidues(result *IntegrationResult, field *DifferentialField, skipVar string) {
	// Intentionally no-op.
	//
	// A previous implementation downgraded verified elementary algebraic results
	// to non-elementary based on residue-shape heuristics for hypertangent bases.
	// Those heuristics were incomplete and could reject valid elementary integrals.
	//
	// Until a complete obstruction criterion is implemented for this mixed
	// algebraic/hypertangent branch, preserve the integrator's classification.
	_ = result
	_ = field
	_ = skipVar
}

func buildQuadraticRadicalExtensionFromMinimalPoly(ext *Extension) (*RadicalExtension, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.Var == "" || ext.MinimalPoly.Degree() != 2 {
		return nil, false
	}
	a2 := coeffAtPolyOverField(ext.MinimalPoly, 2)
	a1 := coeffAtPolyOverField(ext.MinimalPoly, 1)
	a0 := coeffAtPolyOverField(ext.MinimalPoly, 0)
	if a2 == nil || a2.IsZero() {
		return nil, false
	}
	if a1 != nil && !a1.IsZero() {
		return nil, false
	}
	if rationalFuncDependsOnVar(a2, ext.Var) || rationalFuncDependsOnVar(a0, ext.Var) {
		return nil, false
	}
	// y^2 = -a0/a2
	radicand := a0.Neg().Div(a2).Simplify()
	if radicand == nil || radicand.IsZero() || rationalFuncDependsOnVar(radicand, ext.Var) {
		return nil, false
	}
	return &RadicalExtension{
		Var:      ext.Var,
		Degree:   2,
		Radicand: radicand,
	}, true
}

// getMinimalPolyCoefficientVar extracts the variable appearing in the coefficients
// of the minimal polynomial. For pure algebraic extensions like y²-x, this is x.
// For mixed extensions like y²-t²-1 where t is transcendental, this is t.
func getMinimalPolyCoefficientVar(minPoly *PolyOverField, field *DifferentialField, fallback string) string {
	if minPoly == nil {
		return fallback
	}

	vars := make(map[string]bool)

	addVarsFromRational := func(r *RationalFunc) {
		if r == nil {
			return
		}
		for v := range collectAllVariablesPolyMV(r.Num) {
			vars[v] = true
		}
		for v := range collectAllVariablesPolyMV(r.Den) {
			vars[v] = true
		}
	}

	if minPoly.Const != nil && !minPoly.Const.IsZero() {
		addVarsFromRational(minPoly.Const)
	}

	for t := minPoly.Head; t != nil; t = t.Next {
		addVarsFromRational(t.Coeff)
	}

	if len(vars) == 0 {
		return fallback
	}

	// Choose the variable highest in the tower, preferring non-constant derivations.
	if field != nil {
		top := fallback
		topLevel := -1
		foundNonConstant := false
		for v := range vars {
			if !varHasNonzeroDeriv(field, v) {
				continue
			}
			level := field.GetLevel(v)
			if level > topLevel {
				topLevel = level
				top = v
				foundNonConstant = true
			}
		}
		if foundNonConstant {
			return top
		}
		// Fallback to highest level if all variables look constant in the field.
		top = fallback
		topLevel = -1
		for v := range vars {
			level := field.GetLevel(v)
			if level > topLevel {
				topLevel = level
				top = v
			}
		}
		if topLevel >= 0 {
			return top
		}
	}

	// Deterministic fallback: smallest lexicographic variable
	choice := ""
	for v := range vars {
		if choice == "" || v < choice {
			choice = v
		}
	}
	if choice != "" {
		return choice
	}

	return fallback
}

func lastNonConstantVar(field *DifferentialField, skipVar string) string {
	if field == nil {
		return ""
	}
	if field.DerivOp != nil && field.DerivOp.VarDeriv != nil {
		for i := len(field.Extensions) - 1; i >= 0; i-- {
			ext := field.Extensions[i]
			if ext == nil || ext.Var == "" || ext.Var == skipVar {
				continue
			}
			if varHasNonzeroDeriv(field, ext.Var) {
				return ext.Var
			}
		}
		if varHasNonzeroDeriv(field, field.BaseVar) {
			return field.BaseVar
		}
	}
	return field.BaseVar
}

func varHasNonzeroDeriv(field *DifferentialField, name string) bool {
	if field == nil || field.DerivOp == nil || field.DerivOp.VarDeriv == nil {
		return false
	}
	dv, ok := field.DerivOp.VarDeriv[name]
	if !ok || dv == nil {
		return false
	}
	return !dv.IsZero()
}

// ================================================================================
// Variable Analysis Functions
// ================================================================================

// GetTopVariableRationalFunc returns the "top" variable in a rational function
// based on the tower ordering. The top variable is the one with the highest
// extension level.
func GetTopVariableRationalFunc(r *RationalFunc, field *DifferentialField) string {
	if r == nil || field == nil {
		return ""
	}

	numVars := collectAllVariablesPolyMV(r.Num)
	denVars := collectAllVariablesPolyMV(r.Den)

	// Merge both sets
	allVars := make(map[string]bool)
	for v := range numVars {
		allVars[v] = true
	}
	for v := range denVars {
		allVars[v] = true
	}

	// Find the variable with the highest level
	topVar := ""
	topLevel := -1

	for v := range allVars {
		level := field.GetLevel(v)
		if level > topLevel {
			topLevel = level
			topVar = v
		}
	}

	return topVar
}

// collectAllVariablesPolyMV gathers all variables that appear in a PolyMV.
func collectAllVariablesPolyMV(p *PolyMV) map[string]bool {
	vars := make(map[string]bool)
	collectVarsPolyMVRecursive(p, vars)
	return vars
}

// collectVarsPolyMVRecursive recursively collects variables from a PolyMV.
func collectVarsPolyMVRecursive(p *PolyMV, vars map[string]bool) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Var != "" {
		vars[p.Var] = true
	}
	for t := p.Head; t != nil; t = t.Next {
		collectVarsPolyMVRecursive(t.Coeff, vars)
	}
}
