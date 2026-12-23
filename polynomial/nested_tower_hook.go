package polynomial

import (
	"fmt"
	"sort"
	"strings"
	"sync"
	"time"
)

// nested_tower_hook.go (Ferratica-6nbz4): where integrateAlgebraicWrapper hands a nested
// radical tower over a log or exp monomial to the mixed case.
//
// CALL FLOW.
//
//	integrateAlgebraicWrapper                      (integrate.go)
//	  -> compositumRadicalModelTooLarge            the wrapper's hang guard. A tower it stops goes to
//	       decideNestedTowerAheadOfHangGuard       this stage FIRST when its curve has degree at most
//	                                               nestedTowerMaxDegreeAheadOfHangGuard; a larger one is
//	                                               declined, and traceNestedTowerBehindHangGuard says so
//	  -> algebraicWrapperBaseVar                   base variable of the top curve
//	  -> nestedTowerForIntegrand                   only when that base variable is ALGEBRAIC, and the
//	                                               integrand, minimal polynomials and derivation carry
//	                                               no constant symbol (nestedTowerConstantSymbols)
//	     nestedTowerForWrapper
//	       buildNestedTowerRepresentation          (nested_tower_representation.go) tower -> one curve
//	       radicalReading.holds                    (nested_tower_branch_reading.go) the tower is the
//	                                               branch-safe reading of the input, else decline
//	  -> decideNestedTowerInWrapper                FIRST, before the simple-radical fast path
//	       integrateNestedTowerOnCurve             memo, deadline, budget of undecided calls
//	         curveIntegrand                        (nested_tower_transport.go) f on k(theta)[Y]/(F)
//	         the registered MixedTowerIntegrator   (algebraic/mixed_tower_bridge.go) the mixed case only
//	         transportResult                       answer back in the tower's own generators
//	       applyRiobooSimplificationFn             real form of an answer with logarithms
//	     decided -> returned; anything else -> the existing code below, unchanged
//	  -> certifyLegacyResultInTowerRing            (nested_tower_ring_check.go) on the legacy result
//
// A result is DECIDED when it is elementary and carries the function-field certificate (the curve's
// exact differentiation check), or is a non-elementary verdict with a proved reason that also holds at
// the values of the tower's builder constants (mixedProofBlockedByConstants). Every other
// outcome (no registered integrator, a decline, an unverified answer, a transport that could not be
// done exactly) is "not handled": the wrapper continues as it did before this file existed. A decline
// is never turned into a verdict.
//
// This is a re-presentation at the existing hand-off, not a new route keyed on the integrand's shape:
// it fires on the FIELD (an algebraic base variable), for every integrand over it.
//
// BUDGET. The registered integrators take no deadline. The representation and the curve call are
// memoized per request (the wrapper is reached twice per request, by the exact core and by the string
// cascade), the curve call is not started once the request's deadline has passed, and it is not tried
// again in a request after nestedTowerMaxDeclinedCurveCalls undecided calls. The work itself is
// bounded by nestedTowerMaxDegree (nested_tower_block.go). An integrand with a constant symbol is
// declined before anything is built (nestedTowerConstantSymbols, a CLAUDE.md §7 override with its
// measurements): one symbolic constant in a pole position took the curve call past the request's limit.
// One undecided curve call can still cost about 12 s (measured on a summand of D(S)/((S-2c)(S-c)),
// c = log(x^2)-2*log(x), S = sqrt(x+sqrt(x+log(x))): undecided in 9.6 s without the stage, 23 s with).
//
// MEMO KEYS. Both keys end with what the registry records about the builder's constants
// (sigWriteBuilderConstants): a verdict is passed on or withheld by those records, and the field and
// call signatures render the declared parameters only. The rule itself is asked of the CALLING field
// (mixedProofBlockedByConstants), not of the field a memoized plan was built from.

// MixedTowerIntegrator integrates fNum/fDen on the curve k(theta)[Y]/(minimalPoly) by the mixed case
// alone. theta is the log or exp monomial, curveVar the algebraic generator Y, D and field the
// derivation and tower of the curve. handled=false means "not decided here" and carries no meaning
// about the integral; a handled result is elementary and verified exactly on the curve, or a
// non-elementary verdict with its proof (reason and certificate), which the integrator issues only
// where it has certified that the curve is irreducible. The hook passes a verdict on only when it also
// holds at the tower's builder constants (mixedProofBlockedByConstants).
type MixedTowerIntegrator func(fNum, fDen, minimalPoly *PolyOverField, theta, curveVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (result *IntegrationResult, handled bool)

var (
	mixedTowerIntegrator   MixedTowerIntegrator
	mixedTowerIntegratorMu sync.RWMutex
)

// RegisterMixedTowerIntegrator registers the mixed-case entry for re-presented nested towers. The
// algebraic package calls it from an init function, as it does RegisterAlgebraicIntegrator.
func RegisterMixedTowerIntegrator(fn MixedTowerIntegrator) {
	mixedTowerIntegratorMu.Lock()
	defer mixedTowerIntegratorMu.Unlock()
	mixedTowerIntegrator = fn
}

func getMixedTowerIntegrator() MixedTowerIntegrator {
	mixedTowerIntegratorMu.RLock()
	defer mixedTowerIntegratorMu.RUnlock()
	return mixedTowerIntegrator
}

// nestedTowerMaxDeclinedCurveCalls is how many curve calls of one request (inner requests included)
// may end undecided before the stage stops being tried in that request.
//
// CLAUDE.md §7 override (Ferratica-6nbz4). The complete version runs the mixed case on every
// integrand the wrapper receives. A request poses many: the term splits and summand rewrites of the
// routes around the core sent 5 to 10 different integrands over the same tower for the inputs
// measured, and each undecided curve call on a quartic cost 3 to 5 s, nearly all of it in the log
// part of the general-curve driver, which then declined. Unbounded, a request the existing code
// decides in 1.2 s took 18 s, close to the CLI's default 20 s limit. The cap keeps the stage for the
// request's own integrand, which was posed first in every request measured, and bounds how many
// calls a request can lose to it (not how long one call takes). A decided
// call does not count, so a sum of terms this stage integrates is never cut short. Past the cap the
// stage declines ("not handled"); it never yields a verdict. Remove the cap once the curve call takes
// a deadline or its declines are cheap.
const nestedTowerMaxDeclinedCurveCalls = 1

const (
	// nestedTowerTraceTitle is the trace step that records the re-presentation (or its decline).
	nestedTowerTraceTitle = "Nested tower re-presentation"
	// nestedTowerCertifiedTraceTitle records the tower-ring certificate of a legacy result.
	nestedTowerCertifiedTraceTitle = "Tower-ring certificate"
	// nestedTowerMemoNamespace prefixes the memo keys of the curve call.
	nestedTowerMemoNamespace = "nestedtower1"
)

// nestedTowerPlan is a memoized re-presentation or its decline reason.
type nestedTowerPlan struct {
	rep *nestedTowerRepresentation
	why string
}

// nestedTowerPlanFor builds the re-presentation of field at most once per request. The key is the
// whole field and its derivation; a nil work or an oversized key builds it directly.
func nestedTowerPlanFor(field *DifferentialField) nestedTowerPlan {
	build := func() nestedTowerPlan {
		rep, why := buildNestedTowerRepresentation(field)
		return nestedTowerPlan{rep: rep, why: why}
	}
	work := field.routeWork
	if work == nil {
		return build()
	}
	var b strings.Builder
	sigWriteDifferentialField(&b, field)
	sigWriteDiffOperator(&b, field.DerivOp)
	// The plan keeps its source field, and what the registry records about that field's builder
	// constants is not in the two signatures above.
	sigWriteBuilderConstants(&b, field)
	if b.Len() > algebraicCoreMemoMaxKeyBytes {
		return build()
	}
	key := b.String()
	work.mu.Lock()
	plan, found := work.nestedTowers[key]
	work.mu.Unlock()
	if found {
		return plan
	}
	plan = build()
	work.mu.Lock()
	defer work.mu.Unlock()
	if work.nestedTowers == nil {
		work.nestedTowers = make(map[string]nestedTowerPlan)
	}
	if len(work.nestedTowers) < algebraicCoreMemoMaxEntries {
		work.nestedTowers[key] = plan
	}
	return plan
}

// nestedTowerForIntegrand is nestedTowerForWrapper for one integrand: it declines, before anything is
// built, an integrand the curve call would decline for its constant symbols
// (nestedTowerConstantSymbols). Building the plan first cost 11 s of a 23 s request on
// D(S)/((S-2c)(S-c)) with c = log(x^2)-2*log(x), whose sub-requests each reached the stage.
func nestedTowerForIntegrand(fNum, fDen *PolyOverField, field *DifferentialField, baseVar string, tracer Tracer) *nestedTowerRepresentation {
	if field == nil {
		return nil
	}
	if base := field.GetExtension(baseVar); base == nil || base.Type != ExtensionAlgebraic {
		return nil
	}
	if symbols := nestedTowerConstantSymbols(fNum, fDen, field); len(symbols) > 0 {
		tracer.AddStep(nestedTowerTraceTitle,
			fmt.Sprintf("The top curve's base variable %s is itself algebraic, but the stage does not act: the integrand, a minimal polynomial or the derivation carries the constant symbol(s) %s (CLAUDE.md §7 override, nestedTowerConstantSymbols). This is a decline, not a statement about the integral; the existing algebraic call follows unchanged.", baseVar, strings.Join(symbols, ", ")),
			"")
		return nil
	}
	return nestedTowerForWrapper(field, baseVar, tracer)
}

// nestedTowerForWrapper returns the re-presentation of the wrapper's field when the base variable the
// wrapper chose is an algebraic generator, and nil otherwise (including every decline, which it
// traces with its reason).
func nestedTowerForWrapper(field *DifferentialField, baseVar string, tracer Tracer) *nestedTowerRepresentation {
	if field == nil {
		return nil
	}
	if base := field.GetExtension(baseVar); base == nil || base.Type != ExtensionAlgebraic {
		return nil
	}
	plan := nestedTowerPlanFor(field)
	if plan.rep == nil {
		tracer.AddStep(nestedTowerTraceTitle,
			fmt.Sprintf("The top curve's base variable %s is itself algebraic. The tower was not re-presented as one curve over a monomial: %s. This is a decline, not a statement about the integral; the existing algebraic call follows unchanged.", baseVar, plan.why),
			"")
		return nil
	}
	// The stage's identities are about the tower's elements. They say something about the integrand
	// only if the builder read its radicals exactly on principal branches
	// (nested_tower_branch_reading.go). Asked after the plan, so that the second build runs only for a
	// tower the stage would take.
	if exact, why := field.radicalReading.holds(plan.rep.sameTowerElement); !exact {
		tracer.AddStep(nestedTowerTraceTitle,
			fmt.Sprintf("The top curve's base variable %s is itself algebraic and the tower can be taken as one curve, but the stage does not act: %s. An exact identity in this tower would then hold for the integrand only where the unwinding number of that identification vanishes (Corless and Jeffrey 1996, Theorem 5, p.31). This is a decline, not a statement about the integral; the existing algebraic call follows unchanged.", baseVar, why),
			"")
		return nil
	}
	rep := plan.rep
	tracer.AddStep(nestedTowerTraceTitle,
		fmt.Sprintf("The top curve's base variable %s is itself algebraic, so the whole algebraic part is taken as ONE curve over the %s monomial %s (Bronstein 1990, mixed case): degree %d, generator %s. The isomorphism was verified exactly both ways, F is squarefree, and the tower's derivation is the one F forces.",
			baseVar, rep.thetaKind(), rep.block.theta.Var, rep.degree(), rep.generatorString()),
		fmt.Sprintf("F = %s;  %s", rep.minimalPoly.String(), rep.identitiesString()))
	return rep
}

// nestedTowerMaxDegreeAheadOfHangGuard is the largest degree N of a re-presented curve for which the
// tower stage runs AHEAD of the wrapper's compositum hang guard.
//
// CLAUDE.md §7 override (Ferratica-6nbz4). The guard (compositumRadicalModelTooLarge) declines
// every field whose radical degrees multiply to more than maxCompositumExtensionDegree = 5, because the
// GENERIC integrator hangs on such compositum curves. The tower stage does not call that integrator: it
// runs the mixed case on one curve of degree N over the monomial, so its cost was measured instead
// (public CLI, one process, 2026-12-23).
//
//	N = 6 (a cube root over a square root, a square root over a cube root; over log x and exp x):
//	      six derivatives and one non-elementary control decided in 1 to 13 s; two bare radicals
//	      left undecided in 2 and 4 s.
//	N = 8 (three nested square roots): three derivatives decided in 37, 55 and 75 s, one of which
//	      the existing routes answer in 2.4 s; sqrt(x+sqrt(x+sqrt(x+log(x)))) and
//	      d/dx (x*sqrt(x+sqrt(x+sqrt(x+log(x))))) did not return in 200 s.
//
// The mixed drivers take no deadline, so N = 8 stays behind the guard. What is incomplete: a triple
// nesting of square roots over a monomial is not decided by the mixed case. The complete version runs
// the stage for every N the re-presentation admits and bounds the work by the request's deadline.
const nestedTowerMaxDegreeAheadOfHangGuard = 6

// decideNestedTowerAheadOfHangGuard is the tower stage for a field that the wrapper's compositum hang
// guard is about to decline. It runs only when the top curve's base variable is algebraic and the
// stage's scope test gives a curve of degree at most nestedTowerMaxDegreeAheadOfHangGuard; otherwise
// it records in the trace that the guard kept the tower out. ok=false is "not handled": the guard
// declines exactly as it did before, which is never a verdict.
func decideNestedTowerAheadOfHangGuard(fNum, fDen *PolyOverField, ext *Extension, field *DifferentialField, numRadicals, model int, tracer Tracer) (*IntegrationResult, bool) {
	if ext == nil || ext.MinimalPoly == nil || field == nil {
		return nil, false
	}
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	baseVar := algebraicWrapperBaseVar(ext, field)
	if base := field.GetExtension(baseVar); base == nil || base.Type != ExtensionAlgebraic {
		return nil, false
	}
	if block, _ := planNestedTowerBlock(field); block == nil || block.degree > nestedTowerMaxDegreeAheadOfHangGuard {
		traceNestedTowerBehindHangGuard(ext, field, numRadicals, model, tracer)
		return nil, false
	}
	rep := nestedTowerForIntegrand(fNum, fDen, field, baseVar, tracer)
	if rep == nil {
		return nil, false
	}
	return decideNestedTowerInWrapper(rep, fNum, fDen, ext, baseVar, field, tracer)
}

// traceNestedTowerBehindHangGuard records that the wrapper's compositum hang guard
// (compositumRadicalModelTooLarge) returned before the tower stage could look at a field whose top
// curve has an algebraic base variable, and what the stage's own scope test says about that tower.
// The guard is silent, so without this step such a request left no line from the stage in its trace:
// seen on x*(x+sqrt(x+log(x)))^(1/3)'s derivative when the builder gave a^(1/3) and a^(-2/3) a
// generator each (degrees 2*3*3 = 18). It decides nothing and builds nothing: only the scope test of
// nested_tower_block.go runs.
func traceNestedTowerBehindHangGuard(ext *Extension, field *DifferentialField, numRadicals, model int, tracer Tracer) {
	if ext == nil || ext.MinimalPoly == nil || field == nil || tracer == nil {
		return
	}
	baseVar := algebraicWrapperBaseVar(ext, field)
	if base := field.GetExtension(baseVar); base == nil || base.Type != ExtensionAlgebraic {
		return
	}
	scope := ""
	if block, why := planNestedTowerBlock(field); block == nil {
		scope = "The stage's own scope test declines this tower as well: " + why + "."
	} else {
		scope = fmt.Sprintf("The stage's own scope test accepts this tower (one curve of degree %d over the monomial %s); it is the guard that keeps it out, since the stage runs ahead of the guard only up to degree %d (CLAUDE.md §7 override, nestedTowerMaxDegreeAheadOfHangGuard).", block.degree, block.theta.Var, nestedTowerMaxDegreeAheadOfHangGuard)
	}
	tracer.AddStep(nestedTowerTraceTitle,
		fmt.Sprintf("The top curve's base variable %s is itself algebraic, but the nested-tower stage was not reached: the compositum hang guard of the algebraic wrapper returned first (%d radical generators, model %d; it admits at most model %d and a product of degrees of %d). %s This is a decline, not a statement about the integral.",
			baseVar, numRadicals, model, maxCompositumRadicalModel, maxCompositumExtensionDegree, scope),
		"")
}

// algebraicWrapperBaseVar is the base variable integrateAlgebraicWrapper takes for the top curve: the
// generator its minimal polynomial's coefficients depend on, else the last non-constant generator
// below it. For a mixed tower Q(x)(t)(y) with y^2 = f(t) it is t, not x.
func algebraicWrapperBaseVar(ext *Extension, field *DifferentialField) string {
	prevVar := lastNonConstantVar(field, ext.Var)
	baseVar := getMinimalPolyCoefficientVar(ext.MinimalPoly, field, prevVar)
	if baseVar == "" || baseVar == ext.Var {
		return prevVar
	}
	return baseVar
}

// decideNestedTowerInWrapper is the tower stage of integrateAlgebraicWrapper: the curve call, then the
// real-form step every elementary result with logarithms gets there. ok=false is "not handled",
// including a real-form step that failed: the existing call decides instead.
func decideNestedTowerInWrapper(rep *nestedTowerRepresentation, fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	res, ok := integrateNestedTowerOnCurve(rep, fNum, fDen, ext, baseVar, field, tracer)
	if !ok {
		return nil, false
	}
	if res.IsElementary && len(res.LogParts) > 0 {
		if err := applyRiobooSimplificationFn(res, ext.Var); err != nil {
			return nil, false
		}
	}
	return res, true
}

// integrateNestedTowerOnCurve runs the mixed case on the re-presented curve and returns its result in
// the tower's generators. ok=false is "not handled": the caller continues with its existing code.
func integrateNestedTowerOnCurve(rep *nestedTowerRepresentation, fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	integrate := getMixedTowerIntegrator()
	if integrate == nil {
		tracer.AddStep(nestedTowerTraceTitle, "No mixed-case integrator for re-presented towers is registered; the existing algebraic call follows unchanged.", "")
		return nil, false
	}
	work := field.routeWork
	if work != nil {
		if deadline := work.requestDeadline(); deadline != 0 && time.Now().UnixNano() > deadline {
			return nil, false
		}
	}
	if symbols := nestedTowerConstantSymbols(fNum, fDen, field); len(symbols) > 0 {
		tracer.AddStep(nestedTowerTraceTitle,
			fmt.Sprintf("The mixed case was not run on the re-presented curve: the integrand, a minimal polynomial or the derivation carries the constant symbol(s) %s (CLAUDE.md §7 override, nestedTowerConstantSymbols). This is a decline, not a statement about the integral; the existing algebraic call follows unchanged.", strings.Join(symbols, ", ")),
			"")
		return nil, false
	}
	run := func(t Tracer) *IntegrationResult {
		if work.nestedTowerDeclines() >= nestedTowerMaxDeclinedCurveCalls {
			t.AddStep(nestedTowerTraceTitle,
				fmt.Sprintf("The mixed case was not run on the re-presented curve: it has already ended undecided %d time(s) in this request (CLAUDE.md §7 override, nestedTowerMaxDeclinedCurveCalls). The existing algebraic call follows unchanged.", nestedTowerMaxDeclinedCurveCalls),
				"")
			return nil
		}
		res := rep.integrateOnCurve(integrate, fNum, fDen, field, t)
		if res == nil {
			work.noteNestedTowerDecline()
		}
		return res
	}
	key, keyed := "", false
	if work != nil {
		key, keyed = algebraicIntegratorCallKey(nestedTowerMemoNamespace, fNum, fDen, ext.MinimalPoly, baseVar, ext.Var, field.DerivOp, field)
		if keyed {
			// A verdict is passed on or withheld by the registry's records of the builder constants,
			// which the call key does not render.
			var constants strings.Builder
			sigWriteBuilderConstants(&constants, field)
			key += constants.String()
		}
	}
	if !keyed {
		res := run(tracer)
		return res, res != nil
	}
	loud := tracerIsLoud(tracer)
	res, trace, hit, _ := work.nestedTowerOnce(key, func() (*IntegrationResult, []recordedTraceEvent, error) {
		if !loud {
			return run(tracer), nil, nil
		}
		rec := newRecordingTracer(tracer)
		return run(rec), rec.recorded(), nil
	})
	if hit && loud {
		replayAlgebraicCoreTrace(tracer, trace)
	}
	return res, res != nil
}

// integrateOnCurve is one uncached curve call: map the integrand, integrate, keep only a decided
// result, map it back. nil means "not handled". caller is the field of the request that makes the
// call: the builder-constant rule is asked of it, not of the field the memoized plan was built from.
func (rep *nestedTowerRepresentation) integrateOnCurve(integrate MixedTowerIntegrator, fNum, fDen *PolyOverField, caller *DifferentialField, tracer Tracer) *IntegrationResult {
	decline := func(why string) *IntegrationResult {
		tracer.AddStep(nestedTowerTraceTitle, why+" The existing algebraic call follows unchanged.", "")
		return nil
	}
	num, den, err := rep.curveIntegrand(fNum, fDen)
	if err != nil {
		return decline(fmt.Sprintf("The integrand was not mapped to the curve (%v).", err))
	}
	res, handled := integrate(num, den, rep.minimalPoly, rep.block.theta.Var, rep.curveVar, rep.field.DerivOp, rep.field, tracer)
	if !handled || res == nil {
		return decline("The mixed case did not decide the integrand on the re-presented curve (a decline, not a verdict).")
	}
	proved := !res.IsElementary && strings.TrimSpace(res.NonElementaryReason) != ""
	if !proved && !(res.IsElementary && res.CertifiedInFunctionField) {
		return decline("The mixed case returned a result without an exact certificate, which is not accepted here.")
	}
	moved, err := rep.transportResult(res)
	if err != nil {
		return decline(fmt.Sprintf("The curve's result was not transported back exactly (%v).", err))
	}
	if proved {
		if why := mixedProofBlockedByConstants(caller, fNum, fDen); why != "" {
			return decline("The mixed case reported a proof that no elementary integral exists, and the verdict is withheld: " + why + ".")
		}
		// Appended, not prepended: consumers recognize the proof by the prefix of the reason
		// (MixedLogCaseProofPrefix and the exponential case's prefix).
		moved.NonElementaryReason = strings.TrimSpace(res.NonElementaryReason) + "; proved on " + rep.describe()
		tracer.AddStep("Verdict on the tower", "The verdict proved on the curve is the verdict for the tower: the two are the same differential field, by the verified isomorphism.", moved.NonElementaryReason)
		return moved
	}
	tracer.AddStep("Transport to the tower",
		fmt.Sprintf("The antiderivative verified on the curve was mapped back by %s = %s and written in the tower's own generators. The isomorphism commutes with the derivation, so the exact certificate holds for the tower.%s",
			rep.curveVar, rep.generatorString(), rep.structureNoteFor(tracer)),
		"")
	return moved
}

// structureNoteFor is towerStructureNote for a tracer that records, led by a space, and "" for a
// quiet one: the note searches for a factorization of F, which nothing but the trace uses.
func (rep *nestedTowerRepresentation) structureNoteFor(tracer Tracer) string {
	if !tracerIsLoud(tracer) {
		return ""
	}
	return " " + rep.towerStructureNote()
}

// certifyLegacyResultInTowerRing gives an elementary result of the legacy call the function-field
// certificate when the exact tower-ring check proves it (nested_tower_ring_check.go). It never changes
// anything else: a result that is not proved is returned exactly as it came.
func certifyLegacyResultInTowerRing(rep *nestedTowerRepresentation, res *IntegrationResult, fNum, fDen *PolyOverField, tracer Tracer) {
	if rep == nil || res == nil || !res.IsElementary || res.CertifiedInFunctionField {
		return
	}
	ok, why := rep.verifyResultInTowerRing(res, fNum, fDen)
	if !ok {
		tracer.AddStep(nestedTowerCertifiedTraceTitle, "The result of the existing algebraic call was not certified in the tower ring: "+why+". It is returned unchanged.", "")
		return
	}
	res.CertifiedInFunctionField = true
	tracer.AddStep(nestedTowerCertifiedTraceTitle,
		fmt.Sprintf("The result of the existing algebraic call was differentiated and compared with the integrand in the tower ring k(%s)[..]/(relations), which is k(%s)[%s]/(F): ring operations and the derivation only, every denominator proved invertible modulo F.%s",
			rep.block.theta.Var, rep.block.theta.Var, rep.curveVar, rep.structureNoteFor(tracer)),
		rep.identitiesString())
}

// nestedTowerConstantSymbols returns, sorted, the symbols of the integrand, of the minimal polynomials
// and of the derivation that are neither the base variable nor a generator of field: declared
// parameters, builder constants and anything unregistered. The stage declines when there is one.
//
// CLAUDE.md §7 override (Ferratica-6nbz4). The mixed case is correct with constants as
// indeterminates of the constant field, and its elementary answers hold for every value of them. It is
// the cost that is not bounded: the mixed drivers take no deadline, and with one symbolic constant in a
// pole position the curve call ran past the request's limit on integrands the existing routes answer
// in about 2 s (public CLI, 2026-12-23, with S = sqrt(x+sqrt(x+log(x))) and the integrand
// D(S)/((S-2c)(S-c)): c = a declared parameter and c = log(2), both verified in 2.3 s without the
// stage and undecided at a 60 s limit with it; c = log(x^2)-2*log(x), undecided in 9.5 s without and
// past a 30 s limit with). What is incomplete: a nested tower over a monomial whose integrand has a
// symbolic constant is not decided by the mixed case. The complete version runs the stage on these too
// and bounds the curve call by the request's deadline. Symbolic parameters in the radicands are
// outside this bead's scope in any case. A decline here is never a verdict.
func nestedTowerConstantSymbols(fNum, fDen *PolyOverField, field *DifferentialField) []string {
	if field == nil {
		return nil
	}
	tower := map[string]bool{field.BaseVar: true}
	seen := map[string]bool{}
	for _, p := range []*PolyOverField{fNum, fDen} {
		addPolyOverFieldCoefficientVariables(p, seen)
	}
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		tower[ext.Var] = true
		if ext.Type == ExtensionAlgebraic && ext.MinimalPoly != nil {
			addPolyOverFieldCoefficientVariables(ext.MinimalPoly, seen)
		}
	}
	if field.DerivOp != nil {
		for v := range tower {
			if dv := field.DerivOp.VarDeriv[v]; dv != nil {
				addRationalFuncVariables(dv, seen)
			}
		}
	}
	var out []string
	for v := range seen {
		if !tower[v] {
			out = append(out, v)
		}
	}
	sort.Strings(out)
	return out
}
