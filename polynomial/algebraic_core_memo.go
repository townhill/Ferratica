package polynomial

// Request-local memo of the registered algebraic integrator (Ferratica-vas6).
//
// THE REPEAT. When the exact core (integrateExprExactCore) finishes with a result that the
// service does not ship -- a certified non-elementary algebraic verdict, or an elementary answer
// whose verification was skipped -- IntegrateString goes on to the heuristic string cascade
// (integrateStringInternalWithWork). Its Integrate call reaches the SAME integrateAlgebraicWrapper
// on the same integrand over the same field, only to arrive at the special-function route behind
// it. On (1+x^3)^(1/3)/(1+2*x^3)^2 that second pass re-ran the whole of Trager's algorithm (integral
// basis, Hermite reduction, residue orbits, the divisor search) and took wall time from ~10 s to
// 19-27 s; the holomorphic-remainder certificate that actually decides the case costs ~5 ms.
//
// WHY MEMOIZING IT IS SOUND. The registered integrator is a deterministic function of exactly
// what integrateAlgebraicWrapper hands it:
//
//   - the integrand numerator and denominator (fNum, fDen),
//   - the minimal polynomial, the base variable and the extension variable,
//   - the derivation (field.DerivOp), and
//   - the field it works in: tower generators, constant field (algebraic constants with their
//     minimal polynomials and root indices, symbolic parameters) and the canonical-arithmetic flag.
//
// It reads nothing else that varies inside one request: the integrator takes no deadline, its
// work budgets (kWorkBudget, coefficient-work budgets) are built fresh inside each call from the
// input's own structure, and the tracer only receives diagnostics. So within ONE IntegrateString
// request a second call with an identical key can only repeat the first. Reusing the first call's
// outcome is therefore faithful in both directions:
//
//   - a certified verdict is a proof about exactly that input, so it is the same proof;
//   - a decline (an error, or a conservative non-elementary remainder without a reason) is never
//     a verdict, and the repeat would have declined identically -- nothing is upgraded or
//     downgraded;
//   - the request's deadline/budget state is shared by both calls (they run under one
//     IntegrateOptions), so reusing the outcome within the request cannot smuggle a decision from
//     a different budget.
//
// The memo lives on integrationRouteWork, which is request-local by construction
// (IntegrateOptions.routeWorkContext). It is deliberately NOT process-global: a process-wide cache
// would let an outcome produced under one request's deadline or load leak into another request.
// The same precedent (and the same reason) as the logPowerSubstitution memo, Ferratica-g797.
// A caller that reuses one *IntegrateOptions across separate IntegrateExpr calls also reuses its
// routeWork (budgets included); every public IntegrateString* entry point builds fresh options per
// call, so the memo does not span them.
//
// KEY. algebraicCoreMemoKey renders every input above in a structural, unambiguous form
// (variable names quoted, every field of every node written, coefficient structure kept as is).
// It is never coarser than the integrator's inputs: it does not canonicalize, so a presentation
// that merely prints alike but differs in any field gets a different key. Being finer than
// necessary only costs a lost speed-up; being coarser would be a correctness bug, which is why
// the human-readable String() forms (not guaranteed injective) are not used.
//
// VALUE. The memo holds a pristine deep copy of the (result, error) pair the integrator
// returned, taken BEFORE anything downstream touches it, and every hit returns a fresh deep copy.
// That matters because integrateAlgebraicWrapper hands the result to applyRiobooSimplificationFn,
// which mutates it in place, and Integrate's callers go on to attach substitutions and working
// data to it. Results that carry Working* data (a preprocessing rewrite's own field) are never
// memoized. Errors are returned as the same value: none of the typed errors reachable here is
// mutated by a consumer (the polynomial package only matches them with errors.Is / errors.As and
// reads them; the algebraic-side evidence structs they carry are not nameable from this package).
//
// TRACE. A hit says so (callAlgebraicIntegrator): one section "Algebraic core (reused)" whose
// first step states that the algorithm was NOT run again, followed by the recorded steps of the
// earlier run, so a user trace still shows Trager's steps without claiming they were redone.
//
// SCOPE. Only the call to the registered integrator is memoized. The guards that precede it in
// integrateAlgebraicWrapper (the compositum model-size decline, the simple-radical fast path) and
// the Rioboo step after it run on every call. Direct library calls to Integrate with a field that
// carries no request context are not memoized. routeWork is set by the exact core and the string
// cascade, and passed on by the radical-compositum routes to the fields they descend to
// (Ferratica-s3x40); nothing else sets it.
//
// CONSTANT MULTIPLES (Ferratica-o56w9). The exact core and the string cascade do not always
// write an integrand alike: inside one nested request on RUBI 1.2.2.5 line 13 each term
// c_k*x^k*(a+c*x^4)^(-1/2)/(d^2-e^2*x^4)^3 reached the integrator once with c_k in the numerator and
// once with -e^6, the exact key missed, and both runs declined (8-28 s each, about 80 s of the row).
// So on a miss, callAlgebraicIntegrator looks for an entry whose key differs only in the numerator,
// with numerator num_0 such that fNum = lambda*num_0 for a lambda that the derivation kills
// (constantMultipleFactor). If that entry is a DECLINE (isScalableAlgebraicDecline: no proof, no
// error, no log or arctan part; at most a rational part beside the non-elementary part), it is
// reused with both parts multiplied by lambda: int lambda*f = lambda*R + int lambda*g exactly when
// int f = R + int g. A decline is never a verdict, so the reuse cannot put a wrong verdict anywhere.
//
// THE PRICE (a deliberate trade, documented as CLAUDE.md §7 asks: coverage, never correctness). The
// algebraic package turns several typed errors into exactly this reasonless decline, the
// coefficient-work budget among them (algebraic/integrate.go, ErrCoefficientWorkBudget), and a
// budget sees coefficient sizes, which lambda changes. So the reuse can skip a run on the multiple
// that would have fitted the budget where the first run did not. On line 13 every reused decline
// was such a budget decline, and each run on the multiple, measured before this lookup existed,
// declined too. A second run on a rescaled presentation is an accident of how two routes write the
// integrand, not a designed retry; a designed retry belongs in the integrator.
//
// Nothing else crosses a factor. A proof's reason may quote residues, which scale with lambda; an
// answer would need rescaling; an error is returned as it is and reused only for the identical input.
//
// THE SIMPLE-RADICAL ADAPTER (Ferratica-e5gy2). radical_adapter.go also calls the registered
// integrator, with its own derivation: from inside that fast path with a nil field, and from the
// limited integration over a quadratic algebraic subfield (primitive.go) with that subfield. Its
// call goes through the same memo (memoizedRadicalAdapterCall), in a table and under a key
// namespace of its own, so its entries never take a slot from callAlgebraicIntegrator. The
// request context reaches it on the RadicalExtension in the first case and on the field in the
// second. Its consumers read the result into a RadicalIntegrationResult and wrap its errors, and
// mutate neither.

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"sync"
)

const (
	// algebraicCoreMemoMaxEntries bounds the number of distinct integrands memoized in one request.
	// A request reaches the algebraic integrator for a handful of distinct inputs; the cap only
	// keeps a pathological recursion from growing the map without bound. Past the cap the
	// integrator simply runs (no memo), which is the pre-vas6 behavior.
	algebraicCoreMemoMaxEntries = 32
	// algebraicCoreMemoMaxKeyBytes skips the memo for an input whose canonical rendering is huge.
	algebraicCoreMemoMaxKeyBytes = 4 << 20
)

// algebraicCoreOutcome is a memoized return of the registered algebraic integrator.
type algebraicCoreOutcome struct {
	result *IntegrationResult // pristine deep copy; never handed out
	err    error
	// trace is the step/section trace the first run wrote to a non-quiet tracer, replayed to a
	// non-quiet tracer on a hit (see callAlgebraicIntegrator). Immutable once stored.
	trace []recordedTraceEvent
}

// algebraicCoreStats are per-request diagnostics for the tests (a hit must be provable without
// timing). They are not a control path.
type algebraicCoreStats struct {
	runs, hits int
}

// algebraicCoreMemo is the memo itself, with its own lock. One request's integrationRouteWork owns
// it; the inner requests of a post-failure route hold the same pointer in their own, otherwise fresh,
// route work (shareAlgebraicCoreMemo, Ferratica-i6r87). That is sound for the reason the file
// comment gives: an outcome is a function of its key alone (the integrator takes no deadline and
// builds its budgets from its input), so it does not matter which request's limits it ran under.
// It never spans two user requests: every public entry point builds fresh options.
type algebraicCoreMemo struct {
	mu      sync.Mutex
	entries map[string]algebraicCoreOutcome
	// adapter holds the entries of the simple-radical adapter (memoizedRadicalAdapterCall), under
	// a cap of their own (Ferratica-e5gy2). The limited integration over a quadratic
	// subfield can send the adapter a dozen distinct inputs in one request; in a shared table they
	// would take slots from callAlgebraicIntegrator, whose inputs past the cap then run Trager's
	// algorithm on every visit. Two tables also keep the two call sites from sharing an entry.
	adapter map[string]algebraicCoreOutcome
	// tower holds the outcomes of the mixed-case call on a re-presented nested tower
	// (nested_tower_hook.go, Ferratica-6nbz4), under a cap of its own for the same reason:
	// its entries must not take slots from callAlgebraicIntegrator. A nil result is an entry too:
	// "the curve call did not decide this integrand". The mixed-case call of the curve-presentation
	// stage on a bare power keeps its outcomes here as well, under a namespace of its own
	// (curve_presentation_mixed.go, Ferratica-kxyhr.1): both are calls of the one
	// MixedTowerIntegrator, on towers of different kinds.
	tower map[string]algebraicCoreOutcome
	// towerDeclines counts the curve calls of the nested-tower stage that ended undecided, in this
	// request and in the inner requests sharing the memo (nestedTowerMaxDeclinedCurveCalls).
	towerDeclines int
	// numerators lists, under a context key (an exact key with the numerator left out), the
	// numerators of the core-table entries with that context, for the constant-multiple lookup
	// (Ferratica-o56w9). Bounded by the core table's cap.
	numerators map[string][]memoNumerator
	stat       algebraicCoreStats
}

// memoNumerator is one core-table entry's key and a private copy of its numerator.
type memoNumerator struct {
	key string
	num *PolyOverField
}

// memoTable is one of the memo's tables.
type memoTable int

const (
	coreTable memoTable = iota
	adapterTable
	towerTable
)

// table returns the selected table, creating it on first use. The caller holds m.mu.
func (m *algebraicCoreMemo) table(which memoTable) map[string]algebraicCoreOutcome {
	if which == adapterTable {
		if m.adapter == nil {
			m.adapter = make(map[string]algebraicCoreOutcome)
		}
		return m.adapter
	}
	if which == towerTable {
		if m.tower == nil {
			m.tower = make(map[string]algebraicCoreOutcome)
		}
		return m.tower
	}
	if m.entries == nil {
		m.entries = make(map[string]algebraicCoreOutcome)
	}
	return m.entries
}

// coreMemo returns w's memo, creating it on first use.
func (w *integrationRouteWork) coreMemo() *algebraicCoreMemo {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.core == nil {
		w.core = &algebraicCoreMemo{}
	}
	return w.core
}

// algebraicCoreOnce returns the outcome of run for key, running it at most once per request.
// run returns the result, the trace it recorded (nil when the tracer was quiet) and the error.
// hit reports whether the outcome came from the memo; trace is then the stored one. A nil
// receiver, an empty key or an uncopyable result runs it directly and memoizes nothing.
//
// The lock is not held while run executes (run is Trager's algorithm and may take minutes, and
// may re-enter the integration pipeline); two concurrent first calls with one key both run, and
// the first store wins, so every later hit sees one consistent value.
func (w *integrationRouteWork) algebraicCoreOnce(key string, run func() (*IntegrationResult, []recordedTraceEvent, error)) (res *IntegrationResult, trace []recordedTraceEvent, hit bool, err error) {
	return w.memoOnce(coreTable, key, run)
}

// radicalAdapterOnce is algebraicCoreOnce for the simple-radical adapter's table.
func (w *integrationRouteWork) radicalAdapterOnce(key string, run func() (*IntegrationResult, []recordedTraceEvent, error)) (res *IntegrationResult, trace []recordedTraceEvent, hit bool, err error) {
	return w.memoOnce(adapterTable, key, run)
}

// nestedTowerOnce is algebraicCoreOnce for the table of the nested-tower curve call
// (nested_tower_hook.go, Ferratica-6nbz4).
func (w *integrationRouteWork) nestedTowerOnce(key string, run func() (*IntegrationResult, []recordedTraceEvent, error)) (res *IntegrationResult, trace []recordedTraceEvent, hit bool, err error) {
	return w.memoOnce(towerTable, key, run)
}

// nestedTowerDeclines returns how many curve calls of the nested-tower stage have ended undecided in
// this request and its inner requests. A nil receiver has none.
func (w *integrationRouteWork) nestedTowerDeclines() int {
	if w == nil {
		return 0
	}
	m := w.coreMemo()
	m.mu.Lock()
	defer m.mu.Unlock()
	return m.towerDeclines
}

// noteNestedTowerDecline counts one undecided curve call.
func (w *integrationRouteWork) noteNestedTowerDecline() {
	if w == nil {
		return
	}
	m := w.coreMemo()
	m.mu.Lock()
	defer m.mu.Unlock()
	m.towerDeclines++
}

// memoOnce is the implementation of algebraicCoreOnce, radicalAdapterOnce and nestedTowerOnce over
// one table. Each table holds at most algebraicCoreMemoMaxEntries entries; runs and hits of the core
// and adapter tables are counted together, and the tower table's are not counted (algebraicCoreTraffic
// reports the registered algebraic integrator's traffic).
func (w *integrationRouteWork) memoOnce(which memoTable, key string, run func() (*IntegrationResult, []recordedTraceEvent, error)) (res *IntegrationResult, trace []recordedTraceEvent, hit bool, err error) {
	if w == nil || key == "" {
		res, trace, err = run()
		return res, trace, false, err
	}
	m := w.coreMemo()
	m.mu.Lock()
	if out, found := m.table(which)[key]; found {
		if which != towerTable { // the traffic counters are those of the registered algebraic integrator
			m.stat.hits++
		}
		m.mu.Unlock()
		// out.result is the pristine copy and is never handed out: copy outside the lock.
		cp, _ := cloneIntegrationResultDeep(out.result)
		return cp, out.trace, true, out.err
	}
	m.mu.Unlock()

	res, trace, err = run()

	pristine, ok := cloneIntegrationResultDeep(res)
	m.mu.Lock()
	defer m.mu.Unlock()
	if which != towerTable {
		m.stat.runs++
	}
	if !ok {
		return res, trace, false, err
	}
	entries := m.table(which)
	if _, found := entries[key]; !found && len(entries) < algebraicCoreMemoMaxEntries {
		entries[key] = algebraicCoreOutcome{result: pristine, err: err, trace: trace}
	}
	return res, trace, false, err
}

// algebraicCoreTraffic returns the memo traffic of this request (and of any inner request sharing
// its memo): integrator runs and memo hits.
func (w *integrationRouteWork) algebraicCoreTraffic() (runs, hits int) {
	if w == nil {
		return 0, 0
	}
	m := w.coreMemo()
	m.mu.Lock()
	defer m.mu.Unlock()
	return m.stat.runs, m.stat.hits
}

// algebraicCoreEntries returns the number of memoized outcomes (tests).
func (w *integrationRouteWork) algebraicCoreEntries() int {
	if w == nil {
		return 0
	}
	m := w.coreMemo()
	m.mu.Lock()
	defer m.mu.Unlock()
	return len(m.entries)
}

// callAlgebraicIntegrator runs the registered algebraic integrator on (fNum, fDen) over ext in
// field, reusing the outcome of an identical earlier call in the same request when the field
// carries its request context. Without one (direct library calls) it just calls the integrator.
//
// TRACE. The user's tracer is attached only to the heuristic string cascade, while the exact core
// writes to the structured outcome trace, so the Trager steps a user sees (for instance the
// certified-verdict step of the holomorphic-remainder certificate) are written by whichever call
// runs there. A hit therefore must not drop them: when the tracer is not quiet, the first run's
// steps are recorded (a pass-through wrapper, never when the tracer is NoOpTracer -- the
// integrator skips diagnostics computation for exactly that type, so wrapping a quiet tracer
// would make every quiet request pay for them) and replayed on a hit under a section that says
// they were reused, never redone.
func callAlgebraicIntegrator(algIntegrator AlgebraicIntegrator, fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
	call := func(t Tracer) (*IntegrationResult, error) {
		return algIntegrator(fNum, fDen, ext.MinimalPoly, baseVar, ext.Var, field.DerivOp, field, t)
	}
	var work *integrationRouteWork
	if field != nil {
		work = field.routeWork
	}
	if work == nil {
		return call(tracer)
	}
	key, context, ok := algebraicCoreMemoKeys(fNum, fDen, ext, baseVar, field)
	if !ok {
		return call(tracer)
	}
	loud := tracerIsLoud(tracer)
	if res, factor, found := work.algebraicCoreDeclineForMultiple(key, context, fNum, field.DerivOp); found {
		if loud {
			noteAlgebraicCoreDeclineReusedForMultiple(tracer, factor)
		}
		return res, nil
	}
	res, trace, hit, err := work.algebraicCoreOnce(key, func() (*IntegrationResult, []recordedTraceEvent, error) {
		if !loud {
			r, e := call(tracer)
			return r, nil, e
		}
		rec := newRecordingTracer(tracer)
		r, e := call(rec)
		return r, rec.recorded(), e
	})
	if hit && loud {
		replayAlgebraicCoreTrace(tracer, trace)
	}
	if !hit {
		work.recordAlgebraicCoreNumerator(key, context, fNum)
	}
	return res, err
}

// algebraicCoreDeclineForMultiple is the constant-multiple lookup (Ferratica-o56w9, file
// comment): for an input whose exact key is not memoized, a fresh copy of a memoized decline with
// the same context whose numerator times factor is fNum, its rational and non-elementary parts
// multiplied by factor. found=false runs the integrator as before.
func (w *integrationRouteWork) algebraicCoreDeclineForMultiple(key, context string, fNum *PolyOverField, D *DiffOperator) (res *IntegrationResult, factor *RationalFunc, found bool) {
	if w == nil || key == "" || context == "" || fNum == nil || fNum.IsZero() || D == nil {
		return nil, nil, false
	}
	type candidate struct {
		num *PolyOverField
		out algebraicCoreOutcome
	}
	m := w.coreMemo()
	m.mu.Lock()
	entries := m.table(coreTable)
	if _, exact := entries[key]; exact {
		m.mu.Unlock()
		return nil, nil, false
	}
	var candidates []candidate
	for _, n := range m.numerators[context] {
		if out, stored := entries[n.key]; stored && isScalableAlgebraicDecline(out.result, out.err) {
			candidates = append(candidates, candidate{num: n.num, out: out})
		}
	}
	m.mu.Unlock()
	for _, c := range candidates {
		lambda, ok := constantMultipleFactor(fNum, c.num, D)
		if !ok {
			continue
		}
		cp, ok := cloneIntegrationResultDeep(c.out.result)
		if !ok || cp == nil {
			continue
		}
		if cp.NonElementaryPart != nil {
			cp.NonElementaryPart = cp.NonElementaryPart.Mul(lambda)
		}
		if cp.RationalPartNum != nil && !cp.RationalPartNum.IsZero() {
			cp.RationalPartNum = NewPolyOverFieldConst(lambda).Mul(cp.RationalPartNum)
		}
		m.mu.Lock()
		m.stat.hits++
		m.mu.Unlock()
		return cp, lambda, true
	}
	return nil, nil, false
}

// recordAlgebraicCoreNumerator lists fNum under context when the core table holds key.
func (w *integrationRouteWork) recordAlgebraicCoreNumerator(key, context string, fNum *PolyOverField) {
	if w == nil || key == "" || context == "" || fNum == nil {
		return
	}
	m := w.coreMemo()
	m.mu.Lock()
	defer m.mu.Unlock()
	if _, stored := m.table(coreTable)[key]; !stored {
		return
	}
	for _, n := range m.numerators[context] {
		if n.key == key {
			return
		}
	}
	if m.numerators == nil {
		m.numerators = make(map[string][]memoNumerator)
	}
	m.numerators[context] = append(m.numerators[context], memoNumerator{key: key, num: clonePolyOverFieldDeep(fNum)})
}

// isScalableAlgebraicDecline reports an outcome of the algebraic integrator that decides nothing
// and is linear in the integrand: no error, not elementary, no reason, certificate, semantics or
// residue-criterion proof, no log, exp-log, real-log or arctan part and no display data. A rational
// part R (Hermite reduction's) beside the non-elementary part g may be present: int f = R + int g.
func isScalableAlgebraicDecline(r *IntegrationResult, err error) bool {
	if err != nil || r == nil || r.IsElementary {
		return false
	}
	if r.NonElementaryReason != "" || r.NonElementaryCertificate != nil || r.NonElementarySemantics != "" ||
		r.NonElementaryByMixedLogCase || r.residueCriterionProof != "" || r.CertifiedInFunctionField {
		return false
	}
	if len(r.LogParts) > 0 || len(r.ExpLogParts) > 0 || len(r.RealLogParts) > 0 || len(r.ArctanParts) > 0 {
		return false
	}
	return r.TrigArg == "" && len(r.VarSubstitutions) == 0 &&
		r.WorkingNum == nil && r.WorkingDen == nil && r.WorkingField == nil
}

// constantMultipleFactor returns lambda with num = lambda*base, when num and base are nonzero
// polynomials in one variable over the coefficient field and D(lambda) = 0. Every test is exact:
// a relation that holds only modulo an algebraic constant's minimal polynomial is not seen, which
// only loses a reuse.
func constantMultipleFactor(num, base *PolyOverField, D *DiffOperator) (*RationalFunc, bool) {
	if num == nil || base == nil || D == nil || num.IsZero() || base.IsZero() || num.Degree() != base.Degree() {
		return nil, false
	}
	if num.Degree() > 0 && num.Var != base.Var {
		return nil, false
	}
	lcBase := base.LeadingCoeff()
	if lcBase == nil || lcBase.IsZero() {
		return nil, false
	}
	lambda := num.LeadingCoeff().Div(lcBase)
	if lambda == nil || lambda.IsZero() {
		return nil, false
	}
	if d := D.DerivRationalFunc(lambda); d == nil || !d.IsZero() {
		return nil, false
	}
	if !num.Sub(NewPolyOverFieldConst(lambda).Mul(base)).IsZero() {
		return nil, false
	}
	return lambda, true
}

// noteAlgebraicCoreDeclineReusedForMultiple tells a loud tracer that a decline was reused across a
// constant factor. The earlier run's steps are not replayed: they were taken on another integrand.
func noteAlgebraicCoreDeclineReusedForMultiple(tracer Tracer, factor *RationalFunc) {
	tracer.PushSection("Algebraic core (reused)")
	tracer.AddStep("Algebraic core decline reused for a constant multiple",
		"This integrand is a constant multiple of one on which the algebraic integrator declined earlier in this request, with the same denominator, minimal polynomial, derivation and constant field. A decline is not a verdict, so it was reused and Trager's algorithm was NOT run again. The earlier run's steps are not shown: they were taken on the other integrand (Ferratica-o56w9).",
		"factor = "+factor.String())
	tracer.PopSection()
}

// algebraicCoreMemoKey is the canonical key of one call of the registered algebraic integrator:
// every input of AlgebraicIntegrator except the tracer. ok=false means "do not memoize" (a nil
// input the renderer does not model, or an oversized rendering).
func algebraicCoreMemoKey(fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField) (string, bool) {
	key, _, ok := algebraicCoreMemoKeys(fNum, fDen, ext, baseVar, field)
	return key, ok
}

// algebraicCoreMemoKeys returns algebraicCoreMemoKey and the context key: the same rendering with
// the numerator left out, under which the constant-multiple lookup lists numerators. It is never a
// key of the memo's tables.
func algebraicCoreMemoKeys(fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField) (key, context string, ok bool) {
	if ext == nil || ext.MinimalPoly == nil || field == nil {
		return "", "", false
	}
	before, after := algebraicIntegratorCallKeyAround(algebraicCoreMemoNamespace, fDen, ext.MinimalPoly, baseVar, ext.Var, field.DerivOp, field)
	key, ok = joinAlgebraicIntegratorCallKey(before, fNum, after)
	if !ok {
		return "", "", false
	}
	return key, before + after, true
}

const (
	// algebraicCoreMemoNamespace prefixes the keys of callAlgebraicIntegrator.
	algebraicCoreMemoNamespace = "algcore1"
	// radicalAdapterMemoNamespace prefixes the keys of the simple-radical adapter
	// (memoizedRadicalAdapterCall), which live in a table of their own. The two call sites never
	// share an entry, even on identical inputs: an adapter run records no trace, and a traced
	// callAlgebraicIntegrator hit on such an entry would replay an empty one where it used to show
	// Trager's steps.
	radicalAdapterMemoNamespace = "algadapter1"
)

// algebraicIntegratorCallKey renders one call of the registered algebraic integrator: every input
// of AlgebraicIntegrator except the tracer, under a namespace. A nil polynomial, derivation or
// field is rendered as such and distinguished from every non-nil one. ok=false means "do not
// memoize" (an oversized rendering).
//
// sigWriteDifferentialField does not render the field's own derivation, because for
// callAlgebraicIntegrator it IS the D argument. A caller that passes another D (the adapter's
// limited-integration call, primitive.go) hands the integrator two derivations, and the integrator
// reads field.DerivOp on its own (algebraic/integrate.go), so the field's is then rendered too.
func algebraicIntegratorCallKey(namespace string, fNum, fDen, minPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (string, bool) {
	before, after := algebraicIntegratorCallKeyAround(namespace, fDen, minPoly, baseVar, extVar, D, field)
	return joinAlgebraicIntegratorCallKey(before, fNum, after)
}

// algebraicIntegratorCallKeyAround renders the key of algebraicIntegratorCallKey up to the
// numerator (before) and from the numerator on (after).
func algebraicIntegratorCallKeyAround(namespace string, fDen, minPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (before, after string) {
	var b strings.Builder
	b.WriteString(namespace)
	b.WriteString("|base=")
	b.WriteString(strconv.Quote(baseVar))
	b.WriteString("|ext=")
	b.WriteString(strconv.Quote(extVar))
	b.WriteString("|F=")
	sigWritePolyOverField(&b, minPoly)
	b.WriteString("|num=")
	before = b.String()
	b.Reset()
	b.WriteString("|den=")
	sigWritePolyOverField(&b, fDen)
	b.WriteString("|D=")
	sigWriteDiffOperator(&b, D)
	b.WriteString("|field=")
	sigWriteDifferentialField(&b, field)
	if field != nil && field.DerivOp != D {
		b.WriteString("|fieldD=")
		sigWriteDiffOperator(&b, field.DerivOp)
	}
	return before, b.String()
}

// joinAlgebraicIntegratorCallKey completes a key from its two halves; ok=false is an oversized key.
func joinAlgebraicIntegratorCallKey(before string, fNum *PolyOverField, after string) (string, bool) {
	var b strings.Builder
	b.WriteString(before)
	sigWritePolyOverField(&b, fNum)
	b.WriteString(after)
	if b.Len() > algebraicCoreMemoMaxKeyBytes {
		return "", false
	}
	return b.String(), true
}

// memoizedRadicalAdapterCall is the simple-radical adapter's call of the registered algebraic
// integrator (radical_adapter.go), run at most once per input in the request that owns work
// (Ferratica-e5gy2). The adapter hands the integrator its own derivation and a field that
// is nil (fast path) or a subfield with a derivation of its own (limited integration), so the key
// renders the derivation it is given, the field, and the field's derivation when it differs. The
// soundness argument is the one at the top of this file: the outcome is a function of the key.
// The call is quiet (NoOpTracer), so no trace is recorded or replayed. A nil work, or a key that
// cannot be rendered, runs the integrator directly, as the adapter always did.
func memoizedRadicalAdapterCall(work *integrationRouteWork, algIntegrator AlgebraicIntegrator, num, den, minPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (*IntegrationResult, error) {
	call := func() (*IntegrationResult, error) {
		return algIntegrator(num, den, minPoly, baseVar, extVar, D, field, NoOpTracer{})
	}
	if work == nil {
		return call()
	}
	key, ok := algebraicIntegratorCallKey(radicalAdapterMemoNamespace, num, den, minPoly, baseVar, extVar, D, field)
	if !ok {
		return call()
	}
	res, _, _, err := work.radicalAdapterOnce(key, func() (*IntegrationResult, []recordedTraceEvent, error) {
		r, e := call()
		return r, nil, e
	})
	return res, err
}

// --- trace recording and replay -------------------------------------------------------------

// tracerIsLoud reports whether t records anything. The algebraic integrator tests for exactly
// NoOpTracer to skip diagnostics, so that is the only type treated as quiet.
func tracerIsLoud(t Tracer) bool {
	if t == nil {
		return false
	}
	_, quiet := t.(NoOpTracer)
	return !quiet
}

type recordedTraceKind uint8

const (
	recordedTraceStep recordedTraceKind = iota
	recordedTracePush
	recordedTracePop
)

// recordedTraceEvent is one structural trace event. Progress messages are live feedback during a
// long computation, not steps, and are neither recorded nor replayed.
type recordedTraceEvent struct {
	kind                        recordedTraceKind
	title, description, formula string
}

// algebraicCoreMaxRecordedTrace bounds one recorded trace; past it the trace is dropped whole
// (a hit then replays nothing but still says the result was reused).
const algebraicCoreMaxRecordedTrace = 20000

// recordingTracer forwards every call to inner and records the structural events.
type recordingTracer struct {
	inner    Tracer
	mu       sync.Mutex
	events   []recordedTraceEvent
	overflow bool
}

func newRecordingTracer(inner Tracer) *recordingTracer { return &recordingTracer{inner: inner} }

func (r *recordingTracer) record(e recordedTraceEvent) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.overflow {
		return
	}
	if len(r.events) >= algebraicCoreMaxRecordedTrace {
		r.overflow = true
		r.events = nil
		return
	}
	r.events = append(r.events, e)
}

// recorded returns the recorded events, or nil if the trace overflowed.
func (r *recordingTracer) recorded() []recordedTraceEvent {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.overflow {
		return nil
	}
	return append([]recordedTraceEvent(nil), r.events...)
}

func (r *recordingTracer) AddStep(title, description, formula string) {
	r.record(recordedTraceEvent{kind: recordedTraceStep, title: title, description: description, formula: formula})
	r.inner.AddStep(title, description, formula)
}

func (r *recordingTracer) PushSection(title string) {
	r.record(recordedTraceEvent{kind: recordedTracePush, title: title})
	r.inner.PushSection(title)
}

func (r *recordingTracer) PopSection() {
	r.record(recordedTraceEvent{kind: recordedTracePop})
	r.inner.PopSection()
}

func (r *recordingTracer) SetIntegrationVar(v string) { r.inner.SetIntegrationVar(v) }
func (r *recordingTracer) GetIntegrationVar() string  { return r.inner.GetIntegrationVar() }
func (r *recordingTracer) Progress(message string)    { r.inner.Progress(message) }

// RecordExactHeuristicCertificate keeps the wrapper a drop-in for the optional certificate
// interface that fanoutTracer and StructuredTracer implement.
func (r *recordingTracer) RecordExactHeuristicCertificate(method, reason string) {
	if rec, ok := r.inner.(interface {
		RecordExactHeuristicCertificate(method, reason string)
	}); ok {
		rec.RecordExactHeuristicCertificate(method, reason)
	}
}

// replayAlgebraicCoreTrace writes the reused result's trace to tracer: one section that says the
// steps below were produced by an earlier identical call in this request and not recomputed,
// followed by those steps. Unbalanced Push/Pop events in the recording cannot unbalance the
// replay: a Pop with nothing open is dropped and anything left open is closed.
func replayAlgebraicCoreTrace(tracer Tracer, events []recordedTraceEvent) {
	tracer.PushSection("Algebraic core (reused)")
	tracer.AddStep("Algebraic core reused",
		"The algebraic integrator already ran on this identical integrand, minimal polynomial, derivation and constant field earlier in this request. Its result was reused and Trager's algorithm was NOT run again; the steps below are the recorded steps of that earlier run (Ferratica-vas6).",
		"")
	depth := 0
	for _, e := range events {
		switch e.kind {
		case recordedTraceStep:
			tracer.AddStep(e.title, e.description, e.formula)
		case recordedTracePush:
			tracer.PushSection(e.title)
			depth++
		case recordedTracePop:
			if depth > 0 {
				tracer.PopSection()
				depth--
			}
		}
	}
	for ; depth > 0; depth-- {
		tracer.PopSection()
	}
	tracer.PopSection()
}

// --- structural signature writers -----------------------------------------------------------
//
// Each writer emits every field of its node, delimiting nodes with brackets and quoting every
// name, so two nodes produce the same text only if they agree field by field. "~" is nil.

func sigWriteRat(b *strings.Builder, r *big.Rat) {
	if r == nil {
		b.WriteByte('~')
		return
	}
	b.WriteString(r.String())
}

func sigWritePolyMV(b *strings.Builder, p *PolyMV) {
	if p == nil {
		b.WriteByte('~')
		return
	}
	b.WriteString("M(")
	b.WriteString(strconv.Quote(p.Var))
	b.WriteByte(',')
	sigWriteRat(b, p.Const)
	for t := p.Head; t != nil; t = t.Next {
		fmt.Fprintf(b, "[%d:", t.Exp)
		sigWritePolyMV(b, t.Coeff)
		b.WriteByte(']')
	}
	b.WriteByte(')')
}

func sigWriteRationalFunc(b *strings.Builder, r *RationalFunc) {
	if r == nil {
		b.WriteByte('~')
		return
	}
	b.WriteString("R(")
	sigWritePolyMV(b, r.Num)
	b.WriteByte('/')
	sigWritePolyMV(b, r.Den)
	b.WriteByte(')')
}

func sigWritePolyOverField(b *strings.Builder, p *PolyOverField) {
	if p == nil {
		b.WriteByte('~')
		return
	}
	b.WriteString("P(")
	b.WriteString(strconv.Quote(p.Var))
	b.WriteByte(',')
	sigWriteRationalFunc(b, p.Const)
	for t := p.Head; t != nil; t = t.Next {
		fmt.Fprintf(b, "[%d:", t.Exp)
		sigWriteRationalFunc(b, t.Coeff)
		b.WriteByte(']')
	}
	b.WriteByte(')')
}

// sigWriteDiffOperator renders the derivation: every variable's derivative (sorted by name) and
// the symbolic parameters, i.e. the names with D = 0 and NO other relation (ConstantVars, only
// the true entries, sorted).
func sigWriteDiffOperator(b *strings.Builder, D *DiffOperator) {
	if D == nil {
		b.WriteByte('~')
		return
	}
	names := make([]string, 0, len(D.VarDeriv))
	for v := range D.VarDeriv {
		names = append(names, v)
	}
	sort.Strings(names)
	b.WriteString("D{")
	for _, v := range names {
		b.WriteString(strconv.Quote(v))
		b.WriteString("'=")
		sigWriteRationalFunc(b, D.VarDeriv[v])
		b.WriteByte(';')
	}
	b.WriteString("|k:")
	params := make([]string, 0, len(D.ConstantVars))
	for v, isConst := range D.ConstantVars {
		if isConst {
			params = append(params, v)
		}
	}
	sort.Strings(params)
	for _, v := range params {
		b.WriteString(strconv.Quote(v))
		b.WriteByte(';')
	}
	b.WriteByte('}')
}

func sigWriteAlgebraicNumber(b *strings.Builder, a *AlgebraicNumber) {
	if a == nil {
		b.WriteByte('~')
		return
	}
	b.WriteString("N(")
	sigWritePolyMV(b, a.Rep)
	b.WriteByte(',')
	sigWritePolyMV(b, a.MinimalPoly)
	fmt.Fprintf(b, ",@%d)", a.RootIndex)
}

// sigWriteDifferentialField renders the inputs to the algebraic call: the base variable, the
// canonical-arithmetic flag as stored (not as UseCanonicalConstantArithmetic derives it, because
// other code reads the raw flag), the constant field (every algebraic constant with its defining
// data and root index, in order, plus CombinedMinPoly and ConstVar), and the whole tower (every
// generator with its type, operand, derivative and minimal polynomial, in order). The field's own
// derivation is not repeated: callers render it separately (it is the integrator's D argument).
// A nil ConstField and an empty ConstantFieldSpec are rendered differently on purpose.
// radicalReading belongs to the caller. nestedTowerForWrapper checks it even on a plan hit,
// before looking up a curve result. The algebraic call itself never reads it.
func sigWriteDifferentialField(b *strings.Builder, f *DifferentialField) {
	if f == nil {
		b.WriteByte('~')
		return
	}
	b.WriteString("Fld{base=")
	b.WriteString(strconv.Quote(f.BaseVar))
	// TopLevelRequest is not part of the field's mathematics, but the algebraic bridge's genus-0
	// restore (restoreGenusZeroPriorForBridge) reads it: on the top-level field a verified pullback
	// is replaced by the generic pipeline's outcome, on any other field it is returned. Two calls
	// that differ only in the flag therefore get different results and must not share an entry
	// (Ferratica-v33p).
	// AdjoinDependentPrimitivesForZeroTest changes what AddPrimitiveExtension accepts, so it is keyed too
	// (Ferratica-egnyy); only zero-test builders set it.
	// FreeParameters decides which constants the structure-theorem refuter may read as independent
	// (rde_structure_refutation.go), so two fields that differ only there can get different Risch DE
	// verdicts (Ferratica-jxnaf).
	// secondPresentation stops the wrapper's second-presentation stage on the field that stage built
	// (curve_presentation_hook.go). The stage runs after the memoized call, not inside it, but the
	// integrator can come back to the wrapper on the field it was given, and there the flag decides
	// whether the stage acts. Two fields that differ only in the flag therefore do not share an
	// entry (Ferratica-kxyhr).
	fmt.Fprintf(b, ";params=%q", f.FreeParameters.Declared())
	fmt.Fprintf(b, ";canon=%t;top=%t;dep0=%t;second=%t;cf=", f.CanonicalConstantArithmetic, f.TopLevelRequest, f.AdjoinDependentPrimitivesForZeroTest, f.secondPresentation)
	if f.ConstField == nil {
		b.WriteByte('~')
	} else {
		b.WriteString("CF{var=")
		b.WriteString(strconv.Quote(f.ConstField.ConstVar))
		b.WriteString(";consts=[")
		for _, ac := range f.ConstField.AlgebraicConstants {
			sigWriteAlgebraicNumber(b, ac)
			b.WriteByte(';')
		}
		b.WriteString("];comb=")
		sigWritePolyMV(b, f.ConstField.CombinedMinPoly)
		b.WriteByte('}')
	}
	b.WriteString(";tower=[")
	for _, e := range f.Extensions {
		if e == nil {
			b.WriteString("~;")
			continue
		}
		b.WriteString("E(")
		b.WriteString(strconv.Quote(e.Var))
		fmt.Fprintf(b, ",type=%d,op=", int(e.Type))
		sigWriteRationalFunc(b, e.Operand)
		b.WriteString(",d=")
		sigWriteRationalFunc(b, e.Deriv)
		b.WriteString(",min=")
		sigWritePolyOverField(b, e.MinimalPoly)
		// An open placeholder's Deriv is not its derivative (Extension.OpenDerivative): a different tower.
		fmt.Fprintf(b, ",open=%t", e.OpenDerivative)
		b.WriteString(");")
	}
	b.WriteString("]}")
}

// --- deep copy ------------------------------------------------------------------------------
//
// The memo stores and returns copies that share NO mutable node with the original: new PolyMV /
// TermMV / RationalFunc / PolyOverField / TermOverField nodes, new big.Rat values, new slices and
// maps, new RealLogTerm / AlgebraicNumber structs. The package treats RationalFunc as immutable
// and no production code frees or rewrites polynomial nodes in place, so sharing would be safe
// today; copying makes the guarantee independent of that convention.
// TestCloneIntegrationResultDeep_* enumerate the struct fields by reflection, so adding a field
// to IntegrationResult, LogPart, ExpLogPart, RealLogTerm or AlgebraicNumber forces a decision here.

func cloneRatDeep(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	return new(big.Rat).Set(r)
}

func clonePolyMVDeep(p *PolyMV) *PolyMV {
	if p == nil {
		return nil
	}
	out := &PolyMV{Var: p.Var, Const: cloneRatDeep(p.Const)}
	tail := &out.Head
	for t := p.Head; t != nil; t = t.Next {
		nt := &TermMV{Coeff: clonePolyMVDeep(t.Coeff), Exp: t.Exp}
		*tail = nt
		tail = &nt.Next
	}
	return out
}

func cloneRationalFuncDeep(r *RationalFunc) *RationalFunc {
	if r == nil {
		return nil
	}
	// The copy is the same fraction, so it stays in lowest terms when the original is (Ferratica-ugvx).
	return &RationalFunc{Num: clonePolyMVDeep(r.Num), Den: clonePolyMVDeep(r.Den), reduced: r.reduced}
}

func clonePolyOverFieldDeep(p *PolyOverField) *PolyOverField {
	if p == nil {
		return nil
	}
	out := &PolyOverField{Var: p.Var, Const: cloneRationalFuncDeep(p.Const)}
	tail := &out.Head
	for t := p.Head; t != nil; t = t.Next {
		nt := &TermOverField{Coeff: cloneRationalFuncDeep(t.Coeff), Exp: t.Exp}
		*tail = nt
		tail = &nt.Next
	}
	return out
}

func cloneAlgebraicNumberDeep(a *AlgebraicNumber) *AlgebraicNumber {
	if a == nil {
		return nil
	}
	return &AlgebraicNumber{
		MinimalPoly: clonePolyMVDeep(a.MinimalPoly),
		Rep:         clonePolyMVDeep(a.Rep),
		RootIndex:   a.RootIndex,
	}
}

func cloneLogPartDeep(lp LogPart) LogPart {
	out := lp // IsArctan, ExplicitQuadratic, ExplicitRootPair, ExplicitRootPairConstantNorm
	out.CoeffPoly = clonePolyOverFieldDeep(lp.CoeffPoly)
	out.ArgPoly = clonePolyOverFieldDeep(lp.ArgPoly)
	out.RootCoeffPoly = clonePolyOverFieldDeep(lp.RootCoeffPoly)
	out.AlgebraicCoeff = cloneAlgebraicNumberDeep(lp.AlgebraicCoeff)
	return out
}

func cloneLogPartsDeep(in []LogPart) []LogPart {
	if in == nil {
		return nil
	}
	out := make([]LogPart, len(in))
	for i, lp := range in {
		out[i] = cloneLogPartDeep(lp)
	}
	return out
}

func cloneRealLogTermsDeep(in []*RealLogTerm) []*RealLogTerm {
	if in == nil {
		return nil
	}
	out := make([]*RealLogTerm, len(in))
	for i, t := range in {
		if t == nil {
			continue
		}
		c := *t // IsArctan, IsArcsin
		c.Coeff = cloneRationalFuncDeep(t.Coeff)
		c.Arg = cloneRationalFuncDeep(t.Arg)
		out[i] = &c
	}
	return out
}

// cloneIntegrationResultDeep returns a copy of r that aliases nothing mutable of r, and ok=false
// when r cannot be copied faithfully: a result that carries Working* data (a preprocessing
// rewrite's own integrand and DifferentialField) is never memoized. A nil r copies to nil.
func cloneIntegrationResultDeep(r *IntegrationResult) (*IntegrationResult, bool) {
	if r == nil {
		return nil, true
	}
	if r.WorkingNum != nil || r.WorkingDen != nil || r.WorkingField != nil {
		return nil, false
	}
	// scalars: IsElementary, NonElementaryReason, NonElementarySemantics, NonElementaryByMixedLogCase, TrigArg,
	// CertifiedInFunctionField, residueCriterionProof. NonElementaryCertificate is shared: a certificate is immutable
	// once built (strings and an inner certificate that nothing mutates).
	out := *r
	out.RationalPartNum = clonePolyOverFieldDeep(r.RationalPartNum)
	out.RationalPartDen = clonePolyOverFieldDeep(r.RationalPartDen)
	out.LogParts = cloneLogPartsDeep(r.LogParts)
	if r.ExpLogParts != nil {
		out.ExpLogParts = make([]ExpLogPart, len(r.ExpLogParts))
		for i, e := range r.ExpLogParts {
			e.LogPart = cloneLogPartDeep(e.LogPart) // ExpPower, ExpVar are scalars
			out.ExpLogParts[i] = e
		}
	}
	out.RealLogParts = cloneRealLogTermsDeep(r.RealLogParts)
	out.ArctanParts = cloneRealLogTermsDeep(r.ArctanParts)
	out.NonElementaryPart = cloneRationalFuncDeep(r.NonElementaryPart)
	if r.VarSubstitutions != nil {
		out.VarSubstitutions = make(map[string]string, len(r.VarSubstitutions))
		for k, v := range r.VarSubstitutions {
			out.VarSubstitutions[k] = v
		}
	}
	return &out, true
}
