package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-6nbz4: the hand-off of nested_tower_hook.go with a stub in place of the mixed-case
// integrator (the real one lives in the algebraic package and is exercised end to end there). What is
// pinned here is the bookkeeping around the call: what counts as decided, the per-request memo, and the
// budget of undecided calls.

// nestedTowerStubIntegrator counts its calls and answers as told: a decline, or a result on the curve.
type nestedTowerStubIntegrator struct {
	calls  int
	answer func(curveVar string) *IntegrationResult
}

func (s *nestedTowerStubIntegrator) integrate(_, _, _ *PolyOverField, _, curveVar string, _ *DiffOperator, _ *DifferentialField, _ Tracer) (*IntegrationResult, bool) {
	s.calls++
	if s.answer == nil {
		return nil, false
	}
	res := s.answer(curveVar)
	return res, res != nil
}

// register installs the stub for the test and restores whatever was registered before.
func (s *nestedTowerStubIntegrator) register(t *testing.T) {
	t.Helper()
	previous := getMixedTowerIntegrator()
	RegisterMixedTowerIntegrator(s.integrate)
	t.Cleanup(func() { RegisterMixedTowerIntegrator(previous) })
}

// nestedTowerHookCall is one call of the stage on integrand*x^k over the tower of expr's field.
type nestedTowerHookCase struct {
	t         *testing.T
	field     *DifferentialField
	rep       *nestedTowerRepresentation
	integrand *RationalFunc
}

func newNestedTowerHookCase(t *testing.T, expr string, withRequest bool, params ...string) *nestedTowerHookCase {
	t.Helper()
	field, integrand := nestedTowerTestField(t, expr, params...)
	field.radicalReading = settledRadicalReadingForTest(true, "")
	if withRequest {
		field.routeWork = newIntegrationRouteWork()
	}
	plan := nestedTowerPlanFor(field)
	if plan.rep == nil {
		t.Fatalf("%s: tower %s was declined: %s", expr, field.displayTower(), plan.why)
	}
	return &nestedTowerHookCase{t: t, field: field, rep: plan.rep, integrand: integrand}
}

// settledRadicalReadingForTest is a reading check that has already been decided. The hook tests build
// their fields directly, where the service would attach the check to the field it builds from the
// input (nested_tower_branch_reading.go).
func settledRadicalReadingForTest(ok bool, why string) *radicalReadingCheck {
	c := &radicalReadingCheck{ok: ok, why: why}
	c.once.Do(func() {})
	return c
}

func (c *nestedTowerHookCase) call(k int, tracer Tracer) (*IntegrationResult, bool) {
	c.t.Helper()
	f := c.integrand
	for i := 0; i < k; i++ {
		f = f.Mul(NewRationalFunc(NewPolyVar("x"), polyOne))
	}
	fNum, fDen := nestedTowerTestOverTop(c.t, c.rep, f)
	ext := c.field.GetExtension(c.rep.topVar())
	return integrateNestedTowerOnCurve(c.rep, fNum, fDen, ext, algebraicWrapperBaseVar(ext, c.field), c.field, tracer)
}

// nestedTowerCurveGenerator is the curve's generator as a certified rational part, the smallest
// result a stub can return that the transport has to write back in the tower's generators.
func nestedTowerCurveGenerator(curveVar string) *IntegrationResult {
	num, err := PolyMVToPolyOverFieldSafe(NewPolyVar(curveVar), curveVar)
	if err != nil {
		return nil
	}
	return &IntegrationResult{IsElementary: true, CertifiedInFunctionField: true,
		RationalPartNum: num, RationalPartDen: NewPolyOverFieldConst(rationalOne)}
}

// The base variable of the top curve is the algebraic generator below it, which is what sends the
// wrapper to this stage.
func TestNestedTowerWrapperBaseVarIsAlgebraic6nbz4(t *testing.T) {
	c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+log(x)))", false)
	ext := c.field.GetExtension(c.rep.topVar())
	base := c.field.GetExtension(algebraicWrapperBaseVar(ext, c.field))
	if base == nil || base.Type != ExtensionAlgebraic || base.Var != c.rep.block.gens[0].Var {
		t.Fatalf("base variable of %s is %+v, want the algebraic generator %s", ext.Var, base, c.rep.block.gens[0].Var)
	}
	if rep := nestedTowerForWrapper(c.field, "x", NoOpTracer{}); rep != nil {
		t.Fatalf("a transcendental base variable was sent to the tower stage")
	}
}

// Only a DECIDED result is handed back: an elementary one with the function-field certificate or a
// non-elementary one with a reason. The reason keeps its prefix and names the re-presentation.
func TestNestedTowerHookAcceptsOnlyDecidedResults6nbz4(t *testing.T) {
	const reason = "mixed case: the residues are not constants"
	for _, tc := range []struct {
		name    string
		answer  func(string) *IntegrationResult
		decided bool
	}{
		{"certified antiderivative", nestedTowerCurveGenerator, true},
		{"uncertified antiderivative", func(v string) *IntegrationResult {
			res := nestedTowerCurveGenerator(v)
			res.CertifiedInFunctionField = false
			return res
		}, false},
		{"verdict with its reason", func(string) *IntegrationResult {
			return &IntegrationResult{NonElementaryReason: reason}
		}, true},
		{"verdict without a reason", func(string) *IntegrationResult { return &IntegrationResult{} }, false},
		{"decline", nil, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+log(x)))", true)
			stub := &nestedTowerStubIntegrator{answer: tc.answer}
			stub.register(t)
			res, ok := c.call(0, NoOpTracer{})
			if ok != tc.decided || (res != nil) != tc.decided || stub.calls != 1 {
				t.Fatalf("decided=%v result=%v after %d call(s), want decided=%v after 1", ok, res, stub.calls, tc.decided)
			}
			if !tc.decided {
				return
			}
			if res.IsElementary {
				got, err := polyOverFieldToRationalFuncMultivariate(res.RationalPartNum)
				if err != nil || !res.CertifiedInFunctionField || got.String() != c.rep.topVar() {
					t.Fatalf("transported answer %v (err %v, certified %v), want the tower's top generator %s", got, err, res.CertifiedInFunctionField, c.rep.topVar())
				}
				return
			}
			if !strings.HasPrefix(res.NonElementaryReason, reason+"; proved on ") || !strings.Contains(res.NonElementaryReason, c.rep.minimalPoly.String()) {
				t.Fatalf("reason %q does not keep its prefix and name the curve", res.NonElementaryReason)
			}
		})
	}
}

// An integrand with a constant symbol does not reach the integrator at all (CLAUDE.md §7 override,
// nestedTowerConstantSymbols): the curve call is not bounded by the request's deadline. That is a
// decline, and it is not counted against the budget of undecided calls, since nothing ran.
//
// Behind that guard stands the rule for verdicts. A non-elementary verdict is a proof with every
// constant symbol as an indeterminate. It may be passed on for an integrand with a declared
// parameter, and not when the integrand carries a builder constant that is not known to take
// transcendental values only: log(x^2) - 2*log(x) is 0 for Re x > 0, where a term it multiplies
// vanishes whatever the proof says about it.
func TestNestedTowerHookDeclinesConstantSymbols6nbz4(t *testing.T) {
	const reason = "mixed case: no solution"
	for _, tc := range []struct {
		name, expr string
		params     []string
		symbols    int  // constant symbols of the integrand
		ruleAllows bool // the verdict rule, asked directly
	}{
		{"no constant", "sqrt(x+sqrt(x+log(x)))", nil, 0, true},
		{"declared parameter", "a*sqrt(x+sqrt(x+log(x)))", []string{"a"}, 1, true},
		// One transcendental constant is as good as a parameter (Lindemann, Ferratica-s180n); the hook still
		// declines it. A zero written as log(x^2)-2*log(x) is not.
		{"log(2)", "sqrt(x+sqrt(x+log(x)))/(log(x)-log(2))", nil, 1, true},
		{"log(x^2) - 2*log(x)", "sqrt(x+sqrt(x+log(x)))*(1+log(x^2)-2*log(x))", nil, 1, false},
		{"log(x^3) - 3*log(x)", "(x+sqrt(x+log(x)))^(1/3)*(x+log(x^3)-3*log(x))", nil, 1, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newNestedTowerHookCase(t, tc.expr, true, tc.params...)
			stub := &nestedTowerStubIntegrator{answer: func(string) *IntegrationResult {
				return &IntegrationResult{NonElementaryReason: reason}
			}}
			stub.register(t)
			fNum, fDen := nestedTowerTestOverTop(t, c.rep, c.integrand)
			if got := nestedTowerConstantSymbols(fNum, fDen, c.field); len(got) != tc.symbols {
				t.Fatalf("constant symbols %v, want %d", got, tc.symbols)
			}
			runs := tc.symbols == 0
			rec := newRecordingTracer(NoOpTracer{})
			res, ok := c.call(0, rec)
			if ok != runs || (res != nil) != runs || (stub.calls == 1) != runs {
				t.Fatalf("decided=%v result=%v after %d call(s), want the integrator called: %v", ok, res, stub.calls, runs)
			}
			if declines := c.field.routeWork.nestedTowerDeclines(); declines != 0 {
				t.Fatalf("%d undecided call(s) counted; a call that did not run is not one", declines)
			}
			ext := c.field.GetExtension(c.rep.topVar())
			early := nestedTowerForIntegrand(fNum, fDen, c.field, algebraicWrapperBaseVar(ext, c.field), rec)
			if (early != nil) != runs {
				t.Fatalf("the stage took the integrand before any plan: %v, want %v", early != nil, runs)
			}
			if !runs {
				steps := rec.recorded()
				if len(steps) == 0 || !strings.Contains(steps[len(steps)-1].description, "constant symbol") || !strings.Contains(steps[len(steps)-1].description, "not a statement about the integral") {
					t.Fatalf("the trace does not name the decline: %+v", steps)
				}
			}
			if blocked := mixedProofBlockedByConstants(c.field, fNum, fDen); (blocked == "") != tc.ruleAllows {
				t.Fatalf("constants rule on the calling field: %q, want allowed=%v", blocked, tc.ruleAllows)
			}
		})
	}
}

// The stage acts only on a field whose reading of the input's radicals is the branch-safe one
// (nested_tower_branch_reading.go). No record, a reading that failed, and a reading that differs are
// declines, each named in the trace; none of them is a verdict.
func TestNestedTowerStageNeedsTheBranchSafeReading6nbz4(t *testing.T) {
	for _, tc := range []struct {
		name    string
		reading *radicalReadingCheck
		acts    bool
		says    string
	}{
		{"the reading holds", settledRadicalReadingForTest(true, ""), true, "ONE curve"},
		{"no record", nil, false, "nothing records how the radicals"},
		{"the reading does not hold", settledRadicalReadingForTest(false, "a branch-safe build of the input gives a different tower"), false, "a different tower"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+log(x)))", true)
			c.field.radicalReading = tc.reading
			ext := c.field.GetExtension(c.rep.topVar())
			rec := newRecordingTracer(NoOpTracer{})
			rep := nestedTowerForWrapper(c.field, algebraicWrapperBaseVar(ext, c.field), rec)
			if (rep != nil) != tc.acts {
				t.Fatalf("the stage acts: %v, want %v", rep != nil, tc.acts)
			}
			steps := rec.recorded()
			if len(steps) != 1 || !strings.Contains(steps[0].description, tc.says) {
				t.Fatalf("trace %+v, want one step saying %q", steps, tc.says)
			}
			if !tc.acts && !strings.Contains(steps[0].description, "not a statement about the integral") {
				t.Fatalf("the decline is not marked as one: %s", steps[0].description)
			}
		})
	}
}

// Two builds within a request may produce the same field from different radical spellings.
// A cached plan must not vouch for the second reading.
func TestNestedTowerPlanRechecksCallerReading(t *testing.T) {
	for _, expr := range []string{"sqrt(x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+exp(x)))"} {
		c := newNestedTowerHookCase(t, expr, true)
		base := algebraicWrapperBaseVar(c.field.GetTopExtension(), c.field)
		if nestedTowerForWrapper(c.field, base, NoOpTracer{}) != c.rep {
			t.Fatalf("%s: expected the cached plan", expr)
		}
		other := *c.field
		other.radicalReading = settledRadicalReadingForTest(false, "different radical spelling")
		if nestedTowerPlanFor(&other).rep != c.rep {
			t.Fatalf("%s: the second caller did not share the plan", expr)
		}
		if nestedTowerForWrapper(&other, base, NoOpTracer{}) != nil {
			t.Fatalf("%s: the cached plan bypassed the second caller's reading", expr)
		}
	}
}

// The check itself: the core's reading against a branch-safe build of the same input. Equal readings
// hold; a build that fails, and a build that gives another tower, do not. It is decided once.
func TestRadicalReadingCheck6nbz4(t *testing.T) {
	build := func(expr string, branchSafe bool) (*FieldBuilder, *RationalFunc, error) {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", expr, errs)
		}
		builder := newIntegrationServiceBuilder(parsed, "x", nil)
		builder.SetBranchSafeRadicals(branchSafe)
		rf, err := builder.BuildNormalized(parsed)
		return builder, rf, err
	}
	const a = "(sqrt(x+log(x))-1/100)"
	for _, tc := range []struct {
		name, core, typed string
		holds             bool
	}{
		{"the same nested tower", "sqrt(x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+log(x)))", true},
		{"two powers of one base", a + "^(2/3)+" + a + "^(1/3)", a + "^(2/3)+" + a + "^(1/3)", true},
		{"another input", "sqrt(x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+exp(x)))", false},
		// One tower, the integrand written two ways: sqrt(u)^2 is u in the tower. The service
		// reduces it before the core's build, the build of the input as typed does not.
		{"a square of a root, reduced before the build",
			"sqrt(x+sqrt(x+log(x))) + (x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+log(x))) + sqrt(x+sqrt(x+log(x)))^2", true},
		{"another element of the same tower",
			"sqrt(x+sqrt(x+log(x))) + (x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+log(x))) + (x-sqrt(x+log(x)))", false},
		// (a^2)^(1/3) and a^(2/3) differ by a cube root of unity where the unwinding number of
		// 2*ln(a) is not 0 (Corless and Jeffrey 1996, Theorem 5(c), p.31).
		// the default builder gives the two one generator, the branch-safe builder one each.
		{"a root of a written power beside the 2/3 power", "(" + a + "^2)^(1/3)/" + a + "^(2/3)", "(" + a + "^2)^(1/3)/" + a + "^(2/3)", false},
		// Beside the cube root of the base each builder gives (a^2)^(1/3) a generator of its own.
		{"a root of a written power beside the root", "(" + a + "^2)^(1/3)*" + a + "^(1/3)", "(" + a + "^2)^(1/3)*" + a + "^(1/3)", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			core, rf, err := build(tc.core, false)
			if err != nil {
				t.Fatalf("build %s: %v", tc.core, err)
			}
			calls := 0
			check := newRadicalReadingCheck(core, rf, func() (*FieldBuilder, *RationalFunc, error) {
				calls++
				return build(tc.typed, true)
			})
			if check == nil {
				t.Fatalf("no check for the tower %s", core.Field.displayTower())
			}
			sameElement := func(p, q *RationalFunc) bool {
				plan := nestedTowerPlanFor(core.Field)
				return plan.rep != nil && plan.rep.sameTowerElement(p, q)
			}
			ok, why := check.holds(sameElement)
			again, _ := check.holds(sameElement)
			if ok != tc.holds || again != ok || calls != 1 || (why == "") != tc.holds {
				t.Fatalf("holds=%v (%q) after %d build(s), want %v after 1", ok, why, calls, tc.holds)
			}
		})
	}
	// A tower with no algebraic generator, or with no logarithm or exponential, cannot reach the
	// stage and gets no check.
	for _, expr := range []string{"sqrt(x+sqrt(x))", "x*log(x)"} {
		core, rf, err := build(expr, false)
		if err != nil {
			t.Fatalf("build %s: %v", expr, err)
		}
		if check := newRadicalReadingCheck(core, rf, func() (*FieldBuilder, *RationalFunc, error) { return build(expr, true) }); check != nil {
			t.Fatalf("%s: a check was made for a tower that cannot reach the stage", expr)
		}
	}
}

// Without the record of the field's parameters nothing is known about its constants, and no verdict
// is passed on.
func TestNestedTowerHookWithholdsVerdictWithoutConstantsRecord6nbz4(t *testing.T) {
	c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+log(x)))", true)
	c.rep.source.FreeParameters = nil
	num, den := nestedTowerTestOverTop(t, c.rep, c.integrand)
	if blocked := mixedProofBlockedByConstants(c.rep.source, num, den); !strings.Contains(blocked, "nothing is recorded") {
		t.Fatalf("constants rule without a parameter record: %q", blocked)
	}
}

// One request: the same integrand is integrated once, and after nestedTowerMaxDeclinedCurveCalls
// undecided calls the integrator is not called again. Decided calls are not counted.
func TestNestedTowerHookBudgetOfUndecidedCalls6nbz4(t *testing.T) {
	c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+exp(x)))", true)
	stub := &nestedTowerStubIntegrator{answer: nestedTowerCurveGenerator}
	stub.register(t)
	work := c.field.routeWork

	for k := 0; k < 3; k++ { // three different integrands, each decided
		if _, ok := c.call(k, NoOpTracer{}); !ok {
			t.Fatalf("integrand %d was not decided", k)
		}
	}
	if stub.calls != 3 || work.nestedTowerDeclines() != 0 {
		t.Fatalf("after three decided calls: %d integrator call(s), %d decline(s) counted", stub.calls, work.nestedTowerDeclines())
	}
	if _, ok := c.call(1, NoOpTracer{}); !ok || stub.calls != 3 {
		t.Fatalf("a repeated integrand was integrated again (%d calls)", stub.calls)
	}

	stub.answer = nil // from here on the integrator declines
	for i := 0; i < nestedTowerMaxDeclinedCurveCalls; i++ {
		if res, ok := c.call(10+i, NoOpTracer{}); ok || res != nil {
			t.Fatalf("a decline came back as a result: %+v", res)
		}
	}
	want := 3 + nestedTowerMaxDeclinedCurveCalls
	if stub.calls != want || work.nestedTowerDeclines() != nestedTowerMaxDeclinedCurveCalls {
		t.Fatalf("after the declines: %d integrator call(s), want %d; %d decline(s) counted", stub.calls, want, work.nestedTowerDeclines())
	}
	// The repeated undecided integrand is a memo hit, and a new one is past the budget: neither
	// reaches the integrator, and the trace says why the new one did not.
	if _, ok := c.call(10, NoOpTracer{}); ok || stub.calls != want {
		t.Fatalf("a repeated undecided integrand reached the integrator (%d calls)", stub.calls)
	}
	rec := newRecordingTracer(NoOpTracer{})
	if res, ok := c.call(20, rec); ok || res != nil || stub.calls != want {
		t.Fatalf("a new integrand past the budget reached the integrator (%d calls, result %+v)", stub.calls, res)
	}
	said := false
	for _, e := range rec.recorded() {
		said = said || (e.title == nestedTowerTraceTitle && strings.Contains(e.description, "nestedTowerMaxDeclinedCurveCalls"))
	}
	if !said {
		t.Fatalf("the trace does not say that the stage was skipped for its budget: %+v", rec.recorded())
	}
	// Past the budget the stage is silent about the integral: never a verdict.
	stub.answer = nestedTowerCurveGenerator
	if _, ok := c.call(30, NoOpTracer{}); ok || stub.calls != want {
		t.Fatalf("the stage ran again after its budget was spent (%d calls)", stub.calls)
	}
}

// The wrapper's compositum hang guard returns before the stage for three nested square roots (degrees
// 2*2*2 = 8) and for towers with two cube-root generators. It is silent itself, so the stage says in
// the trace that it was not reached, with what its own scope test finds: the tower of degree 8 is in
// scope, and a tower past the degree cap is named as such. A field the guard stops whose base variable
// is not algebraic (two radicals of x) is not this stage's business and gets no step.
func TestNestedTowerHangGuardDeclineIsTraced6nbz4(t *testing.T) {
	for _, tc := range []struct {
		name, expr string
		want       []string
	}{
		{"degree 8, in scope", "sqrt(x+sqrt(x+sqrt(x+log(x))))",
			[]string{"hang guard", "was not reached", "scope test accepts this tower (one curve of degree 8", "not a statement about the integral"}},
		{"past the degree cap", "sqrt(x+sqrt(x+sqrt(x+sqrt(x+exp(x)))))",
			[]string{"hang guard", "was not reached", "scope test declines this tower as well", "nestedTowerMaxDegree"}},
		{"radicals of x only", "sqrt(1+x^3)*sqrt(1-2*x+x^5)", nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			field, _ := nestedTowerTestField(t, tc.expr)
			numRadicals, model, tooLarge := compositumRadicalModelTooLarge(field)
			if !tooLarge {
				t.Fatalf("%s: the hang guard does not stop the tower %s", tc.expr, field.displayTower())
			}
			top := field.Extensions[len(field.Extensions)-1]
			rec := newRecordingTracer(NoOpTracer{})
			traceNestedTowerBehindHangGuard(top, field, numRadicals, model, rec)
			steps := rec.recorded()
			if tc.want == nil {
				if len(steps) != 0 {
					t.Fatalf("a field without a nested tower got a step: %+v", steps)
				}
				return
			}
			if len(steps) != 1 || steps[0].title != nestedTowerTraceTitle {
				t.Fatalf("want one %q step, got %+v", nestedTowerTraceTitle, steps)
			}
			for _, want := range tc.want {
				if !strings.Contains(steps[0].description, want) {
					t.Fatalf("the step does not say %q: %s", want, steps[0].description)
				}
			}
		})
	}
	// Malformed inputs are ignored, never a panic.
	traceNestedTowerBehindHangGuard(nil, nil, 0, 0, nil)
	traceNestedTowerBehindHangGuard(&Extension{Var: "y"}, nil, 0, 0, NoOpTracer{})
}

// The stage runs AHEAD of the wrapper's compositum hang guard for a tower whose curve has degree at
// most nestedTowerMaxDegreeAheadOfHangGuard, and only for such a tower. A decided result is returned
// in place of the guard's decline; an undecided call leaves the guard's decline in place and does not
// claim that the stage was not reached. A larger tower is not handed to the integrator at all.
func TestNestedTowerStageAheadOfHangGuard6nbz4(t *testing.T) {
	for _, tc := range []struct {
		name, expr string
		runs       bool
	}{
		{"cube root over a square root, degree 6", "(x+sqrt(x+log(x)))^(1/3)", true},
		{"square root over a cube root, degree 6", "sqrt(x+(x+exp(x))^(1/3))", true},
		{"three square roots, degree 8", "sqrt(x+sqrt(x+sqrt(x+log(x))))", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := newNestedTowerHookCase(t, tc.expr, true)
			numRadicals, model, tooLarge := compositumRadicalModelTooLarge(c.field)
			if !tooLarge {
				t.Fatalf("the hang guard does not stop the tower %s", c.field.displayTower())
			}
			if within := c.rep.degree() <= nestedTowerMaxDegreeAheadOfHangGuard; within != tc.runs {
				t.Fatalf("curve of degree %d: within the bound %v, want %v", c.rep.degree(), within, tc.runs)
			}
			ext := c.field.GetExtension(c.rep.topVar())
			fNum, fDen := nestedTowerTestOverTop(t, c.rep, c.integrand)
			call := func(stub *nestedTowerStubIntegrator) (*IntegrationResult, bool, []recordedTraceEvent) {
				stub.register(t)
				c.field.routeWork = newIntegrationRouteWork() // a fresh request: no memo, no spent budget
				rec := newRecordingTracer(NoOpTracer{})
				res, ok := decideNestedTowerAheadOfHangGuard(fNum, fDen, ext, c.field, numRadicals, model, rec)
				return res, ok, rec.recorded()
			}
			notReached := func(steps []recordedTraceEvent) bool {
				for _, step := range steps {
					if strings.Contains(step.description, "was not reached") {
						return true
					}
				}
				return false
			}

			decided := &nestedTowerStubIntegrator{answer: nestedTowerCurveGenerator}
			res, ok, steps := call(decided)
			if !tc.runs {
				if ok || res != nil || decided.calls != 0 {
					t.Fatalf("a tower past the bound reached the integrator: ok %v, %d call(s)", ok, decided.calls)
				}
				if !notReached(steps) || !strings.Contains(steps[len(steps)-1].description, "nestedTowerMaxDegreeAheadOfHangGuard") {
					t.Fatalf("the trace does not say that the guard kept the tower out: %+v", steps)
				}
				return
			}
			if !ok || res == nil || !res.IsElementary || !res.CertifiedInFunctionField || decided.calls != 1 {
				t.Fatalf("a decided result was not returned ahead of the guard: ok %v, result %+v, %d call(s)", ok, res, decided.calls)
			}

			declining := &nestedTowerStubIntegrator{}
			res, ok, steps = call(declining)
			if ok || res != nil || declining.calls != 1 {
				t.Fatalf("an undecided call came back as a result: ok %v, result %+v, %d call(s)", ok, res, declining.calls)
			}
			if notReached(steps) {
				t.Fatalf("the trace says the stage was not reached although it ran: %+v", steps)
			}
		})
	}

	// A compositum of radicals of x has no algebraic base variable: the stage does not look at it.
	field, _ := nestedTowerTestField(t, "sqrt(1+x^3)*sqrt(1-2*x+x^5)")
	numRadicals, model, tooLarge := compositumRadicalModelTooLarge(field)
	if !tooLarge {
		t.Fatalf("the hang guard does not stop the tower %s", field.displayTower())
	}
	stub := &nestedTowerStubIntegrator{answer: nestedTowerCurveGenerator}
	stub.register(t)
	one := NewPolyOverFieldConst(rationalOne)
	rec := newRecordingTracer(NoOpTracer{})
	top := field.Extensions[len(field.Extensions)-1]
	if res, ok := decideNestedTowerAheadOfHangGuard(one, one, top, field, numRadicals, model, rec); ok || res != nil || stub.calls != 0 || len(rec.recorded()) != 0 {
		t.Fatalf("a compositum of radicals of x was sent to the tower stage: ok %v, %d call(s), steps %+v", ok, stub.calls, rec.recorded())
	}
	// Malformed inputs are ignored, never a panic.
	if res, ok := decideNestedTowerAheadOfHangGuard(nil, nil, nil, nil, 0, 0, nil); ok || res != nil {
		t.Fatalf("a nil call was handled")
	}
}

// Without a request (a bare field, no route work) there is no memo and no budget: every call runs.
func TestNestedTowerHookWithoutRequestContext6nbz4(t *testing.T) {
	c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+log(x)))", false)
	stub := &nestedTowerStubIntegrator{}
	stub.register(t)
	for k := 0; k < 3; k++ {
		if res, ok := c.call(k%2, NoOpTracer{}); ok || res != nil {
			t.Fatalf("a decline came back as a result: %+v", res)
		}
	}
	if stub.calls != 3 {
		t.Fatalf("%d integrator call(s), want 3", stub.calls)
	}
}

// No integrator registered (the algebraic package not linked): the stage declines and says so.
func TestNestedTowerHookWithoutIntegrator6nbz4(t *testing.T) {
	c := newNestedTowerHookCase(t, "sqrt(x+sqrt(x+log(x)))", true)
	previous := getMixedTowerIntegrator()
	RegisterMixedTowerIntegrator(nil)
	t.Cleanup(func() { RegisterMixedTowerIntegrator(previous) })
	if res, ok := c.call(0, NoOpTracer{}); ok || res != nil {
		t.Fatalf("a result without an integrator: %+v", res)
	}
}
