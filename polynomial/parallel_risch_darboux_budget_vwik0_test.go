package polynomial

import (
	"errors"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// Ferratica-vwik0: the degree-two searches of findSpecialsMV had no work meter and did not see
// the request's deadline, so over a tower with an irrational constant the lex Groebner basis of the
// coefficient system used up the whole time limit and no later route ran. Each search now runs on its own
// section of the phase-4 meter. A stopped search leaves specials out, and a smaller set S decides
// nothing (Bronstein Ch.10, pp.308-309).

// vwik0Stopped are integrands whose coefficient system the Groebner search does not finish: an irrational
// constant in the exponent, and a square root of the exponential.
var vwik0Stopped = []string{
	"(sqrt(3)*x-2)/sqrt((sqrt(12)-2*sqrt(3))*x^2+exp(sqrt(3)*x))", // the reported integral
	"(sqrt(2)*x-2)/sqrt((sqrt(8)-2*sqrt(2))*x^2+exp(sqrt(2)*x))",
	"(sqrt(5)*x-2)/sqrt((sqrt(20)-2*sqrt(5))*x^2+exp(sqrt(5)*x))",
	"x*sqrt(1+exp(sqrt(3)*x))",
	"x*sqrt(1+exp(sqrt(2)*x))",
	"x*sqrt(3+2*exp(sqrt(7)*x))",
}

// vwik0Field builds expr as the parallel Risch pipeline receives it, a radical of a number being a constant
// of the field (integrateStringAfterCore).
func vwik0Field(t *testing.T, expr string, params ...string) (*RationalFunc, *DifferentialField, *PolyMV) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("Parse(%q): %v", expr, errs[0])
	}
	b := NewFieldBuilderWithParams("x", params)
	b.SetPromoteNumericRadicalsToConstantField(true)
	rf, err := b.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(%q): %v", expr, err)
	}
	h := denDK(b.Field)
	if h == nil || h.IsZero() {
		t.Fatalf("%q: no den_D(K)", expr)
	}
	if _, monomial := sirrKF(b.Field); monomial {
		t.Fatalf("%q: a monomial tower, which never reaches findSpecialsMV", expr)
	}
	return rf, b.Field, h
}

func vwik0Strings(polys []*PolyMV) string {
	out := make([]string, len(polys))
	for i, p := range polys {
		out[i] = p.String()
	}
	sort.Strings(out)
	return strings.Join(out, ", ")
}

// The search that used to hang is stopped by its own limit, the work it did is on the phase-4 meter, and
// that meter has not tripped: the rest of phase 4 still runs. The bare generators are still in S.
func TestDarbouxSearchStopsWithinItsBudgetVwik0(t *testing.T) {
	for _, expr := range vwik0Stopped {
		t.Run(expr, func(t *testing.T) {
			_, field, h := vwik0Field(t, expr)
			if !field.HasAlgebraicConstants() {
				t.Fatalf("the irrational constant is not a constant of the field")
			}
			search := newFieldWorkMeter(darbouxSearchWorkBudget)
			degreeTwoGroebnerDarbouxSpecialsMV(field, h, orderedTowerVars(field), search)
			if search.err() == nil {
				t.Fatalf("the search finished after %d units: take another integrand", search.spentWork())
			}

			meter := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
			specials := findSpecialsMV(field, h, meter)
			if meter.err() != nil {
				t.Fatalf("stopping the search tripped the phase-4 meter: %v", meter.err())
			}
			if spent := meter.spentWork(); spent < darbouxSearchWorkBudget/2 || spent > 2*darbouxSearchWorkBudget {
				t.Fatalf("spent %d units, want the stopped search's work and at most the two limits of %d", spent, darbouxSearchWorkBudget)
			}
			if exp := field.Extensions[0].Var; !strings.Contains(", "+vwik0Strings(specials)+",", ", "+exp+",") {
				t.Fatalf("the special %s is missing from S = {%s}", exp, vwik0Strings(specials))
			}
		})
	}
}

// End to end. The integrand of the first three is (c*x-2)*exp(-c*x/2) with c = sqrt(n), because
// sqrt(4n) = 2*sqrt(n), and a route after the heuristic integrates it. Before the fix the search ran for about
// 400 s whatever the limit, and the command line, which abandons a request at its limit, printed "Undecided".
// The guard is no speed claim: a request takes 0.3 s, and one that is still running at twice its limit ignores it.
func TestRoutesAfterTheDarbouxSearchRunVwik0(t *testing.T) {
	for _, expr := range vwik0Stopped[:3] {
		t.Run(expr, func(t *testing.T) {
			limit := loadbudget.Scale(20 * time.Second)
			var o *IntegrationOutcome
			var err error
			done := make(chan struct{})
			go func() {
				defer close(done)
				o, err = IntegrateExpr(expr, "x", timeLimitOpts(limit))
			}()
			select {
			case <-done:
			case <-time.After(2 * limit):
				t.Fatalf("still running at twice the time limit of %v", limit)
			}
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: outcome %v, error %v", o, err)
			}
			if o.Status != IntegrationStatusSuccess {
				t.Fatalf("want an elementary antiderivative, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			answer, integrand := k4jxtParse(t, o.Formatted), k4jxtParse(t, expr)
			for _, x := range []complex128{0.3, 1.1, 2.4} {
				env := map[string]complex128{"x": x}
				got, err := cdEval(answer, "x", env)
				if err != nil {
					t.Fatalf("evaluating %s: %v", o.Formatted, err)
				}
				want, err := cdEval(integrand, "x", env)
				if err != nil {
					t.Fatalf("evaluating the integrand: %v", err)
				}
				if cmplx.Abs(got.d-want.v) > 1e-9*(1+cmplx.Abs(want.v)) {
					t.Fatalf("d/dx(%s) = %v at x=%v, want %v", o.Formatted, got.d, x, want.v)
				}
			}
		})
	}
}

// A search that finishes finds exactly what it finds without a limit, well inside the limit.
func TestDarbouxBudgetKeepsFinishedSearchesVwik0(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"(b*csch(c+d*x))^(3/2)", []string{"b", "c", "d"}}, // the dearest pair of searches in 6.6.2
		{"sqrt(c*ProductLog(a+b*x))", []string{"a", "b", "c"}},
		{"x*sqrt(arctan(a*x))", []string{"a"}},
		{"x*sqrt(1+exp(x))", nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			_, field, h := vwik0Field(t, tc.expr, tc.params...)
			limited := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
			got := vwik0Strings(findSpecialsMV(field, h, limited))
			t.Setenv("BL_PHASE4_DARBOUX_CAP", "0")
			free := newFieldWorkMeter(0)
			want := vwik0Strings(findSpecialsMV(field, h, free))
			if got != want {
				t.Fatalf("S = {%s} under the budget, {%s} without one", got, want)
			}
			if limited.spentWork() != free.spentWork() {
				t.Fatalf("the budget stopped a search: %d units, %d without it", limited.spentWork(), free.spentWork())
			}
			if spent := limited.spentWork(); spent <= 0 || spent > darbouxSearchWorkBudget/2 {
				t.Fatalf("the two searches spent %d units, want well inside the limit %d of each", spent, darbouxSearchWorkBudget)
			}
		})
	}
}

// RUBI 8.9, x^4/sqrt(c*ProductLog(a*x^2)): the search needs 4.2 million units to find the special x. It is
// stopped, and the direct test of the generators finds x at once, so S is the same.
func TestStoppedDarbouxSearchKeepsBareGeneratorsVwik0(t *testing.T) {
	_, field, h := vwik0Field(t, "x^4/sqrt(c*ProductLog(a*x^2))", "a", "c")
	search := newFieldWorkMeter(darbouxSearchWorkBudget)
	degreeTwoGroebnerDarbouxSpecialsMV(field, h, orderedTowerVars(field), search)
	if search.err() == nil {
		t.Fatalf("the search finished after %d units: take another integrand", search.spentWork())
	}
	got := vwik0Strings(findSpecialsMV(field, h, newFieldWorkMeter(parallelRischFieldSolveWorkBudget)))
	t.Setenv("BL_PHASE4_DARBOUX_CAP", "0")
	want := vwik0Strings(findSpecialsMV(field, h, newFieldWorkMeter(0)))
	if got != want || !strings.Contains(", "+want+",", ", x,") {
		t.Fatalf("S = {%s} under the budget, {%s} without one; want the same set, with x", got, want)
	}
}

// The extactic search is stopped in the same way, wherever its limit falls: what it returns is a part of
// what it finds with no limit.
func TestExtacticSearchStopsVwik0(t *testing.T) {
	_, field, h := vwik0Field(t, "(b*csch(c+d*x))^(3/2)", "b", "c", "d")
	ordered := orderedTowerVars(field)
	free := newFieldWorkMeter(0)
	all := map[string]bool{}
	for _, p := range degreeTwoExtacticDarbouxSpecialsMV(field, h, ordered, free) {
		all[p.String()] = true
	}
	if free.spentWork() <= 0 {
		t.Fatalf("the extactic search charged nothing")
	}
	for _, limit := range []int{1, free.spentWork() / 100, free.spentWork() / 10, free.spentWork() / 2, free.spentWork() - 1} {
		meter := newFieldWorkMeter(limit)
		got := degreeTwoExtacticDarbouxSpecialsMV(field, h, ordered, meter)
		if meter.err() == nil {
			t.Fatalf("limit %d of %d: the meter did not trip", limit, free.spentWork())
		}
		for _, p := range got {
			if !all[p.String()] {
				t.Fatalf("limit %d: the stopped search returned %s, which the full one does not find", limit, p)
			}
		}
	}
}

// A stopped search does not stop phase 4: here the search reaches its limit, and the ansatz with the specials
// at hand finds the antiderivative 2*(1+exp(c*x))^(3/2)/(3*c), c = sqrt(2) or sqrt(3).
func TestPhase4AnswersAfterStoppedSearchVwik0(t *testing.T) {
	for _, expr := range []string{
		"exp(sqrt(2)*x)*sqrt(1+exp(sqrt(2)*x))",
		"exp(sqrt(3)*x)*sqrt(1+exp(sqrt(3)*x))",
	} {
		f, field, _ := vwik0Field(t, expr)
		meter := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
		v, _, ok := tryParallelIntegratePhase4Metered(f, field, meter)
		if meter.spentWork() < darbouxSearchWorkBudget/2 {
			t.Fatalf("%q: %d units spent, so the search was not stopped: take another integrand", expr, meter.spentWork())
		}
		if !ok || v == nil || meter.err() != nil {
			t.Fatalf("%q: phase 4 declined after a stopped search (meter: %v)", expr, meter.err())
		}
		if residual := f.Sub(field.DerivOp.DerivRationalFunc(v)); !IsZeroInField(residual, field) {
			t.Fatalf("%q: D(%s) is not the integrand", expr, v)
		}
	}
}

// Both searches poll the deadline. An expired one ends them at their first step and phase 4 declines, also for
// an integrand that it answers in time: it does not run on with a set S that the request's time cut short.
func TestDarbouxSearchHonoursDeadlineVwik0(t *testing.T) {
	_, field, h := vwik0Field(t, vwik0Stopped[0])
	searches := map[string]func(*DifferentialField, *PolyMV, []string, *fieldWorkMeter) []*PolyMV{
		"groebner": degreeTwoGroebnerDarbouxSpecialsMV,
		"extactic": degreeTwoExtacticDarbouxSpecialsMV,
	}
	for name, search := range searches {
		whole := newFieldWorkMeter(parallelRischFieldSolveWorkBudget)
		whole.deadline = time.Now().Add(-time.Second)
		section := whole.section(darbouxSearchWorkBudget)
		search(field, h, orderedTowerVars(field), section)
		if !section.timedOut() || !whole.timedOut() {
			t.Fatalf("%s: an expired deadline did not stop the search (section %v, whole %v)", name, section.err(), whole.err())
		}
		if !errors.Is(section.err(), errIntegrationTimeLimit) {
			t.Fatalf("%s: %v does not say that the time limit stopped it", name, section.err())
		}
		if section.spentWork() > darbouxSearchWorkBudget/100 {
			t.Fatalf("%s: %d units after the deadline", name, section.spentWork())
		}
	}
	for _, expr := range []string{"exp(x)*sqrt(1+exp(x))", "log(x)*sqrt(1+log(x))/x", "1/(1+ProductLog(x))"} {
		f, field, _ := vwik0Field(t, expr)
		if _, _, ok := tryParallelIntegratePhase4(f, field, time.Time{}); !ok {
			t.Fatalf("%q: phase 4 does not answer it with no deadline: take another integrand", expr)
		}
		if v, logs, ok := tryParallelIntegratePhase4(f, field, time.Now().Add(-time.Second)); ok || v != nil || logs != nil {
			t.Fatalf("%q: phase 4 answered past its deadline: %v, %v", expr, v, logs)
		}
	}
}

// vwik0Systems are small polynomial systems for the metered Groebner basis: a zero-dimensional one, one with a
// curve of solutions, and an inconsistent one, whose basis is {1}.
func vwik0Systems() map[string][]*PolyMV {
	x, y, z := NewPolyVar("x"), NewPolyVar("y"), NewPolyVar("z")
	k := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }
	return map[string][]*PolyMV{
		"points": {
			x.Mul(x).Add(y.Mul(y)).Add(z.Mul(z)).Sub(k(4)),
			x.Mul(x).Add(y.Mul(y).Mul(k(2))).Sub(k(5)),
			x.Mul(z).Sub(k(1)),
		},
		"curve":        {x.Mul(y).Sub(z), y.Mul(z).Sub(x)},
		"inconsistent": {x.Mul(y).Sub(k(1)), x.Mul(x).Add(y), x.Add(y), y.Sub(k(3))},
	}
}

// With enough budget the metered basis is the unmetered one. With any smaller budget the result is the budget
// error and no basis: a partial basis, or "inconsistent", would be read as a statement about the system.
func TestMeteredGroebnerBasisVwik0(t *testing.T) {
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: []string{"x", "y", "z"}}
	for name, system := range vwik0Systems() {
		want, err := ReducedGroebnerBasis(system, order)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		meter := newFieldWorkMeter(0)
		got, err := reducedGroebnerBasisMetered(system, order, meter)
		if err != nil || vwik0Strings(got) != vwik0Strings(want) {
			t.Fatalf("%s: metered basis {%s} (%v), unmetered {%s}", name, vwik0Strings(got), err, vwik0Strings(want))
		}
		full := meter.spentWork()
		if full <= 0 {
			t.Fatalf("%s: nothing charged", name)
		}
		step := full/50 + 1
		for limit := 1; limit < full; limit += step {
			got, err := reducedGroebnerBasisMetered(system, order, newFieldWorkMeter(limit))
			if got != nil || !errors.Is(err, errPolynomialCoefficientWorkBudget) {
				t.Fatalf("%s: limit %d of %d gave {%s}, %v; want the budget error alone", name, limit, full, vwik0Strings(got), err)
			}
		}
	}
}

// The solvers of the coefficient system return no solutions when their basis is stopped. Over a field with
// algebraic constants the raw equations are a fallback for a failed basis, not for a stopped one.
func TestStoppedCoefficientSystemHasNoSolutionsVwik0(t *testing.T) {
	_, field, _ := vwik0Field(t, vwik0Stopped[0])
	u, v := NewPolyVar("u"), NewPolyVar("v")
	equations := []*PolyMV{u.Sub(polyOne), v.Sub(u)}
	unknowns := []string{"u", "v"}
	if got := solveAlgebraicPolynomialSystemByGroebner(equations, unknowns, field, 16, newFieldWorkMeter(0)); len(got) == 0 {
		t.Fatalf("no solution of u = 1, v = u without a limit")
	}
	if got := solveAlgebraicPolynomialSystemByGroebner(equations, unknowns, field, 16, newFieldWorkMeter(1)); got != nil {
		t.Fatalf("a stopped basis gave the solutions %v", got)
	}
	if got := solveRationalPolynomialSystemByGroebner(equations, unknowns, 16, newFieldWorkMeter(1)); got != nil {
		t.Fatalf("a stopped basis over Q gave the solutions %v", got)
	}
}

func TestFieldWorkMeterSectionVwik0(t *testing.T) {
	whole := newFieldWorkMeter(100)
	part := whole.section(30)
	if err := part.charge(20); err != nil {
		t.Fatalf("20 of 30: %v", err)
	}
	if whole.spentWork() != 20 {
		t.Fatalf("the whole accounts %d of the section's 20", whole.spentWork())
	}
	// A refused step is never carried out, whatever its estimate.
	if err := part.charge(int(^uint(0) >> 1)); !errors.Is(err, errPolynomialCoefficientWorkBudget) || part.timedOut() {
		t.Fatalf("over the section's limit: %v, timed out %v", err, part.timedOut())
	}
	if whole.err() != nil || whole.spentWork() != 20 {
		t.Fatalf("a refused step of the section reached the whole: %v, %d units", whole.err(), whole.spentWork())
	}
	// The whole's own limit stops a section that is inside its limit.
	next := whole.section(1000)
	if err := next.charge(81); err == nil || whole.err() == nil {
		t.Fatalf("101 of 100 in all: section %v, whole %v", err, whole.err())
	}
	// A product estimate that overflows an int is refused, not wrapped around to a small charge.
	const maxInt = int(^uint(0) >> 1)
	if err := newFieldWorkMeter(maxInt-1).chargeWeights(maxInt/2, 3); err == nil {
		t.Fatalf("an overflowing product estimate was accepted")
	}
	// No limit accounts only; a section of no meter stands alone.
	var none *fieldWorkMeter
	alone := none.section(5)
	if alone.charge(5) != nil || alone.charge(1) == nil {
		t.Fatalf("a section of a nil meter does not keep its own limit")
	}
	if free := none.section(0); free.charge(1<<40) != nil || free.spentWork() != 1<<40 {
		t.Fatalf("a section with no limit tripped or did not account")
	}
	if none.timedOut() || none.chargeWeights(3, 4) != nil || none.chargePolyMVs(polyOne) != nil {
		t.Fatalf("a nil meter is not a no-op")
	}
}

// The unknowns of the coefficient system are named after the cofactor's monomials, and their order is the lex
// order of its basis. It must not follow a map's iteration order: the work, and so whether a search is stopped,
// would differ from run to run.
func TestDarbouxSearchWorkIsDeterministicVwik0(t *testing.T) {
	_, field, h := vwik0Field(t, "(b*csch(c+d*x))^(3/2)", "b", "c", "d")
	first := 0
	for run := 0; run < 8; run++ {
		meter := newFieldWorkMeter(0)
		degreeTwoGroebnerDarbouxSpecialsMV(field, h, orderedTowerVars(field), meter)
		if run == 0 {
			first = meter.spentWork()
		}
		if meter.spentWork() != first || first == 0 {
			t.Fatalf("run %d spent %d units, the first %d", run, meter.spentWork(), first)
		}
	}
}
