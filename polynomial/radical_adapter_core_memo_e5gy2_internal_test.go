package polynomial

import (
	"errors"
	"strings"
	"sync/atomic"
	"testing"
)

// Unit tests of the simple-radical adapter's memo entry point (Ferratica-e5gy2,
// algebraic_core_memo.go). The end-to-end test is radical_adapter_core_memo_e5gy2_test.go.

// e5gy2CountingIntegrator returns an integrator that counts its runs and returns a fresh result.
func e5gy2CountingIntegrator(calls *int32, err error) AlgebraicIntegrator {
	return func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		atomic.AddInt32(calls, 1)
		if err != nil {
			return nil, err
		}
		return freshMemoTestResult(), nil
	}
}

func e5gy2Inputs(t *testing.T) (num, den, minPoly *PolyOverField, D *DiffOperator) {
	t.Helper()
	num = mustBuildPolyOverFieldForTest(t, "x^4 + x^3 + x + 1", "y1")
	den = mustBuildPolyOverFieldForTest(t, "y1", "y1")
	minPoly = mustBuildPolyOverFieldForTest(t, "y1^2 - x^4 - x^3 - x - 1", "y1")
	D = &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}
	return num, den, minPoly, D
}

// TestMemoizedRadicalAdapterCallRunsOncePerRequestAndInputE5gy2: one request runs the integrator
// once per input; a second request, and a call with no request, run it again.
func TestMemoizedRadicalAdapterCallRunsOncePerRequestAndInputE5gy2(t *testing.T) {
	num, den, minPoly, D := e5gy2Inputs(t)
	var calls int32
	integrator := e5gy2CountingIntegrator(&calls, nil)

	work := newIntegrationRouteWork()
	for i := 0; i < 3; i++ {
		res, err := memoizedRadicalAdapterCall(work, integrator, num, den, minPoly, "x", "y1", D, nil)
		if err != nil || res == nil {
			t.Fatalf("call %d: (%v, %v)", i, res, err)
		}
	}
	if calls != 1 {
		t.Errorf("one request ran the integrator %d times on one input, want 1", calls)
	}
	if runs, hits := work.algebraicCoreTraffic(); runs != 1 || hits != 2 {
		t.Errorf("memo traffic runs=%d hits=%d, want 1 and 2", runs, hits)
	}

	if _, err := memoizedRadicalAdapterCall(newIntegrationRouteWork(), integrator, num, den, minPoly, "x", "y1", D, nil); err != nil || calls != 2 {
		t.Errorf("a second request reused the first one's entry (runs %d, err %v)", calls, err)
	}
	for i := 0; i < 2; i++ {
		if _, err := memoizedRadicalAdapterCall(nil, integrator, num, den, minPoly, "x", "y1", D, nil); err != nil {
			t.Fatal(err)
		}
	}
	if calls != 4 {
		t.Errorf("calls with no request context ran the integrator %d times in all, want 4 (never memoized)", calls)
	}
}

// TestMemoizedRadicalAdapterCallDistinguishesItsInputsE5gy2: a change in any input is a new entry,
// including the derivation and whether there is a field, which callAlgebraicIntegrator's key takes
// from the field and the adapter passes on its own.
func TestMemoizedRadicalAdapterCallDistinguishesItsInputsE5gy2(t *testing.T) {
	num, den, minPoly, D := e5gy2Inputs(t)
	otherNum := mustBuildPolyOverFieldForTest(t, "x + 1", "y1")
	otherMin := mustBuildPolyOverFieldForTest(t, "y1^2 - x^3 - 1", "y1")
	otherD := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "u": rationalOne}}
	field := NewDifferentialField("x")
	fieldOtherD := NewDifferentialField("x")
	fieldOtherD.DerivOp.VarDeriv["x"] = NewRationalFunc(NewPolyVar("x"), polyOne)

	var calls int32
	integrator := e5gy2CountingIntegrator(&calls, nil)
	work := newIntegrationRouteWork()
	type input struct {
		name            string
		num, den, min   *PolyOverField
		baseVar, extVar string
		D               *DiffOperator
		field           *DifferentialField
	}
	inputs := []input{
		{"base", num, den, minPoly, "x", "y1", D, nil},
		{"numerator", otherNum, den, minPoly, "x", "y1", D, nil},
		{"denominator", num, num, minPoly, "x", "y1", D, nil},
		{"minimal polynomial", num, den, otherMin, "x", "y1", D, nil},
		{"base variable", num, den, minPoly, "u", "y1", D, nil},
		{"extension variable", num, den, minPoly, "x", "y2", D, nil},
		{"derivation", num, den, minPoly, "x", "y1", otherD, nil},
		{"nil derivation", num, den, minPoly, "x", "y1", nil, nil},
		{"field", num, den, minPoly, "x", "y1", D, field},
		// Same D, same tower, another derivation ON THE FIELD: the integrator reads field.DerivOp
		// itself, and the field's rendering leaves it out (it is callAlgebraicIntegrator's D).
		{"derivation of the field", num, den, minPoly, "x", "y1", D, fieldOtherD},
	}
	for round := 0; round < 2; round++ {
		for _, in := range inputs {
			if _, err := memoizedRadicalAdapterCall(work, integrator, in.num, in.den, in.min, in.baseVar, in.extVar, in.D, in.field); err != nil {
				t.Fatalf("%s: %v", in.name, err)
			}
		}
	}
	if int(calls) != len(inputs) {
		t.Errorf("%d distinct inputs ran the integrator %d times over two rounds, want once each", len(inputs), calls)
	}
}

// TestMemoizedRadicalAdapterCallKeepsItsOwnNamespaceE5gy2: on identical inputs the adapter and
// callAlgebraicIntegrator do not share an entry (an adapter run records no trace to replay), and
// callAlgebraicIntegrator's key is what it was.
func TestMemoizedRadicalAdapterCallKeepsItsOwnNamespaceE5gy2(t *testing.T) {
	num, den, minPoly, _ := e5gy2Inputs(t)
	field := NewDifferentialField("x")
	if err := field.AddAlgebraicExtension(minPoly, "y1"); err != nil {
		t.Fatal(err)
	}
	ext := field.GetTopExtension()
	coreKey, ok := algebraicCoreMemoKey(num, den, ext, "x", field)
	if !ok || !strings.HasPrefix(coreKey, "algcore1|base=\"x\"|ext=\"y1\"|F=") {
		t.Fatalf("callAlgebraicIntegrator's key changed: ok=%v %.60q", ok, coreKey)
	}
	adapterKey, ok := algebraicIntegratorCallKey(radicalAdapterMemoNamespace, num, den, ext.MinimalPoly, "x", "y1", field.DerivOp, field)
	if !ok {
		t.Fatal("no adapter key")
	}
	if adapterKey == coreKey {
		t.Fatal("the adapter and callAlgebraicIntegrator share a key on identical inputs")
	}
	if strings.TrimPrefix(adapterKey, radicalAdapterMemoNamespace) != strings.TrimPrefix(coreKey, algebraicCoreMemoNamespace) {
		t.Error("the two keys differ in more than their namespace on identical inputs")
	}
}

// TestMemoizedRadicalAdapterCallMemoizesErrorsE5gy2: a decline is the same decline on a repeat,
// returned as the same error value without a second run.
func TestMemoizedRadicalAdapterCallMemoizesErrorsE5gy2(t *testing.T) {
	num, den, minPoly, D := e5gy2Inputs(t)
	var calls int32
	sentinel := errors.New("declined")
	integrator := e5gy2CountingIntegrator(&calls, sentinel)
	work := newIntegrationRouteWork()
	for i := 0; i < 2; i++ {
		res, err := memoizedRadicalAdapterCall(work, integrator, num, den, minPoly, "x", "y1", D, nil)
		if res != nil || !errors.Is(err, sentinel) {
			t.Fatalf("call %d: (%v, %v), want the integrator's error", i, res, err)
		}
	}
	if calls != 1 {
		t.Errorf("the integrator ran %d times for one declined input, want 1", calls)
	}
}

// TestRadicalAdapterEntriesDoNotTakeCoreSlotsE5gy2: the adapter has a table and a cap of its own.
// However many inputs it memoizes, callAlgebraicIntegrator keeps all of its slots, and the reverse.
func TestRadicalAdapterEntriesDoNotTakeCoreSlotsE5gy2(t *testing.T) {
	work := newIntegrationRouteWork()
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	key := func(prefix string, i int) string { return prefix + string(rune('A'+i/26)) + string(rune('a'+i%26)) }

	// Fill the adapter's table past its cap.
	for i := 0; i < algebraicCoreMemoMaxEntries+5; i++ {
		work.radicalAdapterOnce(key("adapter-", i), run)
	}
	// Every core key up to the cap is still memoized.
	for round := 0; round < 2; round++ {
		for i := 0; i < algebraicCoreMemoMaxEntries; i++ {
			_, _, hit, _ := work.algebraicCoreOnce(key("core-", i), run)
			if hit != (round == 1) {
				t.Fatalf("round %d, core key %d: hit=%v", round, i, hit)
			}
		}
	}
	// The adapter's first entries are memoized, the ones past its cap are not, and a full core
	// table did not evict any of them.
	if _, _, hit, _ := work.radicalAdapterOnce(key("adapter-", 0), run); !hit {
		t.Error("an adapter entry within the cap was not memoized")
	}
	if _, _, hit, _ := work.radicalAdapterOnce(key("adapter-", algebraicCoreMemoMaxEntries+1), run); hit {
		t.Error("an adapter entry past the cap was memoized")
	}
	// The same key string in the two tables is two entries.
	work2 := newIntegrationRouteWork()
	var calls2 int32
	run2 := memoRunner(freshMemoTestResult, nil, &calls2)
	work2.algebraicCoreOnce("same", run2)
	if _, _, hit, _ := work2.radicalAdapterOnce("same", run2); hit || calls2 != 2 {
		t.Errorf("the adapter hit a core entry (hit %v, runs %d)", hit, calls2)
	}
}
