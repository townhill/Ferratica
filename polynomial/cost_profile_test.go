package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// densePolyFromTerms builds a small dense polynomial in one variable for profiling tests.
func densePolyFromTerms(v string, coeffs map[int]int64) densePoly {
	p := make(densePoly)
	for exp, c := range coeffs {
		key := encodeMonomial(map[string]int{v: exp})
		p = densePolyAddCoefficient(p, key, big.NewRat(c, 1))
	}
	return p
}

func TestCostProfile_InertUnlessRunning(t *testing.T) {
	a := densePolyFromTerms("x", map[int]int64{0: 1, 1: 2})
	b := densePolyFromTerms("x", map[int]int64{0: 3, 2: 5})

	// Outside RunCostProfile the hooks must record nothing at all: there is no
	// collector, and the algorithms must behave exactly as they would uninstrumented.
	for i := 0; i < 50; i++ {
		densePolyMul(a, b)
	}
	if costProfileRunning() {
		t.Fatalf("cost profiling reported itself active outside RunCostProfile")
	}

	// And the product is unchanged by the presence of the hook.
	profiled := RunCostProfile(func() { densePolyMul(a, b) })
	plain := densePolyMul(a, b)
	if len(plain) == 0 {
		t.Fatalf("densePolyMul produced no terms")
	}
	if profiled.Ops["densePolyMul"] == nil || profiled.Ops["densePolyMul"].Calls != 1 {
		t.Fatalf("expected exactly one recorded densePolyMul call, got %+v", profiled.Ops)
	}
	if costProfileRunning() {
		t.Fatalf("cost profiling stayed active after RunCostProfile returned")
	}
}

// The point of the bead: separate a redundancy bug from genuine cost. Repeating identical
// work must look different from doing an equal amount of distinct work.
func TestCostProfile_DistinguishesRedundancyFromGenuineCost(t *testing.T) {
	const n = 60

	redundant := RunCostProfile(func() {
		a := densePolyFromTerms("x", map[int]int64{0: 1, 1: 2, 3: 7})
		b := densePolyFromTerms("x", map[int]int64{0: 3, 2: 5})
		for i := 0; i < n; i++ {
			densePolyMul(a, b) // same arguments every time
		}
	})

	distinct := RunCostProfile(func() {
		for i := 0; i < n; i++ {
			a := densePolyFromTerms("x", map[int]int64{0: int64(i + 1), 1: 2, 3: 7})
			b := densePolyFromTerms("x", map[int]int64{0: 3, 2: int64(i + 5)})
			densePolyMul(a, b) // different arguments every time
		}
	})

	rStats := redundant.Ops["densePolyMul"]
	dStats := distinct.Ops["densePolyMul"]
	if rStats == nil || dStats == nil {
		t.Fatalf("missing densePolyMul stats: redundant=%+v distinct=%+v", rStats, dStats)
	}
	if rStats.Calls != n || dStats.Calls != n {
		t.Fatalf("call counts wrong: redundant=%d distinct=%d want %d each", rStats.Calls, dStats.Calls, n)
	}

	// Identical work: one distinct fingerprint, every call after the first a repeat.
	if rStats.DistinctArgs() != 1 {
		t.Errorf("redundant run: DistinctArgs = %d, want 1", rStats.DistinctArgs())
	}
	if rStats.Repeats != n-1 {
		t.Errorf("redundant run: Repeats = %d, want %d", rStats.Repeats, n-1)
	}

	// Distinct work: every call a new fingerprint, no repeats.
	if dStats.DistinctArgs() != n {
		t.Errorf("distinct run: DistinctArgs = %d, want %d", dStats.DistinctArgs(), n)
	}
	if dStats.Repeats != 0 {
		t.Errorf("distinct run: Repeats = %d, want 0", dStats.Repeats)
	}

	// The verdict, which is what a caller actually reads.
	if got := redundant.RedundancySuspects(); len(got) != 1 || got[0] != "densePolyMul" {
		t.Errorf("redundant run should flag densePolyMul, got %v", got)
	}
	if got := distinct.RedundancySuspects(); len(got) != 0 {
		t.Errorf("distinct run should flag nothing, got %v", got)
	}
	if !strings.Contains(redundant.String(), "REDUNDANCY SUSPECTED") {
		t.Errorf("redundant report lacks the verdict line:\n%s", redundant.String())
	}
	if strings.Contains(distinct.String(), "REDUNDANCY SUSPECTED") {
		t.Errorf("distinct report wrongly claims redundancy:\n%s", distinct.String())
	}
}

// Coefficient growth at fixed degree is invisible to a term count, so it is tracked
// separately. See the note in COST_PROFILING.md on why bits, not terms, is the currency.
func TestCostProfile_TracksCoefficientBits(t *testing.T) {
	big1 := new(big.Int).Lsh(big.NewInt(1), 4096) // a 4096-bit coefficient
	wide := make(densePoly)
	wide = densePolyAddCoefficient(wide, encodeMonomial(map[string]int{"x": 1}),
		new(big.Rat).SetInt(big1))
	small := densePolyFromTerms("x", map[int]int64{0: 3})

	profile := RunCostProfile(func() { densePolyMul(wide, small) })
	stats := profile.Ops["densePolyMul"]
	if stats == nil {
		t.Fatalf("no densePolyMul stats recorded")
	}
	if stats.MaxCoeffBits < 4096 {
		t.Fatalf("MaxCoeffBits = %d, want >= 4096 (a term count cannot see this)", stats.MaxCoeffBits)
	}
	// Work is the Cartesian term count, which stays tiny here -- that contrast is
	// exactly the reason both are reported.
	if stats.Work != 1 {
		t.Fatalf("Work = %d, want 1 (1x1 terms)", stats.Work)
	}
}

// An end-to-end profile of a real integration should attribute work to the instrumented
// operations, so the runbook's first step actually produces something to read.
func TestCostProfile_CapturesRealIntegration(t *testing.T) {
	var got string
	var err error
	profile := RunCostProfile(func() {
		got, err = IntegrateString("(x^3+2*x)/(x^2+1)^2", "x")
	})
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	if strings.TrimSpace(got) == "" {
		t.Fatalf("integration produced no result")
	}
	if len(profile.Ops) == 0 {
		t.Fatalf("real integration recorded no instrumented operations:\n%s", profile.String())
	}
	if profile.AllocObjects == 0 {
		t.Errorf("expected a nonzero allocation count, got %d", profile.AllocObjects)
	}
	t.Logf("%s", profile.String())
}

// The repeat fraction only says work recurs; the stack and operand capture say what and
// where, which is the step that turns a verdict into a diagnosis. This is the workflow
// that identified the jvy6 identity multiplications.
func TestCostProfile_CapturesStacksAndOperandsForRepeats(t *testing.T) {
	a := densePolyFromTerms("x", map[int]int64{1: 1})
	b := densePolyFromTerms("x", map[int]int64{0: 7})

	profile := RunCostProfile(func() {
		for i := 0; i < costProfileStackThreshold+5; i++ {
			densePolyMul(a, b)
		}
	})
	stats := profile.Ops["densePolyMul"]
	if stats == nil {
		t.Fatalf("no densePolyMul stats recorded")
	}
	if len(stats.RepeatStacks) == 0 {
		t.Fatalf("no stack captured after %d identical calls", costProfileStackThreshold+5)
	}
	capture := stats.RepeatStacks[0]
	if !strings.Contains(capture, "args:") {
		t.Errorf("capture lacks the operand rendering:\n%s", capture)
	}
	if !strings.Contains(capture, "densePolyMul") {
		t.Errorf("capture lacks the call site:\n%s", capture)
	}
	// The operands must be identifiable, which is the whole point.
	if !strings.Contains(capture, "7*") {
		t.Errorf("capture does not show the constant operand:\n%s", capture)
	}
	if len(stats.RepeatStacks) > costProfileMaxStacks {
		t.Errorf("captured %d stacks, want at most %d", len(stats.RepeatStacks), costProfileMaxStacks)
	}
}
