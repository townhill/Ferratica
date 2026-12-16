package polynomial

import (
	"strings"
	"testing"
)

func TestM373ScalarToleranceAndStoppingData(t *testing.T) {
	tol, err := RootToleranceDataString("decimal", "6", 8)
	if err != nil {
		t.Fatalf("RootToleranceDataString returned error: %v", err)
	}
	if !strings.Contains(tol, "tolerance = 0.0000005") {
		t.Fatalf("unexpected tolerance output: %s", tol)
	}

	stop, err := SimpleIterationStoppingDataString("15/16", "5e-7", 8)
	if err != nil {
		t.Fatalf("SimpleIterationStoppingDataString returned error: %v", err)
	}
	if !strings.Contains(stop, "successive_iterate_tolerance = 0.00000003") {
		t.Fatalf("unexpected stopping output: %s", stop)
	}
}

func TestM373ScalarAddNxContractionAndRateData(t *testing.T) {
	add, err := AddNxIterationString("x^2-2", "1", "-2", 6, "1e-6", "5")
	if err != nil {
		t.Fatalf("AddNxIterationString returned error: %v", err)
	}
	for _, want := range []string{"method = M373 add-nx", "iterations = 5"} {
		if !strings.Contains(add, want) {
			t.Fatalf("add-nx output missing %q: %s", want, add)
		}
	}

	contract, err := ContractionIntervalDataString("x/2+1/4", "0", "1", 6)
	if err != nil {
		t.Fatalf("ContractionIntervalDataString returned error: %v", err)
	}
	if !strings.Contains(contract, "is_contraction = true") {
		t.Fatalf("unexpected contraction output: %s", contract)
	}

	rate, err := IterationRateDataString("x-(x^2-2)/(2*x)", "1.41421356237", 6)
	if err != nil {
		t.Fatalf("IterationRateDataString returned error: %v", err)
	}
	if !strings.Contains(rate, "local_order = at least quadratic") {
		t.Fatalf("unexpected rate output: %s", rate)
	}
}

// assertM373Fields fails unless out contains every wanted "field = value" line.
func assertM373Fields(t *testing.T, label, out string, want ...string) {
	t.Helper()
	for _, w := range want {
		if !strings.Contains(out, w) {
			t.Fatalf("%s: output missing %q:\n%s", label, w, out)
		}
	}
}

func TestM373ContractionIntervalProvesAffineSymbolically(t *testing.T) {
	// Non-affine maps whose g'' vanishes at a, (a+b)/2 and b. Sampling saw a
	// constant derivative; 6x^5-15x^4+10x^3 has g'(1/2) = 15/8.
	for _, g := range []string{"6*x^5-15*x^4+10*x^3", "x^3-3*x^2/2+x/2", "100*(x*(x-1)*(x-1/2))^2"} {
		if out, err := ContractionIntervalDataString(g, "0", "1", 6); err == nil {
			t.Fatalf("ContractionIntervalDataString(%s) certified a non-affine map:\n%s", g, out)
		}
	}
	cases := []struct {
		g, a, b string
		want    []string
	}{
		{"x/2+1/4", "0", "1", []string{"is_contraction = true"}},
		// Affine in disguise: (x+1)^2 - x^2 - 3x/2 = x/2 + 1 maps [0,2] into [1,2].
		{"(x+1)^2-x^2-3*x/2", "0", "2", []string{"lipschitz_bound = 0.5", "is_contraction = true"}},
		{"2*x", "0", "1", []string{"maps_interval_into_itself = false", "is_contraction = false"}},
		{"x/2+100", "0", "1", []string{"maps_interval_into_itself = false", "is_contraction = false"}},
	}
	for _, tc := range cases {
		out, err := ContractionIntervalDataString(tc.g, tc.a, tc.b, 6)
		if err != nil {
			t.Fatalf("ContractionIntervalDataString(%s) error: %v", tc.g, err)
		}
		assertM373Fields(t, tc.g, out, tc.want...)
	}
}

func TestM373IterationRateRequiresAnAttractingFixedPoint(t *testing.T) {
	// alpha must solve alpha = g(alpha): 2 + x^2 at 0 is not a fixed point.
	for _, tc := range []struct{ g, alpha string }{{"2+x^2", "0"}, {"x/2+1", "1"}, {"x-(x^2-2)/(2*x)", "1.4"}} {
		if out, err := IterationRateDataString(tc.g, tc.alpha, 6); err == nil {
			t.Fatalf("IterationRateDataString(%s, %s) reported a rate at a non-fixed point:\n%s", tc.g, tc.alpha, out)
		}
	}
	// |g'(alpha)| = 1: Theorem 3.3 does not decide.
	for _, g := range []string{"x+x^2", "-x", "sin(x)"} {
		if out, err := IterationRateDataString(g, "0", 6); err == nil {
			t.Fatalf("IterationRateDataString(%s, 0) decided the |g'| = 1 case:\n%s", g, out)
		}
	}
	cases := []struct {
		g, alpha string
		want     []string
	}{
		// Repelling: nearby iterates move away, so no local order exists.
		{"2*x", "0", []string{"status = proved_infeasible", "local_order = none"}},
		{"x^2", "1", []string{"status = proved_infeasible", "local_order = none"}},
		{"x/2", "0", []string{"status = proved_feasible", "local_order = linear"}},
		{"x^2", "0", []string{"status = proved_feasible", "local_order = at least quadratic"}},
		{"x-(x^2-2)/(2*x)", "1.41421356237", []string{"status = proved_feasible", "local_order = at least quadratic"}},
	}
	for _, tc := range cases {
		out, err := IterationRateDataString(tc.g, tc.alpha, 6)
		if err != nil {
			t.Fatalf("IterationRateDataString(%s, %s) error: %v", tc.g, tc.alpha, err)
		}
		assertM373Fields(t, tc.g+" at "+tc.alpha, out, tc.want...)
	}
}
