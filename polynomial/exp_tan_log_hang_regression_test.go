package polynomial

import (
	"strings"
	"testing"
	"time"
)

func mustIntegrateWithTimeoutAndTracer(t *testing.T, expr, variable string, d time.Duration) string {
	t.Helper()
	ch := make(chan string, 1)
	go func() {
		tracer := NewConsoleTracer()
		res, err := IntegrateString(expr, variable, tracer)
		if err != nil {
			ch <- "ERROR: " + err.Error()
			return
		}
		ch <- res
	}()
	select {
	case r := <-ch:
		return r
	case <-time.After(parallelLoadTimeout(d)):
		t.Errorf("TIMEOUT (%v) computing traced ∫%s d%s", parallelLoadTimeout(d), expr, variable)
		return "TIMEOUT"
	}
}

// Bronstein §5.9 and §5.12 reduce mixed hyperexponential coefficient-field
// problems to in-field RDE recognition in the smaller tower. These nearby
// exp(x)*tan(x)*log(x)^m families should therefore terminate quickly instead of
// looping in the coefficient-field solver.
func TestExpTanLogMixedTowerFamiliesTerminateQuickly(t *testing.T) {
	tests := []string{
		"exp(x)*tan(x)*log(x)",
		"exp(x)*tan(x)*(log(x)+1)",
		"exp(x)*tan(x)*log(x)^2",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got := mustIntegrateWithTimeout(t, expr, "x", 20*time.Second)
			if strings.Contains(got, "TIMEOUT") || strings.Contains(got, "ERROR") {
				t.Fatalf("IntegrateString(%q) failed: %q", expr, got)
			}
			if !IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want no elementary antiderivative (a decline)", expr, got)
			}
		})
	}
}

func TestExpTanLogMixedTowerTraceTerminatesQuickly(t *testing.T) {
	expr := "exp(x)*tan(x)*log(x)"
	got := mustIntegrateWithTimeoutAndTracer(t, expr, "x", 10*time.Second)
	if strings.Contains(got, "TIMEOUT") || strings.Contains(got, "ERROR") {
		t.Fatalf("traced IntegrateString(%q) failed: %q", expr, got)
	}
	if !IsNoElementaryAnswerOutput(got) {
		t.Fatalf("traced IntegrateString(%q) = %q, want no elementary antiderivative (a decline)", expr, got)
	}
}

// Bronstein §5.10 and §5.12 require nested hypertangent towers to descend to
// smaller coefficient-field problems. These pure nested trig compositions
// should therefore terminate quickly instead of looping in recursive
// coefficient matching or rewrite fallback paths.
func TestNestedTrigTowerFamiliesTerminateQuickly(t *testing.T) {
	tests := []string{
		"sin(cos(tan(x)))",
		"cos(sin(tan(x)))",
		"sin(cos(2*tan(x)))",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
			}
			if !IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want no elementary antiderivative (a decline)", expr, got)
			}
		})
	}
}

func TestNestedTrigTowerTraceTerminatesQuickly(t *testing.T) {
	expr := "sin(cos(tan(x)))"
	got, err := IntegrateString(expr, "x", NewConsoleTracer())
	if err != nil {
		t.Fatalf("traced IntegrateString(%q) returned error: %v", expr, err)
	}
	if !IsNoElementaryAnswerOutput(got) {
		t.Fatalf("traced IntegrateString(%q) = %q, want no elementary antiderivative (a decline)", expr, got)
	}
}
