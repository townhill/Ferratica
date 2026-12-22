package polynomial

import (
	"strings"
	"testing"
)

func TestDefiniteIntegrateString_FiniteBoundsViaAntiderivative(t *testing.T) {
	got, err := DefiniteIntegrateString("x", "x", "-2", "17/5")
	if err != nil {
		t.Fatalf("DefiniteIntegrateString returned error: %v", err)
	}
	if got != "189/50" {
		t.Fatalf("expected 189/50, got %q", got)
	}
}

func TestDefiniteIntegrateString_FiniteDecimalBoundsViaAntiderivative(t *testing.T) {
	got, err := DefiniteIntegrateString("x", "x", "-2", "3.4")
	if err != nil {
		t.Fatalf("DefiniteIntegrateString returned error: %v", err)
	}
	if got != "189/50" {
		t.Fatalf("expected 189/50 from decimal bounds, got %q", got)
	}
}

func TestDefiniteIntegrateReportWithTraceFiniteBounds(t *testing.T) {
	tracer := NewStructuredTracer("x")
	report, err := DefiniteIntegrateReportWithTrace("x", "x", "-2", "17/5", tracer)
	if err != nil {
		t.Fatalf("DefiniteIntegrateReportWithTrace returned error: %v", err)
	}
	if report.Value != "189/50" {
		t.Fatalf("expected 189/50, got %q", report.Value)
	}
	entries := structuredTraceEntries(tracer)
	if len(entries) == 0 {
		t.Fatalf("expected trace entries")
	}
	foundDifference := false
	for _, entry := range entries {
		if entry.Type == IntegrationTraceStep && entry.Title == "Difference" {
			foundDifference = true
			break
		}
	}
	if !foundDifference {
		t.Fatalf("expected Difference step in trace: %+v", entries)
	}
}

func TestDefiniteIntegrateString_UsesFullFallbackEngine(t *testing.T) {
	got, err := DefiniteIntegrateString("x^2", "x", "0", "2")
	if err != nil {
		t.Fatalf("DefiniteIntegrateString returned error: %v", err)
	}
	if got != "8/3" {
		t.Fatalf("expected 8/3, got %q", got)
	}
}

func TestDefiniteIntegrateAliasRejectsSingularFTCFallback(t *testing.T) {
	cases := []struct {
		name  string
		expr  string
		lower string
		upper string
	}{
		{name: "interior pole", expr: "1/x", lower: "-1", upper: "1"},
		{name: "endpoint pole", expr: "1/x", lower: "0", upper: "1"},
		{name: "affine interior pole", expr: "1/(x-1/2)", lower: "0", upper: "1"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := DefiniteIntegrateAliasString(tc.expr, "x", tc.lower, tc.upper)
			if err == nil {
				t.Fatalf("expected singular fallback rejection for %s on [%s,%s]", tc.expr, tc.lower, tc.upper)
			}
			if !strings.Contains(err.Error(), "limit/singularity analysis") {
				t.Fatalf("expected limit/singularity error, got %v", err)
			}
		})
	}
}

func TestDefiniteIntegrateAliasRejectsNegativeInfinityBound(t *testing.T) {
	_, err := DefiniteIntegrateAliasString("x", "x", "-inf", "1")
	if err == nil {
		t.Fatalf("expected negative infinity bound rejection")
	}
	if !strings.Contains(err.Error(), "unsupported for these bounds") {
		t.Fatalf("expected unsupported-bound error, got %v", err)
	}
}

func TestIntegrationOutcomeStatusTextNilSafe(t *testing.T) {
	if got := integrationOutcomeStatusText(nil); got != "<nil>" {
		t.Fatalf("expected nil status marker, got %q", got)
	}
	if got := integrationOutcomeStatusText(&IntegrationOutcome{Status: IntegrationStatusSuccess}); got != string(IntegrationStatusSuccess) {
		t.Fatalf("expected success status, got %q", got)
	}
}
