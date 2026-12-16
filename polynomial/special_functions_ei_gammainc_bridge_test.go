package polynomial

import (
	"strings"
	"testing"
)

func TestEiGammaIncBridge_TraceAndPlainConsistency(t *testing.T) {
	plain, err := IntegrateString("exp(-x)/x", "x")
	if err != nil {
		t.Fatalf("plain integration failed: %v", err)
	}
	if !strings.Contains(plain, "Ei(") {
		t.Fatalf("plain output missing Ei canonical form: %q", plain)
	}

	traceRes, err := IntegrateString("exp(-x)/x", "x", NewConsoleTracer())
	if err != nil {
		t.Fatalf("trace integration failed: %v", err)
	}
	if traceRes != plain {
		t.Fatalf("trace/plain mismatch:\ntrace: %q\nplain: %q", traceRes, plain)
	}
}
