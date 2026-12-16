package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateLogOverSqrt(t *testing.T) {
	out, err := IntegrateString("log(x)/sqrt(x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	clean := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(clean, "log(x)") || !strings.Contains(clean, "sqrt(x)") {
		t.Fatalf("expected log(x) and sqrt(x) in output, got: %s", out)
	}
	if !strings.Contains(clean, "-4*sqrt(x)") && !strings.Contains(clean, "+-4*sqrt(x)") {
		t.Fatalf("expected -4*sqrt(x) term in output, got: %s", out)
	}
}
