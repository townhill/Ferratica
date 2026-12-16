package polynomial

import (
	"strings"
	"testing"
)

func TestTanhSqrtRegression(t *testing.T) {
	// tanh(x) / sqrt(1 - tanh(x)^2)
	// Should be elementary. Ideally sinh(x) -> cosh(x).

	expr := "tanh(x) / sqrt(1 - tanh(x)^2)"
	tracer := NewConsoleTracer()

	res, err := IntegrateString(expr, "x", tracer)
	if err != nil {
		t.Fatalf("Integration failed: %v", err)
	}

	t.Logf("Result: %s", res)

	if IsNoElementaryAnswerOutput(res) {
		t.Errorf("Result is Non-elementary, fix failed.")
	}

	// We expect a result involving exp(x) or cosh(x)
	if !strings.Contains(res, "exp") && !strings.Contains(res, "osh") {
		t.Logf("Warning: Result might be incorrect form: %s", res)
	}
}
