package polynomial

import "testing"

func TestIntegrate_TanSqrtX(t *testing.T) {
	// Regression: this used to hang in the general Risch path.
	// We only assert termination and that the engine does not claim an elementary antiderivative.
	res, err := IntegrateString("tan(sqrt(x))", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if !noElementaryClaim("tan(sqrt(x))", res) { // a decline, or a certified dilogarithm answer (batch 22)
		t.Fatalf("expected no elementary antiderivative, got %q", res)
	}
}
