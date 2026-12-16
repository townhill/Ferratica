package polynomial

import "testing"

func TestSimplifyString_ExactFactorCancellationAcrossCompositeTerm(t *testing.T) {
	expr := "(1/(x+1))*exp(x*exp(x))*(x+1)*exp(x)"
	got, err := SimplifyString(expr, "x")
	if err != nil {
		t.Fatalf("SimplifyString failed: %v", err)
	}
	if got != "exp(x*exp(x))*exp(x)" {
		t.Fatalf("expected exact factor cancellation, got %q", got)
	}
}
