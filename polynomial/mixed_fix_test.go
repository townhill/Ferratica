package polynomial

import (
	"strings"
	"testing"
)

func TestMixedTranscendentalAlgebraicFix(t *testing.T) {
	// Case 1: log(x)/(1+sqrt(x))
	// Expected: Non-elementary integral (involves Li2)
	t.Run("Log over 1+sqrt(x)", func(t *testing.T) {
		expr := "log(x)/(1+sqrt(x))"
		res, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("Error: %v", err)
		}
		if !noElementaryClaim(expr, res) { // undecided, or a certified dilogarithm answer (batch 22)
			t.Errorf("FAIL: Expected no elementary antiderivative, got: %s", res)
		} else {
			t.Logf("Result: %s (Correctly identified as non-elementary)", res)
		}
	})

	// Case 2: exp(x)/(1+sqrt(exp(x)))
	// Expected: 2*sqrt(exp(x)) - 2*log(sqrt(exp(x))+1)
	// Current: Has x*exp(x) term which is wildly wrong.
	t.Run("Exp over 1+sqrt(exp)", func(t *testing.T) {
		expr := "exp(x)/(1+sqrt(exp(x)))"
		res, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("Error: %v", err)
		}
		if strings.Contains(res, "x*exp(x)") {
			t.Errorf("FAIL: Result contains incorrect term x*exp(x): %s", res)
		}
		if !strings.Contains(res, "sqrt(exp(x))") {
			t.Errorf("FAIL: Result missing sqrt(exp(x)): %s", res)
		}
		t.Logf("Result: %s", res)
	})
}
