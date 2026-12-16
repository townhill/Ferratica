package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestIntegrateString_ExpOfExpFastPath(t *testing.T) {
	testCases := []string{
		"exp(exp(x))",
		"exp(exp(2*x+1))",
		"exp(exp(exp(x)))",
		"5*exp(exp(exp(2*x+1)))",
		"exp(x*exp(x))",
		"3*exp((2*x+1)*exp(5*x-3))",
	}

	for _, expr := range testCases {
		t.Run(expr, func(t *testing.T) {
			done := make(chan struct{})
			var got string
			var err error
			start := time.Now()

			go func() {
				defer close(done)
				got, err = IntegrateString(expr, "x")
			}()

			select {
			case <-done:
			case <-time.After(parallelLoadTimeout(3 * time.Second)):
				t.Fatalf("integration timed out for exp-of-exp regression: %s", expr)
			}

			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
			}
			if !strings.Contains(got, "Non-elementary integral") {
				t.Fatalf("expected fast non-elementary classification, got: %s", got)
			}

			elapsed := time.Since(start)
			if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
				t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
			}
		})
	}
}

func TestIntegrateString_AffineTimesExpOfAffineExp_DoesNotBreakElementaryDerivativeCase(t *testing.T) {
	expr := "(x+1)*exp(x)*exp(x*exp(x))"

	done := make(chan struct{})
	var got string
	var err error

	go func() {
		defer close(done)
		got, err = IntegrateString(expr, "x")
	}()

	select {
	case <-done:
	case <-time.After(parallelLoadTimeout(3 * time.Second)):
		t.Fatalf("integration timed out for derivative case: %s", expr)
	}

	if err != nil {
		t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary derivative case, got: %s", got)
	}
	if !strings.Contains(got, "exp(") {
		t.Fatalf("expected exponential antiderivative, got: %s", got)
	}
}
