package polynomial_test

import (
	"strings"
	"testing"
	"time"

	_ "ferratica/algebraic"
	"ferratica/polynomial"
)

func TestIntegrateString_RadicalHyperbolicExpDoesNotRouteThroughEiVerifier(t *testing.T) {
	expr := "sqrt(1+exp(-x))/sinh(x)"

	done := make(chan struct{})
	var got string
	var err error
	go func() {
		defer close(done)
		got, err = polynomial.IntegrateString(expr, "x")
	}()

	select {
	case <-done:
	case <-time.After(polynomial.ParallelLoadTimeout(12 * time.Second)):
		t.Fatalf("IntegrateString(%q) timed out; radical-hyperbolic expressions must not enter speculative Ei verification", expr)
	}

	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if polynomial.IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) returned non-elementary; got %q", expr, got)
	}
	if strings.Contains(got, "Ei(") {
		t.Fatalf("IntegrateString(%q) returned an Ei candidate instead of the elementary logarithmic primitive: %q", expr, got)
	}
	if !strings.Contains(got, "log(") || !strings.Contains(got, "sqrt(exp(-x) + 1)") {
		t.Fatalf("IntegrateString(%q) = %q, want logarithmic primitive in sqrt(1+exp(-x))", expr, got)
	}

	verCh := make(chan *polynomial.VerificationResult, 1)
	go func() {
		verCh <- polynomial.VerifyByDifferentiation(expr, got, "x")
	}()

	var ver *polynomial.VerificationResult
	select {
	case ver = <-verCh:
	case <-time.After(polynomial.ParallelLoadTimeout(12 * time.Second)):
		t.Fatalf("VerifyByDifferentiation(%q, %q) timed out", expr, got)
	}
	if ver == nil || ver.IsSkipped() || !ver.Valid {
		t.Fatalf("VerifyByDifferentiation(%q, %q) failed: %+v", expr, got, ver)
	}
}
