package polynomial

import (
	"testing"
)

func TestIntegrateString_MultiLogExactDerivative_NotRejected(t *testing.T) {
	expr := "log(log(x))/((x+1)*log(x+1))+log(log(x+1))/(x*log(x))"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) unexpectedly rejected as non-elementary: %q", expr, got)
	}

	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		if ver == nil {
			t.Fatalf("VerifyByDifferentiation returned nil for %q -> %q", expr, got)
		}
		t.Fatalf("verification failed for %q -> %q: %s", expr, got, ver.Details)
	}
}
