package polynomial

import (
	"strings"
	"testing"
	"time"
)

func integrateStringUnderTimeout(t *testing.T, expr string, timeout time.Duration) string {
	t.Helper()
	ch := make(chan struct {
		res string
		err error
	}, 1)
	go func() {
		res, err := IntegrateString(expr, "x")
		ch <- struct {
			res string
			err error
		}{res: res, err: err}
	}()

	select {
	case out := <-ch:
		if out.err != nil {
			t.Fatalf("IntegrateString failed unexpectedly: %v", out.err)
		}
		return out.res
	case <-time.After(parallelLoadTimeout(timeout)):
		t.Fatalf("IntegrateString timed out after %v for %q", parallelLoadTimeout(timeout), expr)
		return ""
	}
}

func TestIntegrateString_ShiftedSinRatioDoesNotReturnX(t *testing.T) {
	got := integrateStringUnderTimeout(t, "sin(129*x)/sin(129*x+3)", 5*time.Second)

	if strings.TrimSpace(got) == "Non-elementary integral" {
		t.Fatalf("shifted sine ratio incorrectly classified as non-elementary: %q", got)
	}

	normalized := strings.ReplaceAll(strings.TrimSpace(got), " ", "")
	if normalized == "x" || normalized == "(x)" {
		t.Fatalf("shifted sine ratio incorrectly integrated as x: %q", got)
	}
}

func TestIntegrateString_ShiftedSinRatio_CanonicalPostSimplify(t *testing.T) {
	expr := "sin(129*x)/sin(129*x+3)"
	got := integrateStringUnderTimeout(t, expr, 5*time.Second)

	if strings.Contains(got, "Σ_") || strings.Contains(got, "u2_c") {
		t.Fatalf("expected post-simplified closed form, got unresolved algebraic sum: %q", got)
	}
	if !strings.Contains(got, "cos(3)") {
		t.Fatalf("expected compact cos(3) term in result, got: %q", got)
	}
	if !strings.Contains(strings.ReplaceAll(got, " ", ""), "log(sin(129*x+3))") {
		t.Fatalf("expected compact log(sin(129*x+3)) term in result, got: %q", got)
	}

	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		if ver == nil {
			t.Fatalf("verification failed: nil verification result")
		}
		t.Fatalf("verification failed: %s", ver.Details)
	}
}

func TestIntegrateString_ShiftedSinRatio_NonZeroNumeratorOffsetPostSimplify(t *testing.T) {
	expr := "sin(7*x+2)/sin(7*x+5)"
	got := integrateStringUnderTimeout(t, expr, 5*time.Second)

	if strings.Contains(got, "Σ_") || strings.Contains(got, "u2_c") {
		t.Fatalf("expected post-simplified closed form, got unresolved algebraic sum: %q", got)
	}
	if !strings.Contains(got, "cos(3)") {
		t.Fatalf("expected delta-angle cos term in result, got: %q", got)
	}
	if !strings.Contains(strings.ReplaceAll(got, " ", ""), "log(sin(7*x+5))") {
		t.Fatalf("expected denominator-angle log term in result, got: %q", got)
	}

	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		if ver == nil {
			t.Fatalf("verification failed: nil verification result")
		}
		t.Fatalf("verification failed: %s", ver.Details)
	}
}
