package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestIntegrateString_K52b_NestedRadicalFastPath(t *testing.T) {
	BLRunBounded(t, "k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalFastPath", parallelLoadTimeout(120*time.Second))
}

func TestIntegrateString_K52b_NestedRadicalMonomialFastPath(t *testing.T) {
	BLRunBounded(t, "k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalMonomialFastPath", parallelLoadTimeout(120*time.Second))
}

func TestIntegrateString_K52b_NestedRadicalPolynomialFastPath(t *testing.T) {
	BLRunBounded(t, "k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalPolynomialFastPath", parallelLoadTimeout(120*time.Second))
}

func TestIntegrateString_K52b_NestedRadicalTimesSqrtFastPath(t *testing.T) {
	BLRunBounded(t, "k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalTimesSqrtFastPath", parallelLoadTimeout(120*time.Second))
}

func TestIntegrateString_K52b_NestedRadicalQuarticFastPath(t *testing.T) {
	BLRunBounded(t, "k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalQuarticFastPath", parallelLoadTimeout(120*time.Second))
}

// Ferratica-xfts: process isolation replaces the unjoined goroutine raced
// against time.After. The work is not interruptible, so an expiry used to leave it
// running beside every later test.
func init() {
	BLRegisterSubprocCase("k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalFastPath", func(t *testing.T) {
		var got string
		var err error

		start := time.Now()
		got, err = IntegrateString("1/sqrt(x + sqrt(x))", "x")

		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary result, got: %s", got)
		}
		if !strings.Contains(got, "sqrt") {
			t.Fatalf("expected nested-radical elementary form, got: %s", got)
		}

		elapsed := time.Since(start)
		if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
			t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
		}
	})
	BLRegisterSubprocCase("k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalMonomialFastPath", func(t *testing.T) {
		var got string
		var err error

		start := time.Now()
		got, err = IntegrateString("x/sqrt(x + sqrt(x))", "x")

		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary result, got: %s", got)
		}
		if strings.Contains(got, "log(1 + sqrt(x))") {
			t.Fatalf("expected nested-radical family output, not invalid logarithmic fallback: %s", got)
		}
		if !strings.Contains(got, "arcsinh") || !strings.Contains(got, "sqrt(sqrt(x))") {
			t.Fatalf("expected nested-radical monomial form, got: %s", got)
		}

		elapsed := time.Since(start)
		if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
			t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
		}
	})
	BLRegisterSubprocCase("k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalPolynomialFastPath", func(t *testing.T) {
		var got string
		var err error

		start := time.Now()
		got, err = IntegrateString("(x+1)/sqrt(x + sqrt(x))", "x")

		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary result, got: %s", got)
		}
		if !strings.Contains(got, "arcsinh") || !strings.Contains(got, "sqrt(sqrt(x))") {
			t.Fatalf("expected nested-radical polynomial form, got: %s", got)
		}
		if ver := VerifyByDifferentiation("(x+1)/sqrt(x + sqrt(x))", got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("verification failed for polynomial fast path: %#v", ver)
		}

		elapsed := time.Since(start)
		if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
			t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
		}
	})
	BLRegisterSubprocCase("k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalTimesSqrtFastPath", func(t *testing.T) {
		var got string
		var err error

		start := time.Now()
		got, err = IntegrateString("x*sqrt(x + sqrt(x))", "x")

		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary result, got: %s", got)
		}
		if !strings.Contains(got, "arcsinh") || !strings.Contains(got, "sqrt(sqrt(x))") {
			t.Fatalf("expected nested-radical times-sqrt form, got: %s", got)
		}
		if ver := VerifyByDifferentiation("x*sqrt(x + sqrt(x))", got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("verification failed for times-sqrt fast path: %#v", ver)
		}

		elapsed := time.Since(start)
		if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
			t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
		}
	})
	BLRegisterSubprocCase("k52b-timeout-regression/TestIntegrateString_K52b_NestedRadicalQuarticFastPath", func(t *testing.T) {
		var got string
		var err error

		start := time.Now()
		got, err = IntegrateString("1/sqrt(x^2 + sqrt(x^4+1))", "x")

		if err != nil {
			t.Fatalf("IntegrateString returned error: %v", err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("expected elementary result, got: %s", got)
		}
		if !strings.Contains(got, "arctanh(") || !strings.Contains(got, "sqrt(x^4 + 1)") {
			t.Fatalf("expected quartic nested-radical closed form, got: %s", got)
		}
		if ver := VerifyByDifferentiation("1/sqrt(x^2 + sqrt(x^4+1))", got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("verification failed for quartic fast path: %#v", ver)
		}

		elapsed := time.Since(start)
		if limit := parallelLoadTimeout(2 * time.Second); elapsed > limit {
			t.Fatalf("expected fast-path runtime under %v, got %v", limit, elapsed)
		}
	})
}
