package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

// TestLiPhase15RationalPartNoPanic is the regression for a panic in the
// logarithmic-integral (Li) Phase-15 fallback. For integrands such as
// 1/(2-log(1+x^2))^5 the integral is genuinely non-elementary, but the engine
// still probes a Li-based closed form via tryLiPhase15FallbackFromLogIntegralObstruction.
// That probe needs the derivative of the rational
// part g of the partial result. The rational part is a PolyOverField in the
// transcendental extension variable (t1 = log(1+x^2)) whose coefficients are
// rational functions of x with NON-constant denominators, e.g.
//
//	(x^8 - 10*x^4 - 24*x^2 - 15) / (384*x^7).
//
// The old code converted that PolyOverField with (*PolyOverField).ToPolyMV,
// which PANICS on a coefficient whose denominator is not constant. The fix
// converts via polyOverFieldToRationalFuncMultivariate, which clears coefficient
// denominators through their LCM and never panics.
//
// Every case here panicked pre-fix (except where noted) and must now complete in
// bounded time. These integrals are non-elementary (RUBI reports Unintegrable),
// so the expected outcome is the honest "Non-elementary integral" marker; if any
// closed form is returned instead it must verify by differentiation.
func TestLiPhase15RationalPartNoPanic(t *testing.T) {
	cases := []string{
		"1/(2-log(1+x^2))^5", // the reported reproducer (coeff .../(384*x^7))
		"1/(2-log(1+x^2))^4", // coeff .../(48*x^5)
		"1/(2-log(1+x^2))^3", // coeff .../(8*x^3)
		"1/(3-log(2+x^2))^5", // different constant and inner radicand
		"1/(1+log(1+x^2))^5", // positive-sign constant
		"1/(2-log(1+x^3))^5", // cubic inner argument (coeff .../(1944*x^11))
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				defer func() {
					if r := recover(); r != nil {
						done <- fmt.Sprintf("PANIC: %v", r)
					}
				}()
				res, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- res
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "PANIC:") {
					t.Fatalf("IntegrateString(%q) panicked: %s", expr, strings.TrimPrefix(got, "PANIC:"))
				}
				if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" {
					t.Fatalf("IntegrateString(%q) returned no usable result: %q", expr, got)
				}
				// Genuinely non-elementary: the honest marker is the expected answer.
				// Any closed form returned instead must be correct (verify by diff).
				if !IsNoElementaryAnswerOutput(got) {
					ver := VerifyByDifferentiation(expr, got, "x")
					if ver == nil || (!ver.Valid && !ver.IsSkipped()) {
						t.Fatalf("IntegrateString(%q) returned an unverified closed form: %q (ver=%+v)", expr, got, ver)
					}
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>30s)", expr)
			}
		})
	}
}

func TestLogRationalWithoutDerivativeDeclinesQuickly(t *testing.T) {
	cases := []string{
		"1/(log(x)^2 - 1)",
		"x/(2-log(x))^3",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				res, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- res
			}()
			select {
			case got := <-done:
				if strings.TrimSpace(got) != "Non-elementary integral" {
					t.Fatalf("IntegrateString(%q) = %q, want Non-elementary integral", expr, got)
				}
			case <-time.After(parallelLoadTimeout(5 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>5s)", expr)
			}
		})
	}
}

func TestLogRationalWithDerivativeFactorStillElementary(t *testing.T) {
	expr := "1/(x*(log(x)^2 - 1))"
	got, err := IntegrateString(expr, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString(%q) returned error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) = %q, want elementary primitive", expr, got)
	}
	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || (!ver.Valid && !ver.IsSkipped()) {
		t.Fatalf("IntegrateString(%q) returned unverified primitive %q (ver=%+v)", expr, got, ver)
	}
}
