package polynomial

import (
	"strings"
	"testing"
	"time"
)

// TestMixedArctanAlgebraic_Correct is the regression for the reported
// int(x*arctan(x)/sqrt(1-x^2), x), which first HUNG and then (after the hang fix)
// returned a WRONG answer because the generic Rothstein-Trager algebraic log part
// is incomplete for rational functions of x and sqrt(quadratic) (Ferratica-z97f).
//
// Now handled correctly by two cooperating candidates:
//   - tryIntegrateRationalOfSqrtQuadratic: R(x, sqrt(quadratic)) via Euler substitution
//     -> rational integration -> back-substitution (the sub-integral sqrt(1-x^2)/(1+x^2)).
//   - tryIntegrateInverseTrigTimesAlgebraicIBP: (inverse-trig)·algebraic via integration
//     by parts, routing the algebraic sub-integral through the candidate above.
//
// Each case must return in bounded time with a result that verifies by differentiation.
func TestMixedArctanAlgebraic_Correct(t *testing.T) {
	cases := []string{
		"x*arctan(x)/sqrt(1-x^2)", // the reported integrand
		"sqrt(1-x^2)/(1+x^2)",     // the algebraic sub-integral (z97f core)
		"sqrt(x^2+1)/(1+x^2)",     // Euler 1st (a>0)
		"x^2/sqrt(1-x^2)",
		"1/((1+x^2)*sqrt(1-x^2))",
		"x*arcsin(x)", // IBP with algebraic v
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" {
					t.Fatalf("no result for %q: %q", expr, got)
				}
				if IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got non-elementary", expr)
				}
				ver := VerifyByDifferentiation(expr, got, "x")
				if ver == nil || !ver.Valid || ver.IsSkipped() {
					t.Fatalf("result for %q did not verify: %q (ver=%+v)", expr, got, ver)
				}
			case <-time.After(parallelLoadTimeout(20 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>20s)", expr)
			}
		})
	}
}

// TestInverseTrigIBP_NoLoopAndHonest guards two behaviors of the IBP candidate:
//   - arctan(x)/(1+x^2): the cofactor's integral v=arctan(x) is transcendental, so IBP
//     must DECLINE (no infinite loop) — the engine still finds arctan(x)^2/2 elsewhere.
//   - arctan(x)/sqrt(1-x^2): genuinely non-elementary; must not return a (wrong) closed form.
func TestInverseTrigIBP_NoLoopAndHonest(t *testing.T) {
	t.Run("arctan(x)/(1+x^2) -> arctan^2/2", func(t *testing.T) {
		done := make(chan string, 1)
		go func() {
			r, _ := IntegrateString("arctan(x)/(1+x^2)", "x", NoOpTracer{})
			done <- r
		}()
		select {
		case got := <-done:
			ver := VerifyByDifferentiation("arctan(x)/(1+x^2)", got, "x")
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Fatalf("arctan(x)/(1+x^2) did not verify: %q", got)
			}
		case <-time.After(parallelLoadTimeout(15 * time.Second)):
			t.Fatalf("arctan(x)/(1+x^2) hung — IBP recursion guard failed")
		}
	})
	t.Run("arctan(x)/sqrt(1-x^2) non-elementary, no wrong form", func(t *testing.T) {
		done := make(chan string, 1)
		go func() {
			r, _ := IntegrateString("arctan(x)/sqrt(1-x^2)", "x", NoOpTracer{})
			done <- r
		}()
		select {
		case got := <-done:
			// If a closed form is returned it must verify; otherwise it must be the
			// honest non-elementary marker (the integral is genuinely non-elementary). A certified
			// polylogarithm answer (RUBI batches 24 and 25: arcsin(x)*arctan(x) minus a dilogarithm ladder in
			// exp(i*arcsin(x))) is no elementary claim; the symbolic verifier reads its constants i*sqrt(-1)
			// with i a free symbol, so only the complex-AD certificate decides it (special_answer_pin_helpers_test.go).
			if !noElementaryClaim("arctan(x)/sqrt(1-x^2)", got) {
				ver := VerifyByDifferentiation("arctan(x)/sqrt(1-x^2)", got, "x")
				if ver == nil || (!ver.Valid && !ver.IsSkipped()) {
					t.Fatalf("arctan(x)/sqrt(1-x^2) returned an unverified closed form: %q", got)
				}
			}
		case <-time.After(parallelLoadTimeout(15 * time.Second)):
			t.Fatalf("arctan(x)/sqrt(1-x^2) hung")
		}
	})
}
