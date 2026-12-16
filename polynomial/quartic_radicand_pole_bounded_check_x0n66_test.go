package polynomial

import (
	"testing"
	"time"
)

// Ferratica-x0n66. Regression pin for PR #300 (Ferratica-pm4fb) on a family its
// own tests do not cover: powers of the radicand x^2*(a+b*x+c*x^2) over a pole at x = 0, through
// the full IntegrateStringWithParams pipeline.
//
// Before #300, RUBI 1.2.4.2 row 42, (a*x^2+b*x^3+c*x^4)^(3/2)/x^4, allocated about 1 GB/s
// without finishing (3.6 TB in 40 minutes in one reported run). The SIGQUIT dump at 230b6a073 put
// it in the core's polynomial step (algebraic/integrate.go:844): verifyIntegrationResultExactly
// ran solveAlgebraicDLogTraceOverField, the compositum Bareiss solve pm4fb describes. #300 applies
// the bounded-cost guard there, and the row answers in about 2 s.
//
// Every case below timed out (60 s) at 230b6a073 and answers in under 7 s after #300. The
// variations change the pole order, the power of the radicand and the sign of b. The reduced
// forms the core sees, such as (a+b*x+c*x^2)^(3/2)/x, never hung: the hang needs the x^2 factor
// in the radicand, so the pin goes through the public entry point and not a core fixture.
var quarticRadicandPoleCases = []string{
	"(a*x^2+b*x^3+c*x^4)^(3/2)/x^4", // RUBI 1.2.4.2 row 42
	"(a*x^2+b*x^3+c*x^4)^(3/2)/x^6", // RUBI 1.2.4.2 row 44
	"(a*x^2-b*x^3+c*x^4)^(3/2)/x^4",
	"(a*x^2+b*x^3+c*x^4)^(5/2)/x^7",
	"(a*x^2+b*x^3+c*x^4)^(5/2)/x^8",
}

var quarticRadicandPoleParams = []string{"a", "b", "c"}

func quarticRadicandPoleKey(integrand string) string {
	return blPolySubprocKey("quartic-radicand-pole-x0n66", integrand)
}

func init() {
	for _, in := range quarticRadicandPoleCases {
		BLRegisterSubprocCase(quarticRadicandPoleKey(in), func(t *testing.T) {
			got, err := IntegrateStringWithParams(in, "x", quarticRadicandPoleParams)
			if err != nil {
				t.Fatalf("%s: %v", in, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("%s: no elementary answer for an elementary integrand: %s", in, got)
			}
			if v := verifyAntiderivativeNumericVerdict(in, got, "x", quarticRadicandPoleParams); v != numericDerivativePass {
				t.Fatalf("%s: answer failed the real derivative check (verdict %d): %s", in, v, got)
			}
			if !radicalTransportVerifies(got, in, "x", radicalTransportBindings(quarticRadicandPoleParams)) {
				t.Fatalf("%s: answer failed the complex derivative checks with both signs of the parameters: %s", in, got)
			}
			if v := verifyAntiderivativeNumericVerdict(in, "(101/100)*("+got+")", "x", quarticRadicandPoleParams); v != numericDerivativeFail {
				t.Fatalf("%s: a tampered answer was not refuted (verdict %d)", in, v)
			}
		})
	}
}

// TestQuarticRadicandPoleRowsTerminate integrates each case in a child process. The bound is a
// hang guard, about ten times the slowest case run alone; the answer is checked in the child.
func TestQuarticRadicandPoleRowsTerminate(t *testing.T) {
	for _, in := range quarticRadicandPoleCases {
		t.Run(in, func(t *testing.T) {
			BLRunBounded(t, quarticRadicandPoleKey(in), parallelLoadTimeout(60*time.Second))
		})
	}
}
