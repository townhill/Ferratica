package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-34ns / 0p7r at the public boundary. The algebraic core's genus-0
// completion (rational-point pullback, exactly verified) reaches this package only where the
// sqrt-quadratic conic decomposition declines -- here, off-curve poles over an irreducible
// CUBIC and a norm denominator of degree 4. Both printed "Non-elementary integral" before, which
// is impossible on a genus-0 curve. Each printed answer is checked independently of the code
// that produced it: the RootSum form by the rendered-RootSum numeric verifier, the closed form
// by forward-mode complex AD off the real axis.
func TestGenusZeroConicPublicCoverage(t *testing.T) {
	xs := []complex128{complex(-1.1, 0.1), complex(-0.4, 0.1), complex(0.3, 0.1),
		complex(0.9, 0.1), complex(1.3, -0.1), complex(0.05, -0.1)}
	for _, expr := range []string{
		"sqrt(2-x^2)/(x^3-3)",
		"1/(sqrt(3-x-10*x^2)+x^2)",
	} {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil || strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("genus-0 integrand not integrated: %q (%v)", got, err)
			}
			if answerHasRootSum(got) {
				if verdict := verifyRenderedRootSumNumeric(expr, got, "x"); verdict != renderedMatch {
					t.Fatalf("rendered RootSum does not differentiate to the integrand: %v\n%s", verdict, got)
				}
				return
			}
			v, verr := verifyByComplexADAt(got, expr, "x", nil, xs)
			if verr != nil || v.checked < 5 || v.worst > 1e-8 {
				t.Fatalf("D(answer) != integrand off the real axis: worst=%.3e checked=%d err=%v\n%s", v.worst, v.checked, verr, got)
			}
		})
	}
}
