package algebraic_test

// Public regression for Ferratica-tyluj (review finding A2). Each integrand is
// D((2x+3)·y) + D(log(y+x-1)) for y = M(x)^(1/n), written out by hand, so it is elementary with
// the witness (2x+3)·y + log(y+x-1). Before the fix the whole integral exited with "integration
// failed: ... constructed logarithmic part failed exact derivative verification". The core now
// certifies each answer by exact differentiation in the function field (infinite_place_reduction_test.go
// checks that directly); here the PRINTED answer is re-parsed and differentiated by the chain rule at
// complex points off the real axis (assertMixedResiduePrimitive, shared with the hoqq regression),
// which shares no code with the integrator.

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestTylujReportedMixedExactPlusLogIntegrands(t *testing.T) {
	for _, integrand := range []string{
		// The reported case, y^3 = x^3 + 2.
		"(x^3+2)^(1/3)*2+(2*x+3)*x^2/(x^3+2)^(2/3)+(x^2/(x^3+2)^(2/3)+1)/((x^3+2)^(1/3)+x-1)",
		// The review's other two curves.
		"(x^3+1)^(1/3)*2+(2*x+3)*x^2/(x^3+1)^(2/3)+(x^2/(x^3+1)^(2/3)+1)/((x^3+1)^(1/3)+x-1)",
		"(x^3+x+1)^(1/3)*2+(2*x+3)*(3*x^2+1)/(3*(x^3+x+1)^(2/3))+((3*x^2+1)/(3*(x^3+x+1)^(2/3))+1)/((x^3+x+1)^(1/3)+x-1)",
		// A degree-4 curve: y^4 = x^4 + 2, the same exact part and log argument.
		"2*(x^4+2)^(1/4)+(2*x+3)*x^3/((x^4+2)^(1/4))^3+(x^3/((x^4+2)^(1/4))^3+1)/((x^4+2)^(1/4)+x-1)",
	} {
		t.Run(integrand, func(t *testing.T) {
			rendered := assertMixedResiduePrimitive(t, integrand)
			if !strings.Contains(rendered, "log(") {
				t.Fatalf("expected the logarithmic part in the answer, got %s", rendered)
			}
		})
	}
}

// TestTylujPartsAloneStillIntegrateString: the two halves of the reported integrand succeeded
// before the fix and must still.
func TestTylujPartsAloneStillIntegrateString(t *testing.T) {
	for _, integrand := range []string{
		"(x^3+2)^(1/3)*2+(2*x+3)*x^2/(x^3+2)^(2/3)",
		"(x^2/(x^3+2)^(2/3)+1)/((x^3+2)^(1/3)+x-1)",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertMixedResiduePrimitive(t, integrand)
		})
	}
}

// TestTylujNonElementaryCubicStaysUnanswered: sound negatives. ∫(x^3+2)^(1/3) dx and
// ∫(x^3+1)^(-2/3) dx are not elementary (Chebyshev's criterion: p, (m+1)/n and (m+1)/n + p are
// all non-integers), and ∫(x^3+x+1)^(1/3) dx has a pole of order 3 at each place over ∞ that the
// new reduction now touches. None may come back as an elementary (log/algebraic) antiderivative,
// and none may fail with an error.
func TestTylujNonElementaryCubicStaysUnanswered(t *testing.T) {
	for _, integrand := range []string{
		"(x^3+2)^(1/3)",
		"1/(x^3+1)^(2/3)",
		"(x^3+x+1)^(1/3)",
	} {
		t.Run(integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if strings.Contains(rendered, "log(") || strings.Contains(rendered, "arctan(") {
				t.Fatalf("a non-elementary integrand got an elementary-looking answer: %s", rendered)
			}
			lower := strings.ToLower(rendered)
			if !strings.Contains(lower, "undecided") && !polynomial.IsNoElementaryAnswerOutput(rendered) &&
				!strings.Contains(rendered, "Hypergeometric") {
				t.Fatalf("unexpected outcome for a non-elementary integrand: %s", rendered)
			}
		})
	}
}
