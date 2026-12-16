package polynomial

import "testing"

// A parallel-Risch candidate that names an internal splitting-field constant (alpha_split_k) is not an
// expression in the integrand's symbols and is rejected before any differentiation check. RUBI 6.7
// (batch 16): the heuristic's candidate for 1/(cosh(2+3*x)^2+2*sinh(2+3*x)^2) named three such
// constants, its verification ran past the two-minute row budget, and the exact core, which answers
// the row with one arctan, was never reached.
func TestParallelRischInternalConstantCandidateRejected(t *testing.T) {
	for _, s := range []string{"alpha_split_1*log(x)", "(3*alpha_split_2^2 + 1)/(alpha_split_1 - x)"} {
		if !parallelRischCandidateHasInternalConstant(s) {
			t.Fatalf("%q must be recognized as naming an internal constant", s)
		}
	}
	for _, s := range []string{"alpha*log(x)", "log(x)/sqrt(2)", "exp(x)/(x-1)"} {
		if parallelRischCandidateHasInternalConstant(s) {
			t.Fatalf("%q names no internal constant", s)
		}
	}
	if testing.Short() {
		t.Skip("the heuristic itself takes about 40 s on this row before the exact core answers")
	}
	for _, row := range []struct{ integrand, expected string }{
		{"1/(cosh(2+3*x)^2+2*sinh(2+3*x)^2)", "1/3*arctan(sqrt(2)*tanh(2+3*x))/sqrt(2)"},
		{"csch(2+3*x)^2/(1-2*coth(2+3*x)^2)", "-1/3*atanh(tanh(2+3*x)/sqrt(2))/sqrt(2)"},
	} {
		result, err := IntegrateString(row.integrand, "x")
		if err != nil {
			t.Fatalf("%q: %v", row.integrand, err)
		}
		if IsNoElementaryAnswerOutput(result) {
			t.Fatalf("%q: no antiderivative: %s", row.integrand, result)
		}
		if parallelRischCandidateHasInternalConstant(result) {
			t.Fatalf("%q: answer names an internal constant: %s", row.integrand, result)
		}
		if !RubiResultEquivalent(row.integrand, "x", result, row.expected) {
			t.Fatalf("%q:\n  got  %s\n  RUBI %s", row.integrand, result, row.expected)
		}
	}
}
