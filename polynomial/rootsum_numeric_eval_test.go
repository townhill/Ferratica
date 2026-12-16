package polynomial

import "testing"

// The numeric antiderivative gate must be DECISIVE on root-sum answers, not merely non-abstaining.
// Ferratica: a correct root-sum primitive previously read as "failed numeric derivative
// check" because parser.Parse cannot read Sigma_{...} syntax, the verdict was Abstain, and the
// bool wrapper collapses Abstain to false. That cost a wrongful revert. These tests pin both
// directions: a correct answer passes, and corrupted ones are still REJECTED.
func TestRootSumNumericVerify(t *testing.T) {
	const integrand = "1/((x-3)*sqrt(2*x^2-2*x-1))"
	correct := "Σ_{z: z^2 - 1/11 = 0} ((1/2)*z)*log(sqrt(2*x^2 - 2*x - 1) - 5*z*x + 4*z)"

	if !answerHasRootSum(correct) {
		t.Fatal("answerHasRootSum did not recognise root-sum syntax")
	}
	if got := verifyAntiderivativeNumericVerdict(integrand, correct, "x", nil); got != numericDerivativePass {
		t.Fatalf("correct root-sum primitive: verdict = %v, want pass", got)
	}

	// Corruptions of the kind that matter must still be rejected, or the gate is decorative.
	for _, bad := range []struct{ name, answer string }{
		{"coefficient halved", "Σ_{z: z^2 - 1/11 = 0} ((1/4)*z)*log(sqrt(2*x^2 - 2*x - 1) - 5*z*x + 4*z)"},
		{"halving dropped", "Σ_{z: z^2 - 1/11 = 0} (z)*log(sqrt(2*x^2 - 2*x - 1) - 5*z*x + 4*z)"},
		{"sign flipped", "Σ_{z: z^2 - 1/11 = 0} ((-1/2)*z)*log(sqrt(2*x^2 - 2*x - 1) - 5*z*x + 4*z)"},
		{"orbit perturbed", "Σ_{z: z^2 - 1/13 = 0} ((1/2)*z)*log(sqrt(2*x^2 - 2*x - 1) - 5*z*x + 4*z)"},
		{"log argument perturbed", "Σ_{z: z^2 - 1/11 = 0} ((1/2)*z)*log(sqrt(2*x^2 - 2*x - 1) - 4*z*x + 4*z)"},
	} {
		if got := verifyAntiderivativeNumericVerdict(integrand, bad.answer, "x", nil); got == numericDerivativePass {
			t.Fatalf("%s: verdict = pass, want reject", bad.name)
		}
	}
}
