package polynomial

import "testing"

// Ferratica-45td: verifyAntiderivativeNumericVerdict returned a FALSE FAIL near a pole.
//
// FAIL is treated as proof that an answer is wrong -- several routes gate on
// "!= numericDerivativeFail" -- so a false FAIL is worse than an abstain: it discards correct
// primitives.
//
// THE CASE. INT sqrt(1+x^8)/(x*(1+x^8)) dx = INT dx/(x*sqrt(1+x^8)). With u = sqrt(1+x^8),
// 2u du = 8x^7 dx, so the integral is INT du/(4*(u^2-1)) = (1/8)*log((u-1)/(u+1)). Confirmed
// numerically to 1e-12. The verdict was nevertheless FAIL.
//
// WHY. Samples are drawn from (-2,2), which includes the integrand's pole at x=0. Near it the
// primitive behaves like 8*log|x|. The old smoothness gate was ABSOLUTE (1e-3), so at x ~ 1e-3
// the second difference (~8e-4) slipped under it, while the central-difference truncation error
// (~0.27) exceeded the comparison tolerance (~0.1). One steep-but-smooth sample then condemned
// the whole answer.
//
// THE FIX measures the finite-difference error instead of guessing: on disagreement the quotient
// is recomputed at step 2h, where a smooth function carries four times the truncation error. A
// large gap means the derivative estimate is unreliable, so the sample abstains rather than
// failing. The smoothness gate is also relative now, and two converged disagreements are
// required before FAIL.

func TestNumericVerdictAcceptsCorrectAnswerWithPoleInSampleRange(t *testing.T) {
	const integrand = "sqrt(1+x^8)/(x*(1+x^8))"
	const correct = "(1/8)*log((sqrt(1 + x^8) - 1)/(sqrt(1 + x^8) + 1))"

	if v := verifyAntiderivativeNumericVerdict(integrand, correct, "x", nil); v == numericDerivativeFail {
		t.Fatalf("the correct primitive for %s was reported FAIL; a pole inside the sample range "+
			"must not condemn a correct answer", integrand)
	}
}

// TestNumericVerdictStillRejectsWrongAnswersNearAPole is the half that keeps the fix honest: if
// the repair had merely blunted the check, these would stop failing.
func TestNumericVerdictStillRejectsWrongAnswersNearAPole(t *testing.T) {
	const integrand = "sqrt(1+x^8)/(x*(1+x^8))"
	for _, wrong := range []string{
		// The correct form with 1/7 for 1/8 -- the subtle case a blunted check would miss.
		"(1/7)*log((sqrt(1 + x^8) - 1)/(sqrt(1 + x^8) + 1))",
		// Correct shape, missing coefficient entirely.
		"log((sqrt(1 + x^8) - 1)/(sqrt(1 + x^8) + 1))",
		"x",
		"sqrt(1+x^8)",
	} {
		if v := verifyAntiderivativeNumericVerdict(integrand, wrong, "x", nil); v != numericDerivativeFail {
			t.Errorf("%q is NOT an antiderivative of %s but the verdict was %v; the check has been "+
				"blunted rather than repaired", wrong, integrand, v)
		}
	}
}

// TestNumericVerdictUnchangedAwayFromPoles pins that ordinary, pole-free verification is
// untouched in both directions.
func TestNumericVerdictUnchangedAwayFromPoles(t *testing.T) {
	if v := verifyAntiderivativeNumericVerdict("2*x", "x^2", "x", nil); v != numericDerivativePass {
		t.Fatalf("d/dx x^2 = 2x must PASS, got %v", v)
	}
	if v := verifyAntiderivativeNumericVerdict("2*x", "x^3", "x", nil); v != numericDerivativeFail {
		t.Fatalf("x^3 is not an antiderivative of 2x and must FAIL, got %v", v)
	}
	if v := verifyAntiderivativeNumericVerdict("1/(1+x^2)", "arctan(x)", "x", nil); v != numericDerivativePass {
		t.Fatalf("d/dx arctan(x) = 1/(1+x^2) must PASS, got %v", v)
	}
}
