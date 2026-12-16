package polynomial

import "testing"

// The root sum of x^(1/3)/(1-x^6) runs over the 18 roots of z^18 - 1 (rsMaxRootDegree). RUBI 1.1.3 line
// 1378 read DIFFER while the cap was 16, because the roots were never recovered.
func TestRenderedRootSumDegree18(t *testing.T) {
	const integrand = "x^(1/3)/(1-x^6)"
	const answer = "Σ_{z:z^18 - 1=0} ((-3*z^3)/(18*z^17))*log((x^(1/3)) - z)"
	if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
		t.Errorf("verifyRenderedAnswerNumeric = %v, want Match", got)
	}
	if !RubiResultEquivalent(integrand, "x", answer, "\x00no-string-match") {
		t.Errorf("RubiResultEquivalent = false, want true")
	}
	// The same family one step down, x^(1/3)/(1-x^5), has the 15th roots of unity.
	if !RubiResultEquivalent("x^(1/3)/(1-x^5)", "x", "Σ_{z:z^15 - 1=0} ((-3*z^3)/(15*z^14))*log((x^(1/3)) - z)", "\x00no-string-match") {
		t.Errorf("degree-15 member: RubiResultEquivalent = false, want true")
	}
	wrong := []string{
		"(11/10)*Σ_{z:z^18 - 1=0} ((-3*z^3)/(18*z^17))*log((x^(1/3)) - z)",
		"Σ_{z:z^18 - 1=0} ((-3*z^2)/(18*z^17))*log((x^(1/3)) - z)",
		"Σ_{z:z^18 - 1=0} ((-3*z^3)/(18*z^17))*log((x^(1/3)) - 2*z)",
	}
	for _, w := range wrong {
		if got := verifyRenderedAnswerNumeric(integrand, w, "x"); got == renderedMatch {
			t.Errorf("verifyRenderedAnswerNumeric(%s) = Match for a wrong answer", w)
		}
		if RubiResultEquivalent(integrand, "x", w, "\x00no-string-match") {
			t.Errorf("RubiResultEquivalent accepted the wrong answer %s", w)
		}
	}
}
