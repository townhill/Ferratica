package polynomial

import "testing"

// Ferratica-oey3: VerifyByDifferentiation must accept shifted-Ei partial-fraction sums.
//
// THE BUG. exp(a*x) over split linear denominators integrates to a sum of shifted exponential
// integrals, e.g.
//
//	int exp(2x)/((x-1)(x-2)) dx = -e^2*Ei(2(x-1)) + e^4*Ei(2(x-2))
//
// which is correct: d/dx Ei(a(x-r)) = e^(a(x-r))/(x-r), so the derivative is
// -e^2*e^(2(x-1))/(x-1) + e^4*e^(2(x-2))/(x-2) = -e^(2x)/(x-1) + e^(2x)/(x-2), and combining over
// the common denominator gives e^(2x)/((x-1)(x-2)).
//
// The verifier rejected it. The field builder was right about the exponential MONOMIAL -- it reuses
// a single t = exp(x-1) for both terms -- but it emitted exp(2), exp(4) and exp(-1) as three
// INDEPENDENT opaque constants with D = 0 and no relation between them. Certifying the difference
// zero needs e^4 * (e^-1)^2 = e^2, which those symbols cannot express, so a correct antiderivative
// was reported as "difference is non-zero". A single Ei term verified fine, which is why the defect
// only showed up on sums.
//
// THE FIX. Under CanonicalizeExpConstants the builder represents exp(p/q) as B^p for a single base
// B = exp(1/q), so the relation is ordinary polynomial arithmetic. It is enabled only in
// verification, because the opaque symbols are what render an answer as exp(2) rather than
// exp(1)^2.
func TestShiftedEiSumsVerifyByDifferentiation(t *testing.T) {
	cases := []string{
		// The reported case.
		"exp(2*x)/((x-1)*(x-2))",
		// Family: unit exponent, so the shift constants are e^1 and e^2.
		"exp(x)/((x-1)*(x-2))",
		// Family: a negative root, so one shift constant is e^-6.
		"exp(3*x)/((x-1)*(x+2))",
		// Family: three simple poles, so three shifted terms must reconcile at once.
		"exp(x)/((x-1)*(x-2)*(x-3))",
		// Control: a single Ei term, which verified even before the fix.
		"exp(2*x)/(x-1)",
	}
	for _, src := range cases {
		src := src
		t.Run(src, func(t *testing.T) {
			ans, err := IntegrateString(src, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if ans == "" || isNonElementaryOutputString(ans) {
				t.Fatalf("no elementary answer: %q", ans)
			}
			v := VerifyByDifferentiation(src, ans, "x")
			if v == nil {
				t.Fatalf("verifier returned nil")
			}
			// A SKIP would pass a naive Valid check while proving nothing, so require a real
			// verdict as well as a positive one.
			if v.IsSkipped() {
				t.Fatalf("verifier skipped instead of deciding: %s\n  answer: %s", v.Details, ans)
			}
			if !v.Valid {
				t.Fatalf("verifier REJECTED a correct shifted-Ei sum: %s\n  answer: %s",
					v.Details, ans)
			}
		})
	}
}

// TestShiftedEiVerificationStillRejectsWrongSums is the soundness guard. Making the exponential
// constants relatable could in principle make the verifier accept anything containing them, so a
// deliberately corrupted coefficient must still be refused. Without this the test above would pass
// just as well against a verifier that had stopped checking.
func TestShiftedEiVerificationStillRejectsWrongSums(t *testing.T) {
	const integrand = "exp(2*x)/((x-1)*(x-2))"
	wrong := []struct{ name, answer string }{
		// e^5 instead of e^4 on the second term.
		{"wrong constant", "-1*exp(2)*(Ei(2*(x - 1))) + (exp(5))*(Ei(2*(x - 2)))"},
		// Correct constants, wrong sign on the first term.
		{"wrong sign", "exp(2)*(Ei(2*(x - 1))) + (exp(4))*(Ei(2*(x - 2)))"},
		// Correct constants, one shift moved to the wrong pole.
		{"wrong shift", "-1*exp(2)*(Ei(2*(x - 1))) + (exp(4))*(Ei(2*(x - 3)))"},
	}
	for _, tc := range wrong {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			v := VerifyByDifferentiation(integrand, tc.answer, "x")
			if v == nil {
				t.Fatalf("verifier returned nil")
			}
			if v.IsSkipped() {
				t.Skipf("verifier skipped this shape (%s); it cannot serve as a soundness guard",
					v.Details)
			}
			if v.Valid {
				t.Fatalf("verifier ACCEPTED a wrong answer for %s:\n  %s", integrand, tc.answer)
			}
		})
	}
}
