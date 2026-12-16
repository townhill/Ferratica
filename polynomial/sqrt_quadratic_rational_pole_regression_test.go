package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Regression for Ferratica-w766: ∫−t/((t²−4)√(t²−1)) dt, i.e. a rational function of t
// and a quadratic radical where a REAL quadratic pole (t=±2) coexists with the radical √(t²−1).
//
// The reported symptom was a HANG in the full string pipeline. It no longer reproduces — the whole
// family below returns in well under a second — so this test exists to keep it that way, and to
// pin the thing that actually matters, which is that the answers are RIGHT.
//
// WHY THERE IS NO STOPWATCH HERE. A hang is a timing symptom, and the obvious test is a deadline,
// but a fixed wall-clock budget inside a test false-fails under the 8-way parallel gate where a
// case is merely competing for cores (see Ferratica-qbz6 for one that does exactly that).
// A genuine hang shows up as the suite's own -timeout, which the gate reports; everything asserted
// below is deterministic.
//
// MATHEMATICS. Every member is ∫R(t, √(at²+bt+c)) dt, which Euler's substitutions reduce to
// ∫Q(t) dt with Q rational — first substitution for a>0, second when b²−4ac>0 (which a<0 forces,
// since the parabola must be non-negative somewhere for the radical to be real at all), third for
// c≥0. So every one of these is elementary, and a decline would itself be a bug.
// Source: "Special Techniques for Solving Integrals: Examples and Problems", §1.2 (pp. 2–9),
// pdf/done/ — "All three cases reduce to ∫Q(t)dt with Q rational."
//
// Hand-checked anchor: with u=√(t²−1), du = t dt/√(t²−1) and t²−4 = u²−3, so
// ∫−t/((t²−4)√(t²−1)) dt = −∫du/(u²−3) = (1/√3)·artanh(√3/√(t²−1)). Verified against numerical
// quadrature to 10 decimal places on [2.5,3], [3,5], [5,9], [−5,−3] and across the pole region
// [1.2,1.8], with the imaginary part of every difference exactly zero.
func TestSqrtQuadraticRationalWithRealPole_w766(t *testing.T) {
	for _, integrand := range []string{
		// The reported integrand, in the exact shape the bead records and in plain form.
		"((1/4)*t)/(((-1/4)*t^2 + (1))*sqrt((1)*t^2 + (-1)))",
		"-t/((t^2-4)*sqrt(t^2-1))",
		"t/((t^2-4)*sqrt(t^2-1))",
		"1/((t^2-4)*sqrt(t^2-1))",

		// Family: move the pole around, including inside the branch cut and off the real axis.
		"t/((t^2-9)*sqrt(t^2-1))",
		"t/((t^2-2)*sqrt(t^2-1))",
		"t/((t^2-1/4)*sqrt(t^2-1))",
		"t/((t^2+4)*sqrt(t^2-1))",
		"1/((t^2+4)*sqrt(t^2-1))",

		// Family: vary the radicand, including a pole sitting on the branch point.
		"t/((t^2-4)*sqrt(t^2+1))",
		"t/((t^2-4)*sqrt(1-t^2))",
		"t/((t^2-4)*sqrt(4-t^2))",

		// Family: linear poles, higher-degree numerators, repeated and multiple poles.
		"t/((t-2)*sqrt(t^2-1))",
		"1/((t-2)*sqrt(t^2-1))",
		"1/((t+3)*sqrt(t^2-1))",
		"t^3/((t^2-4)*sqrt(t^2-1))",
		"(t^2+1)/((t^2-4)*sqrt(t^2-1))",
		"t/((t^2-4)^2*sqrt(t^2-1))",
		"t/((t^2-4)*(t^2-9)*sqrt(t^2-1))",

		// Family: general quadratic radicand (b≠0, a≠1) — the other two Euler branches.
		"t/((t^2-4)*sqrt(t^2+t-1))",
		"t/((t^2-4)*sqrt(2*t^2-3))",
		"t/((t^2-4)*sqrt(t^2-2*t))",
	} {
		t.Run(integrand, func(t *testing.T) {
			res, err := IntegrateString(integrand, "t")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("every member of this family is elementary by Euler's substitutions, got %q", res)
			}
			// Correctness, not just termination: a fast wrong answer is worse than a slow one.
			if v := verifyAntiderivativeNumericVerdict(integrand, res, "t", nil); v == numericDerivativeFail {
				t.Fatalf("numeric verification REJECTED the answer\n  integrand: %s\n  answer:    %s",
					integrand, res)
			}
		})
	}
}

// TestReciprocalQuarticReducedFormUsesEulerMachinery is the other half of w766.
//
// The reciprocal-quartic route (Ferratica-0mij) reduces ∫R(x)/√g dx with g a
// (skew-)palindromic quartic to ∫S(t)/√Q(t) dt under t = x ± 1/x. It was restricted to the narrow
// F(t²)/t handler solely because the general √-quadratic-rational machinery hung on exactly the
// w766 integrand — the restriction was a workaround for that hang, not a mathematical limit.
//
// These three reduced forms are what that route actually produces and what the narrow handler
// declines; the middle one IS the w766 integrand up to scaling. All three must be integrable by
// the general handler, which is what lets the restriction be lifted.
func TestReciprocalQuarticReducedFormUsesEulerMachinery(t *testing.T) {
	for _, reduced := range []string{
		"((-1/4)*t)/(((1/4)*t^2 + (-1))*sqrt((1)*t^2 + (-2)))", // from (1+x^2)/((1-x^2)√(1+x^4))
		"((1/4)*t)/(((-1/4)*t^2 + (1))*sqrt((1)*t^2 + (-1)))",  // the w766 integrand itself
		"((1))/(((1)*t^2 + (4))*sqrt((1)*t^2 + (2)))",          // from x/((1+x^2)√(1+x^4))
	} {
		t.Run(reduced, func(t *testing.T) {
			parsed, errs := parser.Parse(reduced)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			res, ok := tryIntegrateRationalOfSqrtQuadratic(parsed, "t")
			if !ok || res == "" {
				t.Fatalf("the general Euler machinery must handle this reduced form; " +
					"if it declines again, the reciprocal-quartic fallback silently loses its value")
			}
			if v := verifyAntiderivativeNumericVerdict(reduced, res, "t", nil); v == numericDerivativeFail {
				t.Fatalf("numeric verification REJECTED %q for %s", res, reduced)
			}
		})
	}
}
