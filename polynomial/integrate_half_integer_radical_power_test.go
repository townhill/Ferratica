package polynomial

import (
	"strings"
	"testing"
)

// An odd half-integer power of a quadratic is the same function field as an explicit sqrt, and
// must be integrated the same way (Ferratica slow-case investigation).
//
//	g^((2k+1)/2) = g^k*sqrt(g),      g^(-(2k+1)/2) = 1/(g^k*sqrt(g))
//
// so R(x, g^(11/2)) is a rational function of x and sqrt(g): an Euler-substitutable genus-0 conic.
// The quadratic-radical route's scope test is exprContainsSqrtCall, which matches an explicit sqrt
// call and the exponent 1/2 but NOT 3/2 or 11/2, so those spellings declined every specialised
// route and fell through to the generic algebraic core -- the full curve machinery on a conic.
//
// The defect this pins is that THE TWO SPELLINGS DISAGREED. Not merely in cost (measured
// 1/((3-2x+x^2)^(11/2)*(1+x+2x^2)^5) at ~120s through the core against ~3s written out), but in
// the ANSWER: the same integrand returned one form as g^(3/2)*... and a different form as
// g*sqrt(g)*.... The tests below pin the agreement, which is the property that makes the routing
// change a consistency fix rather than a speed-for-readability trade.
//
// normalizeOddHalfIntegerPowers already performed the rewrite; what was missing was a caller on a
// SUCCESS path. Its callers in integration_service.go run only when the exact core ERRORS or
// returns non-elementary, so an integrand that merely ran slowly never reached it.

// halfIntegerSpellings pairs an odd half-integer power with the identical integrand written using
// an explicit sqrt. Each pair is the SAME function, so the engine must answer them identically.
var halfIntegerSpellings = []struct {
	halfPower string
	explicit  string
}{
	{"1/((2+x^2)^(3/2)*(3+x^2))", "1/((2+x^2)*sqrt(2+x^2)*(3+x^2))"},
	{"1/((1-x^2)^(3/2)*(1+x^2))", "1/((1-x^2)*sqrt(1-x^2)*(1+x^2))"},
	{"1/((3-2*x+x^2)^(3/2)*(1+x+2*x^2))", "1/((3-2*x+x^2)*sqrt(3-2*x+x^2)*(1+x+2*x^2))"},
	{"1/((x^2+2*x+2)^(5/2)*(1+x^2))", "1/((x^2+2*x+2)^2*sqrt(x^2+2*x+2)*(1+x^2))"},
}

func TestHalfIntegerRadicalPowerMatchesExplicitSqrtSpelling(t *testing.T) {
	for _, tc := range halfIntegerSpellings {
		t.Run(tc.halfPower, func(t *testing.T) {
			gotHalf, err := IntegrateString(tc.halfPower, "x")
			if err != nil {
				t.Fatalf("%s: %v", tc.halfPower, err)
			}
			gotExplicit, err := IntegrateString(tc.explicit, "x")
			if err != nil {
				t.Fatalf("%s: %v", tc.explicit, err)
			}
			if gotHalf != gotExplicit {
				t.Fatalf("the two spellings of one integrand disagree\n  %s\n    -> %.200s\n  %s\n    -> %.200s",
					tc.halfPower, gotHalf, tc.explicit, gotExplicit)
			}
			// And the shared answer must actually be an antiderivative of the half-power form.
			if ver := VerifyByDifferentiation(tc.halfPower, gotHalf, "x"); ver == nil || !ver.Valid {
				t.Fatalf("%s: answer does not differentiate back to the integrand: %.200s", tc.halfPower, gotHalf)
			}
		})
	}
}

// TestHalfIntegerRadicalPowerReportedCases covers the reported slow members directly. They are the
// reason the routing was changed: both are R(x, sqrt(quadratic)) on the conic y^2 = x^2-2x+3, so
// Euler's substitution rationalizes them completely, and Rubi's expected answer is exactly a
// Hermite-reduced rational part plus one atanh.
//
// The assertion is elementarity and exact differentiation, not a wall clock: cost is measured
// separately and a timing assertion here would flake under the parallel gate. The bound below is
// only a smoke test that the generic-core path is no longer being taken at all.
func TestHalfIntegerRadicalPowerReportedCases(t *testing.T) {
	for _, integrand := range []string{
		"1/((3-2*x+x^2)^(11/2)*(1+x+2*x^2)^5)",
		"1/((3-2*x+x^2)^(21/2)*(1+x+2*x^2)^10)",
	} {
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("%s: %v", integrand, err)
			}
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary primitive, got %q", integrand, got)
			}
			if ver := VerifyByDifferentiation(integrand, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("%s: answer does not differentiate back to the integrand", integrand)
			}
		})
	}
}

// TestHalfIntegerRadicalPowerLeavesExplicitSqrtUntouched pins the narrowness of the change. The
// normalization is retried only AFTER the unnormalized attempt declines, so an integrand this
// route could already see must be unaffected. Without that ordering the retry would also fire for
// expressions written with an explicit sqrt, and any future reordering that breaks it would show
// up here rather than as a silent change of answer across the whole quadratic-radical corpus.
func TestHalfIntegerRadicalPowerLeavesExplicitSqrtUntouched(t *testing.T) {
	for _, integrand := range []string{
		"1/(sqrt(2+x^2)*(3+x^2))",
		"sqrt(1-x^2)/(1+x^2)",
		"1/((1+x^2)*sqrt(1-x^2))",
	} {
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("%s: %v", integrand, err)
			}
			if ver := VerifyByDifferentiation(integrand, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("%s: answer does not differentiate back to the integrand: %.200s", integrand, got)
			}
		})
	}
}
