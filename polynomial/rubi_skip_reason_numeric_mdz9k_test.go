package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-mdz9k: rubiVerifiesIfCheap refused every skip reason other than the root-sum
// and complex-splitting-field ones without evaluating anything, so correct antiderivatives read
// DIFFER in the RUBI harness. The length cap is tested before the root-sum reason, so a long Σ
// answer never reached the numeric root-sum check either. These rows were DIFFER on RUBI 4.1.3 and
// 4.1.7 (batch 11); each is now decided by the bounded numeric derivative checks, and a copy scaled
// by 101/100 must still be rejected.
func TestRubiSkipReasonNumericDecidesCorrectAnswersMdz9k(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		reason    string // expected skip reason of the computed answer ("" = any)
	}{
		{"1/(1-sin(x)^4)", nil, "inverse-function radical/trig display form"},
		{"1/(1+sin(x)^6)", nil, "inverse-function radical/trig display form"},
		{"1/(1-sin(x)^6)", nil, "formatted result exceeds secondary-verification complexity limit"},
		{"1/(1-cos(x)^4)", nil, ""},
		{"1/(1+cos(x)^6)", nil, ""},
		// These two were the parametric length-cap rows; the radical-product reduction
		// (constant-ratio-square-radicand) now answers them in a short form, so any skip reason.
		{"(a+a*sin(e+f*x))^(7/2)*(A+B*sin(e+f*x))/(c-c*sin(e+f*x))^(1/2)", []string{"A", "B", "a", "c", "e", "f"}, ""},
		{"(A+B*sin(e+f*x))*(c-c*sin(e+f*x))^(9/2)/(a+a*sin(e+f*x))^(5/2)", []string{"A", "B", "a", "c", "e", "f"}, ""},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil || IsNoElementaryAnswerOutput(result) {
				t.Fatalf("integration failed: %v %q", err, result)
			}
			reason := rubiVerificationSkipReason(result)
			if tc.reason != "" && reason != tc.reason {
				t.Fatalf("skip reason = %q, want %q (the row no longer exercises this path)", reason, tc.reason)
			}
			if !RubiResultEquivalent(tc.integrand, "x", result, "") {
				t.Fatalf("correct antiderivative not accepted (skip reason %q):\n%s", reason, result)
			}
			tampered := "(101/100)*(" + result + ")"
			if RubiResultEquivalent(tc.integrand, "x", tampered, "") {
				t.Fatalf("tampered antiderivative accepted (skip reason %q)", reason)
			}
		})
	}
}

// A parametric answer the both-sign complex sweep cannot decide must stay "not equal": the
// positive-real fallback is for parameter-free rows only (Ferratica-pdx05).
func TestRubiSkipReasonNumericParametricDeclineStaysUnequalMdz9k(t *testing.T) {
	// The same derivative identity with a parameter: a correct answer, but evaluated through a
	// display form the complex sweep declines on (floor has no complex evaluation).
	integrand := "a/(1-sin(x)^4)"
	result := "a*((1/2)*tan(x) + (1/2)/sqrt(2)*arctan(((1/2)*tan((1/2)*x)^3 + (7/2)*tan((1/2)*x))/sqrt(2)) + " +
		"(1/2)/sqrt(2)*arctan(((1/2)*tan((1/2)*x))/sqrt(2)) + (1/2)/sqrt(2)*pi*floor((x + pi)/(2*pi)))"
	if v := verifyRenderedAnswerNumeric(integrand, result, "x"); v == renderedMatch {
		t.Skip("the complex sweep now decides floor terms; the parametric-decline path is not exercised")
	}
	if rubiSkipReasonNumericEquivalent(integrand, result, "x") {
		t.Fatalf("a parametric answer the complex sweep declined was accepted by a positive-real check")
	}
}

// A parameter-free trig/radical integrand that is complex on the whole real line has no real
// samples; the comparison decides it by the complex sweep (RUBI 4.2.7 sqrt(-1+cos(x)^2)), and still
// rejects a tampered answer.
func TestRubiTrigCarrierComplexValuedRowsMdz9k(t *testing.T) {
	for _, integrand := range []string{"sqrt(-1+cos(x)^2)", "(-1+cos(x)^2)^(3/2)", "1/sqrt(-1+cos(x)^2)", "sqrt(-1+sin(x)^2)"} {
		result, err := IntegrateString(integrand, "x")
		if err != nil || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("%s: integration failed: %v %q", integrand, err, result)
		}
		if !RubiResultEquivalent(integrand, "x", result, "") {
			t.Fatalf("%s: correct answer not accepted: %s", integrand, result)
		}
		if RubiResultEquivalent(integrand, "x", "(101/100)*("+result+")", "") {
			t.Fatalf("%s: tampered answer accepted", integrand)
		}
	}
}

// The rendered verifier capped root-sum blocks at degree 12, so the degree-16 root sums of
// 1/(a +- b*cos(x)^8) (RUBI 4.2.7) declined unseen; at 16 they are decided.
func TestRubiDegreeSixteenRootSumMdz9k(t *testing.T) {
	for _, integrand := range []string{"1/(a+b*cos(x)^8)", "1/(a-b*cos(x)^8)"} {
		result, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b"})
		if err != nil || !strings.Contains(result, "Σ_") {
			t.Fatalf("%s: expected a root-sum answer: %v %q", integrand, err, result)
		}
		if !RubiResultEquivalent(integrand, "x", result, "") {
			t.Fatalf("%s: correct root-sum answer not accepted", integrand)
		}
		if RubiResultEquivalent(integrand, "x", "(11/10)*("+result+")", "") {
			t.Fatalf("%s: tampered root-sum answer accepted", integrand)
		}
	}
}
