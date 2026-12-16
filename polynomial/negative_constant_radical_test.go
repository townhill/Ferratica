package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Regression for Ferratica-rgft: containsNegativeConstantRadical tested the substring
// "sqrt(-" followed by a digit, so it fired on every radicand whose first printed term is a
// negative number (sqrt(-1 + x), sqrt(-2 + 3*x), sqrt(-10*x^2 - x + 3), sqrt(-2*x + 1)), not only
// on a radical of a negative CONSTANT. formattedVerificationSkipReason then answered "complex
// splitting-field form", the service skipped secondary verification of correct answers, and
// RubiResultEquivalent refused them unseen, so the RUBI harness printed DIFFER.

const (
	rgftIntegrandReciprocal = "1/(sqrt(-1+x)*sqrt(1+x))"
	rgftAnswerReciprocal    = "log(x + sqrt(-1 + x)*sqrt(1 + x))"

	rgftIntegrandX2 = "x^2*sqrt(-1+x)*sqrt(1+x)"
	rgftAnswerX2    = "((1/4)*x^3 - (1/8)*x)*sqrt(-1 + x)*sqrt(1 + x) - (1/8)*log(x + sqrt(-1 + x)*sqrt(1 + x))"

	rgftIntegrandTwoLinear = "1/(x*sqrt(-2+3*x)*sqrt(3+5*x))"
	rgftAnswerTwoLinear    = "1/sqrt(6)*arctan(((-x - 12)/(2*sqrt(-2 + 3*x)*sqrt(3 + 5*x)))/sqrt(6))"

	// RootSum answer: verifyRenderedRootSumNumeric certifies it, but the complex-form check used to
	// precede the RootSum branch of formattedVerificationSkipReason.
	rgftIntegrandRootSum = "sqrt(1-2*x)/((2+3*x)*(3+5*x)^(3/2))"
	rgftAnswerRootSum    = "(-2/5)*sqrt(-10*x^2 - x + 3)/(x + 3/5) + Σ_{z: z^2 + 7 = 0} ((1/2)*z)*log(sqrt(-10*x^2 - x + 3) + ((37/14)*z)*x + (10/7)*z)"

	// Genuinely complex constants: sqrt(-2) and (-2)^(3/2) are radicals of a negative constant and
	// must keep being classed as complex. The answer verifies numerically.
	rgftIntegrandComplex = "sqrt(1-2*x)*sqrt(3+5*x)"
	rgftAnswerComplex    = "((-121/4)*atanh((sqrt(5)*sqrt(1 + (-2)*x))/(sqrt(-2)*sqrt(3 + 5*x))))/((-2)^(3/2)*5^(3/2)) + ((1/2)*(1 + (-2)*x)^(3/2)*sqrt(3 + 5*x))/(-2) + ((-11/4)*sqrt(1 + (-2)*x)*sqrt(3 + 5*x))/(-10)"
)

func TestContainsNegativeConstantRadical_RealRadicalsOfPolynomials(t *testing.T) {
	// A negative first term in the radicand does not make the radical a radical of a negative
	// constant: these all mention the variable.
	for _, s := range []string{
		// Odd root indices of a negative constant are real under the real-root convention and
		// were never flagged by the old detector: they must stay verifiable.
		"cbrt(-5)",
		"x*cbrt(-5)",
		"(-8)^(1/3)",
		"sqrt(-1 + x)",
		"log(x + sqrt(-1 + x)*sqrt(1 + x))",
		rgftAnswerReciprocal,
		rgftAnswerX2,
		rgftAnswerTwoLinear,
		"sqrt(-2 + 3*x)",
		"sqrt(-10*x^2 - x + 3)/(x + 3/5)",
		rgftAnswerRootSum,
		"sqrt(-2*x + 1)",
		"sqrt(x - 1)",
		"sqrt(-x)",
		"sqrt(-3*x^2)",
		"(-x)^(1/2)",
		"(-x + 1)^(3/2)",
		"cbrt(-1 + x)",
		"cbrt(-5*x)",
		"sqrt(-1/2 + x/3)",
		"sqrt(-1 + y)*sqrt(-2 + a*x)",
		// No negative constant under any radical.
		"sqrt(2)*x",
		"(-2)^2",
		"(-2)^(-3)",
		"2^(-1/2)",
		"-2^(3/2)",
		"x^(1/2)",
		"(-2)^x",
		"atan(x) + log(x + 1)",
		"x^2 + 1",
		"",
	} {
		if containsNegativeConstantRadical(s) {
			t.Errorf("containsNegativeConstantRadical(%q) = true, want false", s)
		}
	}
}

func TestContainsNegativeConstantRadical_RadicalsOfNegativeConstants(t *testing.T) {
	for _, s := range []string{
		"sqrt(-2)",
		"sqrt(-3)*x",
		"SQRT(-2)",
		"sqrt( -7 )",
		"sqrt(-1)",
		"sqrt(-1/2304)",
		"sqrt((-1)/2304)",
		"sqrt(1 - 3)",
		"x/sqrt(-6) + log(x)",
		"atanh(sqrt(5)/(sqrt(-2)*sqrt(3+5*x)))",
		"(-2)^(3/2)",
		"(-1)^(1/2)",
		"(-2)^(-1/2)",
		"(-1/2304)^(1/4)",
		rgftAnswerComplex,
		// An answer that mixes a radical of a polynomial with a radical of a negative constant.
		"sqrt(-1 + x) + sqrt(-3)",
	} {
		if !containsNegativeConstantRadical(s) {
			t.Errorf("containsNegativeConstantRadical(%q) = false, want true", s)
		}
	}
}

// The rendered Σ_{z: P(z)=0} display syntax is not parseable, so the detector falls back to the
// text form: only sqrt of a whole negative numeric literal counts, never the bare "sqrt(-<digit>"
// prefix that caused rgft.
func TestContainsNegativeConstantRadical_UnparsableFallback(t *testing.T) {
	cases := []struct {
		s    string
		want bool
	}{
		{"Σ_{z: z^2 + 7 = 0} z*log(x + sqrt(-2))", true},
		{"Σ_{z: z^2 + 7 = 0} z*log(x + sqrt(-1/2304)*x)", true},
		{"Σ_{z: z^2 + 7 = 0} z*log(x + sqrt(-2.5))", true},
		{"Σ_{z: z^2 + 7 = 0} z*log(x + sqrt( -3 ))", true},
		{"Σ_{z: z^2 + 7 = 0} z*log(sqrt(-1 + x))", false},
		{"Σ_{z: z^2 + 7 = 0} z*log(sqrt(-10*x^2 - x + 3))", false},
		{"Σ_{z: z^2 + 7 = 0} z*log(sqrt(-2*x + 1))", false},
		{"Σ_{z: z^2 + 7 = 0} z*log(sqrt(-2 + 3*x))", false},
		{"Σ_{z: z^2 + 7 = 0} z*log(x + 1)", false},
	}
	for _, tc := range cases {
		if _, errs := parser.Parse(tc.s); len(errs) == 0 {
			t.Fatalf("test premise broken: %q parses, so it does not exercise the text fallback", tc.s)
		}
		if got := containsNegativeConstantRadical(tc.s); got != tc.want {
			t.Errorf("containsNegativeConstantRadical(%q) = %v, want %v", tc.s, got, tc.want)
		}
	}
}

func TestFormattedVerificationSkipReason_NegativeConstantRadical(t *testing.T) {
	cases := []struct {
		name   string
		answer string
		want   string
	}{
		{"reciprocal-two-radicals", rgftAnswerReciprocal, ""},
		{"x2-two-radicals", rgftAnswerX2, ""},
		{"two-linear-radicals-arctan", rgftAnswerTwoLinear, ""},
		{"negative-leading-term-single-radical", "(-1/3)*(-2*x + 1)^(3/2)", ""},
		{"negative-leading-quadratic-radicand", "sqrt(-10*x^2 - x + 3)/(x + 3/5)", ""},
		// The RootSum display answer must reach the RootSum branch, not the complex one.
		{"rootsum", rgftAnswerRootSum, rootSumDisplayFormSkipReason},
		// Genuine complex constants keep the complex decline.
		{"complex-sqrt-minus-two", rgftAnswerComplex, complexSplittingFieldSkipReason},
		{"complex-sqrt-minus-three", "log(x)/sqrt(-3)", complexSplittingFieldSkipReason},
		{"complex-fractional-power", "x*(-2)^(3/2)", complexSplittingFieldSkipReason},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := formattedVerificationSkipReason(tc.answer); got != tc.want {
				t.Errorf("formattedVerificationSkipReason(%q) = %q, want %q", tc.answer, got, tc.want)
			}
			// The RUBI harness classifies through rubiVerificationSkipReason, which layers its own
			// display-form rules AFTER this one, and its own rules never fire on these answers (the
			// inverse-hyperbolic multi-radical rule sits behind the complex check), so the two must
			// agree. This is the part of the RUBI verdict that depends on the detector alone:
			// rubiVerifiesIfCheap's numeric fallback can rescue a wrong "complex" skip, which would
			// otherwise hide a detector regression from the RubiResultEquivalent tests.
			if got := rubiVerificationSkipReason(tc.answer); got != tc.want {
				t.Errorf("rubiVerificationSkipReason(%q) = %q, want %q", tc.answer, got, tc.want)
			}
		})
	}
	if complexSplittingFieldSkipReason != "complex splitting-field form" {
		t.Errorf("complexSplittingFieldSkipReason changed to %q; service Details strings depend on it", complexSplittingFieldSkipReason)
	}
}

// The service-level guard must not stamp a real negative-leading radical answer as skipped:
// verifyByDifferentiationGuarded is where Skipped (public status unsupported) came from.
func TestVerifyByDifferentiationGuarded_NegativeLeadingRadicandIsNotSkipped(t *testing.T) {
	cases := []struct{ integrand, answer string }{
		{rgftIntegrandReciprocal, rgftAnswerReciprocal},
		{rgftIntegrandX2, rgftAnswerX2},
		{rgftIntegrandTwoLinear, rgftAnswerTwoLinear},
	}
	for _, tc := range cases {
		ver := verifyByDifferentiationGuarded(tc.integrand, tc.answer, "x")
		if ver == nil {
			// An inconclusive guarded verification is acceptable; what is not acceptable is the
			// complex-form skip, which the formattedVerificationSkipReason test above pins.
			continue
		}
		if ver.IsSkipped() && ver.Details != "" && strings.Contains(ver.Details, complexSplittingFieldSkipReason) {
			t.Errorf("verifyByDifferentiationGuarded(%q, %q) skipped as %q", tc.integrand, tc.answer, ver.Details)
		}
	}
}

// rgftOtherReference returns a reference string that is neither a whitespace nor a canonical-display variant
// of answer (it differs by an additive constant), so RubiResultEquivalent's verdict must come
// from verification of the answer against the integrand.
func rgftOtherReference(answer string) string {
	return "(" + answer + ") + 7"
}

func TestRubiResultEquivalent_NegativeLeadingRadicand(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		answer    string
	}{
		{"reciprocal-two-radicals", rgftIntegrandReciprocal, rgftAnswerReciprocal},
		{"x2-two-radicals", rgftIntegrandX2, rgftAnswerX2},
		{"two-linear-radicals-arctan", rgftIntegrandTwoLinear, rgftAnswerTwoLinear},
		// RootSum answer: certified by the rendered RootSum numeric check, which the complex-form
		// check used to pre-empt.
		{"rootsum-negative-leading-radicand", rgftIntegrandRootSum, rgftAnswerRootSum},
		// Variations on the family: a negative first term in the radicand, one or two radicals.
		{"x2-over-sqrt-x2-minus-1", "x^2/(sqrt(-1+x)*sqrt(1+x))", "1/2*x*sqrt(-1 + x)*sqrt(1 + x) + 1/2*log(x + sqrt(-1 + x)*sqrt(1 + x))"},
		{"sqrt-of-negative-leading-linear", "sqrt(-2+3*x)", "2/9*(-2 + 3*x)*sqrt(-2 + 3*x)"},
		{"reciprocal-negative-leading-linear", "1/sqrt(-2+3*x)", "2/3*sqrt(-2 + 3*x)"},
		{"negative-x-coefficient", "sqrt(-2*x+1)", "(-1/3)*(-2*x + 1)*sqrt(-2*x + 1)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := RubiResultEquivalent(tc.integrand, "x", tc.answer, rgftOtherReference(tc.answer)); !got {
				t.Errorf("RubiResultEquivalent(%q, x, %q, ...) = false, want true (correct antiderivative refused unseen)", tc.integrand, tc.answer)
			}
		})
	}
}

func TestRubiResultEquivalent_NegativeLeadingRadicandRejectsWrongAnswers(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		wrong     string
		reference string // a correct antiderivative, which the wrong answer must not match
	}{
		{
			"x2-over-sqrt-x2-minus-1-coefficient-one-third",
			"x^2/(sqrt(-1+x)*sqrt(1+x))",
			"1/3*x*sqrt(-1 + x)*sqrt(1 + x) + 1/2*log(x + sqrt(-1 + x)*sqrt(1 + x))",
			"1/2*x*sqrt(-1 + x)*sqrt(1 + x) + 1/2*log(x + sqrt(-1 + x)*sqrt(1 + x))",
		},
		{
			"x2-two-radicals-wrong-log-coefficient",
			rgftIntegrandX2,
			"((1/4)*x^3 - (1/8)*x)*sqrt(-1 + x)*sqrt(1 + x) - (1/7)*log(x + sqrt(-1 + x)*sqrt(1 + x))",
			rgftAnswerX2,
		},
		{
			"reciprocal-wrong-argument",
			rgftIntegrandReciprocal,
			"log(x + 2*sqrt(-1 + x)*sqrt(1 + x))",
			rgftAnswerReciprocal,
		},
		{
			"negative-x-coefficient-wrong-power-coefficient",
			"sqrt(-2*x+1)",
			"(-1/2)*(-2*x + 1)^(3/2)",
			"(-1/3)*(-2*x + 1)^(3/2)",
		},
		{
			"complex-constant-wrong-coefficient",
			rgftIntegrandComplex,
			"((-121/5)*atanh((sqrt(5)*sqrt(1 + (-2)*x))/(sqrt(-2)*sqrt(3 + 5*x))))/((-2)^(3/2)*5^(3/2)) + ((1/2)*(1 + (-2)*x)^(3/2)*sqrt(3 + 5*x))/(-2) + ((-11/4)*sqrt(1 + (-2)*x)*sqrt(3 + 5*x))/(-10)",
			rgftAnswerComplex,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := RubiResultEquivalent(tc.integrand, "x", tc.wrong, tc.reference); got {
				t.Errorf("RubiResultEquivalent(%q, x, %q, ...) = true, want false (wrong antiderivative accepted)", tc.integrand, tc.wrong)
			}
		})
	}
}

// A genuinely complex-constant answer is still declined by the SYMBOLIC verifier (that decline is
// what the complex splitting-field guard exists for) but is certified by the bounded numeric
// derivative check, which rubiVerifiesIfCheap now tries for exactly that skip reason.
func TestRubiResultEquivalent_ComplexConstantAnswerVerifiesNumerically(t *testing.T) {
	if got := formattedVerificationSkipReason(rgftAnswerComplex); got != complexSplittingFieldSkipReason {
		t.Fatalf("premise: skip reason = %q, want the complex splitting-field decline", got)
	}
	if !RubiResultEquivalent(rgftIntegrandComplex, "x", rgftAnswerComplex, rgftOtherReference(rgftAnswerComplex)) {
		t.Errorf("RubiResultEquivalent(%q, x, complex-constant answer, ...) = false, want true", rgftIntegrandComplex)
	}
}

// End to end through the service: the single-radical answers below are certified by exact
// differentiation, so they must come back Verified. Before the fix the service printed
// "skipped: complex splitting-field form" for them (public status success but verified=false).
func TestIntegrateExpr_NegativeLeadingRadicandIsVerifiedNotSkipped(t *testing.T) {
	for _, in := range []string{
		"sqrt(-2+3*x)",
		"sqrt(-1+x)",
		"x/sqrt(-3+2*x)",
		"sqrt(-2*x+1)",
	} {
		t.Run(in, func(t *testing.T) {
			o, err := IntegrateExpr(in, "x", DefaultIntegrateOptions(), NoOpTracer{})
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr(%q) error: %v", in, err)
			}
			if o.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) status = %v, formatted %q", in, o.Status, o.Formatted)
			}
			details := ""
			if o.Certificate != nil && o.Certificate.Verification != nil {
				details = o.Certificate.Verification.Details
			}
			if strings.Contains(details, complexSplittingFieldSkipReason) {
				t.Errorf("IntegrateExpr(%q) = %q skipped as %q", in, o.Formatted, details)
			}
			if o.Certificate == nil || !o.Certificate.Verified {
				t.Errorf("IntegrateExpr(%q) = %q not verified: %q", in, o.Formatted, details)
			}
		})
	}
}
