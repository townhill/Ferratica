package polynomial

import (
	"regexp"
	"strings"
	"testing"
)

// The pre-exact special-function routes (trySpecial / trySpecialTheoremOnly in
// integration_special_candidates.go) build their answer from text pieces and shipped it as built:
// int ln(x)*exp(x) printed (exp(x))*log(x) + ((((-(1)))))*(Ei(x)). They now reprint it with
// TidyDisplayString before acceptance.

// specialAnswerDisplayCases covers the three routes that printed untidy text: the Ei/Laurent
// recurrence with a logarithm, the Ei partial fractions of exp times a rational function, and
// log times sin/cos through Si/Ci.
var specialAnswerDisplayCases = []struct {
	integrand string
	want      string
}{
	// exp-log-laurent-ei-recurrence: rate 1, 2, -1 and symbolic, a monomial factor, log(c*x^m).
	{"ln(x)*exp(x)", "exp(x)*log(x) - Ei(x)"},
	{"ln(x)*exp(2*x)", "(1/2)*exp(2*x)*log(x) - (1/2)*Ei(2*x)"},
	{"ln(x)*exp(-x)", "-exp(-x)*log(x) + Ei(-x)"},
	{"ln(x)*exp(a*x)", "exp(a*x)*log(x)/a - Ei(a*x)/a"},
	{"x*ln(x)*exp(x)", "exp(x)*x*log(x) - exp(x) - exp(x)*log(x) + Ei(x)"},
	{"ln(3*x^2)*exp(x)", "exp(x)*log(3*x^2) - 2*Ei(x)"},
	// hyperexp-rational-linear-pole-ei: a simple pole, a double pole, a shifted triple pole.
	{"exp(x)/x", "Ei(x)"},
	{"exp(x)/x^2", "Ei(x) - exp(x)/x"},
	{"exp(3*x)/(x-2)^3", "(9/2)*exp(6)*Ei(3*(x - 2)) - (3*exp(3*x))/(2*(x - 2)) - exp(3*x)/(2*(x - 2)^2)"},
	// log-times-trig-sici.
	{"ln(x)*sin(x)", "-log(x)*cos(x) + Ci(x)"},
	{"ln(x)*cos(x)", "log(x)*sin(x) - Si(x)"},
}

func TestSpecialFunctionAnswersPrintTidy(t *testing.T) {
	for _, tc := range specialAnswerDisplayCases {
		t.Run(tc.integrand, func(t *testing.T) {
			outcome, err := integrateStringOutcome(tc.integrand, "x", nil, AlgebraicLogDisplayExplicit)
			if err != nil {
				t.Fatalf("integrate %q: %v", tc.integrand, err)
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("integrate %q: status %v, text %q", tc.integrand, outcome.Status, outcome.Formatted)
			}
			got := publicIntegrationText(outcome)
			if got != tc.want {
				t.Errorf("integrate %q:\n got  %s\n want %s", tc.integrand, got, tc.want)
			}
			// The printed text is the text that was accepted: it must survive the independent
			// refuter on its own, not only the string the route first built.
			if refuted, detail := preExactIndependentRefutation(tc.integrand, got, "x", nil); refuted {
				t.Errorf("integrate %q: printed answer %q refuted: %s", tc.integrand, got, detail)
			}
		})
	}
}

// No answer of these routes may carry the artifacts of text assembly, whatever its exact form:
// more integrands of the same families, without pinning their text.
func TestSpecialFunctionAnswersCarryNoAssemblyArtifacts(t *testing.T) {
	integrands := []string{
		"ln(x)*exp(3*x)", "ln(x)*exp(-2*x)", "ln(2*x)*exp(x)", "x^2*ln(x)*exp(x)", "ln(x)*exp(b*x)",
		"exp(2*x)/x", "exp(-x)/x", "exp(x)/x^3", "exp(x)/(x+1)", "exp(2*x)/(x-1)^2",
		"ln(x)*sin(3*x)", "ln(x)*cos(2*x)",
	}
	for _, tc := range specialAnswerDisplayCases {
		integrands = append(integrands, tc.integrand)
	}
	artifacts := []string{"((((", "(-(1))", "((1)/", "/(1)", " 1*", "-1*", "+ -", "+ (-"}
	// A coefficient (-1)*, not the tail of a call such as exp(-1)*Ei(x + 1).
	minusOneFactor := regexp.MustCompile(`(^|[^A-Za-z0-9_])\(-1\)\*`)
	for _, integrand := range integrands {
		t.Run(integrand, func(t *testing.T) {
			outcome, err := integrateStringOutcome(integrand, "x", nil, AlgebraicLogDisplayExplicit)
			if err != nil {
				t.Fatalf("integrate %q: %v", integrand, err)
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("integrate %q: status %v, text %q", integrand, outcome.Status, outcome.Formatted)
			}
			got := publicIntegrationText(outcome)
			for _, artifact := range artifacts {
				if strings.Contains(got, artifact) {
					t.Errorf("integrate %q: answer %q contains %q", integrand, got, artifact)
				}
			}
			if minusOneFactor.MatchString(got) {
				t.Errorf("integrate %q: answer %q has a factor (-1)", integrand, got)
			}
			if wrappedInOnePairOfParens(got) {
				t.Errorf("integrate %q: answer %q is wrapped in redundant parentheses", integrand, got)
			}
			if refuted, detail := preExactIndependentRefutation(integrand, got, "x", nil); refuted {
				t.Errorf("integrate %q: printed answer %q refuted: %s", integrand, got, detail)
			}
		})
	}
}

// wrappedInOnePairOfParens reports whether the first character of s is a parenthesis closed by
// its last character, as in (Ei(x)) and not in (9/2)*Ei(3*(x - 2)).
func wrappedInOnePairOfParens(s string) bool {
	if !strings.HasPrefix(s, "(") || !strings.HasSuffix(s, ")") {
		return false
	}
	depth := 0
	for i, ch := range s {
		switch ch {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i == len(s)-1
			}
		}
	}
	return false
}
