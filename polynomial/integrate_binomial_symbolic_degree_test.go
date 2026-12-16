package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// C*x^m*(A+B*X)^p with a symbolic degree: each answer is certified against the integrand as written.
func TestBinomialSymbolicDegreeCertified(t *testing.T) {
	cases := []struct{ integrand, needs string }{
		{"1/(a+b*x^n)", "Hypergeometric2F1(1, 1/n"},
		{"x^2/(a+b*x^n)", "Hypergeometric2F1"},
		{"1/(a+b*x^n)^2", "Hypergeometric2F1(2"},
		{"(a+b*x^n)^p", "Hypergeometric2F1(-p"},
		{"x^m*(a+b*x^n)^p", "(1 + m)/n"},
		{"sqrt(a+b*x^n)/x^3", "Hypergeometric2F1(-1/2"},
		{"(a-b*x^(2*n))^(1/3)*sqrt(c*x)", "Hypergeometric2F1"},
		{"3/(a+b*(c*x)^n)", "(c*x)^n"},
		{"1/(2-3*x^(n/2))", "Hypergeometric2F1"},
		{"(a+b*x^n)^(1/3)*sqrt(c+d*x^n)", "AppellF1"},
		{"x/((a+b*x^n)*(c+d*x^n)^(1/2))", "AppellF1"},
	}
	for _, c := range cases {
		outcome, err := IntegrateExpr(c.integrand, "x", &IntegrateOptions{AllowHeuristics: true})
		if err != nil {
			t.Errorf("%s: %v", c.integrand, err)
			continue
		}
		if outcome.Status != IntegrationStatusSuccess || !strings.Contains(outcome.Formatted, c.needs) {
			t.Errorf("%s: status %q, answer %q (want %q in it)", c.integrand, outcome.Status, outcome.Formatted, c.needs)
			continue
		}
		if outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
			t.Errorf("%s: semantics %v", c.integrand, outcome.Semantics)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, outcome.Formatted, "x"); !ver.Certifies() {
			t.Errorf("%s: %q is not certified: %s", c.integrand, outcome.Formatted, ver.Details)
		}
		// A tampered answer is refuted.
		at := strings.Index(outcome.Formatted, "Hypergeometric2F1(")
		if at < 0 {
			at = strings.Index(outcome.Formatted, "AppellF1(")
		}
		tampered := outcome.Formatted[:at] + "(11/10)*" + outcome.Formatted[at:]
		if verifyHypergeometricAnswerByComplexAD(c.integrand, tampered, "x").Certifies() {
			t.Errorf("%s: tampered answer certified: %s", c.integrand, tampered)
		}
	}
}

// Outside the class: a rational degree (the integer reader's and the elementary routes'), two different
// symbolic powers, s = 0, a non-binomial base. And the elementary members keep their elementary answers.
func TestBinomialSymbolicDegreeDeclines(t *testing.T) {
	for _, integrand := range []string{
		"1/(a+b*x^3)", "1/(a+b*x^(3/2))", "1/(a+b*x^n+c*x^(2*n))", "1/(a+b*x^n+c*x^k)", "1/(x*(a+b*x^n))",
		"1/(a+b*x^n+sin(x))", "(a+b*x^n)^p*(c+d*x^k)^q", "1/(a+b*n^x)",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", integrand, errs)
		}
		if answer, ok := binomialSymbolicDegreeCandidate(parsed, "x"); ok {
			t.Errorf("%s: answered %s", integrand, answer)
		}
	}
	for _, integrand := range []string{"x^(n-1)/(a+b*x^n)", "(a+b*x^n)^2"} {
		outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowHeuristics: true})
		// (These elementary answers carry the status "unsupported" today, as before this route.)
		if err != nil || outcome == nil || !strings.Contains(outcome.Formatted, "log(") && !strings.Contains(outcome.Formatted, "exp(") || strings.Contains(outcome.Formatted, "Hypergeometric") {
			t.Errorf("%s: the elementary answer was replaced: %v %v", integrand, outcome, err)
		}
	}
	// A nested request does not run the fallback.
	if _, ok := appellF1FallbackOutcome("1/(a+b*x^n)", "x", nil, &IntegrateOptions{AllowHeuristics: true, nestedWork: true}, nil); ok {
		t.Error("the fallback ran on a nested request")
	}
}

// RUBI 8.10: F(u)*D(u) with u a product of unspecified functions, F a binomial of symbolic degree. The
// abstract-function check decides D(answer) - integrand with Hypergeometric2F1 evaluated at 256 bits
// (special_function_hyp2f1_big.go).
func TestAbstractFunctionBinomialSymbolicDegree(t *testing.T) {
	integrand := "(g(x)*Derivative(1)(f)(x)+f(x)*Derivative(1)(g)(x))/(a+b*(f(x)*g(x))^n)"
	outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowHeuristics: true})
	if err != nil || outcome.Status != IntegrationStatusSuccess || !strings.Contains(outcome.Formatted, "Hypergeometric2F1") {
		t.Fatalf("%s: %v %v", integrand, outcome, err)
	}
	answer := outcome.Formatted
	if !RubiResultEquivalent(integrand, "x", answer, "") {
		t.Errorf("the harness check does not accept %s", answer)
	}
	at := strings.Index(answer, "Hypergeometric2F1")
	if abstractFunctionCheck(integrand, answer[:at]+"(11/10)*"+answer[at:], "x") {
		t.Error("tampered answer accepted")
	}
}

// Variations outside the corpus, each accepted by the abstract-function check.
func TestAbstractFunctionBinomialSymbolicDegreeVariations(t *testing.T) {
	for _, integrand := range []string{"Derivative(1)(f)(x)/(a+b*f(x)^n)", "f(x)^2*Derivative(1)(f)(x)*(a+b*f(x)^n)^p"} {
		outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowHeuristics: true})
		if err != nil || outcome.Status != IntegrationStatusSuccess || !strings.Contains(outcome.Formatted, "Hypergeometric2F1") {
			t.Errorf("%s: %v %v", integrand, outcome, err)
			continue
		}
		if !abstractFunctionCheck(integrand, outcome.Formatted, "x") {
			t.Errorf("%s: %s fails the abstract-function check", integrand, outcome.Formatted)
		}
	}
}

// The jet check: zero for the true primitive; a wrong parameter, a wrong factor and a value the evaluator
// declines (the argument on the cut is not reachable here, c = 0 is) are never "zero".
func TestAbstractFunctionJetCheckWithHypergeometric2F1(t *testing.T) {
	integrand := "Derivative(1)(f)(x)/(a+b*f(x)^n)"
	if v := abstractFunctionJetCheck(integrand, "(Hypergeometric2F1(1, 1/n, (1 + n)/n, (-b)/a*f(x)^n)*f(x))/a", "x"); v != afZero {
		t.Errorf("jet check of the true primitive: %v", v)
	}
	for _, wrong := range []string{
		"(Hypergeometric2F1(1, 2/n, (1 + n)/n, (-b)/a*f(x)^n)*f(x))/a",
		"(11/10)*(Hypergeometric2F1(1, 1/n, (1 + n)/n, (-b)/a*f(x)^n)*f(x))/a",
		"(Hypergeometric2F1(1, 1/n, 0, (-b)/a*f(x)^n)*f(x))/a",
	} {
		if v := abstractFunctionJetCheck(integrand, wrong, "x"); v == afZero {
			t.Errorf("jet check accepted %s", wrong)
		}
	}
}
