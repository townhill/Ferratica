package polynomial_test

import (
	"strings"
	"testing"

	_ "ferratica/algebraic"
	"ferratica/polynomial"
)

// RUBI independent test suites, batch 01. Each row reaches RubiResultEquivalent through the public
// string API, as the corpus harness does, and an 11/10 copy of the answer must not compare equal, so that
// a verifier that accepts anything fails here. The second half of each group is a variation that is
// not in the corpus, for the family rather than the row.
func TestRubiIndependentSuitesRowsB01(t *testing.T) {
	groups := map[string][]struct {
		integrand string
		params    []string
	}{
		"answers the verifiers could not read": {
			{"log(1/x^4+x^4)", nil}, // omega(n,k)
			{"1/(-2+x^6)", nil},
			{"1/(1+x^8)", nil},
			{"1/(3+x^8)", nil},
			{"x^6/(3+2*x^5)^3", nil}, // a constant below the old 1e-13 "at zero" guard
			{"1/((3-2*x)^(21/2)*(1+x+2*x^2)^10)", nil},
			{"x/((1+x)*(1-x^3)^(1/3))", nil}, // sqrt(-3) next to a Σ block
			{"(1-x^3)^(1/3)/(1+x)", nil},
			{"(a+b*x)/((1-x^2)^(1/3)*(3+x^2))", []string{"a", "b"}},
			{"log(x+sqrt(-1+x^2))/(1+x^2)^(3/2)", nil}, // acosh
			{"(1/e^log(cos(x))+e^log(cos(x)))*tan(x)", []string{"e"}},
			{"(-8-8*x-x^2-3*x^3+7*x^4+4*x^5+2*x^6)/((-1+2*x^2)^2*sqrt(1+2*x^2+4*x^3+x^4))", nil}, // 256-bit
		},
		"radical normal form": {
			{"1/(sqrt(1-x)+sqrt(1+x))^2", nil},
			{"(cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", nil},
			{"1/(sqrt(2-x)+sqrt(2+x))^2", nil},
			{"1/(sqrt(1-x)-sqrt(1+x))^2", nil},
			{"x/(sqrt(1-x)+sqrt(1+x))^2", nil},
			{"(cos(2*x)+sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", nil},
		},
		"binomial cofactor": {
			{"(1-x^3)^(1/3)/(2+x)", nil},
			{"(2+x)/((1+x+x^2)*(2+x^3)^(1/3))", nil},
			{"(1+x)/((1+x+x^2)*(a+b*x^3)^(1/3))", []string{"a", "b"}},
			{"(1+x^2)^(1/3)/(2+x)", nil},
			{"(1-x^4)^(1/4)/(2+x)", nil},
			{"(1-x)/((1-x+x^2)*(a+b*x^3)^(1/3))", []string{"a", "b"}},
		},
		"double angle": {
			{"cosh(x)*(-cosh(2*x)+tanh(x))/((sinh(x)^2+sinh(2*x))*sqrt(sinh(2*x)))", nil},
			{"sech(x)*(cosh(2*x)-tanh(x))/sqrt(sinh(2*x))", nil},
			{"cos(x)*(cos(2*x)+tan(x))/((sin(x)^2+sin(2*x))*sqrt(sin(2*x)))", nil},
		},
		"by parts": {
			{"log(e^cos(x))", []string{"e"}},
			{"arcsin(sinh(x))*sech(x)^4", nil},
			{"e^x*arcsin(tanh(x))", []string{"e"}},
			{"log(e^sin(x))", []string{"e"}},
			{"x*log(exp(cos(x)))", nil},
			{"arcsin(sinh(x))*sech(x)^2", nil},
			{"exp(2*x)*arcsin(tanh(x))", nil},
			{"exp(x)*arccos(tanh(x))", nil},
		},
		"expanded radicand": {
			{"(-2+a+x)/((-a+x)*sqrt((2-a)*a*x+(-1-2*a+a^2)*x^2+x^3))", []string{"a"}},
			{"(-a+(-1+2*a)*x)/((-a+x)*sqrt(a^2*x-(-1+2*a+a^2)*x^2+(-1+2*a)*x^3))", []string{"a"}},
		},
		"nested radical": {
			{"sqrt(x^2+sqrt(1+x^4))/((1+x)*sqrt(1+x^4))", nil},
			{"sqrt(x^2+sqrt(1+x^4))/((1+x)^2*sqrt(1+x^4))", nil},
			{"sqrt(x^2+sqrt(1+x^4))/((2+x)*sqrt(1+x^4))", nil},
		},
	}
	for name, rows := range groups {
		for _, row := range rows {
			t.Run(name+"/"+strings.ReplaceAll(row.integrand, "/", "÷"), func(t *testing.T) {
				result, err := polynomial.IntegrateStringWithParams(row.integrand, "x", row.params)
				if err != nil {
					t.Fatalf("%s: %v", row.integrand, err)
				}
				if polynomial.IsNoElementaryAnswerOutput(result) {
					t.Fatalf("%s: no answer: %s", row.integrand, result)
				}
				if !polynomial.RubiResultEquivalent(row.integrand, "x", result, "") {
					t.Errorf("%s: not certified: %s", row.integrand, result)
				}
				if polynomial.RubiResultEquivalent(row.integrand, "x", "(11/10)*("+result+")", "") {
					t.Errorf("%s: the 11/10 copy compared equal: %s", row.integrand, result)
				}
			})
		}
	}
}

// The certified verdicts and pinned declines stay as they were: the post-failure chain may add an answer
// only where nothing has been decided, and an Ei, 2F1 or F1 sum is no reason to give up a proof.
// sqrt(x)*arcsin(x), undecided by the core, gets a certified 2F1 answer from the arcsin by-parts routes
// since RUBI batch 24 (pinned in round10_probe_c837_regression_test.go).
//
// The proved rows keep their exact verdict text (user decision 2026-11-25, Ferratica-d3ix8). Since RUBI
// batches 20/21 the quartic elliptic route and the quadratic-power route (Appell F1) answered x/((x+2)*sqrt(1+x^4))
// and 1/((x-1)*sqrt(x^6+1)) after the core's proof, unseen, because the shard gate never ran this test; those routes
// and the even-quartic reparametrization now decline after a proof (quarticEllipticRoute,
// quarticEvenReparamFallbackOutcome, quadraticPowerFallbackOutcome). x^4/((x-1)*sqrt(2*x^6+6))
// is undecided at the core, so a route may still answer it; the quadratic-power route does, and its answer is
// accepted only when the complex-AD certificate confirms it and refutes an 11/10 copy (an elementary or uncertified
// answer fails).
func TestPostFailureRewritesKeepVerdictsB01(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		want      string
		special   bool // undecided at the core: a certified special-function antiderivative may replace want
	}{
		{"x/((x+2)*sqrt(1+x^4))", "Non-elementary integral", false},
		{"1/((x-1)*sqrt(x^6+1))", "Non-elementary integral", false},
		{"x^4/((x-1)*sqrt(2*x^6+6))", polynomial.UndecidedIntegralText, true},
		{"exp(exp(x))^2+x", "Non-elementary integral", false},
	} {
		got, err := polynomial.IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if got != tc.want && !(tc.special && reportedTargetSpecialAnswer(tc.integrand, got)) {
			t.Errorf("%s: %s, want %s", tc.integrand, got, tc.want)
		}
	}
}
