package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-uvrv3: an answer that is right off the real axis and for x > 0 can be wrong for x < 0, where x lies on
// the cut of log and sqrt.

func TestAnswerWrongOnTheRealLineIsRefuted(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		params            []string
	}{
		{"arctan(x)*(1/(1+x^2)+(log(x)+log(1/x))/x)", "(1/2)*arctan(x)^2", nil},
		{"(log(x)+log(1/x))/(x^2+1)", "0", nil},
		{"sqrt(1/x)", "2*sqrt(x)", nil},
		{"1/(x*sqrt(x^2-1))", "arcsec(x)", nil},
		{"sqrt(a*x)", "(2/3)*sqrt(a)*x^(3/2)", []string{"a"}},
		// abs and sign are read with the sign of their argument at the point.
		{"log((1+2*x)/(1+3*x))/x", "polylog(2,-3*x)-polylog(2,-2*x)", nil}, // wrong for -1/2 < x < -1/3 alone
		{"sign(x)*log(x)/x", "(1/2)*log(x)^2", nil},
		{"abs(x)*log(x)/x^2", "(1/2)*log(x)^2", nil},
		{"sign(x-2)*log(x)^2/x", "-(1/3)*log(x)^3", nil},
		{"abs(x-1)", "x^2/2-x", nil},
		{"abs(x+a)/(x+a)", "x", []string{"a"}},
		{"1/x", "-log(abs(x))", nil},
	} {
		// The limits of the final check: a candidate with a merged radical is read in the form it is shipped in.
		if refuted, _ := preExactIndependentRefutationLimits(c.integrand, c.answer, "x", c.params, preExactVetoLimits); !refuted {
			t.Errorf("%s: the answer %s was not refuted", c.integrand, c.answer)
		}
		out := vetoRefutedFinalOutcome(c.integrand, "x", &IntegrateOptions{Params: c.params}, &IntegrationOutcome{Formatted: c.answer, Status: IntegrationStatusSuccess})
		if out.Status == IntegrationStatusSuccess && out.Formatted == c.answer {
			t.Errorf("%s: the final check let %s through", c.integrand, c.answer)
		}
	}
}

func TestRightAnswerOnACutIsKept(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		params            []string
	}{
		{"1/x", "log(x)", nil},
		{"log(x)/x", "(1/2)*log(x)^2", nil},
		{"log(1/x)/x", "-(1/2)*log(1/x)^2", nil},
		{"sqrt(1/x)", "2*x*sqrt(1/x)", nil},
		{"sqrt(1-x^2)/x", "sqrt(1-x^2)-arctanh(sqrt(1-x^2))", nil},
		{"sqrt(a*x)", "(2/3)*x*sqrt(a*x)", []string{"a"}},
		{"arcsin(x/a)^2/sqrt(a^2-x^2)", "a*sqrt(1-x^2/a^2)/(3*sqrt(a^2-x^2))*arcsin(x/a)^3", []string{"a"}},
		{"1/(x^2*sqrt(x))", "-2/(3*x*sqrt(x))", nil},
		{"log((1+2*x)/(1+3*x))/x", "log(x)*log((2*x+1)/(3*x+1))+(log(1+3*x)-log(1+2*x))*log(x)+polylog(2,-3*x)-polylog(2,-2*x)", nil},
		{"sign(x)*log(x)/x", "(1/2)*sign(x)*log(x)^2", nil},
		{"abs(x)*log(x)/x^2", "(1/2)*sgn(x)*log(x)^2", nil},
		{"abs(x+a)/(x+a)", "abs(x+a)", []string{"a"}},
		{"1/x", "log(abs(x))", nil},
		{"abs(x)^3", "(1/4)*x*abs(x)^3", nil},
		{"abs(log(x))", "sign(log(x))*(x*log(x)-x)", nil}, // log(x) is not real for x < 0: no sign is read there
		{"x*abs(a)", "x^2*abs(a)/2", []string{"a"}},
	} {
		if refuted, why := preExactIndependentRefutation(c.integrand, c.answer, "x", c.params); refuted {
			t.Errorf("%s: the right answer %s was refuted: %s", c.integrand, c.answer, why)
		}
	}
}

func TestSignsAt(t *testing.T) {
	binding := map[string]complex128{"a": -3}
	for _, c := range []struct {
		in   string
		x    float64
		want string // "" when no sign is read
	}{
		{"abs(x)", -2, "-1*x"},
		{"abs(x)", 2, "1*x"},
		{"sign(x+a)*sin(x)", 2, "-1*sin(x)"},
		{"sgn(abs(x)+a)", -2, "-1"},
		{"log(abs(x-1))/x", 0.5, "log(-1*(x-1))/x"},
		{"x+a", 1, "x+a"},
		{"abs(x)", 0, ""},
		{"abs(x+a)", 3, ""},
		{"abs(log(x))", -2, ""},
		{"abs(sqrt(x))", -2, ""},
		{"abs(noSuchFunction(x))", 1, ""},
	} {
		got, ok := signsAt(parse55txl(t, c.in), "x", binding, c.x)
		if ok != (c.want != "") || ok && formatExpr(got) != formatExpr(parse55txl(t, c.want)) {
			t.Errorf("%s at %v: got %v, %v, want %q", c.in, c.x, got, ok, c.want)
		}
	}
}

// The roots of a root sum are float64 numbers, so its error alone refutes nothing.
func TestRootSumOnTheRealLine(t *testing.T) {
	const integrand = "1/(x^5-x-1)"
	answer, err := IntegrateString(integrand, "x")
	if err != nil || !answerHasRootSum(answer) {
		t.Fatalf("%s: got %q, %v; want a root sum", integrand, answer, err)
	}
	if refuted, why := preExactIndependentRefutation(integrand, answer, "x", nil); refuted {
		t.Errorf("the right answer was refuted: %s", why)
	}
	if refuted, why := rootSumRefutedOnRealLine(integrand+"+log(x)+log(1/x)", answer, "x"); !refuted || !strings.Contains(why, "real line") {
		t.Errorf("an answer without the term that is 2*pi*i for x < 0 was not refuted: %q", why)
	}
}

// These integrands got answers that were wrong for x < 0, each from a different rule.
func TestIntegralsHoldForNegativeX(t *testing.T) {
	for _, c := range []struct {
		integrand string
		answered  bool // false: no route finds the right answer, and the wrong one is not returned
	}{
		{"arctan(x)*(1/(1+x^2)+(sqrt(1/x)-1/sqrt(x))/x)", true},
		{"cos(x)*sin(x)+(sqrt(1/x)-1/sqrt(x))/(x^2+1)", true},
		{"1/(x^3+x+1)+(sqrt(1/x)-1/sqrt(x))", true},
		{"arctan(x)/(1+x^2)+log(x)+log(1/x)", true},
		{"log((1+2*x)/(1+3*x))/x", true},
		{"sign(x)*log(x)/x", false},
		{"sign(x-2)*log(x)^2/x", false},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			outcome := s180nOutcome(t, c.integrand)
			if outcome.Status == IntegrationStatusNonElementary {
				t.Fatalf("got a verdict: %s", outcome.Formatted)
			}
			if outcome.Status != IntegrationStatusSuccess {
				if c.answered {
					t.Fatalf("no answer: %s", outcome.Status)
				}
				return
			}
			if ok, why := ihRealAxisAccept(c.integrand, outcome.Formatted, "x", nil); !ok {
				t.Errorf("the answer %s: %s", outcome.Formatted, why)
			}
		})
	}
}

// The terms of this answer (RUBI 6.1, line 106) are 1e19 where the integrand is 1e4, and the real-axis mode dropped a
// genuine part of one of them.
func TestRightAnswerWithCancellingTermsIsKept(t *testing.T) {
	const integrand = "(a+i*a*sinh(e+f*x))^2/(c+d*x)^3"
	const answer = "-a^2*f^2*Chi(2*c*f/d+2*f*x)*cosh(2*e-2*c*f/d)/d^3-2*a^2*cosh(1/4*i*pi+1/2*e+1/2*f*x)^4/(d*(c+d*x)^2)" +
		"+i*a^2*f^2*cosh(e-c*f/d)*Shi(c*f/d+f*x)/d^3-a^2*f^2*Shi(2*c*f/d+2*f*x)*sinh(2*e-2*c*f/d)/d^3" +
		"+i*a^2*f^2*Chi(c*f/d+f*x)*sinh(e-c*f/d)/d^3" +
		"-4*a^2*f*cosh(1/4*i*pi+1/2*e+1/2*f*x)^3*sinh(1/4*i*pi+1/2*e+1/2*f*x)/(d^2*(c+d*x))"
	binding := map[string]complex128{"a": -1.3, "c": -2.7, "d": -0.7, "f": -3.3}
	if x, residual, wrong := refutedOnRealLine(parse55txl(t, answer), parse55txl(t, integrand), "x", binding, false); wrong {
		t.Errorf("a right answer was refuted at x = %v, residual %v", x, residual)
	}
	if _, _, wrong := refutedOnRealLine(parse55txl(t, "("+answer+")*(1+1/10)"), parse55txl(t, integrand), "x", binding, false); !wrong {
		t.Error("the answer times 1.1 was not refuted")
	}
}
