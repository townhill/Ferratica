package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-uvrv3: routes that wrote their answer with another root than the integrand's, which differs from it by a
// sign or a root of unity on part of the real line. Each answer is compared with its integrand at real x of both signs, and
// a wrong multiple of it must be refuted by the same check, so that an answer the check cannot read does not pass.

func requireHoldsOnRealLine(t *testing.T, integrand string, params []string) {
	t.Helper()
	outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("no answer: %+v, %v", outcome, err)
	}
	answer, f := rewriteHyperbolicReciprocals(parse55txl(t, outcome.Formatted)), rewriteHyperbolicReciprocals(parse55txl(t, integrand))
	scaled := rewriteHyperbolicReciprocals(parse55txl(t, "(11/10)*("+outcome.Formatted+")"))
	read := false
	for _, binding := range radicalTransportBindings(params) {
		if x, residual, wrong := refutedOnRealLine(answer, f, "x", binding, false); wrong {
			t.Errorf("the answer %s is wrong at x = %v, %v (residual %v)", outcome.Formatted, x, binding, residual)
		}
		_, _, wrong := refutedOnRealLine(scaled, f, "x", binding, false)
		read = read || wrong
	}
	if !read {
		t.Errorf("11/10 times the answer %s was not refuted, so the check could not read it", outcome.Formatted)
	}
}

func TestRoutesAnswerInTheIntegrandsRoot(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		// sqrt(csch(u)) = -1/sqrt(sinh(u)) for u < 0.
		{"x*cosh(x)*csch(x)^(3/2)", nil},
		{"x*cosh(x)*sqrt(csch(x))", nil},
		{"x*cosh(x)/sqrt(csch(x))", nil},
		{"x*cosh(a+b*x)*csch(a+b*x)^(5/2)", []string{"a", "b"}},
		{"x*cosh(a+b*x)/csch(a+b*x)^(3/2)", []string{"a", "b"}},
		// The siblings, where the root was already the integrand's.
		{"x*cosh(x)*sqrt(sinh(x))", nil},
		{"x*cosh(x)/sinh(x)^(3/2)", nil},
		{"x*sinh(x)*sech(x)^(3/2)", nil},
		// (W+1)^p*(W-1)^(-p) = exp(-2*pi*i*p)*coth(theta)^p for 0 < W < 1, W = exp(2*theta).
		{"coth(a+2*log(x))^p", []string{"a", "p"}},
		{"coth(a+1/4*log(x))^p", []string{"a", "p"}},
		{"coth(a+b*log(x))^p", []string{"a", "b", "p"}},
		{"x^2*coth(a+2*log(x))^p", []string{"a", "p"}},
		{"coth(1+2*log(x))^(1/3)", nil},
		{"tanh(a+2*log(x))^p", []string{"a", "p"}},
		// ((1-x)/(1+x))^(1/n) is another n-th root than (1-x)^(1/n)/(1+x)^(1/n) for x < -1.
		{"x*(1+x)^(2/3)*sqrt(1-x)/(-(1-x)^(5/6)*(1+x)^(1/3)+(1-x)^(2/3)*sqrt(1+x))", nil},
		{"(1+x)^(1/3)*sqrt(1-x)/((1-x)^(1/3)*sqrt(1+x)+(1+x)^(1/3)*sqrt(1-x))", nil},
		// The integrand is even where tan(x) changes sign, and sqrt(tan(x)^2*R)/tan(x) is odd.
		{"sqrt(tan(x)*tan(2*x))", nil},
	} {
		t.Run(c.integrand, func(t *testing.T) { requireHoldsOnRealLine(t, c.integrand, c.params) })
	}
}

// The answers these routes gave before.
func TestAnswersInAnotherRootAreRefuted(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		params            []string
	}{
		{"x*cosh(x)*csch(x)^(3/2)", "(-2)*x/sqrt(sinh(x))-4*i/(sqrt(sinh(x))/sqrt(sinh(x)/(-i)))*elliptic_f(i*(x+i*pi/2)/2,2)", nil},
		{"coth(a+2*log(x))^p", "x*(exp(2*a)*x^4-1)^(-p)*AppellF1(1/4,p,-p,5/4,exp(2*a)*x^4,-exp(2*a)*x^4)/(1-exp(2*a)*x^4)^(-p)", []string{"a", "p"}},
		// An answer with sqrt(f^2*R)/f in it was not tested at any point.
		{"sqrt(tan(x)*tan(2*x))", "-atanh((sqrt(tan(x)^2*((-2)*tan(x)^2+2))/tan(x))/2)", nil},
		{"1", "sqrt(x^2*(x^2+1)^2)/(x^2+1)", nil},
	} {
		if refuted, _ := preExactIndependentRefutationLimits(c.integrand, c.answer, "x", c.params, preExactVetoLimits); !refuted {
			t.Errorf("%s: the answer %s was not refuted", c.integrand, c.answer)
		}
	}
	for integrand, answer := range map[string]string{
		"x/sqrt(x^2)":                    "sqrt(x^2)",
		"x*(x^2+1)/sqrt(x^2*(x^2+1)^2)":  "sqrt(x^2*(x^2+1)^2)/(x^2+1)",
		"sqrt(x^2*(1+x^2))/x+x/(1+x^2)":  "sqrt(x^2*(1+x^2))/x*(x/2)+arcsinh(x)/2*sqrt(x^2*(1+x^2))/(x*sqrt(1+x^2))+log(1+x^2)/2",
		"cos(x)*sin(x)/sqrt(sin(x)^2)/2": "sqrt(sin(x)^2)/2",
	} {
		if refuted, why := preExactIndependentRefutationLimits(integrand, answer, "x", nil, preExactVetoLimits); refuted {
			t.Errorf("%s: the right answer %s was refuted: %s", integrand, answer, why)
		}
	}
}

func TestSubstituteRadicalQuotientPowers(t *testing.T) {
	a, b := parse55txl(t, "1+x"), parse55txl(t, "1-x")
	for _, c := range []struct{ in, want string }{
		{"t", "(1-x)^(1/6)/(1+x)^(1/6)"},
		{"t^4", "(1-x)^(2/3)/(1+x)^(2/3)"},
		{"t^6", "(1-x)/(1+x)"},
		{"t^(-1)", "(1+x)^(1/6)/(1-x)^(1/6)"},
		{"log(t-s)+arctan(t^3)/2", "log((1-x)^(1/6)/(1+x)^(1/6)-s)+arctan((1-x)^(1/2)/(1+x)^(1/2))/2"},
		{"sqrt(t)", "sqrt((1-x)^(1/6)/(1+x)^(1/6))"},
		{"-t2", "-t2"},
	} {
		got := substituteRadicalQuotientPowers(parse55txl(t, c.in), "t", 6, a, b)
		if strings.ReplaceAll(formatExpr(got), " ", "") != strings.ReplaceAll(formatExpr(parse55txl(t, c.want)), " ", "") {
			t.Errorf("%s: got %s, want %s", c.in, formatExpr(got), c.want)
		}
	}
	one, minusOne := big.NewRat(1, 1), big.NewRat(-1, 1)
	aForm, bForm := affineRadicalLinearForm{a: one, b: one}, affineRadicalLinearForm{a: one, b: minusOne}
	text := backSubstituteAffineQuotientAuxVarString("log(t)", "t", "x", 6, aForm, bForm)
	if got, want := formatExpr(parse55txl(t, text)), formatExpr(parse55txl(t, "log((1+(-1)*x)^(1/6)/(1+1*x)^(1/6))")); got != want {
		t.Errorf("the text form is %s, want %s", got, want)
	}
}
