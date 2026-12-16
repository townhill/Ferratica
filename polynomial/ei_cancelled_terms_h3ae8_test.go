package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-h3ae8: the repeated-pole recurrence K_m = lambda*K_(m-1)/((m-1)*beta) - ... writes one Ei term per
// pole ORDER, all with the same argument. Their sum is R*exp(-lambda*alpha/beta)*Ei(lambda*W/beta) with
// R = sum_m c_m*lambda^(m-1)/((m-1)!*beta^m), and the integral is elementary iff R = 0 at every pole. The routes printed
// the terms without adding them, so an elementary integral came back "in terms of Ei" with coefficients of sum 0.

// cancelledTermCase is an integrand with its declared parameters.
type cancelledTermCase struct {
	integrand string
	params    []string
}

// integrateForCancelledTerms integrates through the whole pipeline.
func integrateForCancelledTerms(t *testing.T, tc cancelledTermCase) *IntegrationOutcome {
	t.Helper()
	opts := DefaultIntegrateOptions()
	opts.Params = tc.params
	out, err := IntegrateExpr(tc.integrand, "x", opts)
	if err != nil || out == nil {
		t.Fatalf("integrate %q: %v", tc.integrand, err)
	}
	return out
}

// requireElementaryAnswer asserts a proved elementary answer with no special function that differentiates to the integrand,
// and that an (11/10) copy is refused.
func requireElementaryAnswer(t *testing.T, tc cancelledTermCase) {
	t.Helper()
	out := integrateForCancelledTerms(t, tc)
	if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
		t.Fatalf("%q: %v/%v %q, want success/%v", tc.integrand, out.Status, out.Semantics, out.Formatted, IntegrationSemanticProvedElementary)
	}
	requireNoSpecialFunction(t, tc.integrand, out.Formatted)
	requireNumericAntiderivative(t, tc.integrand, out.Formatted)
}

func requireNoSpecialFunction(t *testing.T, integrand, answer string) {
	t.Helper()
	if containsNamedSpecialFunction(answer) || strings.Contains(answer, "Hypergeometric") {
		t.Fatalf("%q: a special function in the answer of an elementary integral: %s", integrand, answer)
	}
}

func requireNumericAntiderivative(t *testing.T, integrand, answer string) {
	t.Helper()
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("%q: the answer does not match (%v): %s", integrand, v, answer)
	}
	if v := verifyRenderedAnswerNumeric(integrand, "(11/10)*("+answer+")", "x"); v == renderedMatch {
		t.Fatalf("%q: an (11/10) copy of %s was accepted", integrand, answer)
	}
}

func parseForCancelledTerms(t *testing.T, text string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", text, errs)
	}
	return parsed
}

// affineCancelledEiCases are elementary integrals whose Ei coefficients cancel at every affine pole.
var affineCancelledEiCases = []cancelledTermCase{
	// The reported inputs.
	{"(x^2+1)*exp(x)/(x+1)^2", nil},
	{"(x^2-2*x+2)*exp(x)/x^3", nil},
	{"(x^2+4*x+5)*exp(x)/(x+3)^2", nil},
	// Carrier and denominator spellings.
	{"exp(x)*(x-1)/x^2", nil},
	{"exp(x)/x-exp(x)/x^2", nil},
	{"(x+1)/(x^2*exp(x))", nil},
	{"exp(-x)*(x+1)/x^2", nil},
	{"exp(3*x)*(3*x-1)/(2*x^2)", nil},
	{"(x^2+1)*exp(x)/(x^2+2*x+1)", nil},
	{"exp(x)*(2*x-1)/(2*x+1)^2", nil},
	// Poles of order 4 and 5.
	{"(x^2-4*x+6)*exp(x)/x^4", nil},
	{"exp(x)*(x^4-24)/x^5", nil},
	// Several poles, and a polynomial part beside them.
	{"exp(x)*(x^2-x-1)/(x^2*(x+1)^2)", nil},
	{"exp(x)*(1/x-1/x^2+2/(x-1)-2/(x-1)^2)", nil},
	{"exp(x)*(x+1+1/x-1/x^2)", nil},
	// Symbolic rates, shifts and slopes.
	{"exp(b*x)*(b*x-1)/x^2", []string{"b"}},
	{"exp(b*x)*(b^2*(x+s)^2-2)/(x+s)^3", []string{"b", "s"}},
	{"exp(b*x)*(b^2*(x+s)^2-2)/(x^3+3*s*x^2+3*s^2*x+s^3)", []string{"b", "s"}},
	{"exp(b*x)*(b*(c+d*x)-d)/(c+d*x)^2", []string{"b", "c", "d"}},
	{"exp(a+b*x)*(b*x-1)/x^2", []string{"a", "b"}},
	{"exp(a+b*x)*(b*(c+d*x)-d)/(c+d*x)^2", []string{"a", "b", "c", "d"}},
	{"exp(x)*(x^2+s^2+2*s*x-2)/((x+s)*(x+s)^2)", []string{"s"}},
	// Constant bases, and algebraic or transcendental rates.
	{"2^x*(x*log(2)-1)/x^2", nil},
	{"2^x*(x^2*log(2)^2-2)/x^3", nil},
	{"a^x*(x*log(a)-1)/x^2", []string{"a"}},
	{"a^(b*x)*(b^2*x^2*log(a)^2-2)/x^3", []string{"a", "b"}},
	{"exp(sqrt(2)*x)*(x^2-1)/x^3", nil},
	{"exp(sqrt(b)*x)*(b*x^2-2)/x^3", []string{"b"}},
	{"exp(pi*x)*(pi^2*x^2-2)/x^3", nil},
	// The base is one spelling of a constant and the cofactor another.
	{"4^x*(2*x*log(2)-1)/x^2", nil},
	{"2^x*(x*log(4)-2)/x^2", nil},
	{"6^x*((log(2)+log(3))*x-1)/x^2", nil},
	{"4^x*(2*log(2)*x^2+2*log(2)*x-1)/x^2", nil},
	// Two non-monic poles, where the exact core's denominator bound stalls (more than a minute): the route answers.
	{"(-3*(2*x-1)^2-2*(2*x-1)*(3*x+5)*(5*x+4)-2*(3*x+5)^2)*exp(-2*x)/((2*x-1)^2*(3*x+5)^2)", nil},
	{"-2*(108*x^4+552*x^3+920*x^2+471*x+8)*exp(-2*x)/((2*x-1)^2*(3*x+5)^3)", nil},
	{"(-6*(2*x-1)^2+(2*x-1)*(3*x+5)*(2*x+(3*x+5)^2-1)-2*(3*x+5)^3)*exp(x)/((2*x-1)^2*(3*x+5)^3)", nil},
	{"(-10*(3*x-11)^2+(3*x-11)*(5*x+7)*(3*x+(5*x+7)^2-11)-3*(5*x+7)^3)*exp(x)/((3*x-11)^2*(5*x+7)^3)", nil},
	{"(30*x^3+7*x^2-9*x-3)*exp(x)/((2*x+1)^2*(3*x+1)^2)", nil},
	{"2^x*(3*d-(d*x-1)*log(2))/(d*x-1)^4", []string{"d"}},
}

func TestCancelledEiTermsGiveElementaryAnswers(t *testing.T) {
	for _, tc := range affineCancelledEiCases {
		t.Run(tc.integrand, func(t *testing.T) { requireElementaryAnswer(t, tc) })
	}
}

// TestHyperexpLinearPoleRouteAnswersElementaryIntegrals pins the mechanism: when every Ei coefficient cancels, the route
// itself returns the elementary terms. exp(a+b*x) is not a carrier of this route, so it may decline some cases.
func TestHyperexpLinearPoleRouteAnswersElementaryIntegrals(t *testing.T) {
	mustAnswer := map[string]bool{
		"(x^2+1)*exp(x)/(x+1)^2":                                               true,
		"(x^2-2*x+2)*exp(x)/x^3":                                               true,
		"(x^2+4*x+5)*exp(x)/(x+3)^2":                                           true,
		"(30*x^3+7*x^2-9*x-3)*exp(x)/((2*x+1)^2*(3*x+1)^2)":                    true,
		"-2*(108*x^4+552*x^3+920*x^2+471*x+8)*exp(-2*x)/((2*x-1)^2*(3*x+5)^3)": true,
	}
	for _, tc := range affineCancelledEiCases {
		t.Run(tc.integrand, func(t *testing.T) {
			out, ok := tryIntegrateHyperexpRationalLinearPoleEi(parseForCancelledTerms(t, tc.integrand), "x")
			if !ok {
				if mustAnswer[tc.integrand] {
					t.Fatalf("the route declined %q", tc.integrand)
				}
				return
			}
			requireNoSpecialFunction(t, tc.integrand, out)
			requireNumericAntiderivative(t, tc.integrand, out)
		})
	}
}

// TestEiTermsAreCombinedPerPole: what does not cancel is ONE Ei term per pole, and a pole whose terms cancel leaves none.
func TestEiTermsAreCombinedPerPole(t *testing.T) {
	for _, tc := range []struct {
		cancelledTermCase
		eiTerms int
	}{
		{cancelledTermCase{"exp(x)/x", nil}, 1},
		{cancelledTermCase{"exp(x)/x^2", nil}, 1},
		{cancelledTermCase{"exp(-x)/x^3", nil}, 1},
		{cancelledTermCase{"(x+1)*exp(x)/x^2", nil}, 1},
		{cancelledTermCase{"(x^2+x+1)*exp(x)/x^3", nil}, 1},
		{cancelledTermCase{"x^3*exp(x)/(x+1)^2", nil}, 1},
		{cancelledTermCase{"x^2*exp(x)/(x+1)^2", nil}, 1},
		{cancelledTermCase{"2^x*(x*log(2)+1)/x^2", nil}, 1},
		{cancelledTermCase{"4^x*(2*log(2)*x^2+x-1)/x^2", nil}, 1}, // 1 - log(4)
		{cancelledTermCase{"exp(b*x)*(b^2*(c+d*x)^2-d^2)/(c+d*x)^2", []string{"b", "c", "d"}}, 1},
		{cancelledTermCase{"exp(b*x)*(b*x+1)/(x^2*(x+s)^2)", []string{"b", "s"}}, 2},
		{cancelledTermCase{"(x^3+x^2+x-1)*exp(x)/(x^2*(x+1))", nil}, 2}, // 2 - 1 at the pole 0
		// The terms at 0 cancel, those at -1 or -s do not.
		{cancelledTermCase{"exp(x)*((x-1)/x^2+1/(x+1))", nil}, 1},
		{cancelledTermCase{"exp(b*x)*((b*x-1)/x^2+1/(x+s)^2)", []string{"b", "s"}}, 1},
		// The residue s^2 - s^2 at a simple pole is zero.
		{cancelledTermCase{"exp(x)*(x^2-s^2)/((x-s)*(x+1)*(x+2))", []string{"s"}}, 2},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out := integrateForCancelledTerms(t, tc.cancelledTermCase)
			if out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("%q: %v %q, want a certified Ei answer", tc.integrand, out.Semantics, out.Formatted)
			}
			if got := strings.Count(out.Formatted, "Ei("); got != tc.eiTerms {
				t.Fatalf("%q: %d Ei terms, want %d: %s", tc.integrand, got, tc.eiTerms, out.Formatted)
			}
			requireEiAnswerCertified(t, tc.integrand, out.Formatted)
		})
	}
}

// TestEiAnswersHaveNoShiftAtTheOrigin: t(0) = 1 for a carrier exp(k*x) or a^(k*x), so a pole at 0 has no factor exp(0).
func TestEiAnswersHaveNoShiftAtTheOrigin(t *testing.T) {
	for _, tc := range []cancelledTermCase{
		{"exp(x)/x^2", nil},
		{"1/(x^2*exp(x))", nil},
		{"exp(b*x)/x^3", []string{"b"}},
		{"a^x/x^2", []string{"a"}},
		{"exp(x)/(x^2*(x+1))", nil},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out, ok := tryIntegrateHyperexpRationalLinearPoleEi(parseForCancelledTerms(t, tc.integrand), "x")
			if !ok {
				t.Fatalf("the route declined %q", tc.integrand)
			}
			for _, shift := range []string{"exp(0)", "exp(-0)", "exp((-0", "a^0", "a^(0)", "a^(-0"} {
				if strings.Contains(out, shift) {
					t.Fatalf("%q: the shift %s is 1: %s", tc.integrand, shift, out)
				}
			}
			requireEiAnswerCertified(t, tc.integrand, out)
		})
	}
}

// The same recurrence in u = log(x) (log-laurent-ei-substitution) and beside logarithms (exp-log-laurent-ei-recurrence).
func TestCancelledEiTermsInLogarithmRoutes(t *testing.T) {
	for _, tc := range []cancelledTermCase{
		{"(log(x)+1)/(x^2*log(x)^2)", nil},
		{"(2*log(x)+1)/(x^3*log(x)^2)", nil},
		{"(log(x)+2)/(x^2*log(x)^3)", nil},
		{"(log(x)^2-2)/(x^2*log(x)^3)", nil},
		{"(log(x)^2+2*log(x)+2)/(x^2*log(x)^3)", nil},
		{"(a*log(x)+a)/(x^2*log(x)^2)", []string{"a"}},
		{"(log(x)+1)/(x^2*log(x)^2)+(2*log(x)+1)/(x^3*log(x)^2)", nil},
		{"exp(x)*(log(x)+1/x)", nil},
		{"exp(x)*(log(x)+1/x+1)", nil},
		{"exp(x)*(log(x)+2/x-1/x^2)", nil},
		{"exp(2*x)*(2*log(x)+3/x-1/x^2)", nil},
		{"exp(a*x)*(a*log(x)+1/x+a/x-1/x^2)", []string{"a"}},
		{"exp(x)*(log(c*x^2)+3/x-1/x^2)", []string{"c"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) { requireElementaryAnswer(t, tc) })
	}
}

func TestLogarithmRoutesKeepGenuineEiTerms(t *testing.T) {
	type route func(ast.Expr, string) (string, bool)
	for _, tc := range []struct {
		integrand string
		route     route
		eiTerms   int
	}{
		{"1/(x^2*log(x))", tryIntegrateLogLaurentEiSubstitution, 1},
		{"(log(x)+2)/(x^2*log(x)^2)", tryIntegrateLogLaurentEiSubstitution, 1},
		{"1/(x^2*log(x))+1/(x^3*log(x))", tryIntegrateLogLaurentEiSubstitution, 2},
		// Rate -1 cancels, rate -2 does not.
		{"(log(x)+1)/(x^2*log(x)^2)+1/(x^3*log(x))", tryIntegrateLogLaurentEiSubstitution, 1},
		{"exp(x)*log(x)", tryIntegrateExpLogLaurentEiRecurrence, 1},
		{"exp(x)*(log(x)+2/x)", tryIntegrateExpLogLaurentEiRecurrence, 1},
		{"exp(a*x)*(log(x)+1/x^2)", tryIntegrateExpLogLaurentEiRecurrence, 1},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out, ok := tc.route(parseForCancelledTerms(t, tc.integrand), "x")
			if !ok {
				t.Fatalf("the route declined %q", tc.integrand)
			}
			if got := strings.Count(out, "Ei("); got != tc.eiTerms {
				t.Fatalf("%q: %d Ei terms, want %d: %s", tc.integrand, got, tc.eiTerms, out)
			}
			requireEiAnswerCertified(t, tc.integrand, out)
		})
	}
}

// With five or more parameters exp-gamma answers before the core, so it states the elementary integral itself. Its terms
// cancel in every function it uses: Ei (n = 1 and n = -1), erfi, the Kummer function and the incomplete gamma function.
func TestExpGammaCancelledTermsGiveElementaryAnswers(t *testing.T) {
	abcdk := []string{"a", "b", "c", "d", "k"}
	for _, tc := range []cancelledTermCase{
		{"k*exp(a+b*x)*(b*(c+d*x)-d)/(c+d*x)^2", abcdk},
		{"k*exp(a+b*x)*(b^2*(c+d*x)^2-2*d^2)/(c+d*x)^3", abcdk},
		{"k*f^(a+b*x)*(b^2*log(f)^2*(c+d*x)^2-2*d^2)/(c+d*x)^3", []string{"a", "b", "c", "d", "f", "k"}},
		{"k*exp(a+b/(c+d*x))*(1-b/(c+d*x))", abcdk},
		{"k*m*exp(a+b*x+c*x^2)*((b+2*c*x)^2+2*c)", []string{"a", "b", "c", "k", "m"}},
		{"a*b*c*d*k*exp(x)*(2*x+1)/(2*sqrt(x))", abcdk},
		{"k*exp(a+b*(c+d*x)^3)*(1+3*b*(c+d*x)^3)", abcdk},
		{"k*exp(a+b/(c+d*x)^2)*(1-2*b/(c+d*x)^2)", abcdk},
		{"k*exp(a+b*sqrt(c+d*x))*(b*sqrt(c+d*x)-2)/(c+d*x)^2", abcdk},
		{"k*m*exp(a+b*x)*(2*b*(c+d*x)-d)/(c+d*x)^(3/2)", []string{"a", "b", "c", "d", "k", "m"}},
		{"k*(a+b*log(c*x^n)+b*n)/(x^2*(a+b*log(c*x^n))^2)", []string{"a", "b", "c", "k", "n"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) { requireElementaryAnswer(t, tc) })
	}
}

// RUBI 2.2 line 399. The three Ei terms of the pole share their expanded denominators (f*c-e*d)^k with the elementary
// terms. Normalized into one fraction, the coefficient's (f*c-e*d)^6 is expanded differently, and where f*c is close
// to e*d (0.03 on the second parameter set of the complex-AD verifier) float64 rounding no longer cancels: the verifier
// refuted the correct answer (relative error 138), which the base certified.
func TestMergedEiCoefficientKeepsTheTermsSpelling(t *testing.T) {
	tc := cancelledTermCase{"F^(a+b/(c+d*x))/(e+f*x)^4", []string{"F", "a", "b", "c", "d", "e", "f"}}
	out := integrateForCancelledTerms(t, tc)
	if out.Status != IntegrationStatusSuccess || strings.Count(out.Formatted, "Ei(") != 1 {
		t.Fatalf("%q: %v/%v %q, want one Ei term", tc.integrand, out.Status, out.Semantics, out.Formatted)
	}
}

func TestExpGammaKeepsGenuineTerms(t *testing.T) {
	for _, tc := range []struct {
		cancelledTermCase
		function string
		terms    int
	}{
		{cancelledTermCase{"k*exp(a+b*x)/(c+d*x)^2", []string{"a", "b", "c", "d", "k"}}, "Ei(", 1},
		{cancelledTermCase{"k*exp(a+b*x)*(b^2*(c+d*x)^2-d^2)/(c+d*x)^3", []string{"a", "b", "c", "d", "k"}}, "Ei(", 1},
		{cancelledTermCase{"k*exp(a+b*(c+d*x)^3)*(1+b*(c+d*x)^3)", []string{"a", "b", "c", "d", "k"}}, "Hypergeometric1F1(", 1},
		{cancelledTermCase{"k*(a+b*log(c*x^n)+2*b*n)/(x^2*(a+b*log(c*x^n))^2)", []string{"a", "b", "c", "k", "n"}}, "Ei(", 1},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out := integrateForCancelledTerms(t, tc.cancelledTermCase)
			if got := strings.Count(out.Formatted, tc.function); got != tc.terms {
				t.Fatalf("%q: %d terms in %s), want %d: %s", tc.integrand, got, tc.function, tc.terms, out.Formatted)
			}
			requireEiAnswerCertified(t, tc.integrand, out.Formatted)
		})
	}
}

// The sine and cosine integrals of trig-power-sici-fresnel: their coefficients were added, but a symbolic sum such as
// -a*a + a^2 was not recognised as zero.
func TestCancelledSineCosineIntegralTerms(t *testing.T) {
	for _, tc := range []cancelledTermCase{
		{"(x^2+2)*cos(x)/x^3", nil},
		{"(a^2*x^2+2)*cos(a*x)/x^3", []string{"a"}},
		{"(a^2*x^2+2)*sin(a*x)/x^3", []string{"a"}},
		{"(a^2*x^2+2)*cos(b+a*x)/x^3", []string{"a", "b"}},
		{"(4*a^2*x^4+3)*sin(a*x^2)/x^4", []string{"a"}},
	} {
		t.Run(tc.integrand, func(t *testing.T) { requireElementaryAnswer(t, tc) })
	}
	out := integrateForCancelledTerms(t, cancelledTermCase{"(a^2*x^2+3)*cos(a*x)/x^3", []string{"a"}})
	if !strings.Contains(out.Formatted, "Ci(") {
		t.Fatalf("a genuine cosine integral was dropped: %s", out.Formatted)
	}
	requireEiAnswerCertified(t, "(a^2*x^2+3)*cos(a*x)/x^3", out.Formatted)
}

// withImaginaryUnitAsSymbol writes text with the parser's imaginary unit as a symbol, so that a numeric check samples it.
func withImaginaryUnitAsSymbol(t *testing.T, text string) string {
	t.Helper()
	written := strings.TrimSpace(formatExpr(imaginaryUnitAsIndeterminate(parseForCancelledTerms(t, text))))
	return strings.ReplaceAll(written, "zImaginaryUnit", "j")
}

// A declared parameter i is parsed as sqrt(-1), and a route cannot tell the two apart. Terms whose coefficients cancel only
// for i^2 = -1 must therefore stay: dropping them was a wrong answer for the parameter.
func TestDeclaredParameterIKeepsItsTerms(t *testing.T) {
	for _, tc := range []struct {
		cancelledTermCase
		function string
	}{
		{cancelledTermCase{"exp(x)*(-i^2*x-1)/x^2", []string{"i"}}, "Ei("},
		{cancelledTermCase{"k*exp(a+b*x)*(-i^2*b*(c+d*x)-d)/(c+d*x)^2", []string{"a", "b", "c", "d", "k", "i"}}, "Ei("},
		{cancelledTermCase{"(-i^2*log(x)+1)/(x^2*log(x)^2)", []string{"i"}}, "Ei("},
		{cancelledTermCase{"exp(x)*(-i^2*log(x)+1/x)", []string{"i"}}, "Ei("},
		{cancelledTermCase{"(i^2*x^2-2)*cos(x)/x^3", []string{"i"}}, "Ci("},
		{cancelledTermCase{"(-i^2*x^2+2)*cos(x)/x^3", []string{"i"}}, "Ci("},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out := integrateForCancelledTerms(t, tc.cancelledTermCase)
			if out.Status != IntegrationStatusSuccess || !strings.Contains(out.Formatted, tc.function) {
				t.Fatalf("%q: %v/%v %q, want an answer with %s)", tc.integrand, out.Status, out.Semantics, out.Formatted, tc.function)
			}
			requireEiAnswerCertified(t, withImaginaryUnitAsSymbol(t, tc.integrand), withImaginaryUnitAsSymbol(t, out.Formatted))
		})
	}
}

// The routes' own answers keep a term whose coefficient vanishes only on part of the parameter space: sqrt(1/a) is
// -1/sqrt(a) for a < 0, so exp(x)*(sqrt(1/a)*x - 1/sqrt(a))/x^2 has the Ei coefficient 2*sqrt(1/a) there.
func TestRoutesKeepTermsThatCancelOnlyOffACut(t *testing.T) {
	type route func(ast.Expr, string) (string, bool)
	astRoute := func(build func(ast.Expr, string) (ast.Expr, bool)) route {
		return func(e ast.Expr, v string) (string, bool) {
			answer, ok := build(e, v)
			if !ok || answer == nil {
				return "", false
			}
			return formatExpr(answer), true
		}
	}
	for _, tc := range []struct {
		integrand string
		route     route
		function  string
	}{
		{"exp(x)*(sqrt(1/a)*x-1/sqrt(a))/x^2", tryIntegrateHyperexpRationalLinearPoleEi, "Ei("},
		{"exp(x)*((1/a)^(1/3)*x-1/a^(1/3))/x^2", tryIntegrateHyperexpRationalLinearPoleEi, "Ei("},
		{"exp(x)*(sqrt(1/a)*x-1/sqrt(a))/x^2", astRoute(expGammaAnswer), "Ei("},
		{"exp(x)*((1/a)^(1/3)*x-1/a^(1/3))/x^2", astRoute(expGammaAnswer), "Ei("},
		{"(sqrt(1/a)*log(x)+1/sqrt(a))/(x^2*log(x)^2)", astRoute(logPowerMonomialAnswer), "Ei("},
		{"(sqrt(1/a)*log(x)+1/sqrt(a))/(x^2*log(x)^2)", tryIntegrateLogLaurentEiSubstitution, "Ei("},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			out, ok := tc.route(parseForCancelledTerms(t, tc.integrand), "x")
			if ok && !strings.Contains(out, tc.function) {
				t.Fatalf("%q: the term was dropped: %s", tc.integrand, out)
			}
		})
	}
}

// The coefficients are read back in the integrand's spelling, where a symbol named like a builder constant (clog_21 for
// log(2), c1 for pi) would be that constant: the route declines rather than cancel log(2) against clog_21.
func TestLinearPoleRouteDeclinesBuilderConstantNames(t *testing.T) {
	for _, integrand := range []string{
		"exp(x)*(x*log(2)-clog_21)/x^2",
		"exp(x)*(x*pi-c1)/x^2",
	} {
		t.Run(integrand, func(t *testing.T) {
			if out, ok := tryIntegrateHyperexpRationalLinearPoleEi(parseForCancelledTerms(t, integrand), "x"); ok {
				requireEiAnswerCertified(t, integrand, out)
			}
			out := integrateForCancelledTerms(t, cancelledTermCase{integrand, nil})
			if !strings.Contains(out.Formatted, "Ei(") {
				t.Fatalf("%q: the Ei term was dropped: %v %s", integrand, out.Semantics, out.Formatted)
			}
			requireEiAnswerCertified(t, integrand, out.Formatted)
		})
	}
}

// constantProvedZero drops a term of an answer, so it needs a proof: undecided and nonzero are both false.
func TestConstantProvedZero(t *testing.T) {
	for _, tc := range []struct {
		text string
		want bool
	}{
		{"0", true},
		{"1/2-1/3-1/6", true},
		{"s^2-s^2", true},
		{"b^2/d-(b*d)^2/d^3", true},
		{"sqrt(2)^2-2", true},
		{"sqrt(b)^2-b", true},
		{"i-i", true},
		{"2*i*s-i*s-i*s", true},
		{"log(4)-2*log(2)", true},
		{"log(6)-log(2)-log(3)", true},
		{"exp(2)-e^2", true},
		{"1", false},
		{"s", false},
		{"s^2-t^2", false},
		{"log(5)-log(2)-log(3)", false},
		{"10^(-40)", false},
		// The field builder names pi c1, and merges sqrt(a)*sqrt(b) into sqrt(a*b), which differs from it for a, b < 0.
		{"c1-pi", false},
		{"sqrt(a*b)-sqrt(a)*sqrt(b)", false},
		{"log(a*b)-log(a)-log(b)", false},
		// The parser reads i as sqrt(-1), but a route cannot tell it from a declared parameter i, so a zero that needs
		// i^2 = -1 is not proved.
		{"i^2+1", false},
		{"I^2+1", false},
		{"(1+2*i)*(1-2*i)-5", false},
		// A reciprocal under a root, which the algebraic builder merges, is 1/root only for a positive radicand
		// (Corless-Jeffrey 1996, Thm 5): sqrt(1/a) = -1/sqrt(a) for a < 0. The generic complex samples never see the cut.
		{"sqrt(1/a)-1/sqrt(a)", false},
		{"sqrt(-1/a)-1/sqrt(-a)", false},
		{"sqrt(a)*sqrt(1/a)-1", false},
		{"sqrt(1/(a-b))-1/sqrt(a-b)", false},
		{"(1/a)^(1/3)-1/a^(1/3)", false},
		{"(1/a)^(3/2)-a^(-3/2)", false},
		{"sqrt(b/a)*sqrt(a/b)-1", false},
		{"sqrt(1/a^3)-1/sqrt(a^3)", false},
		{"sqrt(a^2)-a", false},
		// Powers of one base add their exponents on every branch.
		{"sqrt(a)*sqrt(a)*sqrt(a)-a*sqrt(a)", true},
		{"a^(1/3)*a^(2/3)-a", true},
	} {
		if got := constantProvedZero(parseForCancelledTerms(t, tc.text)); got != tc.want {
			t.Errorf("constantProvedZero(%s) = %v, want %v", tc.text, got, tc.want)
		}
	}
}
