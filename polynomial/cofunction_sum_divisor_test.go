package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-hei75, PR 560 review: an antiderivative computed with arctan(u) + arccot(u) as a free constant is
// not returned when it divides by 0 at a value the sum takes on the real line, pi/2 or -pi/2.

func TestAnswersUndefinedAtTheCofunctionSumAreWithheld(t *testing.T) {
	for _, integrand := range []string{
		"1/((x+arctan(x^2+1)+arccot(x^2+1))*(x+pi/2))",
		"1/((x+arctan(x)+arccot(x))*(x+pi/2))",
		"1/((x+arctan(x)+arccot(x))*(x-pi/2))",
		"1/((x+arctan(-x^2-1)+arccot(-x^2-1))*(x-pi/2))",
		"1/((x+arctan(x^2+1)+arccot(x^2+1))*(x+arctan(x^2+2)+arccot(x^2+2)))",
		"1/(x^2+(arctan(x)+arccot(x))^2-pi^2/4)",
		"x/((x^2+arctan(x^2+1)+arccot(x^2+1))*(x^2+pi/2))",
		// u has one of its signs far away or on a short interval only, where samples miss it.
		"1/((x+arctan(exp(x)-1000000)+arccot(exp(x)-1000000))*(x+pi/2))",
		"1/((x+arctan(log(x)-20)+arccot(log(x)-20))*(x+pi/2))",
		"1/((x+arctan(1/x-1000)+arccot(1/x-1000))*(x+pi/2))",
		"1/((x+arctan((x-50)/(x-51))+arccot((x-50)/(x-51)))*(x-pi/2))",
		// The 0 shows only after sqrt((x+pi/2)^2) = x + pi/2.
		"1/sqrt((x+arctan(x)+arccot(x))*(x+pi/2))",
		"1/(x*sqrt((1+(arctan(x)+arccot(x))*x)*(1+x*pi/2)))",
		"sqrt((x+arctan(x)+arccot(x))/(x+pi/2))",
		// A route writes arctan(x) as -i*atanh(i*x), so the answer has no pair of its own.
		"exp((arctan(x)+arccot(x)+pi/2)*x)",
		"cos((arctan(x)+arccot(x)+pi/2)*x)",
		"sinh((arctan(x)+arccot(x)+pi/2)*x)",
		"2^((arctan(x)+arccot(x)+pi/2)*x)",
		"exp((arctan(2*x)+arccot(2*x)+pi/2)*x)",
	} {
		got, err := IntegrateString(integrand, "x")
		if err != nil || IsNoElementaryAnswerOutput(got) {
			if strings.Contains(got, "Non-elementary") {
				t.Errorf("%s: false proof %q", integrand, got)
			}
			continue
		}
		if why := cofunctionSumVerdict(t, integrand, got); why != "" {
			t.Errorf("%s -> %s is undefined: %s", integrand, got, why)
		}
	}
}

// TestAnswersDefinedAtTheCofunctionSumAreKept: a divisor that is 0 only at a sign u never has, or nowhere, is no
// objection, and neither is one the integrand has itself.
func TestAnswersDefinedAtTheCofunctionSumAreKept(t *testing.T) {
	for _, integrand := range []string{
		"arctan(x)+arccot(x)",
		"1/((x+arctan(x)+arccot(x))*(x+1))",
		"1/((x+arctan(x^2+1)+arccot(x^2+1))*(x-pi/2))",
		"1/((x+arctan(-x^2-1)+arccot(-x^2-1))*(x+pi/2))",
		"1/((x+arctan(x^2)+arccot(x^2))*(x-pi/2))",
		"1/((x+arctan(exp(x))+arccot(exp(x)))*(x-pi/2))",
		"exp((arctan(x^2)+arccot(x^2)+pi/2)*x)",
		"1/((x+arctan(-exp(x)-x^2)+arccot(-exp(x)-x^2))*(x+pi/2))",
	} {
		got, err := IntegrateString(integrand, "x")
		if err != nil || IsNoElementaryAnswerOutput(got) {
			t.Errorf("%s: no answer: %q, %v", integrand, got, err)
			continue
		}
		if why := cofunctionSumVerdict(t, integrand, got); why != "" {
			t.Errorf("%s -> %s: refuted: %s", integrand, got, why)
		}
	}
}

func cofunctionSumVerdict(t *testing.T, integrand, answer string) string {
	t.Helper()
	f := mustParseCofunction(t, integrand)
	answer = strings.ReplaceAll(answer, "π", "pi")
	if answerHasRootSum(answer) {
		body, blocks, err := rsBuildEnvExpr(answer)
		if err != nil {
			t.Fatalf("%s: %v", answer, err)
		}
		return answerUnprovedAtCofunctionSum(body, blocks, f, "x")
	}
	return answerUnprovedAtCofunctionSum(mustParseCofunction(t, answer), nil, f, "x")
}

func mustParseCofunction(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(text)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%s does not parse: %v", text, errs)
	}
	return e
}

// TestAnswerUnprovedAtCofunctionSum reads hand-written answers: the check alone, with the reason it gives.
func TestAnswerUnprovedAtCofunctionSum(t *testing.T) {
	const sum = "(arctan(U)+arccot(U))"
	for _, c := range []struct {
		name, integrand, answer, u string
		undefined                  bool
	}{
		{"0 where u > 0", "1/((x+S)*(x+pi/2))", "log((x+pi/2)/(x+S))/(S-pi/2)", "x", true},
		{"0 where u < 0", "1/((x+S)*(x-pi/2))", "log((x-pi/2)/(x+S))/(S+pi/2)", "x", true},
		{"u never negative", "1/((x+S)*(x-pi/2))", "log((x-pi/2)/(x+S))/(S+pi/2)", "x^2+1", false},
		{"u positive on a short interval only", "1/((x+S)*(x+pi/2))", "log((x+pi/2)/(x+S))/(S-pi/2)", "(x-1/2)*(3/5-x)", true},
		{"a negative power", "1/((x+S)*(x+pi/2))", "log((x+pi/2)/(x+S))*(2*S-pi)^(-1)", "x", true},
		{"a square, both signs", "1/(x^2+S^2-pi^2/4)", "arctan(x/sqrt(S^2-pi^2/4))/sqrt(S^2-pi^2/4)", "x", true},
		{"the integrand has the divisor too", "1/(S-pi/2)", "x/(S-pi/2)", "x^2+1", false},
		{"a divisor that is not 0", "1/((x+S)*(x+1))", "log((x+1)/(x+S))/(S-1)", "x", false},
		{"a parameter in u", "1/((x+S)*(x+pi/2))", "log((x+pi/2)/(x+S))/(S-pi/2)", "a*x+1", true},
		{"0 behind a radical", "1/sqrt((x+S)*(x+pi/2))", "log(2*sqrt((x+S)*(x+pi/2))-S-pi/2-2*x)", "x", true},
		{"0 in an inverse hyperbolic tangent", "1/((x+S)*(x+pi/2))", "atanh((2*x+S+pi/2)/(S-pi/2))/(S-pi/2)", "x", true},
		{"base of a symbolic power", "(S+pi/2)^x", "(S+pi/2)^x/log(S+pi/2)", "x", true},
		{"the pair written with atanh", "exp((S+pi/2)*x)", "exp((S+pi/2)*x)/(-i*atanh(i*U)+arccot(U)+pi/2)", "x", true},
		{"a sum that is 0 only by an identity", "1/((x+S)*(x+pi/2))", "x/(S-2*arctan(1))", "x", true},
		{"a transcendental divisor", "1/(x+S+exp(x))", "log(x+S+exp(x))", "x", false},
		{"no pair", "1/((x+arctan(U))*(x+pi/2))", "log((x+pi/2)/(x+arctan(U)))/(arctan(U)-pi/2)", "x", false},
	} {
		put := func(s string) ast.Expr {
			return mustParseCofunction(t, strings.ReplaceAll(strings.ReplaceAll(s, "S", sum), "U", "("+c.u+")"))
		}
		why := answerUnprovedAtCofunctionSum(put(c.answer), nil, put(c.integrand), "x")
		if (why != "") != c.undefined {
			t.Errorf("%s: undefined = %v (%s), want %v", c.name, why != "", why, c.undefined)
		}
	}
}

// TestRealLineSign: a sign is reported only when u keeps it wherever it is defined and not 0.
func TestRealLineSign(t *testing.T) {
	for u, want := range map[string]int{
		"x^2+1": 1, "x^2": 1, "-x^2-1": -1, "-(x-3)^2/(x^2+1)": -1, "(x-1)^3*(x-1)": 1, "1/(x^2+x+1)": 1, "2": 1, "-1/2": -1,
		"exp(x)": 1, "-exp(x)-x^2": -1, "exp(x)*(x^2+1)": 1, "cosh(x)/(-x^2-2)": -1, "a^2*x^2+1": 1, "exp(a*x)": 1,
		"x": 0, "x^3": 0, "x^2-1": 0, "1/x": 0, "(x-50)/(x-51)": 0, "exp(x)-1000000": 0, "a*x^2": 0, "x^2-x+1/5": 0,
		"exp(x)-x^2": 0, "exp(i*x)": 0, "log(x)": 0, "0": 0, "x-x": 0,
	} {
		if got := realLineSign(mustParseCofunction(t, u), "x"); got != want {
			t.Errorf("realLineSign(%s) = %d, want %d", u, got, want)
		}
	}
}
