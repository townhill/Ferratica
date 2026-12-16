package polynomial

import (
	"strings"
	"testing"
)

// mpe496b9Solve integrates and certifies independently; "0" as expected text so that the equal-string shortcut
// cannot certify anything.
func mpe496b9Solve(t *testing.T, expr string, params []string) string {
	t.Helper()
	got, err := IntegrateStringWithParams(expr, "x", params)
	// GAMMA, or for numeric n > 0 and s > 0 the lower form in Hypergeometric1F1 (Ferratica-1pfgo).
	special := strings.Contains(got, "GAMMA") || strings.Contains(got, "Hypergeometric1F1")
	if err != nil || strings.Contains(got, "Undecided") || strings.Contains(got, "Non-elementary") || !special {
		t.Fatalf("%s: err=%v result=%q", expr, err, got)
	}
	if !RubiResultEquivalent(expr, "x", got, "0") {
		t.Fatalf("%s: answer not certified: %s", expr, got)
	}
	return got
}

func TestMonomialPowerExponentialFamily496b9(t *testing.T) {
	ab := []string{"a", "b", "n"}
	cases := []struct {
		expr   string
		params []string
	}{
		{"cosh(a+b*x^n)", ab}, {"cosh(a+b*x^n)^2", ab}, {"x*sinh(a+b*x^n)^3", ab},
		{"sinh(a+b*x^n)/x^2", ab}, {"x^(-1-n)*cosh(a+b*x^n)^2", ab}, {"x^(-1+1/2*n)*sinh(a+b*x^n)", ab},
		{"x^m*cosh(a+b*x^n)", []string{"a", "b", "m", "n"}}, {"(e*x)^m*sinh(a+b*x^n)^2", []string{"a", "b", "e", "m", "n"}},
		{"(e*x)^m*sinh(a+b*x^2)^2", []string{"a", "b", "e", "m"}}, {"(e*x)^m*sinh(a+b/x)", []string{"a", "b", "e", "m"}},
		{"(e*x)^m*sinh(a+b/x^2)^3", []string{"a", "b", "e", "m"}},
		{"cosh(a+b/x^2)/x^4", []string{"a", "b"}}, {"sinh(a+b/x^2)/x^6", []string{"a", "b"}},
		{"x^4*sinh(a+b/x^2)", []string{"a", "b"}},
		// variations not in the corpus
		{"exp(a+b*x^n)", ab}, {"x^m*exp(b*x^n)", []string{"b", "m", "n"}}, {"cosh(a+b*x^3)", []string{"a", "b"}},
		{"x*sinh(b*x^3)^2", []string{"b"}}, {"x^(-1-n)*exp(a+b*x^n)", ab},
		{"(e*x)^m*cosh(a+b*x^3)", []string{"a", "b", "e", "m"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) { mpe496b9Solve(t, tc.expr, tc.params) })
	}
}

func TestTanhCothReciprocalPowerExponential496b9(t *testing.T) {
	p := []string{"a", "c", "d", "e", "f", "m"}
	for _, expr := range []string{
		"(c+d*x)^m/(a+a*tanh(e+f*x))", "(c+d*x)^m/(a+a*tanh(e+f*x))^3",
		"(c+d*x)^m/(a+a*coth(e+f*x))", "(c+d*x)^m/(a+a*coth(e+f*x))^2",
		"(c+d*x)^m/(a-a*tanh(e+f*x))", "(c+d*x)^m/(a-a*coth(e+f*x))^2",
	} {
		t.Run(expr, func(t *testing.T) { mpe496b9Solve(t, expr, p) })
	}
}

func TestMonomialPowerExponentialDeclines496b9(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"cosh(a+b*x^n+x)", []string{"a", "b", "n"}},
		{"(c+d*x)^m/(a+b*tanh(e+f*x))", []string{"a", "b", "c", "d", "e", "f", "m"}},
	} {
		parsed, _ := parseStandaloneExpr(tc.expr)
		if text, ok := monomialPowerExponentialAnswer(parsed, "x"); ok {
			t.Errorf("%s: monomial route answered %s", tc.expr, text)
		}
		if text, ok := symbolicPowerExponentialAnswer(parsed, "x"); ok {
			t.Errorf("%s: 88iku route answered %s", tc.expr, text)
		}
	}
}
