package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// TestInverseSecantTimesRationalByParts: arcsec(u) and arccsc(u) times a rational multiplier, by parts, with the
// remainder taken against sqrt(u^2 - 1) and transported back to sqrt(1 - 1/u^2) (inverse_secant_by_parts.go).
// Bench F 468, arcsec(a+b*x)/x^4, ran 36 s through the exp(i*arcsec) chart and hit the 20 s limit; the by-parts
// route declined every symbolic multiplier because its numeric check bound no parameters. Variations: the other
// powers of x, arccsc, a second pole, and a quadratic argument.
func TestInverseSecantTimesRationalByParts(t *testing.T) {
	set1 := map[string]float64{"a": 1.7, "b": 0.6}
	set2 := map[string]float64{"a": 0.9, "b": 2.2}
	for _, integrand := range []string{
		"arcsec(a+b*x)/x^4",
		"arcsec(a+b*x)/x^2",
		"arccsc(a+b*x)/x^3",
		"arccsc(a+b*x)/x^4",
		"arcsec(a+b*x)*(2*x+1)/(x^2*(1+x)^2)",
		"arcsec(a+b*x^2)/x^3",
	} {
		start := time.Now()
		answer := benchStyleVerified(t, integrand, set1, set2)
		if elapsed := time.Since(start); elapsed > loadbudget.Scale(15*time.Second) {
			t.Errorf("%s took %v", integrand, elapsed)
		}
		if strings.Contains(answer, "exp(") {
			t.Errorf("%s: answered through the exponential chart, not by parts: %s", integrand, answer)
		}
	}
}

// TestInverseSecantByPartsRemainderDeclines: only arcsec and arccsc of a rational argument are handled here.
func TestInverseSecantByPartsRemainderDeclines(t *testing.T) {
	for _, w := range []string{"arcsin(a+b*x)", "arcsec(sqrt(x))", "arcsec(a)"} {
		if rem, ok := inverseSecantByPartsRemainder(mustParseExpr(t, w), "-1/(3*x^3)", "x"); ok {
			t.Errorf("%s: remainder %q, want a decline", w, rem)
		}
	}
}

// A constant or polynomial multiplier is outside the by-parts route's scope, parameters included: the parametric
// ones (1/a, x/c) were declined only because the numeric check abstained without parameter values, and once it
// bound them, log(log(x))/a took an li answer under the elementary label (decided_verdict_params_qxvo9_test.go).
func TestInverseTrigTimesRationalIBPDeclinesPolynomialMultipliers(t *testing.T) {
	for _, in := range []string{"log(log(x))/a", "log(log(x))*(a+1)", "x*arcsec(a+b*x)/c", "(a*x^2+1)*arctan(x)", "arcsec(a+b*x)/c"} {
		if got, ok := tryIntegrateInverseTrigTimesRationalIBP(mustParseExpr(t, in), "x"); ok {
			t.Errorf("%s: answered %q, want a decline", in, got)
		}
	}
	// A pole in the variable stays in scope, with or without parameters.
	for _, in := range []string{"arcsec(a+b*x)/(c*x^2)", "arcsec(a+b*x)*a^(-1)*x^(-2)"} {
		if _, ok := tryIntegrateInverseTrigTimesRationalIBP(mustParseExpr(t, in), "x"); !ok {
			t.Errorf("%s: declined, want an answer", in)
		}
	}
	for _, c := range []struct {
		in   string
		want bool
	}{{"1/a", false}, {"x/c", false}, {"(a*x^2+1)/(b+1)", false}, {"1/(a*x)", true}, {"a*x^(-2)", true}, {"(x+1)^2/c", false}} {
		if got := variableInRationalDenominator(mustParseExpr(t, c.in), "x"); got != c.want {
			t.Errorf("variableInRationalDenominator(%s) = %v, want %v", c.in, got, c.want)
		}
	}
}
