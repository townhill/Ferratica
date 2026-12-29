package polynomial

import (
	"math/cmplx"
	"testing"
)

func TestSmallDifferenceIsRefuted(t *testing.T) {
	for _, c := range []struct{ integrand, answer string }{
		{"x+(cbrt(-1)+1)/1000", "x^2/2"},
		{"x+(cbrt(-1)+1)/10^20", "x^2/2"},
		{"x+(cbrt(-8)+2)*10^20", "x^2/2"},
		{"x+(cbrt(x^3)-x)/10^12", "x^2/2"},           // differs for x < 0
		{"x+(sqrt(exp(2*x))-exp(x))/10^12", "x^2/2"}, // differs off the real line
		{"x+(sqrt(a^2)-a)/10^12", "x^2/2"},           // differs for a < 0
		{"exp(x)+li(x)/10^18", "exp(x)"},             // li is known to float64 precision
		{"arctan(x)+1/10^15", "x*arctan(x)-log(1+x^2)/2"},
		{"abs(x)+1/10^15", "x*abs(x)/2"},
		{"sign(x)*exp(x)+(cbrt(x^3)-x)/10^12", "sign(x)*exp(x)"},
	} {
		rep := refutedBySmallDifference(parse55txl(t, c.answer), parse55txl(t, c.integrand), "x", nil)
		if !rep.refuted || rep.detail == "" {
			t.Errorf("%s is not an antiderivative of %s: got %+v", c.answer, c.integrand, rep)
		}
	}
}

// TestSmallDifferenceOfAnswersForRealVariables goes through the acceptance gate, which reads answers with abs, sign and
// sqrt(f^2*R)/f at real points only.
func TestSmallDifferenceOfAnswersForRealVariables(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		refuted           bool
	}{
		{"abs(x)", "x*abs(x)/2", false},
		{"abs(x)+1/10^15", "x*abs(x)/2", true},
		{"sign(x)*exp(x)", "sign(x)*exp(x)", false},
		{"sign(x)*exp(x)+(cbrt(x^3)-x)/10^12", "sign(x)*exp(x)", true},
		// sqrt(x^2*(x+4))/x is sign(x)*sqrt(x+4) for real x, and the integrand is written for real x too.
		{"sqrt(x^2)/x/(2*sqrt(x+4))", "sqrt(x^2*(x+4))/x", false},
		{"sqrt(x^2)/x/(2*sqrt(x+4))+1/10^12", "sqrt(x^2*(x+4))/x", true},
		// Right for real x only: abs(x+1)*(x+1) off the real line is not (x+1)^2.
		{"sqrt((x+1)^2)", "sqrt((x+1)^2*(x+1)^2)*sqrt((x+1)^2)/(2*(x+1))", false},
	} {
		rep := preExactIndependentRefutationOutcome(c.integrand, c.answer, "x", nil, preExactVetoLimits)
		if rep.refuted != c.refuted {
			t.Errorf("%s for %s: got %+v", c.answer, c.integrand, rep)
		}
	}
}

// TestErrorsOfTheEvaluatorDoNotRefute: a value lifted from float64, a quotient by rounding noise, and a sum that cancels.
func TestErrorsOfTheEvaluatorDoNotRefute(t *testing.T) {
	for _, c := range []struct{ integrand, answer string }{
		{"x+(cbrt(-1)+1)/1000", "x^2/2+(1/2+i*sqrt(3)/2+1)*x/1000"},
		{"arctan(x/10^18)", "x*arctan(x/10^18)-10^18*log(1+x^2/10^36)/2"},
		{"exp(-x)/x", "-GammaInc(0,x)"},
		{"x", "x^2/2*(sqrt(2)*sqrt(3)-sqrt(6))/(sqrt(2)*sqrt(3)-sqrt(6))"},
		{"x", "x^2/2*(sin(1)^2+cos(1)^2-1)/(sin(1)^2+cos(1)^2-1)"},
		{"x", "x^2/2+10^30*(sqrt(x^2+1)^2-x^2-1)"},
		{"sqrt(x)*sqrt(x+1)/(x+1)", "sqrt(x)*sqrt(x+1)-asinh(sqrt(x))"},
		{"abs(x)", "x*abs(x)/2"},
		{"sign(x-1)*exp(x)", "sign(x-1)*exp(x)"},
		{"sign(unknownfunction(x))", "x"},
		{"unknownfunction(x)", "x"},
	} {
		if rep := refutedBySmallDifference(parse55txl(t, c.answer), parse55txl(t, c.integrand), "x", nil); rep.refuted {
			t.Errorf("%s was refuted for %s: %s", c.answer, c.integrand, rep.detail)
		}
	}
}

func TestSmallDifferenceOfRootSum(t *testing.T) {
	const integrand = "1/(x^5-x-1)"
	answer, err := IntegrateString(integrand, "x")
	if err != nil || !answerHasRootSum(answer) {
		t.Fatalf("got %s, %v", answer, err)
	}
	if rep := rootSumRefutedBySmallDifference(integrand, answer, "x"); rep.refuted {
		t.Errorf("the right answer was refuted: %s", rep.detail)
	}
	for _, other := range []string{"1/(x^5-x-1+1/10^9)", "1/(x^5-x-1+(cbrt(-1)+1)/10^18)", "1/(x^5-x-1)+a/10^12"} {
		if rep := rootSumRefutedBySmallDifference(other, answer, "x"); !rep.refuted {
			t.Errorf("the answer for %s passed for %s", integrand, other)
		}
	}
	// The sums over the roots of a polynomial with a parameter, and one that is not a root sum.
	if answer, err = IntegrateString("1/(x^5-x-a)", "x"); err != nil {
		t.Fatal(err)
	}
	if rep := rootSumRefutedBySmallDifference("1/(x^5-x-a)", answer, "x"); rep.refuted {
		t.Errorf("the right answer was refuted: %s", rep.detail)
	}
	if rep := rootSumRefutedBySmallDifference("1/(x^5-x-a-1/10^9)", answer, "x"); !rep.refuted {
		t.Error("the answer for 1/(x^5-x-a) passed with another constant")
	}
	if rep := rootSumRefutedBySmallDifference("x+1/10^9", "x^2/2", "x"); rep.refuted {
		t.Error("an answer without a root sum was examined")
	}
}

// TestPrincipalRootValue compares the value written for a root of a negative number with the principal power.
func TestPrincipalRootValue(t *testing.T) {
	unit := map[string]complex128{"i": 1i, imaginaryUnitSymbol: 1i}
	for text, want := range map[string]complex128{
		"cbrt(-1)":           cmplx.Pow(-1, 1.0/3),
		"cbrt(-8)":           cmplx.Pow(-8, 1.0/3),
		"cbrt(-2/3)":         cmplx.Pow(-2.0/3, 1.0/3),
		"(-1)^(1/5)":         cmplx.Pow(-1, 1.0/5),
		"(-32)^(1/5)":        cmplx.Pow(-32, 1.0/5),
		"(-2)^(-7/3)":        cmplx.Pow(-2, -7.0/3),
		"(-3)^(5/12)":        cmplx.Pow(-3, 5.0/12),
		"(-4)^(1/4)":         cmplx.Pow(-4, 1.0/4),
		"exp(log(-8)/3)":     cmplx.Pow(-8, 1.0/3),
		"exp(2/3*log(-8))":   cmplx.Pow(-8, 2.0/3),
		"exp(-(log(-5)/2))":  cmplx.Pow(-5, -1.0/2),
		"exp(3*log(-5)*1/7)": cmplx.Pow(-5, 3.0/7),
	} {
		value, ok := principalRootValue(parse55txl(t, text))
		if !ok {
			t.Errorf("%s has no value", text)
			continue
		}
		got, ok := constantNumericValue(evaluableConstantForm(value), unit)
		if !ok || cmplx.Abs(got-want) > 1e-13*cmplx.Abs(want) {
			t.Errorf("%s: got %s = %v, want %v", text, formatExpr(value), got, want)
		}
	}
	for _, text := range []string{
		"cbrt(2)", "cbrt(0)", "cbrt(x)", "cbrt(-x)", "(-2)^3", "(-2)^x", "x^(1/3)", "sqrt(-2)", "(-2)^(1/2)", "(-2)^(3/2)",
		"exp(log(8)/3)", "exp(log(-2))", "exp(x*log(-2))", "exp(1/3)", "exp(log(-2)/0)", "exp(log(0)/3)", "log(-2)",
		"exp(log(-2)/3+1)", "max(-8,1/3)",
	} {
		if value, ok := principalRootValue(parse55txl(t, text)); ok {
			t.Errorf("%s became %s", text, formatExpr(value))
		}
	}
}
