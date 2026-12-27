package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestDefiniteIntegrateString_BetaFamily_Complete(t *testing.T) {
	got, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "Gamma(1/2)*Gamma(2/3)*(Gamma((1/2)+(2/3)))^(-1)"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}

func TestDefiniteIntegrateString_BetaFamily_Incomplete(t *testing.T) {
	got, err := DefiniteIntegrateString("2*x^(-1/2)*(1-x)^(-1/3)", "x", "0", "1/3")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "2*IncompleteBeta(1/2,2/3,1/3)"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}

func TestDefiniteIntegrateString_BetaFamily_AssumedSymbolicParameter(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := AssumeString("a", "positive"); err != nil {
		t.Fatalf("failed to set a assumption: %v", err)
	}

	got, err := DefiniteIntegrateString("x^(a-1)*(1-x)^(-1/3)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error for assumed-positive symbolic beta parameter: %v", err)
	}
	want := "Gamma(a)*Gamma(2/3)*(Gamma((a)+(2/3)))^(-1)"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}

func TestDefiniteIntegrateString_BetaFamily_Guards(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := DefiniteIntegrateString("x^(-1)*(1-x)^(-1/3)", "x", "0", "1"); err == nil {
		t.Fatalf("expected endpoint divergence rejection for alpha <= 0")
	}
	if _, err := DefiniteIntegrateString("x^(a-1)*(1-x)^(-1/3)", "x", "0", "1"); err == nil {
		t.Fatalf("expected symbolic alpha rejection without positivity assumptions")
	}
	if _, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "2"); err == nil {
		t.Fatalf("expected out-of-range upper bound rejection")
	}
	if _, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "u"); err == nil {
		t.Fatalf("expected symbolic incomplete-beta upper bound rejection without unit-interval assumptions")
	}
}

// x^a*(1-x)^b from 0 to less than 1 has an elementary value when a or b is a whole number from 0 on, and
// when a, b or a+b is an integer.
func TestDefiniteElementaryBeta(t *testing.T) {
	for _, c := range []struct{ expr, upper, want string }{
		{"x", "1/2", "1/8"},
		{"x^2", "1/2", "1/24"},
		{"3*x^2", "1/2", "1/8"},
		{"5*x^4", "1/3", "1/243"},
		{"1-x", "1/2", "3/8"},
		{"x*(1-x)", "1/2", "1/12"},
		{"x^3*(1-x)", "1/2", "3/320"},
		{"x^(1/2)", "1/2", "1/(3*sqrt(2))"},
		{"x^(-1/2)*(1-x)^(-1/2)", "1/2", "pi/2"},
		{"x^(1/2)*(1-x)^(1/2)", "1/2", "pi/16"},
		{"x^2*(1-x)^(1/3)", "1/2", "27/140 - (111/1120)*4^(1/3)"},
		{"x^(-1/2)", "1/2", "sqrt(2)"},
	} {
		text, value := definiteReportValue(t, c.expr, "0", c.upper)
		if want := realValueAt(t, c.want, "x", 0); !(math.Abs(value-want) <= 1e-13*(1+math.Abs(want))) || strings.Contains(text, "Beta") {
			t.Errorf("%s from 0 to %s = %s, want %s", c.expr, c.upper, text, c.want)
		}
		if text, err := DefiniteIntegrateString(c.expr, "x", "0", c.upper); err != nil || strings.TrimSpace(text) == "" {
			t.Errorf("DefiniteIntegrateString of %s from 0 to %s: %q, %v", c.expr, c.upper, text, err)
		}
	}
	report, err := IteratedIntegrateReport("x*y", []IntegrationRange{{"x", "0", "1/2"}, {"y", "0", "1/2"}})
	if err != nil || report.Value != "1/64" {
		t.Errorf("the double integral of x*y: %+v, %v", report, err)
	}
}

// The function stays where the integral is not elementary, and where the elementary value would be a
// fraction with a huge number of digits. It has a numeric value.
func TestDefiniteIncompleteBetaStays(t *testing.T) {
	for expr, want := range map[string]string{
		"x^(1/3)*(1-x)^(1/5)":     "IncompleteBeta(4/3,6/5,1/2)",
		"2*x^(-1/2)*(1-x)^(-1/3)": "2*IncompleteBeta(1/2,2/3,1/2)",
		"x^1000000":               "IncompleteBeta(1000001,1,1/2)",
	} {
		report, err := DefiniteIntegrateReport(expr, "x", "0", "1/2")
		if err != nil || report.Value != want {
			t.Errorf("%s: %+v, %v, want %s", expr, report, err, want)
		}
	}
	lower, upper := mustParse(t, "0"), mustParse(t, "1/2")
	if definiteQuadratureRefutes("x^(1/3)*(1-x)^(1/5)", "x", lower, upper, "IncompleteBeta(4/3, 6/5, 1/2)") ||
		!definiteQuadratureRefutes("x^(1/3)*(1-x)^(1/5)", "x", lower, upper, "IncompleteBeta(4/3, 6/5, 1/3)") {
		t.Error("the value of IncompleteBeta is not that of the integral")
	}
}

// IncompleteBeta(1, b, z) = (1-(1-z)^b)/b, IncompleteBeta(1/2, 1/2, z) = 2*arcsin(sqrt(z)), and
// IncompleteBeta(a, b, z) + IncompleteBeta(b, a, 1-z) = Gamma(a)*Gamma(b)/Gamma(a+b).
func TestIncompleteBetaDigits(t *testing.T) {
	for _, c := range [][2]string{
		{"IncompleteBeta(1, 2/3, 1/4)", "(1-(3/4)^(2/3))*3/2"},
		{"IncompleteBeta(1/2, 1/2, 9/10)", "2*arcsin(sqrt(9/10))"},
		{"IncompleteBeta(4/3, 6/5, 1/3)", "gamma(4/3)*gamma(6/5)/gamma(38/15) - betainc(6/5, 4/3, 2/3)"},
		{"IncompleteBeta(4/3, 6/5, 1)", "gamma(4/3)*gamma(6/5)/gamma(38/15)"},
		{"IncompleteBeta(2, 3, 5/2)", "(5/2)^2/2 - 2*(5/2)^3/3 + (5/2)^4/4"},
	} {
		var values [2]DigitsValue
		for i, text := range c {
			ev, err := NewDigitsEvaluator(text, "x")
			if err != nil {
				t.Fatal(err)
			}
			if values[i] = ev.Eval(nil, 30); values[i].Err != "" || values[i].Digits < 30 {
				t.Errorf("%s: %+v", text, values[i])
			}
		}
		if values[0].Re != values[1].Re {
			t.Errorf("%s = %s, but %s = %s", c[0], values[0].Re, c[1], values[1].Re)
		}
	}
	ev, err := NewDigitsEvaluator("IncompleteBeta(0, 1/2, 1/3)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if v := ev.Eval(nil, 20); v.Err == "" {
		t.Errorf("IncompleteBeta(0, 1/2, 1/3) = %s", v.Re)
	}
}
