package polynomial

import (
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

func g9bqrIntegrateWithParams(t *testing.T, expr string, params []string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, Params: params})
	if err != nil || out == nil {
		t.Fatalf("integrate %s: %v", expr, err)
	}
	return out
}

// Answers that are defined for every value of lambda are kept.
func TestConstantRatioAnswerDefinedEverywhereIsKept(t *testing.T) {
	for _, expr := range []string{
		"1/(x+2*sqrt((x+sqrt(2))^2))",
		"1/sqrt(x^2+2*sqrt(2)*x+2)",
		"1/(1+(x^3)^(2/3))",
		"1/(x+2)+1/sqrt((x-sqrt(3))^2)",
	} {
		out := g9bqrIntegrateWithParams(t, expr, nil)
		bindings := radicalTransportBindings(nil)
		if out.Status != IntegrationStatusSuccess {
			t.Errorf("%s: status %s: %s", expr, out.Status, out.Formatted)
		} else if !radicalTransportVerifies(out.Formatted, expr, "x", bindings) {
			t.Errorf("%s: %s is not verified", expr, out.Formatted)
		}
	}
}

func TestConstantRatioAnswerUndefinedReadsTheValuesOfLambda(t *testing.T) {
	// sqrt((x+s)^2) is lambda*(x+s) with lambda = -1 on the half-line x < -s. The antiderivative of 1/(x+lambda*(x+s)) for a
	// generic lambda divides by lambda+1, so it is undefined there although the integrand is not.
	for _, c := range []struct {
		integrand, answer string // the answer in the fresh parameter kq1
		undefined         bool
	}{
		{"1/(x+sqrt((x+sqrt(2))^2))", "log(x+kq1*(x+sqrt(2)))/(1+kq1)", true},
		{"1/(x+sqrt((x+sqrt(2))^2))", "log(x+kq1*(x+sqrt(2)))/(1-kq1)", true},
		{"1/(x+sqrt((x+sqrt(2))^2))", "log(x+kq1*(x+sqrt(2)))/(2+kq1)", false},
		{"1/(x+sqrt((x+a)^2))", "log(x+kq1*(x+a))/(1+kq1)", true}, // a symbol that is not declared
		{"1/(x-((x-13*sqrt(2))^3)^(1/3))", "log(x-kq1*(x-13*sqrt(2)))/(1-kq1)", true},
		// Undefined where the integrand is undefined too.
		{"1/(x+sqrt(2)+sqrt((x+sqrt(2))^2))", "log(x+sqrt(2))/(1+kq1)", false},
	} {
		parsed, errs := parser.Parse(c.integrand)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		image, ratios, ok := substituteInnerConstantRatios(parsed, "x", nil)
		if !ok || len(ratios) != 1 || ratios[0].name != "kq1" {
			t.Fatalf("%s: ratios %v", c.integrand, ratios)
		}
		if why := constantRatioAnswerUndefined(formatExpr(image), c.answer, "x", nil, ratios); (why != "") != c.undefined {
			t.Errorf("%s with %s: %q, want undefined=%v", c.integrand, c.answer, why, c.undefined)
		}
	}
}

// The pullback t = x/w needs w to generate a field extension: sqrt(c*Q^2) does not.
func TestNestedRadicalInversePullbackDeclinesPerfectPowers(t *testing.T) {
	for expr, want := range map[string]bool{
		"1/(x+sqrt((x+sqrt(2))^2))":                     false,
		"1/(x+sqrt(x^2+2*sqrt(2)*x+2))":                 false,
		"1/((x^4+1)*sqrt(sqrt(x^4+1)-x^2))":             true,
		"1/((x^4+sqrt(2))*sqrt(sqrt(x^4+sqrt(2))-x^2))": true,
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		if answer, ok := tryIntegrateNestedRadicalInversePullback(parsed, "x"); ok != want {
			t.Errorf("%s: %q, want handled=%v", expr, answer, want)
		}
	}
}

// A declared parameter i is no imaginary unit: x^2+2*i*x-1 is (x+i)^2 only for i = sqrt(-1).
func TestPerfectPowerOverNumericConstantsDeclinesAParameterNamedI(t *testing.T) {
	radicand, errs := parser.Parse("x^2+2*i*x-1")
	if len(errs) > 0 {
		t.Fatal(errs[0])
	}
	if _, ok := perfectPowerOverNumericConstants(radicand, "x", nil, 2); !ok {
		t.Error("the imaginary unit: not recognized")
	}
	if root, ok := perfectPowerOverNumericConstants(radicand, "x", []string{"i"}, 2); ok {
		t.Errorf("a parameter i: root %s", formatExpr(root))
	}
}

// A symbol of the radicand with the name the builder gives to sqrt(2) is not sqrt(2): x^2+2*sqrt(2)*x+c1^2 is no square.
func TestPerfectPowerOverNumericConstantsDeclinesABuilderConstantName(t *testing.T) {
	radicand, errs := parser.Parse("x^2+2*sqrt(2)*x+c1^2")
	if len(errs) > 0 {
		t.Fatal(errs[0])
	}
	for _, params := range [][]string{nil, {"c1"}} {
		if root, ok := perfectPowerOverNumericConstants(radicand, "x", params, 2); ok {
			t.Errorf("parameters %v: root %s", params, formatExpr(root))
		}
	}
}

func TestPerfectPowerWithScaleReturnsTheConstant(t *testing.T) {
	for radicand, want := range map[string]string{
		"x^2+2*sqrt(2)*x+2":         "1",
		"sqrt(2)*x^2+4*x+2*sqrt(2)": "sqrt(2)",
		"-x^2-2*sqrt(2)*x-2":        "-1",
	} {
		parsed, errs := parser.Parse(radicand)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		scale, root, ok := perfectPowerWithScale(parsed, "x", nil, 2)
		if !ok || formatExpr(root) != "x + sqrt(2)" && formatExpr(root) != "sqrt(2) + x" {
			t.Fatalf("%s: %v, %v", radicand, root, ok)
		}
		got, okGot := constantNumericValue(scale, nil)
		wanted, errs := parser.Parse(want)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		if value, okWant := constantNumericValue(wanted, nil); !okGot || !okWant || cmplx.Abs(got-value) > 1e-12 {
			t.Errorf("%s: scale %s, want %s", radicand, formatExpr(scale), want)
		}
	}
}

// The degree is read off the spelling, so a radicand above the cap costs no arithmetic in K.
func TestDegreeOfARadicandIsReadOffTheSpelling(t *testing.T) {
	for expr, want := range map[string]int{
		"(x+sqrt(2))^200+1":       200,
		"x^2/sqrt(3)+sqrt(2)*x":   2,
		"-(x^3+sqrt(2))*(x-1)/pi": 4,
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		if degree, ok := polynomialDegreeASTInVariable(withConstantsAsOne(parsed, "x"), "x"); !ok || degree != want {
			t.Errorf("%s: degree %d, %v, want %d", expr, degree, ok, want)
		}
	}
}
