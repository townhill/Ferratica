package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

func TestDefiniteIntegrateReportMethods(t *testing.T) {
	for _, tc := range []struct {
		f, a, b string
		method  DefiniteIntegralMethod
		hasF    bool
	}{
		{"x^3", "0", "1", DefiniteMethodCuratedFamily, false},
		{"x^3", "1", "2", DefiniteMethodFTC, true},
		{"sqrt((x-1)^2)", "0", "2", DefiniteMethodFTCJumpCorrected, true},
		{"x^3", "0", "a", DefiniteMethodFTCEntire, true},
		{"exp(-x)", "0", "oo", DefiniteMethodCuratedFamily, false},
	} {
		report, err := DefiniteIntegrateReport(tc.f, "x", tc.a, tc.b)
		if err != nil {
			t.Errorf("%s on [%s, %s]: %v", tc.f, tc.a, tc.b, err)
			continue
		}
		if report.Method != tc.method || (report.Antiderivative != "") != tc.hasF || report.Value == "" {
			t.Errorf("%s on [%s, %s]: %+v, want method %s", tc.f, tc.a, tc.b, *report, tc.method)
		}
	}
}

// The three differences of DefiniteIntegrateReport do not reach the string API of the REPL.
func TestDefiniteIntegrateStringUnchangedByReport(t *testing.T) {
	if _, err := DefiniteIntegrateString("x^2", "x", "0", "a"); err == nil || !strings.Contains(err.Error(), "symbolic parameters") {
		t.Errorf("x^2 on [0, a]: the string API must still decline symbolic parameters, got %v", err)
	}
	if got, err := DefiniteIntegrateString("x^n", "x", "0", "1"); err != nil || got != "1/((n+1))" {
		t.Errorf("x^n on [0, 1]: %q, %v", got, err)
	}
	// The report states the condition that the string API leaves out.
	if report, err := DefiniteIntegrateReport("x^n", "x", "0", "1"); err != nil || report.Value != "1/(n + 1)" ||
		strings.Join(report.Conditions, ", ") != "n > -1" || report.Method != DefiniteMethodFTCLimits {
		t.Errorf("x^n on [0, 1]: %+v, %v, want 1/(n + 1) for n > -1", report, err)
	}
	if report, err := DefiniteIntegrateReport("x^(-1/2)", "x", "0", "1"); err != nil || report.Method != DefiniteMethodCuratedFamily {
		t.Errorf("x^(-1/2) on [0, 1]: %+v, %v", report, err)
	}
}

func TestDefiniteExprEntireByStructure(t *testing.T) {
	for expr, want := range map[string]bool{
		"x^2":                    true,
		"a*x^3 - x/2 + 7":        true,
		"exp(-x^2)*sin(b*x)":     true,
		"cosh(x)*sinh(x)^3":      true,
		"(1/3)*x^3":              true,
		"-cos(x)":                true,
		"x/a":                    false, // not defined at a = 0
		"exp(a*x)/a":             false,
		"1/x":                    false,
		"x^(1/2)":                false,
		"x^a":                    false,
		"x^(-1)":                 false,
		"sqrt(1+x^2)":            false,
		"log(x)":                 false,
		"tan(x)":                 false,
		"abs(x)":                 false,
		"x/0":                    false,
		"erf(x)":                 false, // entire, and not claimed
		"x + oo":                 false,
		"exp(sin(x) + cos(x)^2)": true,
	} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if got := definiteExprEntireByStructure(parsed); got != want {
			t.Errorf("definiteExprEntireByStructure(%s) = %v, want %v", expr, got, want)
		}
	}
}

// The two numerical vetoes reject a wrong value, accept a right one, and conclude nothing when
// they cannot evaluate.
func TestDefiniteNumericalVetoes(t *testing.T) {
	lower, _ := parseStandaloneExpr("-1")
	upper, _ := parseStandaloneExpr("2")
	// sqrt(x^2) = |x| on [-1, 2] is 5/2.
	if definiteQuadratureRefutes("sqrt(x^2)", "x", lower, upper, "5/2") {
		t.Error("the quadrature rejects the value 5/2 of sqrt(x^2) on [-1, 2]")
	}
	if !definiteQuadratureRefutes("sqrt(x^2)", "x", lower, upper, "3/2") {
		t.Error("the quadrature accepts 3/2 for sqrt(x^2) on [-1, 2]")
	}
	// Reversed bounds change the sign.
	if definiteQuadratureRefutes("sqrt(x^2)", "x", upper, lower, "-5/2") || !definiteQuadratureRefutes("sqrt(x^2)", "x", upper, lower, "5/2") {
		t.Error("the quadrature mishandles reversed bounds")
	}
	// Functions with steps have their values here.
	if definiteQuadratureRefutes("abs(x)", "x", lower, upper, "5/2") || !definiteQuadratureRefutes("abs(x)", "x", lower, upper, "3/2") {
		t.Error("the quadrature mishandles abs(x) on [-1, 2]")
	}
	// A function the evaluator does not know: nothing is concluded.
	if definiteQuadratureRefutes("f(x)", "x", lower, upper, "3/2") {
		t.Error("the quadrature concludes something about an integrand it cannot evaluate")
	}
	// A principal cube root across 0: the real-root value 0 is rejected, the complex one accepted.
	one, _ := parseStandaloneExpr("1")
	if !definiteQuadratureRefutes("x^(1/3)", "x", lower, one, "0") {
		t.Error("the quadrature accepts 0 for the principal x^(1/3) on [-1, 1]")
	}
	if definiteQuadratureRefutes("x^(1/3)", "x", lower, one, "(3/4)*(1 - (-1)^(4/3))") {
		t.Error("the quadrature rejects the principal value of x^(1/3) on [-1, 1]")
	}
	// Nothing is concluded for a symbolic value or a symbolic bound.
	symbolic, _ := parseStandaloneExpr("a")
	if definiteQuadratureRefutes("x", "x", lower, symbolic, "a^2/2 - 1/2") || definiteQuadratureRefutes("x", "x", lower, upper, "a") {
		t.Error("the quadrature concludes something about a symbolic integral")
	}

	if !definiteEndpointValuesRefute("(3/4)*x^(4/3)", "x", lower, one, "0") {
		t.Error("the endpoint check accepts 0 for (3/4)*x^(4/3) between -1 and 1")
	}
	if definiteEndpointValuesRefute("(1/3)*x^3", "x", lower, upper, "3") || !definiteEndpointValuesRefute("(1/3)*x^3", "x", lower, upper, "7/3") {
		t.Error("the endpoint check is wrong on x^3/3 between -1 and 2")
	}
	// arcsin has values at its branch points +-1, so the difference pi is checked.
	if definiteEndpointValuesRefute("arcsin(x)", "x", lower, one, "pi") || !definiteEndpointValuesRefute("arcsin(x)", "x", lower, one, "17") {
		t.Error("the endpoint check is wrong on arcsin between -1 and 1")
	}
	// arctanh is infinite at 1: nothing is concluded.
	if definiteEndpointValuesRefute("arctanh(x)", "x", lower, one, "17") {
		t.Error("the endpoint check concludes something where the antiderivative has no value")
	}
}

func TestDefiniteCompositeGauss(t *testing.T) {
	got, ok := definiteAdaptiveGauss(func(x float64) (complex128, bool) { return complex(math.Exp(x), math.Cos(x)), true }, 0, 2)
	want := complex(math.Exp(2)-1, math.Sin(2))
	if !ok || cmplx.Abs(got-want) > 1e-7 {
		t.Errorf("exp(x) + i*cos(x) on [0, 2]: %v, %v, want %v", got, ok, want)
	}
	// A branch point at a panel boundary and inside a panel: |x|^(1/3) on [-1, 1] is 3/2, and on
	// [-1, 8] it is 3/4 + 12.
	for hi, want := range map[float64]float64{1: 1.5, 8: 12.75} {
		got, ok = definiteAdaptiveGauss(func(x float64) (complex128, bool) { return complex(math.Cbrt(math.Abs(x)), 0), true }, -1, hi)
		if !ok || cmplx.Abs(got-complex(want, 0)) > 1e-5 {
			t.Errorf("|x|^(1/3) on [-1, %g]: %v, %v, want %g", hi, got, ok, want)
		}
	}
	// A kink inside a panel: |x| on [-1, 2] is 5/2.
	got, ok = definiteAdaptiveGauss(func(x float64) (complex128, bool) { return complex(math.Abs(x), 0), true }, -1, 2)
	if !ok || cmplx.Abs(got-2.5) > 1e-7 {
		t.Errorf("|x| on [-1, 2]: %v, %v", got, ok)
	}
	// No value at a node, and no convergence, conclude nothing.
	if _, ok := definiteAdaptiveGauss(func(x float64) (complex128, bool) { return 0, x < 1.5 }, 0, 2); ok {
		t.Error("a function without a value at a node was integrated")
	}
	if _, ok := definiteAdaptiveGauss(func(x float64) (complex128, bool) { return complex(math.Sin(1e6*x), 0), true }, 0, 2); ok {
		t.Error("an unresolved oscillation was reported as converged")
	}
}
