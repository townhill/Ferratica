package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
	"time"
)

func TestParametricRegression_ElementaryMisses(t *testing.T) {
	cases := []struct {
		expr     string
		verifyAs string
		variable string
		params   []string
		want     []string
	}{
		{
			expr:     "(a^2-x^2)^(5/2)",
			variable: "x",
			params:   []string{"a"},
			want:     []string{"(1/6)*x*(a^2 - x^2)^(5/2)", "(5/16)*a^6*arctan(x/sqrt(a^2 - x^2))"},
		},
		{
			expr:     "x^3/e^(x^2)",
			verifyAs: "x^3*exp(-x^2)",
			variable: "x",
			want:     []string{"exp((-1)*x^2)", "(-1/2)*x^2", "-1/2"},
		},
		{
			expr:     "e^(a*x)*sin(b*x)",
			verifyAs: "exp(a*x)*sin(b*x)",
			variable: "x",
			params:   []string{"a", "b"},
			want:     []string{"exp(a*x)", "a*sin(b*x) - b*cos(b*x)", "a^2 + b^2"},
		},
		{
			expr:     "e^(a*x)*cos(b*x)",
			verifyAs: "exp(a*x)*cos(b*x)",
			variable: "x",
			params:   []string{"a", "b"},
			want:     []string{"exp(a*x)", "a*cos(b*x) + b*sin(b*x)", "a^2 + b^2"},
		},
	}

	for _, tc := range cases {
		got := integrateWithParamsOrTimeout(t, tc.expr, tc.variable, tc.params, 10*time.Second)
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) unexpectedly returned %s", tc.expr, got)
		}
		for _, needle := range tc.want {
			if !strings.Contains(got, needle) {
				t.Fatalf("IntegrateString(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
		verifyExpr := tc.expr
		if tc.verifyAs != "" {
			verifyExpr = tc.verifyAs
		}
		ver := VerifyByDifferentiation(verifyExpr, got, tc.variable)
		if ver == nil || !ver.Valid {
			details := "<nil>"
			if ver != nil {
				details = ver.Details
			}
			t.Fatalf("VerifyByDifferentiation(%q, %q) failed: %s", tc.expr, got, details)
		}
	}
}

func TestParametricRegression_SymbolicLinearTrigQuotientDoesNotHang(t *testing.T) {
	expr := "(b1*cos(x)+a1*sin(x))/(b*cos(x)+a*sin(x))"
	params := []string{"a", "b", "a1", "b1"}
	got := integrateWithParamsTraceOrTimeout(t, expr, "x", params, 10*time.Second)
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateStringWithParams(%q) returned %s", expr, got)
	}
	for _, needle := range []string{
		"a1",
		"b1",
		"a",
		"b",
		"log(b*cos(x) + a*sin(x))",
	} {
		if !strings.Contains(got, needle) {
			t.Fatalf("IntegrateStringWithParams(%q) = %s, missing %q", expr, got, needle)
		}
	}
	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		details := "<nil>"
		if ver != nil {
			details = ver.Details
		}
		t.Fatalf("VerifyByDifferentiation(%q, %q) failed: %s", expr, got, details)
	}
}

func TestParametricRegression_QuadraticRadicalRubiFamilies(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		want   []string
	}{
		{
			expr:   "((a+x)/(a-x))^(1/2)",
			params: []string{"a"},
			want:   []string{"2*a*arctan(sqrt(((a+x)/(a-x))))", "(a-x)*sqrt(((a+x)/(a-x)))"},
		},
		{
			expr:   "sqrt((b-x)*(-a+x))",
			params: []string{"a", "b"},
			want:   []string{"(-1/8)*(a-b)^2*arctan(", "sqrt("},
		},
		{
			expr:   "1/sqrt((b-x)*(-a+x))",
			params: []string{"a", "b"},
			want:   []string{"-arctan(", "sqrt("},
		},
	}

	for _, tc := range cases {
		got := integrateWithParamsOrTimeout(t, tc.expr, "x", tc.params, 10*time.Second)
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateStringWithParams(%q) returned %s", tc.expr, got)
		}
		gotCompact := strings.ReplaceAll(got, " ", "")
		for _, needle := range tc.want {
			needleCompact := strings.ReplaceAll(needle, " ", "")
			if !strings.Contains(gotCompact, needleCompact) {
				t.Fatalf("IntegrateStringWithParams(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
		ver := VerifyByDifferentiation(tc.expr, got, "x")
		if ver == nil || !ver.Valid {
			details := "<nil>"
			if ver != nil {
				details = ver.Details
			}
			t.Fatalf("VerifyByDifferentiation(%q, %q) failed: %s", tc.expr, got, details)
		}
	}
}

func TestParametricRegression_ComplexLogDerivativeDoesNotHang(t *testing.T) {
	expr := "(-1+i*eps*sinh(x))/(i*a-x+i*eps*cosh(x))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs)
	}
	if direct, ok := tryIntegrateExactLogDerivative(parsed, "x"); !ok || !strings.Contains(direct, "log(") {
		t.Fatalf("log-derivative pre-exact detector failed: %q ok=%v", direct, ok)
	}
	got := integrateWithParamsOrTimeout(t, expr, "x", []string{"a", "eps"}, 5*time.Second)
	if !strings.Contains(got, "log(") || !strings.Contains(got, "eps*cosh(x)") {
		t.Fatalf("IntegrateStringWithParams(%q) = %s, want logarithmic derivative primitive", expr, got)
	}
}

func TestParametricRegression_IntegerHarmonicTrigRationalDoesNotHang(t *testing.T) {
	cases := []string{
		"1/(cos(x)+cos(3*x))^5",
		"1/(sin(x)+sin(3*x))^3",
	}
	for _, expr := range cases {
		got := integrateWithParamsOrTimeout(t, expr, "x", nil, 10*time.Second)
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) returned %s", expr, got)
		}
		if !strings.Contains(got, "tan((1/2)*x)") {
			t.Fatalf("IntegrateString(%q) = %s, want Weierstrass tangent-half-angle primitive", expr, got)
		}
	}
}

func TestParametricRegression_ArctanSqrtSecMinusOneSinDoesNotHang(t *testing.T) {
	cases := []struct {
		expr string
		want []string
	}{
		{
			expr: "arctan(sqrt(-1+sec(x)))*sin(x)",
			want: []string{"1/2-cos(x)", "arctan(sqrt(sec(x)-1))", "(1/2)*cos(x)*sqrt(sec(x)-1)"},
		},
		{
			expr: "arctan(sqrt(1/cos(2*x)-1))*sin(2*x)",
			want: []string{"1/2-cos(2*x)", "arctan(sqrt(sec(2*x)-1))", "cos(2*x)*sqrt(sec(2*x)-1)"},
		},
	}
	for _, tc := range cases {
		got := integrateWithParamsOrTimeout(t, tc.expr, "x", nil, 10*time.Second)
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) returned %s", tc.expr, got)
		}
		for _, needle := range tc.want {
			if !strings.Contains(got, needle) {
				t.Fatalf("IntegrateString(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
	}
}

func integrateWithParamsOrTimeout(t *testing.T, expr, variable string, params []string, d time.Duration) string {
	t.Helper()
	type result struct {
		value string
		err   error
	}
	ch := make(chan result, 1)
	go func() {
		var (
			res string
			err error
		)
		if len(params) > 0 {
			res, err = IntegrateStringWithParams(expr, variable, params)
		} else {
			res, err = IntegrateString(expr, variable)
		}
		ch <- result{value: res, err: err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateString(%q, %q) error: %v", expr, variable, r.err)
		}
		return r.value
	case <-time.After(parallelLoadTimeout(d)):
		t.Fatalf("TIMEOUT (%v) computing int(%s,%s)", parallelLoadTimeout(d), expr, variable)
		return ""
	}
}

func integrateWithParamsTraceOrTimeout(t *testing.T, expr, variable string, params []string, d time.Duration) string {
	t.Helper()
	type result struct {
		value string
		err   error
	}
	ch := make(chan result, 1)
	go func() {
		res, err := IntegrateStringWithParams(expr, variable, params, NewStructuredTracer(variable))
		ch <- result{value: res, err: err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateStringWithParams(%q, %q) error: %v", expr, variable, r.err)
		}
		return r.value
	case <-time.After(parallelLoadTimeout(d)):
		t.Fatalf("TIMEOUT (%v) computing traced int(%s,%s)", parallelLoadTimeout(d), expr, variable)
		return ""
	}
}
