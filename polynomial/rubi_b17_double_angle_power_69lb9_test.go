package polynomial

import (
	"strings"
	"testing"
)

// RUBI 6.7.1 (a+b*cosh(c+d*x)*sinh(c+d*x))^m and its circular twin RUBI 4.7.7 (a+b*cos(c+d*x)*sin(c+d*x))^m
// (Ferratica-69lb9): undecided before the trig chart read sin(u)*cos(u) = sin(2u)/2 (NIST Handbook 4.21.27)
// in the base of a non-integer power (integrate_trig_chart_double_angle_product.go). The hyperbolic row reaches the
// chart through the circular rotation.
func TestDoubleAngleProductPowerRubiRows69lb9(t *testing.T) {
	for _, tc := range []struct{ expr, rubi string }{
		{"(a+b*cosh(c+d*x)*sinh(c+d*x))^m", "i*AppellF1(1/2,1/2,-m,3/2,1/2*(1-i*sinh(2*c+2*d*x)),b*(1-i*sinh(2*c+2*d*x))/(2*i*a+b))*cosh(2*c+2*d*x)*(a+1/2*b*sinh(2*c+2*d*x))^m/(d*((2*a+b*sinh(2*c+2*d*x))/(2*a-i*b))^m*sqrt(2)*sqrt(1+i*sinh(2*c+2*d*x)))"},
		{"(a+b*cos(c+d*x)*sin(c+d*x))^m", "-AppellF1(1/2,1/2,-m,3/2,1/2*(1-sin(2*c+2*d*x)),b*(1-sin(2*c+2*d*x))/(2*a+b))*cos(2*c+2*d*x)*(a+1/2*b*sin(2*c+2*d*x))^m/(d*((2*a+b*sin(2*c+2*d*x))/(2*a+b))^m*sqrt(2)*sqrt(1+sin(2*c+2*d*x)))"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", []string{"a", "b", "c", "d", "m"})
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an AppellF1 answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
			if v := verifyHypergeometricAnswerByComplexAD(tc.expr, "(11/10)*("+got+")", "x"); v.Certifies() {
				t.Fatalf("%s: an 11/10 copy of the answer was certified", tc.expr)
			}
		})
	}
}

// The family: both factor orders, the circular twin, symbolic and numeric non-integer exponents, and a cofactor
// sin(u)*cos(u) beside the base. Each answer is certified against the integrand as written, and a tampered copy is
// not.
func TestDoubleAngleProductPowerVariations69lb9(t *testing.T) {
	for _, tc := range []struct {
		expr, params, method string
	}{
		{"(a+b*sin(c+d*x)*cos(c+d*x))^m", "a,b,c,d,m", "trig-linear-chart"},
		{"(a+b*sinh(x)*cosh(x))^m", "a,b,m", "hyperbolic-circular-rotation"},
		{"(a+b*cos(x)*sin(x))^(1/3)", "a,b", "trig-linear-chart"},
		{"(a+b*cosh(x)*sinh(x))^(1/3)", "a,b", "hyperbolic-circular-rotation"},
		{"sin(x)*cos(x)*(a+b*cos(x)*sin(x))^m", "a,b,m", "trig-linear-chart"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			out := doubleAngleProductOutcome69lb9(t, tc.expr, tc.params)
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != tc.method {
				t.Fatalf("%s: want a %s answer, got status %q certificate %+v: %s", tc.expr, tc.method, out.Status, out.Certificate, out.Formatted)
			}
			answer := strings.TrimSpace(out.Formatted)
			if v := verifyHypergeometricAnswerByComplexAD(tc.expr, answer, "x"); !v.Certifies() {
				t.Fatalf("%s: answer %q not certified: %s", tc.expr, answer, v.Details)
			}
			if v := verifyHypergeometricAnswerByComplexAD(tc.expr, "(11/10)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("%s: an 11/10 copy of the answer was certified", tc.expr)
			}
		})
	}
}

// Controls the reading must not touch: integer powers keep their elementary answers, the elementary
// derivative-divides form keeps its proof, and the elliptic routes ahead of the chart keep the square roots.
func TestDoubleAngleProductPowerControls69lb9(t *testing.T) {
	for _, tc := range []struct {
		expr, params, method string
	}{
		{"(a+b*cosh(x)*sinh(x))^2", "a,b", "rational-base-case"},
		{"(a+b*cos(x)*sin(x))^2", "a,b", "hypertangent-risch"},
		{"(a+b*cos(x)*sin(x))^m*cos(2*x)", "a,b,m", "hyperexponential-risch"},
		{"sqrt(a+b*sin(x)*cos(x))", "a,b", "trig-elliptic-reduction"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			out := doubleAngleProductOutcome69lb9(t, tc.expr, tc.params)
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != tc.method {
				t.Fatalf("%s: want the %s answer, got status %q certificate %+v: %s", tc.expr, tc.method, out.Status, out.Certificate, out.Formatted)
			}
			if strings.Contains(out.Formatted, "AppellF1(") {
				t.Fatalf("%s: the answer carries an Appell F1: %s", tc.expr, out.Formatted)
			}
		})
	}
}

// The rewrite on its own: which integrands carry the reading, and that every pair is rewritten.
func TestTrigChartDoubleAngleProducts69lb9(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"(a+b*cos(x)*sin(x))^m", "(a + sin(2*x)/2*b)^m"},
		{"(a+b*sin(c+d*x)*cos(c+d*x))^m", "(a + sin(2*(c + d*x))/2*b)^m"},
		{"sqrt(a+cos(x)*b*sin(x))", "sqrt(a + sin(2*x)/2*b)"},
		{"cbrt(1-sin(x)*cos(x))", "cbrt(1 - sin(2*x)/2)"},
		{"(a+b*cos(x)*sin(x))^(-1/2)", "(a + sin(2*x)/2*b)^((-1)/2)"},
		{"sin(x)*cos(x)*(a+b*cos(x)*sin(x))^m", "sin(2*x)/2*(a + sin(2*x)/2*b)^m"},
	} {
		got, ok := trigChartDoubleAngleProducts(mustParseExpr(t, tc.in), "x")
		if !ok {
			t.Errorf("%s: the reading declined", tc.in)
			continue
		}
		if text := strings.TrimSpace(formatExpr(got)); text != tc.want {
			t.Errorf("%s: rewritten to %q, want %q", tc.in, text, tc.want)
		}
	}
	// No reading: integer powers (a polynomial in sin, cos, or a rational function of them), no pair, a pair of
	// different arguments, a squared factor, a pair outside every non-integer power, and x-free trig calls.
	for _, in := range []string{
		"(a+b*cos(x)*sin(x))^2",
		"(a+b*cos(x)*sin(x))^(-1)",
		"1/(a+b*cos(x)*sin(x))",
		"(a+b*sin(x))^m",
		"(a+b*cos(x)*sin(2*x))^m",
		"(a+b*cos(x)^2*sin(x))^m",
		"sin(x)*cos(x)*(a+b*sin(x))^m",
		"(a+b*cos(c)*sin(c)*x)^m",
	} {
		if got, ok := trigChartDoubleAngleProducts(mustParseExpr(t, in), "x"); ok {
			t.Errorf("%s: the reading should decline, got %q", in, formatExpr(got))
		}
	}
}

func doubleAngleProductOutcome69lb9(t *testing.T, expr, params string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", &IntegrateOptions{
		Params: strings.Split(params, ","), AllowSplit: true, AllowHeuristics: true, Verify: true,
	})
	if err != nil || out == nil {
		t.Fatalf("%s: IntegrateExpr failed: %v", expr, err)
	}
	return out
}
