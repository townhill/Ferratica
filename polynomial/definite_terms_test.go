package polynomial

import (
	"math"
	"testing"
)

// The integral of a sum with functions of unrelated arguments, and that of a constant times a power of
// a sine, against a quadrature of the integrand.
func TestDefiniteByTermsAndConstantFactors(t *testing.T) {
	for _, c := range []struct {
		expr, lower, upper string
		want               float64
		method             DefiniteIntegralMethod
	}{
		{"sin(sqrt(x))-sin(x^2)-(sqrt(x)-x^2)*sin(x)", "0", "1", 0.151091399608, DefiniteMethodTerms},
		{"cos(x^2)+sin(sqrt(x))", "0", "1", 0.904524237900 + 0.602337357879, DefiniteMethodTerms},
		{"sin(69*x)^2/2", "0", "pi", math.Pi / 4, ""},
		{"sin(20*x)^2/2", "0", "pi", math.Pi / 4, ""},
		{"-3*sin(20*x)^2/7", "0", "pi", -3 * math.Pi / 14, ""},
	} {
		report, err := DefiniteIntegrateReport(c.expr, "x", c.lower, c.upper)
		if err != nil {
			t.Errorf("%s: %v", c.expr, err)
			continue
		}
		if got := realValueAt(t, report.Value, "x", 0); math.Abs(got-c.want) > 1e-10 {
			t.Errorf("%s: %s = %v, want %v", c.expr, report.Value, got, c.want)
		}
		if c.method != "" && report.Method != c.method {
			t.Errorf("%s: method %s", c.expr, report.Method)
		}
	}
}

// The terms of these have no integral of their own, so that they are not added up one by one.
func TestDefiniteByTermsNeedsConvergentTerms(t *testing.T) {
	for _, expr := range []string{"cos(sqrt(x))/x-cos(x^2)/x", "1/x-cos(x^2)/x"} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatal(err)
		}
		if report, ok := definiteByTerms(dsolveAdditiveTermsAST(parsed), "x", "0", "1", nil, NoOpTracer{}); ok {
			t.Errorf("%s: %s", expr, report.Value)
		}
	}
}

// Sums that are taken apart because of their arguments are written as a sum that is taken as a whole: the same
// value, antiderivative and method as before they were taken apart.
func TestDefiniteTermsApartKeepTheirForm(t *testing.T) {
	for _, c := range []struct{ expr, value, primitive string }{
		{"sin(x+1)+cos(x)", "cos(1) + sin(1) - cos(2)", "sin(x) - cos(x + 1)"},
		{"sin(x+1)+cos(x)+x", "cos(1) + sin(1) - cos(2) + 1/2", "sin(x) - cos(x + 1) + (1/2)*x^2"},
		{"sin(x+a)+cos(x)", "cos(a) + sin(1) - cos(1 + a)", "sin(x) - cos(x + a)"},
		{"sin(2*x+1)^2+cos(3*x)^2", "(1/8)*sin(2) + 1 - (1/24)*sin(6)", "x - (1/8)*sin(4*x + 2) + (1/12)*sin(6*x)"},
		{"sin(9*x)+cos(16*x)+exp(x)", "(1/16)*sin(16) - 8/9 - (1/9)*cos(9) + e", "(1/16)*sin(16*x) - (1/9)*cos(9*x) + exp(x)"},
	} {
		got, err := DefiniteIntegrateReport(c.expr, "x", "0", "1")
		if err != nil || got.Value != c.value || got.Antiderivative != c.primitive || got.Method != DefiniteMethodFTCLimits {
			t.Errorf("%s: %+v, %v, want %s by %s", c.expr, got, err, c.value, c.primitive)
		}
	}
}
