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
