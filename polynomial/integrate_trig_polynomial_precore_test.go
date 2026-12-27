package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"
)

// A constant factor, written as a quotient or not, does not change the form of the antiderivative: no
// half-angle quotient, and D(answer) = integrand.
func TestTrigPolynomialConstantFactors(t *testing.T) {
	for _, expr := range []string{
		"sin(x)^2/2", "(1/2)*sin(x)^2", "3*sin(x)^2/2", "sin(x)^2*3/2", "sin(20*x)^2/2", "cos(16*x)^2/3",
		"cos(x)^4/3", "sin(x)^3/2", "sin(x)*cos(x)/2", "sin(x)^3*cos(x)^2/7", "sin(x)*cos(2*x)/3",
		"(sin(x)+cos(x))^2/3", "(1+sin(x))^2/4", "sin(x/2)^2/3", "sin(x+1)^2/3", "sin(a*x)^2/b",
		"a*sin(3*x)^2/2", "sin(pi*x)^2/2", "pi*sin(x)^2/2", "sin(x)^2/pi", "sqrt(2)*sin(x)^2", "-sin(x)^2/2",
		"sin(x)^2+cos(x)^2/3", "sin(x)^2/2+cos(x)/3", "sin(x)/3+cos(2*x)/5",
		"sin(3*x)/3-sin(5*x)/5+sin(7*x)/7", "sin(2*x)^2+cos(3*x)^2/2",
	} {
		out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if err != nil || out.Status != IntegrationStatusSuccess {
			t.Errorf("%s: %v, %+v", expr, err, out)
			continue
		}
		if strings.Contains(out.Formatted, "tan(") || strings.Contains(out.Formatted, "/(1 + cos") {
			t.Errorf("%s: half-angle form %s", expr, out.Formatted)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(expr, out.Formatted, "x"); !ver.Certifies() {
			t.Errorf("%s: %s is not its antiderivative: %s", expr, out.Formatted, ver.Details)
		}
	}
}

// Frequencies that are far apart are integrated one by one, with polynomials beside them.
func TestTrigPolynomialFrequenciesApart(t *testing.T) {
	for _, c := range []struct{ expr, want string }{
		{"sin(9*x)^2+cos(16*x)^2", "x + (-1/36)*sin(18*x) + 1/64*sin(32*x)"},
		{"sin(9*x)^2+cos(16*x)^2/3+x", "(1/2)*x^2 + (2/3)*x + (-1/36)*sin(18*x) + 1/192*sin(32*x)"},
		{"x*sin(9*x)+x^2*cos(16*x)", ""},
		{"sin(9*x)^2*cos(16*x)^2/3", ""},
		{"(sin(9*x)+cos(16*x))^2", ""},
		{"sin(100*x)^2+cos(x)^2", ""},
		{"sin(3*x/5)^2-x^3*cos(7*x)/2+4", ""},
	} {
		start := time.Now()
		out, err := IntegrateExpr(c.expr, "x", DefaultIntegrateOptions())
		if err != nil || out.Status != IntegrationStatusSuccess {
			t.Errorf("%s: %v, %+v", c.expr, err, out)
			continue
		}
		if c.want != "" && out.Formatted != c.want {
			t.Errorf("%s: %s, want %s", c.expr, out.Formatted, c.want)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, out.Formatted, "x"); !ver.Certifies() {
			t.Errorf("%s: %s is not its antiderivative: %s", c.expr, out.Formatted, ver.Details)
		}
		if d := time.Since(start); d > 20*time.Second {
			t.Errorf("%s took %v", c.expr, d)
		}
	}
}

// What other routes answer well stays with them.
func TestTrigPolynomialRouteScope(t *testing.T) {
	for _, expr := range []string{
		"sin(x)^2", "3*sin(x)^2", "sin(x)^2+x", "sin(x)^2/2+x", "cos(x)/3", "sin(x)*cos(2*x)", "x*sin(x)^2/2",
		"sin(x)+cos(2*x)+x", "sin(9*x)*cos(16*x)", "sin(x)/(3*cos(x))", "tan(x)^2/2", "sin(x)^2*exp(x)/2",
		"1/(2+sin(x))/3", "sin(x^2)/2", "sin(x)^n/2",
	} {
		if out, ok := trigPolynomialPreCoreOutcome(expr, "x", DefaultIntegrateOptions(), nil); ok {
			t.Errorf("%s was taken: %s", expr, out.Formatted)
		}
	}
}

func TestReadTrigSum(t *testing.T) {
	for _, c := range []struct {
		expr string
		ok   bool
		size int
	}{
		{"sin(x)^2+cos(x)^2-1", true, 0},
		{"2*sin(3*x)*cos(2*x)-sin(5*x)-sin(x)", true, 0},
		{"sin(-3*x)+sin(3*x)", true, 0},
		{"(x+1)^2-x^2-2*x-1", true, 0},
		{"sin(x)^64", true, 33},
		{"sin(x)^65", false, 0},
		{"sin(x+1)", false, 0},
		{"1/sin(x)", false, 0},
		{"sin(x)^(1/2)", false, 0},
		{"a*sin(x)", false, 0},
	} {
		s, ok := readTrigSum(mustParse(t, c.expr), "x")
		if ok != c.ok || ok && len(s) != c.size {
			t.Errorf("%s: %v with %d harmonics, want %v with %d", c.expr, ok, len(s), c.ok, c.size)
		}
	}
}

func TestDefiniteConstantFactorsAndSquares(t *testing.T) {
	for _, c := range []struct {
		expr, want string
		value      float64
	}{
		{"sin(x)^2", "1-(1/4)*sin(4)", 1 - math.Sin(4)/4},
		{"sin(x)^2/2", "1/2-(1/8)*sin(4)", 0.5 - math.Sin(4)/8},
		{"3*sin(x)^2", "3-(3/4)*sin(4)", 3 - 3*math.Sin(4)/4},
		{"sin(20*x)^2/2", "1/2-(1/160)*sin(80)", 0.5 - math.Sin(80)/160},
		{"cos(16*x)^2/3", "(1/192)*sin(64)+1/3", 1.0/3 + math.Sin(64)/192},
		{"sin(9*x)^2+cos(16*x)^2", "2-(1/36)*sin(36)+(1/64)*sin(64)", 2 - math.Sin(36)/36 + math.Sin(64)/64},
		{"sin(9*x)^2+cos(16*x)^2/3+x", "10/3-(1/36)*sin(36)+(1/192)*sin(64)", 10.0/3 - math.Sin(36)/36 + math.Sin(64)/192},
		// Terms that the sine sum does not cover, one by one.
		{"sin(9*x)^2+cos(16*x)^2/3+exp(x)", "", 1 - math.Sin(36)/36 + 1.0/3 + math.Sin(64)/192 + math.Exp(2) - 1},
		{"sin(2*x+1)^2+cos(3*x)^2/2", "", 1.5 - math.Sin(10)/8 + math.Sin(2)/8 + math.Sin(12)/24},
	} {
		text, value := definiteReportValue(t, c.expr, "0", "2")
		if c.want != "" && strings.ReplaceAll(text, " ", "") != c.want {
			t.Errorf("%s: %s, want %s", c.expr, text, c.want)
		}
		if math.Abs(value-c.value) > 1e-9 {
			t.Errorf("%s: %s = %v, want %v", c.expr, text, value, c.value)
		}
	}
}
