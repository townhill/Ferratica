package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// Rational functions times sines and cosines over the line and, when even, over half of it.
func TestDefiniteResidues(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"cos(x)/(1+x^2)", "0", "oo", "pi*exp(-1)/2"},
		{"cos(x)/(1+x^2)", "-oo", "oo", "pi*exp(-1)"},
		{"cos(x)/(1+x^2)", "-oo", "0", "pi*exp(-1)/2"},
		{"x*sin(x)/(1+x^2)", "0", "oo", "pi*exp(-1)/2"},
		{"sin(x)/(x*(1+x^2))", "0", "oo", "pi*(1-exp(-1))/2"},
		{"cos(x)/(1+x^4)", "0", "oo", "pi*sqrt(2)/4*exp(-1/sqrt(2))*(cos(1/sqrt(2))+sin(1/sqrt(2)))"},
		{"cos(x)/(1+x^2)^2", "0", "oo", "pi*exp(-1)/2"}, // a pole of order 2
		{"cos(2*x)/((x^2+1)*(x^2+4))", "0", "oo", "pi*(exp(-2)/6 - exp(-4)/12)"},
		{"cos(x)/(x^2+2*x+2)", "-oo", "oo", "pi*exp(-1)*cos(1)"}, // poles -1 +- i, not even
		{"sin(x)/(x^2+2*x+2)", "-oo", "oo", "-pi*exp(-1)*sin(1)"},
		{"cos(x)^2/(1+x^2)", "0", "oo", "pi*(1+exp(-2))/4"},       // with a rational term
		{"sin(x)^2/(x^2*(1+x^2))", "0", "oo", "pi/4*(1+exp(-2))"}, // a removable double pole
		{"cos(x)/(pi^2-4*x^2)", "-oo", "oo", "1/2"},               // removable poles only
	}, false)
}

// A parameter: under an assumption, and with the condition the value needs.
func TestDefiniteResiduesWithParameter(t *testing.T) {
	check := func(f, want string, at map[string]float64) {
		t.Helper()
		report, err := DefiniteIntegrateReport(f, "x", "0", "oo")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			return
		}
		requireConditionsHold(t, f, report.Conditions, at)
		if got, w := dfTestValue(t, report.Value, at), dfTestValue(t, want, at); cmplx.Abs(got-w) > 1e-12 {
			t.Errorf("%s = %s, want %s", f, report.Value, want)
		}
	}
	withAssumed(t, "a>0", "b>0")
	check("cos(a*x)/(1+x^2)", "pi*exp(-a)/2", map[string]float64{"a": 1.3})
	check("cos(a*x)/(b^2+x^2)", "pi*exp(-a*b)/(2*b)", map[string]float64{"a": 1.3, "b": 0.7})
}

// A pole on the line that does not cancel, a term of too high a degree and an odd integrand get no value, and
// never a principal value.
func TestDefiniteResiduesDeclined(t *testing.T) {
	requireNoValue(t, [][3]string{
		{"cos(x)/(x*(1+x^2))", "-oo", "oo"},
		{"cos(x)/(x^2-1)", "0", "oo"},
		{"sin(x)/(x^2*(1+x^2))", "-oo", "oo"},
		{"x^2*cos(x)/(1+x^2)", "0", "oo"},
		{"x^2*cos(x)^2/(1+x^2)", "0", "oo"},
	})
	for _, tc := range []struct{ f, a, b string }{
		{"sin(x)/(1+x^2)", "0", "oo"},     // not even
		{"cos(x)/(1+x^2)", "1", "oo"},     // not half of the line
		{"cos(x)/(1+x^3+x^6)", "0", "oo"}, // neither even nor with poles in closed form
		{"1/(1+x^2)", "-oo", "oo"},        // left to the antiderivative
	} {
		e, err := parseStandaloneExpr(tc.f)
		if err != nil {
			t.Fatal(err)
		}
		if report, ok := definiteByResidues(e, "x", tc.a, tc.b, nil, NoOpTracer{}); ok {
			t.Errorf("%s on [%s, %s]: the residues give %s", tc.f, tc.a, tc.b, report.Value)
		}
	}
}

// All roots of a polynomial: they multiply out to it.
func TestDefinitePolynomialRoots(t *testing.T) {
	for _, tc := range []string{"x^2+1", "2*x^2-3*x+5", "x^4+1", "3*x^4-x^2+2", "x^4-5*x^2+6", "x^4+5*x^2+6", "x^3-1", "x^5+x", "x^6-1"} {
		v := newDfEnv()
		p, ok := v.polynomialIn(dfTestForm(t, v, tc, "x"), dfVariableName)
		if !ok {
			t.Fatalf("%s is not a polynomial", tc)
		}
		var roots []dfComplex
		if why, ok := dfTry(func() { roots = v.polynomialRoots(p) }); !ok {
			t.Errorf("%s: %v", tc, why)
			continue
		}
		if len(roots) != len(p)-1 {
			t.Errorf("%s: %d roots", tc, len(roots))
		}
		for _, z := range roots {
			at := dfTestValue(t, v.format(z.re), nil) + 1i*dfTestValue(t, v.format(z.im), nil)
			sum := complex128(0)
			for i := len(p) - 1; i >= 0; i-- {
				sum = sum*at + dfTestValue(t, v.format(p[i]), nil)
			}
			if cmplx.Abs(sum) > 1e-12 {
				t.Errorf("%s at the root %v is %v", tc, at, sum)
			}
		}
	}
	v := newDfEnv()
	p, _ := v.polynomialIn(dfTestForm(t, v, "x^5-x+1", "x"), dfVariableName)
	if why, ok := dfTry(func() { v.polynomialRoots(p) }); ok || !strings.Contains(why, "closed form") {
		t.Errorf("the roots of x^5-x+1: %v %v", ok, why)
	}
}
