package polynomial

import (
	"math"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// Tests of the definite integrals by a direct formula (definite_transform.go, definite_beta.go,
// definite_log_gamma.go, definite_bessel_mellin.go). A value is compared with a closed form written
// another way, or with a number from an independent computation (mpmath, 25 digits), both evaluated by the
// certified evaluator of evalf; values of absolutely convergent integrals also with nintegrate.

// transformNumber is the certified value of an expression at rational values of its symbols.
func transformNumber(t *testing.T, text string, at map[string]string) float64 {
	t.Helper()
	names := make([]string, 0, len(at))
	for name := range at {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		text = definiteRenameVariable(text, name, "("+at[name]+")")
	}
	ev, err := NewDigitsEvaluator(text, "")
	if err != nil {
		t.Fatalf("evalf cannot read %q: %v", text, err)
	}
	value := ev.Eval(nil, 20)
	if value.Err != "" {
		t.Fatalf("%q has no value: %s", text, value.Err)
	}
	if im, err := strconv.ParseFloat(value.Im, 64); value.Im != "" && (err != nil || math.Abs(im) > 1e-12) {
		t.Fatalf("%q is not real: %s + %s*i", text, value.Re, value.Im)
	}
	re, err := strconv.ParseFloat(value.Re, 64)
	if err != nil {
		t.Fatalf("%q: unreadable value %q", text, value.Re)
	}
	return re
}

type transformCase struct {
	assumed    []string
	expr       string
	lower      string
	upper      string
	want       string            // a closed form, or a number
	at         map[string]string // values of the symbols, which satisfy the assumptions and the conditions
	conditions string            // the conditions of the answer, joined with ", " and sorted
	quadrature bool              // compare with nintegrate as well
}

func (c transformCase) run(t *testing.T) *DefiniteIntegralReport {
	t.Helper()
	withAssumed(t, c.assumed...)
	report, err := DefiniteIntegrateReport(c.expr, "x", c.lower, c.upper)
	if err != nil {
		t.Errorf("%s on [%s, %s] under %v: %v", c.expr, c.lower, c.upper, c.assumed, err)
		return nil
	}
	if report.Convergence == DefiniteDivergent {
		t.Errorf("%s on [%s, %s]: reported divergent with the value %s", c.expr, c.lower, c.upper, report.Value)
		return nil
	}
	sorted := append([]string(nil), report.Conditions...)
	sort.Strings(sorted)
	if got := strings.Join(sorted, ", "); got != c.conditions {
		t.Errorf("%s on [%s, %s] under %v: conditions %q, want %q", c.expr, c.lower, c.upper, c.assumed, got, c.conditions)
	}
	got, want := transformNumber(t, report.Value, c.at), transformNumber(t, c.want, c.at)
	if math.Abs(got-want) > 1e-10*(1+math.Abs(want)) {
		t.Errorf("%s on [%s, %s]: %s = %.15g at %v, want %s = %.15g", c.expr, c.lower, c.upper, report.Value, got, c.at, c.want, want)
	}
	if c.quadrature {
		integrand, lower, upper := c.expr, c.lower, c.upper
		for name, value := range c.at {
			integrand = definiteRenameVariable(integrand, name, "("+value+")")
			if !isInfiniteBound(lower) {
				lower = definiteRenameVariable(lower, name, "("+value+")")
			}
			if !isInfiniteBound(upper) {
				upper = definiteRenameVariable(upper, name, "("+value+")")
			}
		}
		numeric, err := NIntegrateString(integrand, "x", lower, upper)
		if err != nil {
			t.Logf("nintegrate of %s on [%s, %s] gave no number to compare with: %v", integrand, lower, upper, err)
		} else if math.Abs(numeric.Value-got) > 1e-5*(1+math.Abs(got)) {
			t.Errorf("%s on [%s, %s]: %s = %.12g at %v, but nintegrate finds %.12g", c.expr, c.lower, c.upper, report.Value, got, c.at, numeric.Value)
		}
	}
	return report
}

// requireNoFiniteValue fails when an integral that diverges, or whose convergence the assumptions do not
// allow, is given a finite value.
func requireNoFiniteValue(t *testing.T, assumed []string, expr, lower, upper string) {
	t.Helper()
	withAssumed(t, assumed...)
	report, err := DefiniteIntegrateReport(expr, "x", lower, upper)
	if err == nil && report.Convergence != DefiniteDivergent {
		t.Errorf("%s on [%s, %s] under %v: the value %s (conditions %v) for an integral that does not converge", expr, lower, upper, assumed, report.Value, report.Conditions)
	}
}

// The rows of part 36.5.
func TestDefiniteBesselTransformRows(t *testing.T) {
	for _, c := range []transformCase{
		{expr: "besselj(0,x)", lower: "0", upper: "oo", want: "1"},
		{assumed: []string{"a > 0"}, expr: "besselj(0,x)*exp(-a*x)", lower: "0", upper: "oo", want: "1/sqrt(1+a^2)", at: map[string]string{"a": "13/10"}, quadrature: true},
		{expr: "x*besselj(0,x)*exp(-x^2)", lower: "0", upper: "oo", want: "exp(-1/4)/2", quadrature: true},
	} {
		report := c.run(t)
		if report == nil {
			continue
		}
		if report.Method != DefiniteMethodCuratedFamily || report.Convergence != DefiniteConvergent || report.Antiderivative != "" {
			t.Errorf("%s: method %q, convergence %q, antiderivative %q", c.expr, report.Method, report.Convergence, report.Antiderivative)
		}
	}
	withAssumed(t)
	if report, err := DefiniteIntegrateReport("besselj(0,x)", "x", "0", "oo"); err != nil || report.Value != "1" {
		t.Errorf("besselj(0,x) on [0, oo): %+v, %v, want 1", report, err)
	}
}

// Weber's integral without a decaying factor (NIST Handbook 10.22.43) and the Mellin transform of K
// (10.43.19). The numbers are from mpmath.
func TestDefiniteBesselMellinTransform(t *testing.T) {
	for _, c := range []transformCase{
		{expr: "besselj(1,x)", want: "1"},
		{expr: "besselj(0,2*x)", want: "1/2"},
		{expr: "besselj(2,x)", want: "1"},
		{expr: "besselj(0,x)/sqrt(x)", want: "gamma(1/4)/(sqrt(2)*gamma(3/4))"},
		{expr: "x^(-1/2)*besselj(2,x)", want: "0.69736641336873383"},
		{expr: "x^(1/4)*besselj(1/3,3*x/2)", want: "0.51272933120958563"},
		{expr: "x^(-3/2)*besselj(1,2*x)", want: "1.9724500794590925949"},
		{expr: "x^(2/5)*besselj(1/2,x)", want: "0.84214490053491620658"},
		{expr: "x^(1/4)*besselj(-3/4,x)", want: "0"},
		{expr: "besselj(-1,x)", want: "-1"},
		{expr: "besselj(1,-x)", want: "-1"},
		{expr: "3*besselj(0,x)/2", want: "3/2"},
		{assumed: []string{"b > 0"}, expr: "besselj(0,b*x)", want: "1/b", at: map[string]string{"b": "7/3"}},
		{expr: "besselj(0,b*x)", want: "1/b", at: map[string]string{"b": "7/3"}, conditions: "b > 0"},
		{assumed: []string{"nu > -1"}, expr: "besselj(nu,x)", want: "1", at: map[string]string{"nu": "3/7"}},
		{assumed: []string{"s > 0", "s < 3/2"}, expr: "x^(s-1)*besselj(0,x)", want: "2^(s-1)*gamma(s/2)/gamma(1-s/2)", at: map[string]string{"s": "4/5"}},
		{expr: "x^(s-1)*besselj(0,x)", want: "2^(s-1)*gamma(s/2)/gamma(1-s/2)", at: map[string]string{"s": "4/5"}, conditions: "s < 3/2, s > 0"},
		{expr: "besselk(0,x)", want: "pi/2", quadrature: true},
		{expr: "x*besselk(1,3*x)", want: "pi/18", quadrature: true},
		{expr: "sqrt(x)*besselk(1/3,2*x)", want: "0.40340593539601295", quadrature: true},
		{expr: "x^2*besselk(-2,x)", want: "3*pi/2", quadrature: true},
	} {
		c.lower, c.upper = "0", "oo"
		if report := c.run(t); report != nil && report.Convergence != DefiniteConvergent {
			t.Errorf("%s: convergence %q", c.expr, report.Convergence)
		}
	}
}

// The Laplace transform of x^(s-1)*J_nu(b*x) (NIST Handbook 10.22.49), with its elementary cases.
func TestDefiniteBesselLaplaceTransform(t *testing.T) {
	for _, c := range []transformCase{
		{expr: "besselj(0,x)*exp(-2*x)", want: "1/sqrt(5)"},
		{expr: "exp(-x/2)*besselj(0,3*x)", want: "1/sqrt(37/4)"},
		{expr: "besselj(1,x)*exp(-2*x)", want: "(sqrt(5)-2)/sqrt(5)"},
		{expr: "besselj(2,x)*exp(-x)", want: "(sqrt(2)-1)^2/sqrt(2)"},
		{expr: "besselj(2,3*x)*exp(-x)/x", want: "(sqrt(10)-1)^2/18"},
		{expr: "x*besselj(1,x)*exp(-x)", want: "2^(-3/2)"},
		{expr: "x*besselj(0,x)*exp(-x)", want: "2^(-3/2)"},
		{expr: "x^2*besselj(0,2*x)*exp(-x)", want: "-0.035777087639996635"},
		{expr: "sqrt(x)*besselj(1/3,5*x/2)*exp(-2*x)", want: "0.12798540309718088"},
		{expr: "besselj(0,x)*e^(-2*x)", want: "1/sqrt(5)"},
		{expr: "besselj(0,x)*exp(1-2*x)", want: "exp(1)/sqrt(5)"},
		{expr: "besselj(0,x)/exp(2*x)", want: "1/sqrt(5)"},
		{expr: "besselj(0,x)*exp(-x)*exp(-x)", want: "1/sqrt(5)"},
		{assumed: []string{"a > 0", "b > 0"}, expr: "besselj(0,b*x)*exp(-a*x)", want: "1/sqrt(a^2+b^2)", at: map[string]string{"a": "13/10", "b": "7/10"}},
		{expr: "besselj(0,x)*exp(-a*x)", want: "1/sqrt(a^2+1)", at: map[string]string{"a": "13/10"}, conditions: "a > 0"},
		{assumed: []string{"a > 0", "nu > -1"}, expr: "besselj(nu,x)*exp(-a*x)", want: "(sqrt(a^2+1)-a)^nu/sqrt(a^2+1)", at: map[string]string{"a": "13/10", "nu": "1/2"}},
		{assumed: []string{"a > 0", "nu > 0"}, expr: "besselj(nu,x)*exp(-a*x)/x", want: "(sqrt(a^2+1)-a)^nu/nu", at: map[string]string{"a": "13/10", "nu": "3/2"}},
	} {
		c.lower, c.upper, c.quadrature = "0", "oo", true
		c.run(t)
	}
}

// Weber's second integral and its generalization (NIST Handbook 10.22.51, 10.22.54), and the one for I
// (10.43.23).
func TestDefiniteBesselGaussianTransform(t *testing.T) {
	for _, c := range []transformCase{
		{expr: "x^2*besselj(1,x)*exp(-4*x^2)", want: "exp(-1/16)/64"},
		{expr: "x^(3/2)*besselj(1/2,2*x)*exp(-x^2)", want: "sqrt(2)*exp(-1)/2^(3/2)"},
		{expr: "x^3*besselj(0,x)*exp(-x^2)", want: "0.29205029365177662"},
		{expr: "x^5*besselj(0,2*x)*exp(-x^2)", want: "-0.18393972058572117"},
		{expr: "besselj(0,x)*exp(-x^2)", want: "0.78515055033388401"},
		{expr: "besselj(1,3*x)*exp(-x^2/4)", want: "0.33329219673197131"},
		{assumed: []string{"p > 0", "b > 0"}, expr: "x*besselj(0,b*x)*exp(-p*x^2)", want: "exp(-b^2/(4*p))/(2*p)", at: map[string]string{"p": "13/10", "b": "7/10"}},
		{expr: "x*besseli(0,x)*exp(-x^2)", want: "exp(1/4)/2"},
		{expr: "x^2*besseli(1,3*x)*exp(-4*x^2)", want: "3*exp(9/16)/64"},
		{expr: "x^(3/2)*besseli(1/2,2*x)*exp(-x^2)", want: "sqrt(2)*exp(1)/2^(3/2)"},
	} {
		c.lower, c.upper, c.quadrature = "0", "oo", true
		c.run(t)
	}
}

// What the family must not answer: divergent integrals, hypotheses that the assumptions exclude, and
// shapes outside its theorems.
func TestDefiniteBesselTransformDeclines(t *testing.T) {
	for _, c := range []struct {
		assumed []string
		expr    string
	}{
		{nil, "x*besselj(0,x)"},                           // oscillates with a growing amplitude
		{nil, "sqrt(x)*besselj(0,x)"},                     // m = 1/2: not convergent
		{nil, "besselj(0,x)/x"},                           // like 1/x at 0
		{nil, "besselj(1,x)/x^2"},                         // like 1/x at 0
		{nil, "besselj(-3/2,x)"},                          // like x^(-3/2) at 0
		{nil, "besseli(0,x)"},                             // grows like exp(x)
		{nil, "besseli(0,x)/x^3"},                         // grows like exp(x)
		{nil, "besselk(0,x)/x"},                           // like log(x)/x at 0
		{nil, "besselk(2,x)*x"},                           // like 1/x at 0
		{nil, "besselj(0,x)*exp(2*x)"},                    // grows
		{nil, "besselj(0,x)*exp(x^2)"},                    // grows
		{nil, "besselj(0,x)*exp(-2*x)/x"},                 // like 1/x at 0
		{nil, "x*besseli(0,x)*exp(x^2)"},                  // grows
		{[]string{"a < 0"}, "besselj(0,x)*exp(-a*x)"},     // grows under the assumption
		{[]string{"s >= 3/2"}, "x^(s-1)*besselj(0,x)"},    // not convergent under the assumption
		{[]string{"nu < -1"}, "besselj(nu,x)*exp(-x)"},    // like x^nu at 0, unless nu is an integer
		{[]string{"p < 0"}, "x*besselj(0,x)*exp(-p*x^2)"}, // grows under the assumption
	} {
		requireNoFiniteValue(t, c.assumed, c.expr, "0", "oo")
	}
	// Outside the theorems: declined, or answered by another route, but never by a formula that does not
	// apply. A value that is given must be the integral.
	withAssumed(t)
	for _, c := range []struct{ expr, lower, upper string }{
		{"besselj(0,x)", "0", "1"},
		{"besselj(0,x)", "1", "oo"},
		{"besselj(0,x)^2*exp(-x)", "0", "oo"},
		{"besselj(0,x)*besselj(1,x)*exp(-x)", "0", "oo"},
		{"besselj(0,x^2)*exp(-x)", "0", "oo"},
		{"besselj(0,x+1)*exp(-x)", "0", "oo"},
		{"besselj(0,x)*exp(-x-x^2)", "0", "oo"},
		{"besselj(0,x)*exp(-x^3)", "0", "oo"},
		{"besseli(0,x)*exp(-2*x)", "0", "oo"},
		{"besselk(0,x)*exp(-x)", "0", "oo"},
		{"besselk(0,x)*exp(-x^2)", "0", "oo"},
		{"bessely(0,x)*exp(-x)", "0", "oo"},
		{"besseli(0,x)*exp(-x^2)", "0", "oo"},
	} {
		report, err := DefiniteIntegrateReport(c.expr, "x", c.lower, c.upper)
		if err != nil || report.Convergence == DefiniteDivergent {
			continue
		}
		numeric, nerr := NIntegrateString(c.expr, "x", c.lower, c.upper)
		if nerr != nil {
			continue
		}
		if got := transformNumber(t, report.Value, nil); math.Abs(got-numeric.Value) > 1e-6*(1+math.Abs(got)) {
			t.Errorf("%s on [%s, %s]: %s = %.12g, but nintegrate finds %.12g", c.expr, c.lower, c.upper, report.Value, got, numeric.Value)
		}
	}
}

// The Beta integrals of part 36.4, with symbolic exponents under assumptions.
func TestDefiniteBetaIntegralRows(t *testing.T) {
	for _, c := range []transformCase{
		{assumed: []string{"a > 0", "a < 1"}, expr: "x^(a-1)/(1+x)", lower: "0", upper: "oo", want: "pi/sin(pi*a)", at: map[string]string{"a": "3/10"}},
		{assumed: []string{"a > -1", "b > -1"}, expr: "x^a*(1-x)^b", lower: "0", upper: "1", want: "gamma(a+1)*gamma(b+1)/gamma(a+b+2)", at: map[string]string{"a": "-3/10", "b": "6/5"}},
	} {
		c.quadrature = true
		report := c.run(t)
		if report == nil {
			continue
		}
		if report.Method != DefiniteMethodCuratedFamily || report.Antiderivative != "" || strings.Contains(report.Value, "ypergeometric") {
			t.Errorf("%s: method %q, antiderivative %q, value %s", c.expr, report.Method, report.Antiderivative, report.Value)
		}
	}
	// The value on the half-line is written without the Gamma function.
	withAssumed(t, "a > 0", "a < 1")
	if report, err := DefiniteIntegrateReport("x^(a-1)/(1+x)", "x", "0", "oo"); err != nil || strings.Contains(strings.ToLower(report.Value), "gamma") ||
		!strings.Contains(report.Value, "sin(") || report.Convergence != DefiniteConvergent {
		t.Errorf("x^(a-1)/(1+x) on [0, oo): %+v, %v, want pi/sin(pi*a)", report, err)
	}
}

// Variations: other spellings, the substitution x -> c*x^q, rational exponents, and conditions that are
// stated when no assumption settles them.
func TestDefiniteBetaIntegralFamily(t *testing.T) {
	for _, c := range []transformCase{
		// The half-line.
		{expr: "x^(a-1)/(1+x)", upper: "oo", want: "pi/sin(pi*a)", at: map[string]string{"a": "3/10"}, conditions: "a < 1, a > 0"},
		{assumed: []string{"a > 0"}, expr: "x^(a-1)/(1+x)", upper: "oo", want: "pi/sin(pi*a)", at: map[string]string{"a": "3/10"}, conditions: "a < 1"},
		{assumed: []string{"a > 0", "a < 1"}, expr: "x^(a-1)*(x+1)^(-1)", upper: "oo", want: "pi/sin(pi*a)", at: map[string]string{"a": "7/10"}},
		{assumed: []string{"a > 0", "a < 1"}, expr: "5*x^a/(x*(1+x))", upper: "oo", want: "5*pi/sin(pi*a)", at: map[string]string{"a": "7/10"}},
		{assumed: []string{"a > 0", "a < 2"}, expr: "x^(a-1)/(1+x^2)", upper: "oo", want: "pi/(2*sin(pi*a/2))", at: map[string]string{"a": "13/10"}},
		{assumed: []string{"a > 0", "a < 1"}, expr: "x^(a-1)/(3+2*x)", upper: "oo", want: "3^(a-1)*2^(-a)*pi/sin(pi*a)", at: map[string]string{"a": "3/10"}},
		{assumed: []string{"a > 0", "c > a"}, expr: "x^(a-1)/(1+x)^c", upper: "oo", want: "gamma(a)*gamma(c-a)/gamma(c)", at: map[string]string{"a": "3/10", "c": "9/5"}},
		{assumed: []string{"a > 0", "a < 2"}, expr: "x^(a-1)/(1+x)^2", upper: "oo", want: "(1-a)*pi/sin(pi*a)", at: map[string]string{"a": "3/10"}},
		{assumed: []string{"a > 0", "a < 3", "p > 0"}, expr: "x^(a-1)/(1+x^p)^(3/p)", upper: "oo", want: "gamma(a/p)*gamma((3-a)/p)/(p*gamma(3/p))", at: map[string]string{"a": "13/10", "p": "5/2"}},
		{expr: "x^(-2/3)/(1+x)", upper: "oo", want: "2*pi/sqrt(3)"},
		{expr: "x^(1/3)/(1+x)^2", upper: "oo", want: "2*pi/(3*sqrt(3))"},
		{expr: "x^(1/4)/(2+x^3)^(3/2)", upper: "oo", want: "2^(5/12-3/2)*gamma(5/12)*gamma(13/12)/(3*gamma(3/2))"},
		{expr: "sqrt(x)/(1+x^2)^(5/4)", upper: "oo", want: "gamma(3/4)*gamma(1/2)/(2*gamma(5/4))"},
		// The interval from 0 to the zero of the base.
		{expr: "x^a*(1-x)^b", upper: "1", want: "gamma(a+1)*gamma(b+1)/gamma(a+b+2)", at: map[string]string{"a": "-3/10", "b": "6/5"}, conditions: "a > -1, b > -1"},
		{assumed: []string{"a > 0", "b > 0"}, expr: "x^(a-1)*(1-x)^(b-1)", upper: "1", want: "gamma(a)*gamma(b)/gamma(a+b)", at: map[string]string{"a": "3/10", "b": "6/5"}},
		{assumed: []string{"a > 0", "b > 0"}, expr: "x^(a-1)*(1-x^2)^(b-1)", upper: "1", want: "gamma(a/2)*gamma(b)/(2*gamma(a/2+b))", at: map[string]string{"a": "3/10", "b": "6/5"}},
		{assumed: []string{"a > 0", "b > 0"}, expr: "x^(a-1)*(4-x^2)^(b-1)", upper: "2", want: "4^(b-1)*2^a*gamma(a/2)*gamma(b)/(2*gamma(a/2+b))", at: map[string]string{"a": "3/10", "b": "6/5"}},
		{assumed: []string{"a > 0", "b > 0"}, expr: "x^(a-1)*(1-8*x^3)^(b-1)", upper: "1/2", want: "2^(-a)*gamma(a/3)*gamma(b)/(3*gamma(a/3+b))", at: map[string]string{"a": "3/10", "b": "6/5"}},
		{assumed: []string{"a > 0", "b > 0", "c > 0"}, expr: "x^(a-1)*(1-x/c)^(b-1)", upper: "c", want: "c^a*gamma(a)*gamma(b)/gamma(a+b)", at: map[string]string{"a": "3/10", "b": "6/5", "c": "7/3"}},
		{assumed: []string{"a > 0"}, expr: "x^(a-1)/(1-x)^a", upper: "1", want: "pi/sin(pi*a)", at: map[string]string{"a": "3/10"}, conditions: "a < 1"},
		{expr: "x^(-1/3)*(1-x)^(-2/3)", upper: "1", want: "2*pi/sqrt(3)"},
	} {
		c.lower, c.quadrature = "0", true
		c.run(t)
	}
}

// A Beta integral that diverges, or may diverge under the assumptions, gets no value.
func TestDefiniteBetaIntegralDeclines(t *testing.T) {
	for _, c := range []struct {
		assumed            []string
		expr, lower, upper string
	}{
		{[]string{"a >= 1"}, "x^(a-1)/(1+x)", "0", "oo"},
		{[]string{"a > 1"}, "x^(a-1)/(1+x)", "0", "oo"},
		{[]string{"a <= 0"}, "x^(a-1)/(1+x)", "0", "oo"},
		{[]string{"a < 0"}, "x^(a-1)/(1+x)", "0", "oo"},
		{nil, "1/(1+x)", "0", "oo"},
		{nil, "x^(1/2)/(1+x)", "0", "oo"},
		{nil, "x^(-1)/(1+x)", "0", "oo"},
		{nil, "x^(-3/2)/(1+x)^2", "0", "oo"},
		{[]string{"a < -1"}, "x^a*(1-x)^b", "0", "1"},
		{[]string{"b <= -1"}, "x^a*(1-x)^b", "0", "1"},
		{nil, "x^(-1)*(1-x)^(1/2)", "0", "1"},
		{nil, "x^(1/2)*(1-x)^(-1)", "0", "1"},
		{nil, "x^(1/2)/(1-x^2)^(3/2)", "0", "1"},
	} {
		requireNoFiniteValue(t, c.assumed, c.expr, c.lower, c.upper)
	}
	// With a > 0 alone the condition a < 1 is stated, not dropped.
	withAssumed(t, "a > 0")
	report, err := DefiniteIntegrateReport("x^(a-1)/(1+x)", "x", "0", "oo")
	if err != nil || strings.Join(report.Conditions, ", ") != "a < 1" {
		t.Errorf("x^(a-1)/(1+x) under a > 0: %+v, %v, want the condition a < 1", report, err)
	}
	// Another upper bound is an incomplete Beta function, not this family: a value must agree with nintegrate.
	withAssumed(t)
	for _, c := range []struct{ expr, upper string }{
		{"x^(-1/3)*(1-x^2)^(-2/3)", "1/2"},
		{"x^(-1/3)*(4-x^2)^(-2/3)", "1"},
		{"x^(-1/3)*(1+x^2)^(-2/3)", "1"},
	} {
		report, err := DefiniteIntegrateReport(c.expr, "x", "0", c.upper)
		if err != nil {
			continue
		}
		numeric, nerr := NIntegrateString(c.expr, "x", "0", c.upper)
		if nerr != nil {
			continue
		}
		if got := transformNumber(t, report.Value, nil); math.Abs(got-numeric.Value) > 1e-6*(1+math.Abs(got)) {
			t.Errorf("%s on [0, %s]: %s = %.12g, but nintegrate finds %.12g", c.expr, c.upper, report.Value, got, numeric.Value)
		}
	}
}

// Raabe's formula: the row of part 36.4, other unit intervals, several of them, and a linear argument.
func TestDefiniteLogGammaIntegral(t *testing.T) {
	for _, c := range []transformCase{
		{expr: "log(gamma(x))", lower: "0", upper: "1", want: "log(2*pi)/2"},
		{expr: "loggamma(x)", lower: "0", upper: "1", want: "log(2*pi)/2"},
		{expr: "log(gamma(x))", lower: "1", upper: "2", want: "log(2*pi)/2 - 1", quadrature: true},
		{expr: "log(gamma(x))", lower: "1/2", upper: "3/2", want: "log(2*pi)/2 + log(1/2)/2 - 1/2", quadrature: true},
		{expr: "log(gamma(x))", lower: "7/3", upper: "10/3", want: "log(2*pi)/2 + 7*log(7/3)/3 - 7/3", quadrature: true},
		{expr: "log(gamma(x))", lower: "0", upper: "3", want: "3*log(2*pi)/2 - 1 + 2*log(2) - 2"},
		{expr: "log(gamma(x))", lower: "2", upper: "1", want: "1 - log(2*pi)/2", quadrature: true},
		{expr: "-3*log(gamma(x))", lower: "1", upper: "2", want: "3 - 3*log(2*pi)/2", quadrature: true},
		{expr: "log(gamma(x+1))", lower: "0", upper: "1", want: "log(2*pi)/2 - 1", quadrature: true},
		{expr: "log(gamma(2*x+1))", lower: "0", upper: "3/2", want: "0.71947341336911946", quadrature: true},
		{expr: "log(gamma(3-2*x))", lower: "0", upper: "1", want: "0.11208571376461786", quadrature: true},
		{expr: "log(gamma(x/2))", lower: "0", upper: "2", want: "log(2*pi)"},
		{assumed: []string{"c > 0"}, expr: "log(gamma(x))", lower: "c", upper: "c+1", want: "log(2*pi)/2 + c*log(c) - c", at: map[string]string{"c": "7/3"}, quadrature: true},
		{expr: "log(gamma(x))", lower: "c", upper: "c+1", want: "log(2*pi)/2 + c*log(c) - c", at: map[string]string{"c": "7/3"}, conditions: "c > 0", quadrature: true},
		{assumed: []string{"c > 0"}, expr: "log(gamma(x+c))", lower: "0", upper: "2", want: "log(2*pi) + c*log(c) - c + (c+1)*log(c+1) - c - 1", at: map[string]string{"c": "7/3"}, quadrature: true},
	} {
		report := c.run(t)
		if report == nil {
			continue
		}
		improper := c.lower == "0" && (c.expr == "log(gamma(x))" || c.expr == "loggamma(x)" || c.expr == "log(gamma(x/2))")
		if (report.Convergence == DefiniteConvergent) != improper {
			t.Errorf("%s on [%s, %s]: convergence %q", c.expr, c.lower, c.upper, report.Convergence)
		}
	}
	// log(Gamma) at 0 from the left, and an interval that is not a whole number of unit lengths: no value
	// from the formula.
	for _, c := range []struct {
		assumed            []string
		expr, lower, upper string
	}{
		{nil, "log(gamma(x))", "-1", "0"},
		{nil, "log(gamma(x))", "-1/2", "1/2"},
		{nil, "log(gamma(x-1))", "0", "1"},
		{[]string{"c < 0"}, "log(gamma(x))", "c", "c+1"},
		{nil, "log(gamma(x))", "0", "1/2"},
		{nil, "log(gamma(x))", "0", "oo"},
		{nil, "log(gamma(x))^2", "0", "1"},
		{nil, "log(gamma(x^2))", "0", "1"},
	} {
		withAssumed(t, c.assumed...)
		report, err := DefiniteIntegrateReport(c.expr, "x", c.lower, c.upper)
		if err == nil && report.Method == DefiniteMethodCuratedFamily {
			t.Errorf("%s on [%s, %s] under %v: Raabe's formula does not apply, but the value is %s", c.expr, c.lower, c.upper, c.assumed, report.Value)
		}
	}
}

// The reader of products keeps to identities of the principal values.
func TestDefiniteTransformProductReader(t *testing.T) {
	read := func(text string) (*dtReader, *dtProduct) {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatalf("%s: %v", text, err)
		}
		r := newDtReader(parsed, "x", "0", "oo", nil)
		var p *dtProduct
		if why, ok := dfTry(func() { p = r.product(parsed) }); !ok {
			t.Fatalf("%s: %s", text, why)
		}
		return r, p
	}
	for _, c := range []struct {
		text, coefficient, power string
		rest                     int
	}{
		{"x", "1", "1", 0},
		{"3*x^2/x^(1/2)", "3", "3/2", 0},
		{"-x^a*sqrt(x)", "-1", "a + 1/2", 0},
		{"(x^a)^b", "1", "a*b", 0},
		{"(2*x)^3", "8", "3", 0},
		{"1/(x*sqrt(x))", "1", "-3/2", 0},
		{"(2*x)^a", "1", "0", 1},      // (2*x)^a is not split for a symbolic exponent here
		{"x^2*sin(x)^2", "1", "2", 1}, // sin(x)^2 stays one factor
		{"x/(1+x)^2", "1", "1", 1},
		{"(x*(1+x))^(1/2)", "1", "0", 1}, // a root of a product is not split
	} {
		r, p := read(c.text)
		want, okC := r.v.readForm(c.coefficient)
		power, okP := r.v.readForm(c.power)
		if !okC || !okP || !r.same(p.coefficient, want) || !r.same(p.power, power) || len(p.rest) != c.rest {
			t.Errorf("%s: coefficient %s, power %s, %d other factors; want %s, %s, %d", c.text,
				r.v.format(p.coefficient), r.v.format(p.power), len(p.rest), c.coefficient, c.power, c.rest)
		}
	}
}

// The Gamma function at negative rationals, its reciprocal at the poles, and the Beta function in
// elementary form.
func TestDefiniteTransformGammaValues(t *testing.T) {
	r := newDtReader(nil, "x", "0", "oo", nil)
	form := func(text string) *dfForm {
		u, ok := r.v.readForm(text)
		if !ok {
			t.Fatalf("cannot read %s", text)
		}
		return u
	}
	for _, c := range []struct{ argument, want string }{
		{"-1/2", "-2*sqrt(pi)"},
		{"-3/2", "4*sqrt(pi)/3"},
		{"5/2", "3*sqrt(pi)/4"},
		{"4", "6"},
	} {
		var got *dfForm
		if why, ok := dfTry(func() { got = r.gamma(form(c.argument)) }); !ok {
			t.Errorf("Gamma(%s): %s", c.argument, why)
			continue
		}
		value, want := transformNumber(t, r.v.format(got), nil), transformNumber(t, c.want, nil)
		if math.Abs(value-want) > 1e-12 {
			t.Errorf("Gamma(%s) = %s = %.15g, want %s = %.15g", c.argument, r.v.format(got), value, c.want, want)
		}
	}
	if _, ok := dfTry(func() { r.gamma(form("-2")) }); ok {
		t.Errorf("Gamma(-2) has a value")
	}
	if got := r.reciprocalGamma(form("-2")); !got.isZero() {
		t.Errorf("1/Gamma(-2) = %s, want 0", r.v.format(got))
	}
	for _, c := range []struct{ p, q, want string }{
		{"1/3", "2/3", "2*pi/sqrt(3)"},
		{"1/2", "1/2", "pi"},
		{"2", "3", "1/12"},
		{"1/3", "5/3", "(2/3)*2*pi/sqrt(3)"},
		{"1/4", "11/4", "(7/4)*(3/4)*pi*sqrt(2)/2"},
	} {
		var got *dfForm
		if why, ok := dfTry(func() { got = r.betaValue(form(c.p), form(c.q)) }); !ok {
			t.Errorf("B(%s, %s): %s", c.p, c.q, why)
			continue
		}
		value, want := transformNumber(t, r.v.format(got), nil), transformNumber(t, c.want, nil)
		if math.Abs(value-want) > 1e-12 {
			t.Errorf("B(%s, %s) = %s = %.15g, want %s = %.15g", c.p, c.q, r.v.format(got), value, c.want, want)
		}
	}
}
