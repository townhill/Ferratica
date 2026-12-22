package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"reflect"
	"strings"
	"testing"
)

// Tests of the definite integrator over pieces (definite_improper.go and the files it uses): the
// zeros and limits it is built from, the values with their conditions, what must be divergent and
// what must be declined. Every value over a finite range is compared with nintegrate, which shares
// no code with it.

func dfTestForm(t *testing.T, v *dfEnv, text, variable string) *dfForm {
	t.Helper()
	u, ok := v.readForm(text)
	if !ok {
		t.Fatalf("cannot read %q", text)
	}
	if variable != "" {
		u = v.substitute(u, variable, dfSymbolForm(dfVariableName))
	}
	return u
}

func TestDefiniteZeros(t *testing.T) {
	const declined = "declined"
	for _, tc := range []struct {
		g, lo, hi string // no bounds: the whole real line
		want      string
	}{
		{"4-x^2", "0", "1", ""},
		{"4-x^2", "", "", "-2, 2"},
		{"x^4+1", "", "", ""},
		{"x^3-2", "0", "2", "2^(1/3)"},
		{"x^3+x+1", "0", "1", ""},
		{"x^3+x+1", "-1", "0", declined}, // there is one, and it has no short closed form
		{"cos(x)", "0", "2*pi", "(1/2)*pi, (3/2)*pi"},
		{"1+cos(x)", "0", "3*pi", "pi"},
		{"sin(x)-cos(x)", "0", "2*pi", "(1/4)*pi, (5/4)*pi"},
		{"2+cos(x)+sin(x)", "0", "10", ""},
		{"sin(2*x)-sin(x)", "0", "pi", "(1/3)*pi"},
		{"2*cos(x)^2-1", "0", "pi", "(1/4)*pi, (3/4)*pi"},
		{"tan(x)-1", "0", "pi", "(1/4)*pi"},
		{"sin(1/x)", "1/10", "1", "1/(3*pi), 1/(2*pi), 1/pi"},
		{"x*sin(x)", "-1", "4", "0, pi"},
		{"exp(2*x)-3*exp(x)+2", "0", "1", "log(2)"},
		{"log(x)-1", "1", "5", "e"},
		{"x-sqrt(x+2)", "0", "4", "2"},
		{"x+exp(x)", "0", "3", ""},
		{"x+exp(x)", "-1", "3", declined}, // the zero is -LambertW(1)
	} {
		v := newDfEnv()
		var got []string
		why, ok := dfTry(func() {
			var r dfRange
			if tc.lo != "" {
				r = dfRange{dfTestForm(t, v, tc.lo, ""), dfTestForm(t, v, tc.hi, "")}
			}
			for _, z := range v.zerosOn(dfTestForm(t, v, tc.g, "x"), r) {
				got = append(got, v.format(z))
			}
		})
		text := strings.Join(got, ", ")
		if !ok {
			text = declined
		}
		if text != tc.want {
			t.Errorf("zeros of %s on (%s, %s): %q, want %q (%s)", tc.g, tc.lo, tc.hi, text, tc.want, why)
		}
	}
}

func TestDefiniteOneSidedLimits(t *testing.T) {
	for _, tc := range []struct {
		u, at     string // at "": infinity
		dir       int64
		want      string
		condition string
	}{
		{"x*log(x)-x", "0", 1, "0", ""},
		{"-1/x", "0", 1, "-oo", ""},
		{"-1/x", "0", -1, "oo", ""},
		{"tan(x)", "pi/2", -1, "oo", ""},
		{"tan(x)", "pi/2", 1, "-oo", ""},
		{"sin(x)", "", 1, "none", ""},
		{"x*sin(1/x)", "", 1, "1", ""},
		{"(1-cos(x))/x^2", "0", 1, "1/2", ""},
		{"sqrt(x^2+x)-x", "", 1, "1/2", ""},
		{"sqrt(x^2+x)-x", "", -1, "oo", ""},
		{"(1/5)*log((x-2)/(x+3))", "", 1, "0", ""},
		{"(1/2)*log(x^2+1)-log(x)", "", 1, "0", ""},
		{"arctan(tan(x)/2)", "pi/2", -1, "(1/2)*pi", ""},
		{"arctan(tan(x)/2)", "pi/2", 1, "-(1/2)*pi", ""},
		{"2*arctan(exp(x))", "", -1, "0", ""},
		{"(sqrt(pi)/2)*erf(x)", "", 1, "(1/2)*sqrt(pi)", ""},
		{"Si(x)", "", 1, "(1/2)*pi", ""},
		{"FresnelS(x)", "", 1, "1/2", ""},
		{"x*Hypergeometric1F1(1/3, 4/3, -x^3)", "", 1, "(1/3)*Gamma(1/3)", ""},
		{"polylog(2,x)", "1", -1, "(1/6)*pi^2", ""},
		{"arccosh(x)-log(x)", "", 1, "log(2)", ""},
		{"log(log(x))", "", 1, "oo", ""},
		// With a parameter the limit holds under a condition.
		{"exp(-a*x)/a", "", 1, "0", "a > 0"},
		{"x*exp(-p*log(x))/(1-p)", "", 1, "0", "p > 1"},
		{"-GammaInc(a+1, x)", "0", 1, "-Gamma(a + 1)", "a > -1"},
	} {
		v := newDfEnv()
		got := "none"
		why, ok := dfTry(func() {
			u := dfTestForm(t, v, tc.u, "x")
			var s *dfForm
			if tc.at != "" {
				s = dfTestForm(t, v, tc.at, "")
			}
			out := v.limit(u, dfVariableName, s, tc.dir)
			switch {
			case out.value != nil:
				got = v.format(out.value)
			case out.sign > 0:
				got = "oo"
			case out.sign < 0:
				got = "-oo"
			}
		})
		if !ok {
			got = "aborted: " + why
		}
		_, conditions := v.conditions()
		if got != tc.want || strings.Join(conditions, ", ") != tc.condition {
			t.Errorf("limit of %s at %q, direction %d: %s %v, want %s %q", tc.u, tc.at, tc.dir, got, conditions, tc.want, tc.condition)
		}
	}
}

// definiteCase is an integral with its value, conditions and convergence as reported. at gives
// values of the symbols that satisfy the conditions, for the comparison with nintegrate.
type definiteCase struct {
	f, variable, a, b string
	want              string
	conditions        string
	convergence       string
	at                map[string]float64
}

var definiteCases = []definiteCase{
	// Infinite bounds.
	{"x*exp(-x^2)", "x", "0", "oo", "1/2", "", "convergent", nil},
	{"exp(-x^2)", "x", "0", "oo", "(1/2)*sqrt(pi)", "", "convergent", nil},
	{"exp(-x^2)", "x", "-oo", "oo", "sqrt(pi)", "", "convergent", nil},
	{"x^2*exp(-x^2)", "x", "0", "oo", "(1/4)*sqrt(pi)", "", "convergent", nil},
	{"1/(1+x^2)", "x", "0", "oo", "(1/2)*pi", "", "convergent", nil},
	{"1/x^2", "x", "1", "oo", "1", "", "convergent", nil},
	{"x*y*exp(-x^2-y^2)", "y", "0", "oo", "(1/2)*x*exp(-x^2)", "", "convergent", nil},
	{"exp(-x)", "x", "0", "oo", "1", "", "convergent", nil},
	{"sin(x)/x", "x", "0", "oo", "(1/2)*pi", "", "convergent", nil},
	{"1/(x*sqrt(x^2-1))", "x", "1", "oo", "(1/2)*pi", "", "convergent", nil},
	{"exp(-a*x)", "x", "0", "oo", "1/a", "a > 0", "convergent", nil},
	{"x^(-p)", "x", "1", "oo", "1/(p - 1)", "p > 1", "convergent", nil},
	{"1/(1+a*x^2)", "x", "0", "oo", "pi/(2*sqrt(a))", "a > 0", "convergent", nil},
	// A singularity at an end or inside, with a finite value.
	{"log(x)", "x", "0", "1", "-1", "", "convergent", nil},
	{"1/sqrt(x)", "x", "0", "1", "2", "", "convergent", nil},
	{"1/sqrt(1-x)", "x", "0", "1", "2", "", "convergent", nil},
	{"(1/(x-3)^2)^(1/3)", "x", "2", "4", "6", "", "convergent", nil},
	{"x^a", "x", "0", "1", "1/(a + 1)", "a > -1", "convergent", map[string]float64{"a": 1.5}},
	// Continuous on the closed interval, although a part of the integrand is not everywhere.
	{"2*r/sqrt(4-r^2)", "r", "0", "1", "4 - 2*sqrt(3)", "", "", map[string]float64{}},
	{"1/(1+cos(x))", "x", "0", "pi/2", "1", "", "", map[string]float64{}},
	{"1/sqrt(u)", "u", "1", "3", "2*sqrt(3) - 2", "", "", map[string]float64{}},
	{"tan(x)", "x", "0", "pi/3", "log(2)", "", "", map[string]float64{}},
	{"1/(x^2-4)", "x", "-1", "1", "-(1/2)*log(3)", "", "", map[string]float64{}},
	// The antiderivative jumps where the integrand is continuous.
	{"1/(2+cos(x))", "x", "0", "2*pi", "(2/3)*sqrt(3)*pi", "", "", map[string]float64{}},
	{"abs(sin(x)-cos(x))", "x", "0", "2*pi", "4*sqrt(2)", "", "", nil},
	// Parameters and symbolic bounds.
	{"1/(x+y)", "y", "1", "2", "log(x + 2) - log(x + 1)", "x > -1", "", map[string]float64{"x": -0.4}},
	{"exp(x/y)", "x", "0", "y", "y*(e - 1)", "y != 0", "", map[string]float64{"y": -1.7}},
	{"x^2*sqrt(y)", "y", "x^2", "x", "(2/3)*x^2*(x^(3/2) - (x^2)^(3/2))", "x >= 0", "", map[string]float64{"x": 1.6}},
	{"sin(x+y)", "x", "0", "y", "cos(y) - cos(2*y)", "", "", map[string]float64{"y": math.Pi / 2}},
	{"rho^2*sin(phi)", "rho", "0", "sin(phi)", "(1/3)*sin(phi)^4", "", "", map[string]float64{"phi": 4}},
	{"1/x", "x", "1", "a", "log(a)", "a > 0", "", map[string]float64{"a": 0.3}},
	{"exp(a*x)", "x", "0", "1", "(exp(a) - 1)/a", "a != 0", "", map[string]float64{"a": -2.5}},
	{"1/((x+a)*(x+b))", "x", "1", "2", "(log(1 + b) - log(1 + a) + log(2 + a) - log(2 + b))/(b - a)", "b != a, a > -1, b > -1", "", map[string]float64{"a": 0.5, "b": 2}},
	{"1/(x+a)^2", "x", "-1", "1", "2/((a - 1)*(1 + a))", "a > 1", "", map[string]float64{"a": 1.8}},
	{"a", "x", "0", "1", "a", "", "", map[string]float64{"a": 3}},
	// The same denominator multiplied out: slow while the sign rules combined any number of
	// conditions.
	{"1/(x^2+(a+b)*x+a*b)", "x", "1", "2", "", "", "", map[string]float64{"a": 0.5, "b": -2.6}},
	// A form with abs or a square under a root needs the sign of what is inside.
	{"abs(x-a)", "x", "0", "1", "a - 1/2", "a > 1", "", nil},
	{"abs(a*x)", "x", "-1", "1", "a", "a > 0", "", nil},
	{"exp(-a*abs(x))", "x", "-a", "a", "2*(1 - exp(-a^2))/a", "a > 0", "", nil},
	{"sign(x-a)", "x", "0", "1", "-1", "a > 1", "", nil},
	// A real answer is preferred to a complex one, and its condition is as wide as the radicand's.
	{"sqrt(x-a)", "x", "1", "2", "(2/3)*(2 - a)^(3/2) - (2/3)*(1 - a)^(3/2)", "a <= 1", "", map[string]float64{"a": 0.2}},
	{"sqrt(x-a)", "x", "a", "c", "(2/3)*(c - a)^(3/2)", "c >= a", "", map[string]float64{"a": 0.2, "c": 2}},
	{"log(x-a)", "x", "0", "1", "a*log(-a) + log(1 - a) - 1 - a*log(1 - a)", "a < 0", "", map[string]float64{"a": -0.7}},
}

func TestDefiniteImproperAndParametricValues(t *testing.T) {
	for _, tc := range definiteCases {
		name := fmt.Sprintf("%s d%s on [%s, %s]", tc.f, tc.variable, tc.a, tc.b)
		report, err := DefiniteIntegrateReport(tc.f, tc.variable, tc.a, tc.b)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if tc.want != "" && (report.Value != tc.want || strings.Join(report.Conditions, ", ") != tc.conditions) || report.Convergence != tc.convergence {
			t.Errorf("%s = %s %q %q, want %s %q %q", name, report.Value, report.Conditions, report.Convergence, tc.want, tc.conditions, tc.convergence)
		}
		if tc.at == nil {
			continue
		}
		requireConditionsHold(t, name, report.Conditions, tc.at)
		requireAgreesWithNIntegrate(t, name, report.Value, tc.f, tc.variable, tc.a, tc.b, tc.at)
	}
}

func dfTestValue(t *testing.T, text string, at map[string]float64) complex128 {
	t.Helper()
	point := map[string]complex128{}
	for name, x := range at {
		point[name] = complex(x, 0)
	}
	z, ok := dfEvaluate(text, point)
	if !ok {
		t.Fatalf("%q has no value at %v", text, at)
	}
	return z
}

func requireConditionsHold(t *testing.T, name string, conditions []string, at map[string]float64) {
	t.Helper()
	for _, c := range conditions {
		parts := strings.Fields(c)
		i := 0
		for i < len(parts) && !strings.ContainsAny(parts[i], "<>=") {
			i++
		}
		if i == len(parts) {
			t.Fatalf("%s: unreadable condition %q", name, c)
		}
		l := real(dfTestValue(t, strings.Join(parts[:i], " "), at))
		r := real(dfTestValue(t, strings.Join(parts[i+1:], " "), at))
		holds := map[string]bool{"<": l < r, "<=": l <= r, ">": l > r, ">=": l >= r, "!=": l != r}[parts[i]]
		if !holds {
			t.Errorf("%s: the condition %q does not hold at %v", name, c, at)
		}
	}
}

func requireAgreesWithNIntegrate(t *testing.T, name, value, f, variable, a, b string, at map[string]float64) {
	t.Helper()
	number := func(text string) string { return fmt.Sprintf("(%.17g)", real(dfTestValue(t, text, at))) }
	for symbol, x := range at {
		f = definiteRenameVariable(f, symbol, fmt.Sprintf("(%.17g)", x))
	}
	want, err := NIntegrateString(f, variable, number(a), number(b))
	if err != nil {
		t.Errorf("%s: nintegrate at %v: %v", name, at, err)
		return
	}
	if got := dfTestValue(t, value, at); cmplx.Abs(got-complex(want.Value, 0)) > 1e-8*(1+math.Abs(want.Value)) {
		t.Errorf("%s: %s = %v at %v, but nintegrate finds %v", name, value, got, at, want.Value)
	}
}

// Closed forms over finite ranges against nintegrate, over a family of integrands and ranges.
func TestDefiniteValuesAgainstNIntegrate(t *testing.T) {
	answered := 0
	for _, f := range []string{
		"1/(x^2+1)", "x/(x^2+1)", "1/(x+3)", "1/(x^2+x+1)", "sqrt(9-x^2)", "1/sqrt(9-x^2)", "x*sqrt(x+3)",
		"tan(x/4)", "sec(x/4)^2", "1/(2+sin(x))", "1/(5-4*cos(x))", "cos(x)^3", "x*sin(x)", "exp(-x)*sin(3*x)",
		"log(x+3)", "x*log(x+3)", "arctan(x)", "tanh(x)", "1/cosh(x)", "exp(x)/(1+exp(x))", "abs(x-1)", "sqrt((x-1)^2)",
		"exp(-x^2)", "sin(x^2)", "sin(x)^2/(x+3)", "1/(x^4+1)", "x^3/sqrt(x^2+1)", "floor(x)", "sign(x)*x",
		"cos(x+1)-cos(x)", "x*cos(x+1)-x*cos(x)", "sin(x+2)^2-sin(x)", "(1-cos(x+3))/(x+3)",
	} {
		for _, r := range [][2]string{{"0", "1"}, {"-1", "2"}, {"1/2", "pi/2"}, {"2", "-2"}} {
			report, err := DefiniteIntegrateReport(f, "x", r[0], r[1])
			if err != nil {
				continue
			}
			answered++
			if report.Convergence == DefiniteDivergent {
				t.Errorf("%s on %v is reported divergent, but it is bounded", f, r)
				continue
			}
			if _, err := NIntegrateString(f, "x", "0", "1"); err != nil {
				continue // nintegrate does not know the function
			}
			if _, ok := dfEvaluate(report.Value, nil); ok {
				requireAgreesWithNIntegrate(t, fmt.Sprint(f, " on ", r), report.Value, f, "x", r[0], r[1], nil)
			}
		}
	}
	if answered < 100 {
		t.Errorf("only %d of the integrals were answered", answered)
	}
}

// A divergent integral is reported as one, and never gets a finite value: not F(b) - F(a) across a
// singularity, and not a principal value.
func TestDefiniteDivergentIntegrals(t *testing.T) {
	for _, tc := range []struct{ f, a, b, want string }{
		{"1/x", "0", "1", "oo"},
		{"1/x", "1", "oo", "oo"},
		{"1/x", "-1", "0", "-oo"},
		{"1/x", "1", "0", "-oo"},
		{"1/x", "-1", "1", "undefined"},
		{"1/x", "-1", "2", "undefined"},
		{"1/x^2", "-1", "1", "oo"},
		{"1/x^2", "1", "-1", "-oo"},
		{"-1/x^2", "-1", "1", "-oo"},
		{"1/x^3", "-1", "1", "undefined"},
		{"1/(x-1)", "0", "2", "undefined"},
		{"sec(x)^2", "0", "pi", "oo"},
		{"sec(x)^2", "0", "2*pi", "oo"},
		{"tan(x)", "0", "pi/2", "oo"},
		{"tan(x)", "0", "pi", "undefined"},
		{"1/(1-cos(x))", "0", "1", "oo"},
		{"1/(x^2+x^4)", "0", "oo", "oo"},
		{"1/(x^2+x-6)", "-oo", "oo", "undefined"},
		{"x", "0", "oo", "oo"},
		{"x", "-oo", "oo", "undefined"},
		{"x^2", "-oo", "oo", "oo"},
		{"sin(x)", "0", "oo", "undefined"},
		{"cos(x)", "-oo", "oo", "undefined"},
		{"exp(x)", "0", "oo", "oo"},
		{"1/(x*log(x))", "2", "oo", "oo"},
		{"1/sqrt(x)", "0", "oo", "oo"},
	} {
		report, err := DefiniteIntegrateReport(tc.f, "x", tc.a, tc.b)
		if err != nil {
			t.Errorf("%s on [%s, %s]: %v", tc.f, tc.a, tc.b, err)
			continue
		}
		if report.Convergence != DefiniteDivergent || report.Value != tc.want {
			t.Errorf("%s on [%s, %s] = %s %q, want %s, divergent", tc.f, tc.a, tc.b, report.Value, report.Convergence, tc.want)
		}
	}
}

// What is not decided is declined with its reason, not answered.
func TestDefiniteDeclinedWithReason(t *testing.T) {
	for _, tc := range []struct{ f, a, b, why string }{
		{"x^x", "0", "1", "no antiderivative"},
		{"exp(-x^2)*cos(x^3)", "0", "1", "no antiderivative"},
		{"tan(x)", "0", "oo", "infinitely many zeros"},
		{"1/(a+b*cos(x))", "0", "1", ""},
		{"1/(x^3+x+1)", "-1", "0", ""},
	} {
		if report, err := DefiniteIntegrateReport(tc.f, "x", tc.a, tc.b); err == nil || !strings.Contains(err.Error(), tc.why) {
			t.Errorf("%s on [%s, %s]: want a reason with %q, got %+v, %v", tc.f, tc.a, tc.b, tc.why, report, err)
		}
	}
}

// cos(y) - cos(2*y) has a value where the half-angle form it replaces has none.
func TestDefiniteTrigResultDefinedEverywhere(t *testing.T) {
	report, err := DefiniteIntegrateReport("sin(x+y)", "x", "0", "y")
	if err != nil {
		t.Fatal(err)
	}
	for y, want := range map[float64]float64{math.Pi / 2: 1, math.Pi: -2, 0: 0, 3 * math.Pi / 2: 1} {
		if got := dfTestValue(t, report.Value, map[string]float64{"y": y}); cmplx.Abs(got-complex(want, 0)) > 1e-12 {
			t.Errorf("%s at y = %v is %v, want %v", report.Value, y, got, want)
		}
	}
}

// The signs that are remembered belong to the facts they were found under.
func TestDefiniteSignsFollowTheFacts(t *testing.T) {
	v := newDfEnv()
	u, a := dfTestForm(t, v, "a^3 + 2*a", ""), dfSymbolForm("a")
	if s := v.signSet(u); s != dfSome {
		t.Errorf("without facts the sign of a^3 + 2*a is %d, want open", s)
	}
	v.know(a, dfPos|dfNil)
	if s := v.signSet(u); s != dfPos|dfNil {
		t.Errorf("a >= 0: %d", s)
	}
	v.know(a, dfPos|dfNeg)
	if s := v.signSet(u); s != dfPos {
		t.Errorf("a >= 0 and a != 0: %d", s)
	}
	v.facts.set([]dfFact{{a, dfNeg}})
	if s := v.signSet(u); s != dfNeg {
		t.Errorf("a < 0: %d", s)
	}
}

func TestIteratedIntegrateReport(t *testing.T) {
	x := func(v, a, b string) IntegrationRange { return IntegrationRange{v, a, b} }
	for _, tc := range []struct {
		f           string
		ranges      []IntegrationRange
		want        string
		conditions  []string
		convergence string
		steps       []string
	}{
		{"3*x^2+y^3", []IntegrationRange{x("x", "y^2", "2*y"), x("y", "0", "2")}, "1664/105", nil, "", []string{"-(y^6) - y^5 + 2*y^4 + 8*y^3", "1664/105"}},
		// The torus rho = sin(phi).
		{"rho^2*sin(phi)", []IntegrationRange{x("rho", "0", "sin(phi)"), x("phi", "0", "pi"), x("theta", "0", "2*pi")}, "(1/4)*pi^2", nil, "", nil},
		{"x*y*exp(-x^2-y^2)", []IntegrationRange{x("y", "0", "oo"), x("x", "0", "oo")}, "1/4", nil, "convergent", nil},
		// The condition x > -1 of the first step holds on the range of the second.
		{"1/(x+y)", []IntegrationRange{x("y", "1", "2"), x("x", "0", "1")}, "-4*log(2) + 3*log(3)", nil, "", nil},
		// y >= 0 is known from the outer range.
		{"1/sqrt(x)", []IntegrationRange{x("x", "0", "y"), x("y", "0", "1")}, "4/3", nil, "convergent", nil},
		{"1/(x*y)", []IntegrationRange{x("x", "1", "2"), x("y", "0", "1")}, "oo", nil, "divergent", nil},
		{"exp(-a*x)*y", []IntegrationRange{x("x", "0", "oo"), x("y", "0", "1")}, "1/(2*a)", []string{"a > 0"}, "convergent", nil},
		// A step uses the conditions of the steps before it, and each is stated once.
		{"1/x", []IntegrationRange{x("x", "1", "a"), x("y", "0", "1")}, "log(a)", []string{"a > 0"}, "", nil},
		// The value of the first step has a coefficient that is a sum.
		{"y*exp(x/y)", []IntegrationRange{x("x", "0", "y"), x("y", "0", "1")}, "(1/3)*e - 1/3", nil, "", nil},
		{"sqrt(x+y)", []IntegrationRange{x("x", "0", "y"), x("y", "0", "1")}, "(8/15)*sqrt(2) - 4/15", nil, "", nil},
		// The engine writes the antiderivative of the whole second integrand in tan((y+1)/2).
		{"sin(x+y)", []IntegrationRange{x("x", "0", "1"), x("y", "0", "1")}, "2*sin(1) - sin(2)", nil, "", nil},
		{"sin(x+y)", []IntegrationRange{x("x", "1", "0"), x("y", "-1", "1")}, "sin(2) - 2*sin(1)", nil, "", nil},
		// The first step needs sin(y) > 0, sqrt(y) > y and sqrt(y) <= 1, which hold between the bounds of y.
		{"sqrt(x)*cos(y)", []IntegrationRange{x("x", "0", "sin(y)"), x("y", "0", "pi/2")}, "4/15", nil, "", nil},
		{"abs(x-y)", []IntegrationRange{x("x", "0", "sqrt(y)"), x("y", "0", "1")}, "11/60", nil, "", nil},
		{"1/sqrt(1-x^2)", []IntegrationRange{x("x", "0", "sqrt(y)"), x("y", "0", "1")}, "(1/4)*pi", nil, "", nil},
		{"abs(x-a)*abs(y-a)", []IntegrationRange{x("x", "1", "2"), x("y", "0", "1")}, "a^2 - 2*a + 3/4", []string{"a > 2"}, "", nil},
	} {
		report, err := IteratedIntegrateReport(tc.f, tc.ranges)
		if err != nil {
			t.Errorf("%s over %v: %v", tc.f, tc.ranges, err)
			continue
		}
		if report.Value != tc.want || report.Convergence != tc.convergence || strings.Join(report.Conditions, ", ") != strings.Join(tc.conditions, ", ") {
			t.Errorf("%s over %v = %s %q %q, want %s %q %q", tc.f, tc.ranges, report.Value, report.Conditions, report.Convergence, tc.want, tc.conditions, tc.convergence)
		}
		var steps []string
		for i, s := range report.Steps {
			steps = append(steps, s.Report.Value)
			if s.Variable != tc.ranges[i].Variable {
				t.Errorf("%s: step %d integrates over %s, want %s", tc.f, i, s.Variable, tc.ranges[i].Variable)
			}
		}
		if tc.steps != nil && !reflect.DeepEqual(steps, tc.steps) {
			t.Errorf("%s: steps %q, want %q", tc.f, steps, tc.steps)
		}
	}
	if _, err := IteratedIntegrateReport("x*y^y", []IntegrationRange{x("x", "0", "1"), x("y", "0", "1")}); err == nil || !strings.HasPrefix(err.Error(), "integrating over y: ") {
		t.Errorf("the failing step is not named: %v", err)
	}
	for _, bad := range [][]IntegrationRange{nil, {x("x", "0", "1"), x("x", "0", "1")}, {x("pi", "0", "1")}, {x("x", "0", "1"), x("y", "0", "x")}} {
		if report, err := IteratedIntegrateReport("x*y", bad); err == nil {
			t.Errorf("ranges %v: want an error, got %+v", bad, report)
		}
	}
}

// The sign of a form in one symbol on the range of the symbol, by its zeros there.
func TestDefiniteSignOnARange(t *testing.T) {
	for _, tc := range []struct {
		form, lo, hi string
		want         int
	}{
		{"sin(y)", "0", "pi", dfPos},
		{"sin(y)", "pi", "2*pi", dfNeg},
		{"sin(y)", "0", "2*pi", dfSome},
		{"cos(y)", "0", "pi", dfSome},
		{"1+cos(y)", "0", "pi", dfPos},
		{"1+cos(y)", "0", "2*pi", dfPos | dfNil},
		{"sqrt(y)-y", "0", "1", dfPos},
		{"sqrt(y)-y", "1", "4", dfNeg},
		{"sqrt(y)-y", "0", "4", dfSome},
		{"4-exp(y)", "0", "1", dfPos},
		{"log(y)", "0", "1", dfNeg},
		{"tan(y)", "0", "pi", dfSome},  // not continuous
		{"y-sin(y)", "0", "1", dfSome}, // positive, but the zero at the end cannot be located
	} {
		v := newDfEnv()
		read := func(s string) *dfForm {
			u, ok := v.readForm(s)
			if !ok {
				t.Fatalf("%s could not be read", s)
			}
			return u
		}
		y := read("y")
		v.know(v.sub(y, read(tc.lo)), dfPos)
		v.know(v.sub(read(tc.hi), y), dfPos)
		if got := v.signSet(read(tc.form)); got != tc.want {
			t.Errorf("%s for %s < y < %s: sign set %03b, want %03b", tc.form, tc.lo, tc.hi, got, tc.want)
		}
	}
}

// An improper integral of the exact library is marked like every other.
func TestDefiniteCuratedFamilyConvergence(t *testing.T) {
	for _, tc := range []struct{ f, a, b, want string }{
		{"exp(-x)", "0", "oo", DefiniteConvergent},
		{"x^(-1/2)", "0", "1", DefiniteConvergent},
		{"x^(-1/2)*(1-x)^(-1/2)", "0", "1", DefiniteConvergent},
		{"(1-x)^(-1/2)*x", "0", "1", DefiniteConvergent},
		{"x^2", "0", "1", ""},
		{"x^(1/2)*(1-x)^(1/2)", "0", "1", ""},
		{"sin(x)^2", "0", "pi/2", ""},
		// A symbol that is a factor.
		{"y*exp(-x)", "0", "oo", DefiniteConvergent},
		{"y*x^(-1/2)", "0", "1", DefiniteConvergent},
		{"y*sin(x)", "0", "pi/2", ""},
	} {
		report, err := DefiniteIntegrateReport(tc.f, "x", tc.a, tc.b)
		if err != nil || report.Convergence != tc.want {
			t.Errorf("%s on [%s, %s]: %+v, %v, want convergence %q", tc.f, tc.a, tc.b, report, err, tc.want)
		}
	}
}
