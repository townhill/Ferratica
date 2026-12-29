package cmd

import (
	"encoding/json"
	"math"
	"math/cmplx"
	"strconv"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Tests of the defint subcommand, in the style of algebra_cli_test.go: the program is run as a
// client runs it, and every value is checked against one computed another way (a closed form
// evaluated by the evalf evaluator, which shares no code with the definite-integral routes).

// defintOutput is the JSON object of defint as a client reads it.
type defintOutput struct {
	Input          []string       `json:"input"`
	Status         string         `json:"status"`
	Result         string         `json:"result"`
	Error          string         `json:"error"`
	Value          *evalValueJSON `json:"value"`
	Antiderivative string         `json:"antiderivative"`
	Method         string         `json:"method"`
	Conditions     []string       `json:"conditions"`
	Convergence    string         `json:"convergence"`
	ResultLaTeX    string         `json:"result_latex"`
}

func runDefint(t *testing.T, args ...string) defintOutput {
	t.Helper()
	run := runAlgebraJSON(t, append([]string{"defint", "--output", "json"}, args...)...)
	var out defintOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	if out.Status != "error" && run.err != nil {
		t.Fatalf("%v: status %q with exit error %v", args, out.Status, run.err)
	}
	return out
}

// defintValue reads the "value" field as a complex number.
func defintValue(t *testing.T, out defintOutput) complex128 {
	t.Helper()
	if out.Value == nil {
		t.Fatalf("%v: no value field (result %q)", out.Input, out.Result)
	}
	re, errRe := strconv.ParseFloat(out.Value.Re, 64)
	im, errIm := strconv.ParseFloat(out.Value.Im, 64)
	if errRe != nil || errIm != nil {
		t.Fatalf("%v: unreadable value %+v", out.Input, *out.Value)
	}
	return complex(re, im)
}

// Established values: the exact result, its numeric value, the method and the antiderivative.
func TestDefintEstablishedValues(t *testing.T) {
	for _, tc := range []struct {
		f, a, b string
		want    string // a closed form of the value, for the evalf evaluator
		methods string // the methods that may establish it
	}{
		{"x^2", "0", "1", "1/3", "curated_family ftc"},
		{"x^2", "1", "3", "26/3", "ftc"},
		{"x^2", "1", "0", "-1/3", "ftc"},
		// An arc length: y = x^2 on [0, 1].
		{"sqrt(1+4*x^2)", "0", "1", "sqrt(5)/2 + log(2+sqrt(5))/4", "ftc"},
		{"sqrt(1+9*x^2)", "0", "2", "sqrt(37) + log(6+sqrt(37))/6", "ftc"},
		{"x^2*exp(-x)*sin(x)", "0", "1", "1/2 - 2*cos(1)*exp(-1)", "ftc"},
		{"x*exp(-x)*cos(x)", "0", "2", "exp(-2)*(3*sin(2)/2 - cos(2))", "ftc"},
		// Bounds that are not rational.
		{"cos(x)^2", "0", "pi", "pi/2", "ftc"},
		{"sin(x)", "0", "pi", "2", "ftc"},
		{"x*sqrt(1+x^2)", "0", "sqrt(3)", "7/3", "ftc"},
		// A solid of revolution and a surface of revolution.
		{"pi*(x^2)^2", "0", "2", "32*pi/5", "ftc"},
		{"2*pi*x*sqrt(1+4*x^2)", "0", "1", "pi*(5*sqrt(5)-1)/6", "ftc"},
		// abs and sign: continuous antiderivatives.
		{"abs(x)", "-1", "2", "5/2", "ftc ftc_jump_corrected"},
		{"abs(x)", "-3", "-1", "4", "ftc ftc_jump_corrected"},
		// The antiderivative of sqrt((x-1)^2) jumps at 1 (Ferratica-jv44s).
		{"sqrt((x-1)^2)", "0", "2", "1", "ftc_jump_corrected"},
		{"abs(x^2-1)", "0", "2", "2", "ftc_jump_corrected"},
		// Non-elementary integrands with a special-function antiderivative.
		{"exp(-x^2)", "0", "1", "sqrt(pi)*erf(1)/2", "ftc"},
		{"sin(x)/x", "1", "2", "Si(2) - Si(1)", "ftc"},
		// Improper integrals of the curated families.
		{"exp(-x)", "0", "oo", "1", "curated_family"},
		{"x^2*exp(-x)", "0", "oo", "2", "curated_family"},
		{"exp(-2*x)", "0", "oo", "1/2", "curated_family"},
	} {
		out := runDefint(t, tc.f, "x", "--", tc.a, tc.b)
		if out.Status != "ok" || out.Result == "" || out.Error != "" {
			t.Errorf("defint %s on [%s, %s]: status %q, result %q, error %q", tc.f, tc.a, tc.b, out.Status, out.Result, out.Error)
			continue
		}
		want := algebraValue(t, tc.want, nil)
		if got := defintValue(t, out); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("defint %s on [%s, %s]: value %v, want %v", tc.f, tc.a, tc.b, got, want)
		}
		// The exact result reads back in the input syntax and has the reported value.
		if got := algebraValue(t, out.Result, nil); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("defint %s on [%s, %s]: result %q = %v, want %v", tc.f, tc.a, tc.b, out.Result, got, want)
		}
		if !strings.Contains(" "+tc.methods+" ", " "+out.Method+" ") {
			t.Errorf("defint %s on [%s, %s]: method %q, want one of %q", tc.f, tc.a, tc.b, out.Method, tc.methods)
		}
		if (out.Antiderivative == "") != (out.Method == "curated_family") {
			t.Errorf("defint %s on [%s, %s]: method %q with antiderivative %q", tc.f, tc.a, tc.b, out.Method, out.Antiderivative)
		}
	}
}

// The result is tidied: 1/3, not the 1/(3) the REPL prints.
func TestDefintResultIsTidied(t *testing.T) {
	if out := runDefint(t, "x^2", "x", "0", "1"); out.Result != "1/3" {
		t.Errorf("result %q, want 1/3", out.Result)
	}
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs([]string{"defint", "x^2", "x", "0", "1"})
	if text := captureStdoutRepl(t, func() { _ = rootCmd.Execute() }); strings.TrimSpace(text) != "1/3" {
		t.Errorf("text output %q, want 1/3", text)
	}
}

// A symbolic bound or parameter: answered without a numeric value, and with the condition under
// which the integrand is continuous between the bounds, if it needs one.
func TestDefintSymbolicParameters(t *testing.T) {
	points := []map[string]complex128{{"a": 0.7, "b": -1.3}, {"a": complex(-2.1, 0.4), "b": 0.9}}
	for _, tc := range []struct{ f, a, b, want string }{
		{"x^2", "0", "a", "a^3/3"},
		{"x^2", "a", "b", "(b^3-a^3)/3"},
		{"a*x^3 + x", "0", "2", "4*a + 2"},
		{"x*exp(x)", "0", "a", "(a-1)*exp(a) + 1"},
		{"cos(x)", "a", "b", "sin(b) - sin(a)"},
	} {
		out := runDefint(t, tc.f, "x", tc.a, tc.b)
		if out.Status != "ok" || out.Method != "ftc_entire" || out.Value != nil || out.Antiderivative == "" {
			t.Errorf("defint %s on [%s, %s]: status %q, method %q, value %v, error %q", tc.f, tc.a, tc.b, out.Status, out.Method, out.Value, out.Error)
			continue
		}
		algebraAgreesAt(t, out.Result, tc.want, points)
	}
	positive := []map[string]complex128{{"a": 0.7}, {"a": 2.3}}
	for _, tc := range []struct{ f, a, b, want, condition string }{
		{"exp(a*x)", "0", "1", "(exp(a)-1)/a", "a != 0"},                        // exp(a*x)/a is not defined at a = 0
		{"1/x", "1", "a", "log(a)", "a > 0"},                                    // a pole at 0
		{"sqrt(1+x^2)", "0", "a", "a*sqrt(1+a^2)/2 + log(a+sqrt(1+a^2))/2", ""}, // branch points at +i and -i only
		{"x^a", "0", "1", "1/(a+1)", "a > -1"},
	} {
		out := runDefint(t, tc.f, "x", tc.a, tc.b)
		if out.Status != "ok" || out.Method != "ftc_limits" || out.Value != nil || strings.Join(out.Conditions, ", ") != tc.condition {
			t.Errorf("defint %s on [%s, %s]: %+v, want condition %q", tc.f, tc.a, tc.b, out, tc.condition)
			continue
		}
		algebraAgreesAt(t, out.Result, tc.want, positive)
	}
	requireUnsupported(t, "defint", "x^2", "x", "0", "oo+1")
}

// The calls of the multiple-integral cell of Ferratica Studio and of the book it follows: improper
// and parametric integrals. value "" stands for a result without a numeric value.
func TestDefintImproperAndParametric(t *testing.T) {
	for _, tc := range []struct {
		args        []string
		result      string
		latex       string
		conditions  string
		convergence string
		value       string
	}{
		{[]string{"x*exp(-x^2)", "x", "0", "oo"}, "1/2", `\frac{1}{2}`, "", "convergent", "1/2"},
		{[]string{"exp(-x^2)", "x", "0", "oo"}, "(1/2)*sqrt(pi)", `\frac{1}{2} \cdot \sqrt{\pi}`, "", "convergent", "sqrt(pi)/2"},
		{[]string{"1/(1+x^2)", "x", "0", "oo"}, "(1/2)*pi", `\frac{1}{2} \cdot \pi`, "", "convergent", "pi/2"},
		{[]string{"1/x^2", "x", "1", "oo"}, "1", "1", "", "convergent", "1"},
		{[]string{"x*y*exp(-x^2-y^2)", "y", "0", "oo"}, "(1/2)*x*exp(-x^2)", `\frac{1}{2} \cdot x \cdot e^{-(x^{2})}`, "", "convergent", ""},
		{[]string{"exp(-x)", "x", "0", "oo"}, "1", "1", "", "convergent", "1"},
		{[]string{"y*exp(-x)", "x", "0", "oo"}, "y", "y", "", "convergent", ""},
		{[]string{"a*sin(x)", "x", "0", "pi/2"}, "a", "a", "", "", ""},
		{[]string{"sin(x)^(3/2)*cos(x)", "x", "0", "pi/2"}, "2/5", `\frac{2}{5}`, "", "", "2/5"},
		{[]string{"x^(1/3)*exp(-x)", "x", "0", "oo"}, "Gamma(4/3)", "", "", "convergent", "Gamma(4/3)"},
		{[]string{"2*r/sqrt(4-r^2)", "r", "0", "1"}, "4 - 2*sqrt(3)", `4 - 2 \cdot \sqrt{3}`, "", "", "4 - 2*sqrt(3)"},
		{[]string{"1/(1+cos(x))", "x", "0", "pi/2"}, "1", "1", "", "", "1"},
		{[]string{"log(x)", "x", "0", "1"}, "-1", "-1", "", "convergent", "-1"},
		{[]string{"1/x", "x", "0", "1"}, "oo", `\infty`, "", "divergent", ""},
		{[]string{"1/(x+y)", "y", "1", "2"}, "log(x + 2) - log(x + 1)", `\log\left(x + 2\right) - \log\left(x + 1\right)`, "x > -1", "", ""},
		{[]string{"exp(x/y)", "x", "0", "y"}, "y*(e - 1)", `y \cdot (e - 1)`, "y != 0", "", ""},
		{[]string{"x^2*sqrt(y)", "y", "x^2", "x"}, "(2/3)*x^2*(x^(3/2) - (x^2)^(3/2))", "", "x >= 0", "", ""},
		{[]string{"sin(x+y)", "x", "0", "y"}, "cos(y) - cos(2*y)", `\cos\left(y\right) - \cos\left(2 \cdot y\right)`, "", "", ""},
		{[]string{"rho^2*sin(phi)", "rho", "0", "sin(phi)"}, "(1/3)*sin(phi)^4", "", "", "", ""},
		// Term by term: the engine writes the antiderivative of the sum in tan((y+1)/2), and finds none
		// with the factor abs(a).
		{[]string{"cos(y+1)-cos(y)", "y", "0", "pi"}, "-2*sin(1)", "", "", "", "-2*sin(1)"},
		{[]string{"cos(y+a)-cos(y)", "y", "0", "pi"}, "-2*sin(a)", "", "", "", ""},
		// Euler's constant is -Digamma(1), which has LaTeX and a value.
		{[]string{"(1-cos(x))/x", "x", "0", "1"}, "-Digamma(1) - Ci(1)", `-\psi\left(1\right) - \operatorname{Ci}\left(1\right)`, "", "", "-Digamma(1) - Ci(1)"},
		{[]string{"1/(x-1)-1/log(x)", "x", "1", "2"}, "-Digamma(1) - li(2)", "", "", "", "-Digamma(1) - li(2)"},
		{[]string{"abs(a)*x^2", "x", "0", "3"}, "9*abs(a)", "", "", "", ""},
		{[]string{"abs(a)*x", "x", "0", "oo"}, "oo", "\\infty", "a != 0", "divergent", ""},
		// Never a finite value, and never a principal value.
		{[]string{"1/x^2", "x", "--", "-1", "1"}, "oo", `\infty`, "", "divergent", ""},
		{[]string{"sec(x)^2", "x", "0", "pi"}, "oo", `\infty`, "", "divergent", ""},
		{[]string{"1/x", "x", "--", "-1", "1"}, "undefined", "", "", "divergent", ""},
		{[]string{"1/(x-1)", "x", "0", "2"}, "undefined", "", "", "divergent", ""},
		{[]string{"tan(x)", "x", "0", "2"}, "undefined", "", "", "divergent", ""},
		{[]string{"1/x", "x", "1", "oo"}, "oo", `\infty`, "", "divergent", ""},
		{[]string{"1/x^2", "x", "--", "1", "-1"}, "-oo", `-\infty`, "", "divergent", ""},
		// Convergent at a singular end, and across a jump of the antiderivative.
		{[]string{"1/sqrt(x)", "x", "0", "1"}, "2", "2", "", "convergent", "2"},
		{[]string{"1/(1+x^2)", "x", "--", "-oo", "oo"}, "pi", `\pi`, "", "convergent", "pi"},
		{[]string{"1/(2+cos(x))", "x", "0", "2*pi"}, "(2/3)*sqrt(3)*pi", "", "", "", "2*pi/sqrt(3)"},
		{[]string{"x^(-p)", "x", "1", "oo"}, "1/(p - 1)", "", "p > 1", "convergent", ""},
	} {
		out := runDefint(t, tc.args...)
		if out.Status != "ok" || out.Result != tc.result || strings.Join(out.Conditions, ", ") != tc.conditions || out.Convergence != tc.convergence || out.Method == "" {
			t.Errorf("defint %q: %+v, want %+v", tc.args, out, tc)
			continue
		}
		if tc.latex != "" && out.ResultLaTeX != tc.latex {
			t.Errorf("defint %q: result_latex %q, want %q", tc.args, out.ResultLaTeX, tc.latex)
		}
		switch {
		case tc.value == "" && out.Value != nil:
			t.Errorf("defint %q: unexpected value %+v", tc.args, *out.Value)
		case tc.value != "":
			if got, want := defintValue(t, out), algebraValue(t, tc.value, nil); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
				t.Errorf("defint %q: value %v, want %v", tc.args, got, want)
			}
		}
	}
}

// Text output says what JSON says in conditions and convergence.
func TestDefintNotes(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"1/(x+y)", "y", "1", "2"}, "log(x + 2) - log(x + 1)\nNote: this holds for x > -1."},
		{[]string{"1/x", "x", "0", "1"}, "oo\nNote: the integral diverges."},
		{[]string{"1/x", "x", "--", "-1", "1"}, "undefined\nNote: the integral diverges, and not to oo or -oo."},
		{[]string{"exp(-x)", "x", "0", "oo"}, "1"},
	} {
		resetCommandFlags()
		t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
		rootCmd.SetArgs(append([]string{"defint"}, tc.args...))
		if got := strings.TrimSpace(captureStdoutRepl(t, func() { _ = rootCmd.Execute() })); got != tc.want {
			t.Errorf("defint %q prints %q, want %q", tc.args, got, tc.want)
		}
	}
}

// What must be declined, never answered with F(b) - F(a).
func TestDefintDeclines(t *testing.T) {
	for _, tc := range []struct{ f, a, b, why string }{
		// No antiderivative found.
		{"x^x", "1", "2", "unsupported for this integrand"},
		{"exp(-x^2)*cos(x^3)", "0", "1", "unsupported for this integrand"},
		// The continuity of the integrand is not decided.
		{"tan(x)", "0", "oo", "infinitely many zeros"},
		{"(1+exp(x))/(x+exp(x))", "-1", "3", "the zeros of x + exp(x) on the interval could not be located"},
		{"tan(a*x)", "0", "1", "the zeros of cos(a*x) on the interval could not be located"},
	} {
		out := requireUnsupported(t, "defint", tc.f, "x", "--", tc.a, tc.b)
		if !strings.Contains(out.Error, tc.why) {
			t.Errorf("defint %s on [%s, %s]: reason %q does not mention %q", tc.f, tc.a, tc.b, out.Error, tc.why)
		}
	}
}

// An odd root over a negative range is integrated on the principal branch, like the integrand
// and the evaluator: the endpoints are evaluated branch-safely (Ferratica-2je1n), so
// (-1)^(4/3) is no longer folded to the real cube root. Before that fix these rows were declined,
// because the real-root value F(b) - F(a) disagreed with the principal one.
// With w = exp(i*pi/3): int_{-1}^{0} x^(1/3) dx = (3/4)*w and int_{-1}^{0} x^(2/3) dx = (3/5)*w^2.
func TestDefintOddRootOverNegativeRangeIsPrincipal(t *testing.T) {
	w := cmplx.Exp(complex(0, math.Pi/3))
	for _, tc := range []struct {
		f, a, b string
		want    complex128
	}{
		{"x^(1/3)", "-1", "1", 0.75 + 0.75*w},
		{"cbrt(x)", "-1", "8", 12 + 0.75*w},
		{"x^(2/3)", "-1", "1", 0.6 + 0.6*w*w},
		{"x^(1/3)", "-8", "8", 12 + 12*w},
	} {
		out := runDefint(t, tc.f, "x", "--", tc.a, tc.b)
		if out.Status != "ok" || cmplx.Abs(defintValue(t, out)-tc.want) > 1e-12 {
			t.Errorf("%s on [%s, %s]: want %v, got %+v", tc.f, tc.a, tc.b, tc.want, out)
		}
	}
	// On the positive axis there is nothing to disagree about.
	out := runDefint(t, "cbrt(x)", "x", "1", "8")
	if out.Status != "ok" || cmplx.Abs(defintValue(t, out)-45.0/4) > 1e-12 {
		t.Errorf("cbrt(x) on [1, 8]: %+v", out)
	}
	// A complex value on principal branches is reported as one: sqrt(x) = i*sqrt(-x) for x < 0.
	out = runDefint(t, "sqrt(x)", "x", "--", "-1", "1")
	if out.Status != "ok" || cmplx.Abs(defintValue(t, out)-complex(2.0/3, 2.0/3)) > 1e-12 {
		t.Errorf("sqrt(x) on [-1, 1]: %+v", out)
	}
}

// Ti_2(1) is Catalan's constant, and is printed as one.
func TestDefintCatalan(t *testing.T) {
	const catalan = 0.915965594177219015
	for _, tc := range []struct {
		f, a, b, want string
		value         float64
	}{
		{"x*Ti_2(1)", "0", "2", "2*Catalan", 2 * catalan},
		{"x*Ti_2(1)", "0", "1", "(1/2)*Catalan", catalan / 2},
		{"x^2+Ti_2(1)", "0", "1", "Catalan + 1/3", catalan + 1.0/3},
		{"arctan(x)/x", "0", "1", "Catalan", catalan},
		{"x*Ti_2(1)*cos(x)", "0", "2", "(-2*tan(1)^2 + 4*tan(1))*Catalan/(tan(1)^2 + 1)", (2*math.Sin(2) + math.Cos(2) - 1) * catalan},
	} {
		out := runDefint(t, tc.f, "x", tc.a, tc.b)
		if out.Status != "ok" || cmplx.Abs(defintValue(t, out)-complex(tc.value, 0)) > 1e-14 || out.Result != tc.want {
			t.Errorf("%s on [%s, %s]: %+v, want %s", tc.f, tc.a, tc.b, out, tc.want)
		}
	}
}

// Improper and special values: polylogarithms at infinity, residues, logarithms of sines, elliptic integrals
// and Catalan's constant. The result must read back in evalf with the value of the closed form.
func TestDefintSpecialValues(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string // a closed form
	}{
		{[]string{"x/(exp(x)-1)", "x", "0", "oo"}, "pi^2/6"},
		{[]string{"x^2/(exp(x)-1)", "x", "0", "oo"}, "2*zeta(3)"},
		{[]string{"x^3/(exp(x)-1)", "x", "0", "oo"}, "pi^4/15"},
		{[]string{"log(x)^2/(1+x^2)", "x", "0", "oo"}, "pi^3/8"},
		{[]string{"cos(x)/(1+x^2)", "x", "--", "-oo", "oo"}, "pi*exp(-1)"},
		{[]string{"cos(x)/(1+x^4)", "x", "0", "oo"}, "pi*sqrt(2)/4*exp(-1/sqrt(2))*(cos(1/sqrt(2))+sin(1/sqrt(2)))"},
		{[]string{"exp(-x)*sin(x)/x", "x", "0", "oo"}, "pi/4"},
		{[]string{"log(sin(x))", "x", "0", "pi"}, "-pi*log(2)"},
		{[]string{"x*sin(x)/(1+cos(x)^2)", "x", "0", "pi"}, "pi^2/4"},
		{[]string{"exp(-x^2)*cos(x)", "x", "0", "oo"}, "sqrt(pi)*exp(-1/4)/2"},
		{[]string{"1/sqrt(1-x^4)", "x", "0", "1"}, "gamma(1/4)^2/(4*sqrt(2*pi))"},
		{[]string{"1/sqrt((1-x^2)*(1-x^2/4))", "x", "0", "1"}, "EllipticF(pi/2,1/4)"},
	} {
		out := runDefint(t, tc.args...)
		if out.Status != "ok" || out.Value == nil {
			t.Errorf("defint %q: %+v", tc.args, out)
			continue
		}
		want := algebraValue(t, tc.want, nil)
		for _, got := range []complex128{defintValue(t, out), algebraValue(t, out.Result, nil)} {
			if cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
				t.Errorf("defint %q: %s = %v, want %v", tc.args, out.Result, got, want)
			}
		}
	}
	for _, tc := range []struct{ f, a, b, want string }{
		{"log(x)/(1+x^2)", "0", "1", "-Catalan"},
		{"arctan(x)/x", "0", "1", "Catalan"},
		{"sqrt(1-sin(x)^2/4)", "0", "pi/2", "EllipticE(pi/2, 1/4)"},
		{"1/sqrt(1-sin(x)^2/4)", "0", "pi/2", "EllipticF(pi/2, 1/4)"},
	} {
		out := runDefint(t, tc.f, "x", tc.a, tc.b)
		spelled := strings.NewReplacer(" ", "", "(1/2)*pi", "pi/2", "elliptic_e", "EllipticE", "elliptic_f", "EllipticF")
		if out.Status != "ok" || spelled.Replace(out.Result) != spelled.Replace(tc.want) {
			t.Errorf("defint %s on [%s, %s]: %+v, want %s", tc.f, tc.a, tc.b, out, tc.want)
		}
	}
	out := runDefint(t, "cos(a*x)/(1+x^2)", "x", "0", "oo", "--assume", "a>0")
	if out.Status != "ok" || out.Method != "residues" || len(out.Conditions) != 0 {
		t.Fatalf("cos(a*x)/(1+x^2): %+v", out)
	}
	at := map[string]complex128{"a": 1.3}
	if got, want := algebraValue(t, out.Result, at), algebraValue(t, "pi*exp(-a)/2", at); cmplx.Abs(got-want) > 1e-12 {
		t.Errorf("cos(a*x)/(1+x^2) = %s", out.Result)
	}
}

// The area under a semicircle ends at the branch points of arcsin: the value is exact and numeric.
func TestDefintValueAtArcsinEndpoints(t *testing.T) {
	out := runDefint(t, "sqrt(1-x^2)", "x", "--", "-1", "1")
	if out.Status != "ok" || out.Result != "(1/2)*pi" || cmplx.Abs(defintValue(t, out)-math.Pi/2) > 1e-15 {
		t.Errorf("sqrt(1-x^2) on [-1, 1]: %+v", out)
	}
}

func TestDefintInputErrors(t *testing.T) {
	requireInputError(t, "defint", "x^2", "x", "0")           // a bound is missing
	requireInputError(t, "defint", "x^2", "x", "0", "1", "2") // one argument too many
	requireInputError(t, "defint", "x^2+", "x", "0", "1")     // unreadable integrand
	requireInputError(t, "defint", "x^2", "2", "0", "1")      // not a variable
	requireInputError(t, "defint", "x^2", "x", "0", "1+")     // unreadable bound
	requireInputError(t, "defint", "x^2", "pi", "0", "1")     // a constant is not a variable
}

// --time-limit declines, with a reason that is not a verdict, and flags may follow "--".
func TestDefintTimeLimit(t *testing.T) {
	stopped, err := withinTimeLimit(20*time.Millisecond, func() (*polynomial.DefiniteIntegralReport, error) {
		time.Sleep(2 * time.Second)
		return &polynomial.DefiniteIntegralReport{Value: "1"}, nil
	})
	if stopped != nil || err == nil || !strings.Contains(err.Error(), "time limit of 20ms") || !strings.Contains(err.Error(), "not a verdict") {
		t.Errorf("stopped computation: %v, %v", stopped, err)
	}
	inTime, err := withinTimeLimit(time.Minute, func() (*polynomial.DefiniteIntegralReport, error) {
		return &polynomial.DefiniteIntegralReport{Value: "1"}, nil
	})
	if err != nil || inTime == nil || inTime.Value != "1" {
		t.Errorf("computation in time: %v, %v", inTime, err)
	}
	if _, err := withinTimeLimit(time.Minute, func() (*polynomial.DefiniteIntegralReport, error) { panic("boom") }); err == nil || !strings.Contains(err.Error(), "internal error") {
		t.Errorf("a panic in the computation: %v", err)
	}
	out := runDefint(t, "abs(x)", "x", "--", "-1", "2", "--time-limit", "0")
	if out.Status != "ok" || math.Abs(real(defintValue(t, out))-2.5) > 1e-12 {
		t.Errorf("flags after --: %+v", out)
	}
}
