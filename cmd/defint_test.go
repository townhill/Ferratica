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

// A symbolic bound or parameter: answered only when integrand and antiderivative are entire, and
// then without a numeric value.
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
	// Not entire, or an antiderivative that divides by a parameter: declined.
	for _, tc := range [][3]string{
		{"exp(a*x)", "0", "1"},    // exp(a*x)/a is not defined at a = 0
		{"1/x", "1", "a"},         // a pole at 0, and a may be negative
		{"sqrt(1+x^2)", "0", "a"}, // branch points at +i and -i
		{"x^a", "0", "1"},         // 1/(a+1) only for a > -1
		{"x^2", "0", "oo+1"},
	} {
		requireUnsupported(t, "defint", tc[0], "x", tc[1], tc[2])
	}
}

// What must be declined, never answered with F(b) - F(a).
func TestDefintDeclines(t *testing.T) {
	for _, tc := range []struct{ f, a, b, why string }{
		// A pole inside the interval: F(1) - F(-1) = -2 for a divergent integral.
		{"1/x^2", "-1", "1", "singularity"},
		{"1/x", "-1", "1", "singularity"},
		{"1/(x-1)", "0", "2", "singularity"},
		// sec(x)^2 has a pole at pi/2: tan(pi) - tan(0) = 0 for a divergent integral.
		{"sec(x)^2", "0", "pi", "singularity"},
		{"tan(x)", "0", "2", "singularity"},
		// The value is 2*pi/sqrt(3); the antiderivative jumps at pi, which is not located.
		{"1/(2+cos(x))", "0", "2*pi", "singularity"},
		// An antiderivative with tan in it: its discontinuities are not located.
		{"sqrt(1+cos(x)^2)", "0", "pi", "discontinuous"},
		// Endpoint singularities, convergent or not.
		{"1/sqrt(x)", "0", "1", "singularity"},
		{"log(x)", "0", "1", "singularity"},
		// Infinite bounds outside the curated families.
		{"1/(1+x^2)", "-oo", "oo", "bounds"},
		{"exp(-x^2)", "0", "oo", "bounds"},
		{"1/x^2", "1", "oo", "bounds"},
		{"1/x", "1", "oo", "bounds"},
		// No antiderivative found.
		{"x^x", "1", "2", "unsupported for this integrand"},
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

// A result the evaluator cannot evaluate keeps its exact form and has no value field: arcsin at
// its branch point 1.
func TestDefintValueAbsentWhenNotEvaluable(t *testing.T) {
	out := runDefint(t, "sqrt(1-x^2)", "x", "--", "-1", "1")
	if out.Status != "ok" || out.Value != nil || !strings.Contains(out.Result, "arcsin") {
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
	stopped, err := defintWithinTimeLimit(20*time.Millisecond, func() (*polynomial.DefiniteIntegralReport, error) {
		time.Sleep(2 * time.Second)
		return &polynomial.DefiniteIntegralReport{Value: "1"}, nil
	})
	if stopped != nil || err == nil || !strings.Contains(err.Error(), "time limit of 20ms") || !strings.Contains(err.Error(), "not a verdict") {
		t.Errorf("stopped computation: %v, %v", stopped, err)
	}
	inTime, err := defintWithinTimeLimit(time.Minute, func() (*polynomial.DefiniteIntegralReport, error) {
		return &polynomial.DefiniteIntegralReport{Value: "1"}, nil
	})
	if err != nil || inTime == nil || inTime.Value != "1" {
		t.Errorf("computation in time: %v, %v", inTime, err)
	}
	if _, err := defintWithinTimeLimit(time.Minute, func() (*polynomial.DefiniteIntegralReport, error) { panic("boom") }); err == nil || !strings.Contains(err.Error(), "internal error") {
		t.Errorf("a panic in the computation: %v", err)
	}
	out := runDefint(t, "abs(x)", "x", "--", "-1", "2", "--time-limit", "0")
	if out.Status != "ok" || math.Abs(real(defintValue(t, out))-2.5) > 1e-12 {
		t.Errorf("flags after --: %+v", out)
	}
}
