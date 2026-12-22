package cmd

import (
	"encoding/json"
	"math"
	"math/cmplx"
	"strconv"
	"strings"
	"testing"
)

// numericOutput is the JSON object of nsolve and nintegrate as a client reads it.
type numericOutput struct {
	Command       string          `json:"command"`
	Status        string          `json:"status"`
	Result        string          `json:"result"`
	Error         string          `json:"error"`
	Solutions     []string        `json:"solutions"`
	Roots         []evalValueJSON `json:"roots"`
	Value         *float64        `json:"value"`
	Method        string          `json:"method"`
	Iterations    *int            `json:"iterations"`
	Residual      *float64        `json:"residual"`
	Converged     *bool           `json:"converged"`
	ErrorEstimate *float64        `json:"error_estimate"`
	Evaluations   *int            `json:"evaluations"`
}

func runNumericJSON(t *testing.T, args ...string) (numericOutput, algebraRun) {
	t.Helper()
	run := runAlgebraJSON(t, append(args, "--output", "json")...)
	var out numericOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	return out, run
}

func runNumericText(t *testing.T, args ...string) string {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(args)
	var err error
	text := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
	if err != nil {
		t.Fatalf("%v: %v", args, err)
	}
	return strings.TrimSpace(text)
}

func parseFloatText(t *testing.T, s string) float64 {
	t.Helper()
	v, err := strconv.ParseFloat(s, 64)
	if err != nil {
		t.Fatalf("%q is not a number: %v", s, err)
	}
	return v
}

func TestNSolveCLIOneRoot(t *testing.T) {
	cases := []struct {
		args   []string
		want   float64
		method string
	}{
		{[]string{"nsolve", "x^5-x-1", "x", "--start", "1"}, 1.1673039782614187, "newton"},
		{[]string{"nsolve", "x^5-x-1", "x", "--interval", "1,2"}, 1.1673039782614187, "bisection"},
		{[]string{"nsolve", "cos(x)=x", "x", "--start", "1"}, 0.7390851332151607, "newton"},
		{[]string{"nsolve", "cos(x)=x", "x", "--interval", "0,1"}, 0.7390851332151607, "bisection"},
		{[]string{"nsolve", "x^2-2", "x", "--start", "-1"}, -math.Sqrt2, "newton"},
		{[]string{"nsolve", "x^2-2", "x", "--interval", "-2,-1"}, -math.Sqrt2, "bisection"},
		{[]string{"nsolve", "x^2-2", "x", "--interval", "0,pi/2"}, math.Sqrt2, "bisection"},
		// A comma inside a call does not split the interval: elliptic_e(1, 1/2) is 0.927.
		{[]string{"nsolve", "x^2-2", "x", "--interval", "elliptic_e(1, 1/2),3"}, math.Sqrt2, "bisection"},
		// An equation that starts with a minus sign, flags after it.
		{[]string{"nsolve", "--", "-x^3 + 2", "x", "--start", "1"}, math.Cbrt(2), "newton"},
	}
	for _, c := range cases {
		out, run := runNumericJSON(t, c.args...)
		if run.err != nil || out.Status != "ok" || out.Command != "nsolve" {
			t.Errorf("%v: %s (%v)", c.args, run.raw, run.err)
			continue
		}
		if len(out.Solutions) != 1 || len(out.Roots) != 1 || out.Result != "["+out.Solutions[0]+"]" {
			t.Errorf("%v: %s", c.args, run.raw)
			continue
		}
		got := parseFloatText(t, out.Solutions[0])
		if math.Abs(got-c.want) > 4e-16*math.Max(1, math.Abs(c.want)) {
			t.Errorf("%v: got %v, want %v", c.args, got, c.want)
		}
		// The printed text reads back as the same float64, and "roots" holds the same number.
		if strconv.FormatFloat(got, 'g', -1, 64) != out.Solutions[0] || out.Roots[0].Re != out.Solutions[0] || out.Roots[0].Im != "0" {
			t.Errorf("%v: solutions %v, roots %+v", c.args, out.Solutions, out.Roots)
		}
		if out.Method != c.method || out.Converged == nil || !*out.Converged {
			t.Errorf("%v: method %q, converged %v", c.args, out.Method, out.Converged)
		}
		if out.Iterations == nil || *out.Iterations < 1 || out.Residual == nil || *out.Residual < 0 || *out.Residual > 1e-14 {
			t.Errorf("%v: iterations and residual: %s", c.args, run.raw)
		}
	}
	if got := runNumericText(t, "nsolve", "cos(x)=x", "x", "--interval", "0,1"); got != "[0.7390851332151607]" {
		t.Errorf("text output: %q", got)
	}
}

func TestNSolveCLIAllRoots(t *testing.T) {
	out, run := runNumericJSON(t, "nsolve", "x^5-x-1", "x")
	if run.err != nil || out.Status != "ok" || out.Method != "polynomial-roots" || len(out.Solutions) != 5 || len(out.Roots) != 5 {
		t.Fatalf("%s (%v)", run.raw, run.err)
	}
	if out.Iterations != nil || out.Converged == nil || !*out.Converged || out.Residual == nil || *out.Residual > 1e-14 {
		t.Errorf("iterations, converged, residual: %s", run.raw)
	}
	if out.Solutions[0] != "1.1673039782614187" || out.Roots[0].Im != "0" {
		t.Errorf("the real root: %q, %+v", out.Solutions[0], out.Roots[0])
	}
	if out.Result != "["+strings.Join(out.Solutions, ", ")+"]" {
		t.Errorf("result %q", out.Result)
	}
	for i, r := range out.Roots {
		z := complex(parseFloatText(t, r.Re), parseFloatText(t, r.Im))
		if p := z*z*z*z*z - z - 1; cmplx.Abs(p) > 1e-14 {
			t.Errorf("root %d: p(%v) = %v", i, z, p)
		}
		// Each solution is an expression with the same value.
		if got := algebraValue(t, out.Solutions[i], map[string]complex128{}); got != z {
			t.Errorf("solution %q reads back as %v, roots say %v", out.Solutions[i], got, z)
		}
	}

	// x^2 + 1 = 0 has no real root: declined from a real start, both roots when all are asked for.
	out, run = runNumericJSON(t, "nsolve", "x^2+1=0", "x", "--start", "1")
	if run.err != nil || out.Status != "unsupported" || out.Error == "" || out.Result != "" || len(out.Solutions) != 0 || out.Converged != nil {
		t.Errorf("x^2+1 from a real start: %s (%v)", run.raw, run.err)
	}
	out, run = runNumericJSON(t, "nsolve", "x^2+1=0", "x")
	if run.err != nil || out.Status != "ok" || out.Result != "[0 - 1*i, 0 + 1*i]" {
		t.Errorf("x^2+1, all roots: %s (%v)", run.raw, run.err)
	}
}

func TestNSolveCLIDeclinesAndErrors(t *testing.T) {
	for _, args := range [][]string{
		{"nsolve", "x^2-2", "x", "--interval", "2,3"},  // no sign change
		{"nsolve", "tan(x)", "x", "--interval", "1,2"}, // a pole
		{"nsolve", "1/x", "x", "--interval=-1,1"},      // a pole at a midpoint
		{"nsolve", "log(x)", "x", "--start=-1"},        // a start outside the domain
		{"nsolve", "exp(-x)", "x", "--start", "1"},     // not converged
		{"nsolve", "(x-1)^2", "x"},                     // a repeated root
		{"nsolve", "x^19-1", "x"},                      // beyond the root isolation
	} {
		out, run := runNumericJSON(t, args...)
		if run.err != nil || out.Status != "unsupported" || out.Error == "" || out.Result != "" || out.Solutions != nil || out.Method != "" || out.Converged != nil {
			t.Errorf("%v: want it declined without a number, got %s (%v)", args, run.raw, run.err)
		}
	}
	for _, args := range [][]string{
		{"nsolve", "x^2-2"},
		{"nsolve", "x^2-2", "2*x", "--start", "1"},
		{"nsolve", "x^2-(", "x", "--start", "1"},
		{"nsolve", "x = 1 = 2", "x", "--start", "1"},
		{"nsolve", "x^2-a", "x", "--start", "1"},
		{"nsolve", "x^2-2", "x", "--start", "a"},
		{"nsolve", "x^2-2", "x", "--start", "1+"},
		{"nsolve", "x^2-2", "x", "--interval", "1"},
		{"nsolve", "x^2-2", "x", "--interval", "1,2,3"},
		{"nsolve", "x^2-2", "x", "--interval", "1,1"},
		{"nsolve", "x^2-2", "x", "--start", "1", "--interval", "1,2"},
		{"nsolve", "sin(x)", "x"},
	} {
		out, run := runNumericJSON(t, args...)
		if run.err == nil || out.Status != "error" || out.Error == "" || strings.Contains(run.raw, "Usage:") {
			t.Errorf("%v: want status error, got %s (%v)", args, run.raw, run.err)
		}
	}
}

func TestNSolveCLIHelp(t *testing.T) {
	help := runNumericText(t, "nsolve", "--help")
	for _, want := range []string{"--start", "--interval", "bisection", "newton", "polynomial-roots", "not a\nproved enclosure", "256-bit", "float64"} {
		if !strings.Contains(help, want) {
			t.Errorf("nsolve --help does not mention %q", want)
		}
	}
}

// systemOutput is the JSON object of nsolve --vars: solutions has the shape of solve --vars.
type systemOutput struct {
	Status     string              `json:"status"`
	Result     string              `json:"result"`
	Error      string              `json:"error"`
	Solutions  []map[string]string `json:"solutions"`
	Variables  []string            `json:"variables"`
	Method     string              `json:"method"`
	Iterations *int                `json:"iterations"`
	Residual   *float64            `json:"residual"`
	Converged  *bool               `json:"converged"`
}

func runNSolveSystem(t *testing.T, args ...string) (systemOutput, linalgRun) {
	t.Helper()
	run := runLinalgJSON(t, append([]string{"nsolve"}, args...)...)
	var out systemOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	return out, run
}

// Example 2.49 from two starting points leads to two solutions.
func TestNSolveCLISystem(t *testing.T) {
	const eq1, eq2 = "x^2+4*x*y+y^2 = 4", "5*x^2-4*x*y+2*y^2 = 8"
	for _, tc := range []struct{ start, x, y string }{
		{"x=-1,y=-0.25", "-1.3926212476455828", "-0.3481553119113957"},
		{"x=0.1,y=2.5", "0", "2"},
	} {
		out, run := runNSolveSystem(t, eq1, eq2, "--vars", "x,y", "--start", tc.start)
		if run.err != nil || out.Status != "ok" || len(out.Solutions) != 1 || out.Solutions[0]["x"] != tc.x || out.Solutions[0]["y"] != tc.y ||
			strings.Join(out.Variables, ",") != "x,y" || out.Method != "newton" || out.Iterations == nil || out.Residual == nil ||
			*out.Residual > 1e-14 || out.Converged == nil || !*out.Converged || strings.Contains(run.raw, `"roots"`) {
			t.Errorf("from %s: %s (%v)", tc.start, run.raw, run.err)
		}
		if out.Result != "[["+tc.x+", "+tc.y+"]]" {
			t.Errorf("from %s: result %q", tc.start, out.Result)
		}
		if text := runNumericText(t, "nsolve", eq1, eq2, "--vars", "x,y", "--start", tc.start); text != "x = "+tc.x+", y = "+tc.y {
			t.Errorf("from %s: text %q", tc.start, text)
		}
	}
	// A starting value may be a number with an exponent, or an expression.
	out, run := runNSolveSystem(t, "x^2 = 10^-18", "y = 2*x", "--vars", "x,y", "--start", "x=2e-9,y=pi/10^9")
	if out.Status != "ok" || parseFloatText(t, out.Solutions[0]["x"]) != 1e-9 {
		t.Errorf("exponent in --start: %s", run.raw)
	}
}

// Declined with the reason and no number; mistakes in the input are errors.
func TestNSolveCLISystemDeclinedAndErrors(t *testing.T) {
	for _, tc := range []struct {
		reason string
		args   []string
	}{
		{"no real solution was established", []string{"x^2+y^2 = -1", "x = y", "--vars", "x,y", "--start", "x=1,y=2"}},
		{"singular", []string{"x^2+4*x*y+y^2 = 4", "5*x^2-4*x*y+2*y^2 = 8", "--vars", "x,y", "--start", "x=0,y=0"}},
		{"as many equations as unknowns", []string{"x + y = 1", "--vars", "x,y", "--start", "x=0,y=0"}},
	} {
		out, run := runNSolveSystem(t, tc.args...)
		if run.err != nil || out.Status != "unsupported" || !strings.Contains(out.Error, tc.reason) || out.Result != "" || out.Solutions != nil || out.Converged != nil || out.Residual != nil {
			t.Errorf("%v: want unsupported with %q, got %s (%v)", tc.args, tc.reason, run.raw, run.err)
		}
	}
	for _, args := range [][]string{
		{"x = 1", "y = 1", "--vars", "x,y"},                                            // no --start
		{"x = 1", "y = 1", "--vars", "x,y", "--start", "1,2"},                          // no names
		{"x = 1", "y = 1", "--vars", "x,y", "--start", "x=1"},                          // one missing
		{"x = 1", "y = 1", "--vars", "x,y", "--start", "x=1,x=2,y=1"},                  // one twice
		{"x = 1", "y = 1", "--vars", "x,y", "--start", "x=1,y=1", "--interval", "0,1"}, // bisection
		{"x = a", "y = 1", "--vars", "x,y", "--start", "x=1,y=1"},                      // a has no value
		{"x = 1", "y = 1"},      // y = 1 is no unknown
		{"x = 1", "y = 1", "x"}, // three arguments without --vars
	} {
		out, run := runNSolveSystem(t, args...)
		if run.err == nil || out.Status != "error" || out.Error == "" {
			t.Errorf("%v: want status error, got %s (%v)", args, run.raw, run.err)
		}
	}
	// The help says what is not known.
	c, _, err := rootCmd.Find([]string{"nsolve"})
	if err != nil || !strings.Contains(strings.Join(strings.Fields(c.Long), " "), "Other solutions may exist") {
		t.Errorf("the help of nsolve does not say that other solutions may exist (%v)", err)
	}
}
