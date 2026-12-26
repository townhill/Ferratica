package cmd

import (
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

type ndsolveOutput struct {
	Command       string               `json:"command"`
	Status        string               `json:"status"`
	Result        string               `json:"result"`
	Error         string               `json:"error"`
	Variables     []string             `json:"variables"`
	Order         int                  `json:"order"`
	T             []float64            `json:"t"`
	Values        map[string][]float64 `json:"values"`
	At            []ndsolveAtOutput    `json:"at"`
	Reached       *float64             `json:"reached"`
	Stopped       string               `json:"stopped"`
	ReachedLeft   *float64             `json:"reached_left"`
	StoppedLeft   string               `json:"stopped_left"`
	Method        string               `json:"method"`
	Steps         int                  `json:"steps"`
	ErrorEstimate map[string]float64   `json:"error_estimate"`
	CertainTo     *float64             `json:"certain_to"`
	CertainFrom   *float64             `json:"certain_from"`
	Tolerance     *float64             `json:"tolerance"`
}

type ndsolveAtOutput struct {
	T      float64            `json:"t"`
	Values map[string]float64 `json:"values"`
	Errors map[string]float64 `json:"errors"`
}

func runNDSolve(t *testing.T, args ...string) (ndsolveOutput, algebraRun) {
	t.Helper()
	run := runAlgebraJSON(t, append(append([]string{"ndsolve"}, args...), "--output", "json")...)
	var out ndsolveOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	return out, run
}

func TestNDSolveCLISystem(t *testing.T) {
	out, run := runNDSolve(t, "x' = y", "y' = -x - 2/3*(x^2-1)*y", "t", "0", "30", "--vars", "x,y",
		"--ic", "x(0) = 1", "--ic", "y(0) = 0", "--at", "1,2", "--at", "pi", "--points", "401")
	if out.Status != "ok" || !slices.Equal(out.Variables, []string{"x", "y"}) || out.Order != 1 ||
		len(out.T) != 401 || math.Abs(out.T[1]-0.075) > 1e-15 || len(out.Values["x"]) != 401 || len(out.Values["y"]) != 401 {
		t.Fatalf("%s", run.raw)
	}
	if *out.Reached != 30 || out.Stopped != "" || out.ReachedLeft != nil || out.Method != "dormand-prince-5(4)" || out.Steps < 200 {
		t.Errorf("reached %v %q, left %v, %s, %d steps", *out.Reached, out.Stopped, out.ReachedLeft, out.Method, out.Steps)
	}
	if len(out.At) != 3 || out.At[2].T != math.Pi || math.Abs(out.At[0].Values["x"]-0.512848) > 5e-7 || math.Abs(out.At[0].Values["y"]+0.969204) > 5e-7 {
		t.Errorf("at %v", out.At)
	}
	if e := out.ErrorEstimate["x"]; e <= 0 || e > 1e-6 {
		t.Errorf("error_estimate %v", out.ErrorEstimate)
	}
	if !strings.Contains(run.raw, `"values":{"x":[1,`) {
		t.Errorf("the keys are not in the order of --vars")
	}
}

func TestNDSolveCLIHigherOrder(t *testing.T) {
	out, run := runNDSolve(t, "y'' + y = 0", "y", "t", "0", "5", "--ic", "y(0) = 0", "--ic", "y'(0) = 1", "--at", "1", "--points", "11", "--tolerance", "1e-10")
	if out.Order != 2 || len(out.Values["y"]) != 11 || len(out.Values["y'"]) != 11 || math.Abs(out.At[0].Values["y"]-0.8414709848) > 1e-9 {
		t.Errorf("%s", run.raw)
	}
	out, run = runNDSolve(t, "y'' + y = 0", "y", "t", "0", "pi/2", "--ic", "y(0) = 0", "--ic", "y(pi/2) = 1", "--at", "1", "--start", "y'=2")
	if math.Abs(out.At[0].Values["y"]-0.8414709848) > 1e-9 || out.Method != "shooting with dormand-prince-5(4)" {
		t.Errorf("%s", run.raw)
	}
}

func TestNDSolveCLIStops(t *testing.T) {
	out, run := runNDSolve(t, "y' = y^2", "y", "t", "0", "2", "--ic", "y(0) = 1", "--at", "1/2,3/2")
	if out.Status != "ok" || !(*out.Reached < 1 && *out.Reached > 0.99999) || out.Stopped != "the solution grows without bound: y" ||
		out.T[len(out.T)-1] != *out.Reached || out.At[1].Values != nil || !strings.Contains(run.raw, `{"t":1.5,"values":null}`) {
		t.Errorf("reached %v %q, at %v", *out.Reached, out.Stopped, out.At)
	}
	out, _ = runNDSolve(t, "--ic", "y(1/4) = -1", "--", "y' = y^2", "y", "t", "-3", "1/2")
	if out.ReachedLeft == nil || math.Abs(*out.ReachedLeft+0.75) > 1e-6 || out.StoppedLeft == "" || *out.Reached != 0.5 || out.Stopped != "" {
		t.Errorf("%+v", out)
	}
	text := runNumericText(t, "ndsolve", "y' = y^2", "y", "t", "0", "2", "--ic", "y(0) = 1", "--at", "1/2,3/2")
	lines := strings.Split(text, "\n")
	if len(lines) != 3 || !strings.HasPrefix(lines[0], "y(0.5) = 2") && !strings.HasPrefix(lines[0], "y(0.5) = 1.99999") || lines[1] != "y(1.5) = none" || !strings.HasPrefix(lines[2], "stopped at t = 0.99999") {
		t.Errorf("text:\n%s", text)
	}
}

func TestNDSolveCLIFiles(t *testing.T) {
	dir := t.TempDir()
	file := func(name, text string) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text+"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		return "@" + path
	}
	out, run := runNDSolve(t, file("f", "y' = -y"), "y", "t", "0", file("b", "log(2)"), "--ic", file("c", "y(0) = 1"))
	if out.Status != "ok" || math.Abs(out.Values["y"][400]-0.5) > 1e-9 {
		t.Errorf("%s", run.raw)
	}
}

// TestNDSolveCLIExponentNumbers: 5e-1 is a number in the equation, in a condition and in a bound.
func TestNDSolveCLIExponentNumbers(t *testing.T) {
	out, run := runNDSolve(t, "y' = 5e-1*y", "y", "t", "0", "2e0", "--ic", "y(0) = 1e-3")
	if out.Status != "ok" || math.Abs(out.Values["y"][400]-math.E/1000) > 1e-11 {
		t.Errorf("%s", run.raw)
	}
}

func TestNDSolveCLIDeclines(t *testing.T) {
	ok := []string{"y' = y", "y", "t", "0", "1", "--ic", "y(0) = 1"}
	for _, c := range []struct {
		status, reason string
		args           []string
	}{
		{"unsupported", "more than one solution", []string{"(y')^2 = y", "y", "t", "0", "1", "--ic", "y(0) = 1"}},
		{"unsupported", "there may be one, or several", []string{"y'' = -5*exp(y)", "y", "t", "0", "1", "--ic", "y(0) = 0", "--ic", "y(1) = 0"}},
		{"unsupported", "needed: 1", []string{"y' = y", "y", "t", "0", "1"}},
		{"error", "the symbol a has no value", []string{"y' = a*y", "y", "t", "0", "1", "--ic", "y(0) = 1"}},
		{"error", "give the equation, the function, the variable and the bounds", []string{"y' = y", "y", "t"}},
		{"error", "--vars names no function", []string{"y' = y", "t", "0", "1", "--vars", ","}},
		{"error", "used twice", []string{"y' = y", "t", "0", "1", "--vars", "t"}},
		{"error", "not a variable name", []string{"y' = y", "2", "t", "0", "1"}},
		{"error", "--points", append(slices.Clone(ok), "--points", "1")},
		{"error", "--tolerance", append(slices.Clone(ok), "--tolerance", "0")},
		{"error", "--tolerance", append(slices.Clone(ok), "--tolerance", "x")},
		{"error", "outside the interval", append(slices.Clone(ok), "--at", "2")},
	} {
		out, _ := runNDSolve(t, c.args...)
		if out.Status != c.status || !strings.Contains(out.Error, c.reason) || out.T != nil || out.Values != nil || out.Reached != nil {
			t.Errorf("%q: %s, %s", c.args, out.Status, out.Error)
		}
	}
}

// TestNDSolveCLIDigits: the text has the digits that the error leaves, and says so when there are none.
func TestNDSolveCLIDigits(t *testing.T) {
	lorenz := func(from, to string, more ...string) []string {
		return append([]string{"x'=-7*x+7*y", "y'=28*x-y-x*z", "z'=x*y-3*z", "t", from, to, "--vars", "x,y,z",
			"--ic", "x(0)=3", "--ic", "y(0)=4", "--ic", "z(0)=2"}, more...)
	}
	out, run := runNDSolve(t, lorenz("0", "25", "--at", "25")...)
	if out.Tolerance == nil || *out.Tolerance != 1e-12 || out.CertainTo != nil || out.Result != "[x(25) = 0.6, y(25) = -5.7, z(25) = 23]" ||
		!(out.At[0].Errors["x"] > 1e-3 && out.At[0].Errors["x"] < 0.1) {
		t.Errorf("%s", run.raw)
	}
	// With --tolerance the problem is not solved again.
	out, run = runNDSolve(t, lorenz("0", "40", "--at", "20,40", "--tolerance", "1e-9")...)
	if out.Tolerance != nil || out.CertainTo == nil || *out.CertainTo < 20 || *out.CertainTo > 26 || len(out.Values["x"]) != 401 ||
		!strings.HasSuffix(out.Result, "x(40): no digit is certain, y(40): no digit is certain, z(40): no digit is certain]") {
		t.Errorf("%s", run.raw)
	}
	text := runNumericText(t, append([]string{"ndsolve"}, lorenz("50", "60")...)...)
	if !strings.HasPrefix(text, "x(60): no digit is certain, y(60): no digit is certain, z(60): no digit is certain\nthe solution is certain up to t = ") {
		t.Errorf("text:\n%s", text)
	}
	if text = runNumericText(t, "ndsolve", "y'=-y", "y", "t", "3", "5", "--ic", "y(0)=1"); strings.TrimSpace(text) != "y(5) = 0.006737947" {
		t.Errorf("text:\n%s", text)
	}
	// A value that is 0 but for its error, where the solution is known.
	out, run = runNDSolve(t, "y''=-y", "y", "t", "0", "pi", "--ic", "y(0)=0", "--ic", "y'(0)=1")
	if out.CertainTo != nil || out.CertainFrom != nil || !strings.HasPrefix(out.Result, "[y(3.141592653589793): no digit is certain, y'(3.141592653589793) = -1") {
		t.Errorf("%s", run.raw)
	}
	text = runNumericText(t, "ndsolve", "y''=-y", "y", "t", "0", "pi", "--ic", "y(0)=0", "--ic", "y'(0)=1")
	if !strings.Contains(text, "\ny(3.141592653589793) is smaller than its error, ") {
		t.Errorf("text:\n%s", text)
	}
}
