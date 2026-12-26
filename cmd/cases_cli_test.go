package cmd

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Functions by cases and functions with a step at the command line: the JSON that a frontend reads.

const bookCasesCLI = "piecewise(x^2+x,x<0,1-x,0<x<3,2*x^2-15*x+25,3<=x<=5,15-2*x,x>5)"

func TestCasesCommands(t *testing.T) {
	registerCatalogue()
	for _, tc := range []struct {
		want string
		args []string
	}{
		{"3", []string{"simplify", "abs(-3)"}},
		{"-1", []string{"simplify", "sign(-3)"}},
		{"2", []string{"simplify", "max(1,2)"}},
		{"2", []string{"simplify", "floor(5/2)"}},
		{"1", []string{"simplify", "heaviside(2)"}},
		{"piecewise(x, x > 0, 0)", []string{"simplify", "if(x>0,x,0)"}},
		{"2", []string{"subs", "piecewise(x^2,x<0,x)", "x=2"}},
		{"piecewise((a+1)^2, a+1 < 0, a+1)", []string{"subs", "piecewise(x^2,x<0,x)", "x=a+1"}},
		{"0", []string{"subs", bookCasesCLI, "x=-1"}},
		{"-3", []string{"subs", bookCasesCLI, "x=4"}},
		{"3", []string{"subs", bookCasesCLI, "x=6"}},
		{"undefined", []string{"subs", bookCasesCLI, "x=0"}},
		{"0", []string{"limit", bookCasesCLI, "x", "0", "--direction", "left"}},
		{"1", []string{"limit", bookCasesCLI, "x", "0", "--direction", "right"}},
		{"-2", []string{"limit", bookCasesCLI, "x", "3"}},
		{"0", []string{"limit", bookCasesCLI, "x", "5", "--direction", "left"}},
		{"5", []string{"limit", bookCasesCLI, "x", "5", "--direction", "right"}},
		{"-1/6", []string{"defint", bookCasesCLI, "x", "--", "-1", "0"}},
		{"-3/2", []string{"defint", bookCasesCLI, "x", "0", "3"}},
		{"2", []string{"defint", "heaviside(x)", "x", "--", "-1", "2"}},
		{"2", []string{"defint", "max(x,0)", "x", "--", "-1", "2"}},
		{"5/2", []string{"defint", "piecewise(-x,x<0,x)", "x", "--", "-1", "2"}},
		{"2", []string{"nintegrate", "heaviside(x)", "x", "--", "-1", "2"}},
		{"2", []string{"nintegrate", "max(x,0)", "x", "--", "-1", "2"}},
		{"0.5", []string{"nintegrate", "piecewise(1, x < y, 0)", "x", "0", "1", "y", "0", "1"}},
		{"0.5", []string{"nintegrate", "heaviside(y-x)", "x", "0", "1", "y", "0", "1"}},
		{"3.14159265359", []string{"nintegrate", "piecewise(1, x^2+y^2 < 1, 0)", "x", "--", "-1", "1", "y", "-1", "1"}},
		{"dirac(x)", []string{"diff", "heaviside(x)", "x"}},
		{"2*dirac(x)", []string{"diff", "sign(x)", "x"}},
		{"0", []string{"diff", "floor(x)", "x"}},
		{"0", []string{"limit", "floor(x)", "x", "1/2"}},
		{"0", []string{"limit", "x*log(x)", "x", "0"}},
		{"0", []string{"limit", "sqrt(x)*log(x)", "x", "0"}},
		{"[-2, 2]", []string{"solve", "piecewise(-x, x < 0, x) = 2", "x"}},
		{"[-2, 2]", []string{"solve", "abs(x) = 2", "x"}},
		{"[-1, 2]", []string{"solve", "abs(x-1) + abs(x) = 3", "x"}},
		{"[1, 3]", []string{"solve", "piecewise(0, x = 1, x-3) = 0", "x"}},
		{"[-2, 2]", []string{"nsolve", "piecewise(-x, x < 0, x) - 2", "x"}},
		{"2", []string{"sum", "piecewise(1, k < 3, 0)", "k", "1", "5"}},
		{"(1/6)*pi^2 + 167/36", []string{"sum", "piecewise(k, k <= 3, 1/k^2)", "k", "1", "oo"}},
		{"9", []string{"sum", "abs(k-3)", "k", "1", "6"}},
		{"(1 - exp(-s))/s", []string{"laplace", "piecewise(1, t < 1, 0)", "t", "s"}},
		{"(1 - exp(-s))/s^2", []string{"laplace", "piecewise(t, t < 1, 1)", "t", "s"}},
		{"C1 + piecewise(t, t < 1, 1)", []string{"dsolve", "y' = piecewise(1, t < 1, 0)", "y", "t"}},
		{"C1*exp(-t) + heaviside(t - 1)*(1 - exp(1 - t))", []string{"dsolve", "y' + y = heaviside(t-1)", "y", "t"}},
		{"x^2", []string{"series", "piecewise(x^2, x < 1, 2)", "x", "0", "3"}},
		{"[piecewise(y, x < 1, 0, x > 1), piecewise(x, x < 1, 1)]", []string{"gradient", "piecewise(x*y, x < 1, y)", "--vars", "x,y"}},
		{"[[piecewise(0, x != 1), piecewise(1, x < 1, 0, x > 1)], [piecewise(1, x < 1, 0, x > 1), 0]]", []string{"hessian", "piecewise(x*y, x < 1, y)", "--vars", "x,y"}},
		{"[[piecewise(y, x < 1, 0, x > 1), piecewise(x, x < 1, 1)], [1, 0]]", []string{"jacobian", "[piecewise(x*y, x < 1, y), x]", "--vars", "x,y"}},
		{"1/2", []string{"multint", "piecewise(1, x < y, 0)", "x", "0", "1", "y", "0", "1"}},
		{"piecewise(x^2+2*x+1, x < 1, x^2+x)", []string{"expand", "piecewise((x+1)^2, x < 1, x*(x+1))"}},
		{"piecewise((x+1)*(x-1), x < 1, x*(x+1))", []string{"factor", "piecewise(x^2-1, x < 1, x^2+x)"}},
		{"piecewise(1/(2*(x-1))-1/(2*(x+1)), x < 1, x)", []string{"apart", "piecewise(1/(x^2-1), x < 1, x)", "x"}},
		{"piecewise(1, x < 1, sin(2*x))", []string{"trigsimp", "piecewise(sin(x)^2+cos(x)^2, x < 1, 2*sin(x)*cos(x))"}},
		{"\\begin{cases} x & \\text{if } x > 0 \\\\ 0 & \\text{otherwise} \\end{cases}", []string{"latex", "piecewise(x,x>0,0)"}},
	} {
		args := append([]string{tc.args[0], "--output", "json"}, tc.args[1:]...)
		if got := runAlgebraOK(t, args...).Result; got != tc.want {
			t.Errorf("%q: %s, want %s", tc.args, got, tc.want)
		}
	}
	both := runAlgebraJSON(t, "limit", "--output", "json", bookCasesCLI, "x", "0").obj
	if both.Result != "undefined" {
		t.Errorf("the two-sided limit at 0 is %q, want undefined", both.Result)
	}
}

// TestStepsJSON: the two sides of a jump, the jumps left out of a derivative, and an integral that no
// method takes.
func TestStepsJSON(t *testing.T) {
	for f, sides := range map[string][2]string{
		"floor(x)": {"1", "2"}, "ceiling(x)": {"2", "3"}, "round(x+1/2)": {"2", "3"}, "trunc(x)": {"1", "2"},
	} {
		run := runAlgebraJSON(t, "limit", "--output", "json", f, "x", "2")
		if run.obj.Status != "ok" || run.obj.Result != "undefined" || !strings.Contains(run.raw, `"left":"`+sides[0]+`","right":"`+sides[1]+`"`) {
			t.Errorf("limit of %s at 2: %s", f, run.raw)
		}
		diff := runAlgebraJSON(t, "diff", "--output", "json", f, "x")
		if diff.obj.Status != "ok" || diff.obj.Result != "0" || !strings.Contains(diff.raw, `"excluded":["`) || !strings.Contains(diff.raw, `"excluded_latex":["`) {
			t.Errorf("derivative of %s: %s", f, diff.raw)
		}
		resetCommandFlags()
		rootCmd.SetArgs([]string{"integrate", f, "x", "--output", "json"})
		raw := captureStdoutRepl(t, func() { _ = rootCmd.Execute() })
		if !strings.Contains(raw, `"status":"unsupported"`) {
			t.Errorf("integral of %s: %s", f, raw)
		}
	}
	rootCmd.SetArgs(nil)
	resetCommandFlags()
}

func TestCasesDiffJSON(t *testing.T) {
	var got struct {
		Status        string   `json:"status"`
		Result        string   `json:"result"`
		LaTeX         string   `json:"result_latex"`
		Excluded      []string `json:"excluded"`
		ExcludedLaTeX []string `json:"excluded_latex"`
	}
	read := func(args ...string) {
		t.Helper()
		got.Excluded, got.ExcludedLaTeX = nil, nil
		run := runAlgebraJSON(t, append([]string{"diff", "--output", "json"}, args...)...)
		if err := json.Unmarshal([]byte(run.raw), &got); err != nil {
			t.Fatal(err)
		}
	}
	read(bookCasesCLI, "x")
	if got.Status != "ok" || got.Result != "piecewise(2*x+1, x < 0, -1, 0 < x < 3, 4*x-15, 3 < x < 5, -2, x > 5)" ||
		strings.Join(got.Excluded, "; ") != "x = 3; x = 5" || strings.Join(got.ExcludedLaTeX, "; ") != "x = 3; x = 5" ||
		!strings.HasPrefix(got.LaTeX, `\begin{cases} `) {
		t.Errorf("the derivative of the book's function: %+v", got)
	}
	read("x^2", "x")
	if got.Excluded != nil {
		t.Errorf("excluded is present without cases: %+v", got)
	}
}

func TestCasesCompileAndEvalf(t *testing.T) {
	dir := t.TempDir()
	points, evalPoints := filepath.Join(dir, "points.json"), filepath.Join(dir, "eval.json")
	for path, text := range map[string]string{points: `[[-1],[0],[4],[6]]`, evalPoints: `[{"x":-1},{"x":0},{"x":4}]`} {
		if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for expr, want := range map[string]string{
		bookCasesCLI: "[0, null, -3, 3]", "sign(x)": "[-1, 0, 1, 1]", "heaviside(x)": "[0, null, 1, 1]",
		"floor(x/4)": "[-1, 0, 1, 1]", "max(x,0)": "[0, 0, 4, 6]", "piecewise(-x,x<0,x)": "[1, 0, 4, 6]",
	} {
		if got := runAlgebraOK(t, "compile", expr, "--vars", "x", "--points", points, "--output", "json").Result; got != want {
			t.Errorf("compile %s: %s, want %s", expr, got, want)
		}
	}
	values := evalAnswerAt(bookCasesCLI, "x", floatPoints(t, []map[string]complex128{{"x": -1}, {"x": 0}, {"x": 4}}), evalValueDigits)
	if values[0].Error != "" || values[1].Error == "" || values[1].Re != "" || !strings.HasPrefix(values[2].Re, "-3.0") {
		t.Errorf("evalf: %+v", values)
	}
}

// TestCasesDeclined: a command without support says so, and nothing else.
func TestCasesDeclined(t *testing.T) {
	registerCatalogue()
	const f = "piecewise(x,x>0,0)"
	for _, args := range [][]string{
		{"ilaplace", f, "x", "t"}, {"critical", f, "--vars", "x"}, {"det", "--matrix", "[[" + f + ",0],[0,1]]"},
		{"gradient", f, "--vars", "x", "--direction", "[1]"}, {"solve", f + "=y", "x=1", "--vars", "x,y"},
		{"dsolve", "x'=" + f, "t", "--vars", "x"}, {"call", "series(" + f + ",x,0,3)"},
	} {
		run := runAlgebraJSON(t, append([]string{args[0], "--output", "json"}, args[1:]...)...)
		if run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, "does not take functions by cases") || run.obj.Result != "" {
			t.Errorf("%q: %s", args, run.raw)
		}
	}
	// Where the cases meet there is no series.
	if run := runAlgebraJSON(t, "series", "--output", "json", "piecewise(x^2, x < 1, 2)", "x", "1", "3"); run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, "the cases change at x = 1") {
		t.Errorf("series at an edge: %s", run.raw)
	}
	// A comparison is not an expression of its own.
	if run := runAlgebraJSON(t, "simplify", "--output", "json", "x>0"); run.obj.Status != "error" || !strings.Contains(run.obj.Error, "condition of piecewise") {
		t.Errorf("simplify x>0: %s", run.raw)
	}
}

func TestCasesIntegrateJSON(t *testing.T) {
	read := func(expr string) (out struct {
		Status, Answer, Error string
		Verified              *bool
	}) {
		t.Helper()
		resetCommandFlags()
		t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
		rootCmd.SetArgs([]string{"integrate", expr, "x", "--output", "json"})
		raw := captureStdoutRepl(t, func() { _ = rootCmd.Execute() })
		if err := json.Unmarshal([]byte(raw), &out); err != nil {
			t.Fatalf("%v: %s", err, raw)
		}
		return out
	}
	if got := read("piecewise(-x,x<0,x)"); got.Status != "antiderivative" || got.Verified == nil || !*got.Verified ||
		!strings.HasPrefix(got.Answer, "piecewise(") {
		t.Errorf("integrate: %+v", got)
	}
	if got := read("piecewise(1,sin(x)>0,0)"); got.Status != "unsupported" || got.Answer != "" || got.Error == "" {
		t.Errorf("a declined integral: %+v", got)
	}
}

func TestCasesRepl(t *testing.T) {
	const f = "piecewise(x,x>0,0)"
	for input, want := range map[string]string{
		"diff(" + f + ",x)":       "piecewise(0, x < 0, 1, x > 0)",
		"limit(" + f + ",x,0)":    "= 0",
		"defint(" + f + ",x,0,2)": "= 2",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if !handled || err != nil || !strings.Contains(out, want) {
			t.Errorf("%s: %q (%v), want %s", input, out, err, want)
		}
	}
	if out, _, err := executeStandaloneCommandRepl("expand("+f+")", polynomial.OutputSyntaxText); err == nil {
		t.Errorf("expand: %s, want a refusal", out)
	}
	for expr, want := range map[string]string{"piecewise(1,2<1)": "undefined", "piecewise(1,2>1,3)": "1.00"} {
		if got, handled, err := polynomial.TryEvaluateNumericString(expr, 2); !handled || err != nil || got != want {
			t.Errorf("%s: %q (%v), want %s", expr, got, err, want)
		}
	}
	if _, handled, _ := polynomial.TryEvaluateNumericString(f, 2); handled {
		t.Error("a function by cases of x was taken for a number")
	}
}

// --assume decides the conditions on the symbols, also those written with = and <=, where the = is not
// that of an equation.
func TestCasesAssumeFlag(t *testing.T) {
	registerCatalogue()
	for _, tc := range []struct {
		args                               []string
		assume, status, result, notDefined string
	}{
		{[]string{"simplify", "piecewise(1,a<=0,2)"}, "a > 1", "ok", "2", ""},
		{[]string{"diff", "piecewise(-x,x<=a,x)", "x"}, "a = 1", "ok", "piecewise(-1, x < 1, 1, x > 1)", "x = 1"},
		{[]string{"diff", "piecewise(-x,x<0,x)", "x"}, "x > 0", "ok", "1", ""},
		{[]string{"limit", "piecewise(1,x<=a,2)", "x", "1", "--direction", "right"}, "a = 1", "ok", "2", ""},
		{[]string{"defint", "piecewise(1,x<=a,2)", "x", "0", "3"}, "a = 1", "ok", "5", ""},
		{[]string{"defint", "piecewise(1,x<a,2)", "x", "0", "3"}, "0 < a < 3", "ok", "6 - a", ""},
		{[]string{"solve", "piecewise(1,x<a,x)=2", "x"}, "a > 0", "ok", "[2 (a <= 2)]", ""},
		{[]string{"simplify", "x"}, "piecewise(1,x>0,2) > 0", "error", "", ""},
	} {
		out := runAssuming(t, append(tc.args, "--assume", tc.assume)...)
		if out["status"] != tc.status || assumingText(out["result"]) != tc.result || assumingText(out["excluded"]) != tc.notDefined {
			t.Errorf("%q under %s: %v", tc.args, tc.assume, out)
		}
	}
}

func TestCallLaplacePeriodicWithCases(t *testing.T) {
	registerCatalogue()
	run := runAlgebraJSON(t, "call", "laplace_periodic(piecewise(1, t < 1, -1), t, s, 2)", "--output", "json")
	if run.obj.Status != "ok" || run.obj.Result != "(1 - exp(-s))/(s*(1 + exp(-s)))" {
		t.Errorf("square wave: %s", run.raw)
	}
	// An integral that has no value is declined; that is not an error of the input.
	run = runAlgebraJSON(t, "call", "laplace_periodic(piecewise(1/t, t < 1, 0), t, s, 2)", "--output", "json")
	if run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, "diverges") {
		t.Errorf("1/t: %s", run.raw)
	}
}
