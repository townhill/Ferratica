package cmd

import (
	"encoding/json"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests of the multint subcommand and of the catalogue entries and REPL calls that answer through
// the same functions.

type multintOutput struct {
	defintOutput
	Steps []multintStepJSON `json:"steps"`
}

func runMultint(t *testing.T, args ...string) multintOutput {
	t.Helper()
	run := runAlgebraJSON(t, append([]string{"multint", "--output", "json"}, args...)...)
	var out multintOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("%v: %v\n%s", args, err, run.raw)
	}
	return out
}

func TestMultint(t *testing.T) {
	for _, tc := range []struct {
		args       []string
		result     string
		steps      string // variable=result, ...
		conditions string
		value      string
	}{
		{[]string{"3*x^2+y^3", "x", "y^2", "2*y", "y", "0", "2"}, "1664/105", "x=-y^6 - y^5 + 2*y^4 + 8*y^3, y=1664/105", "", "1664/105"},
		{[]string{"rho^2*sin(phi)", "rho", "0", "sin(phi)", "phi", "0", "pi", "theta", "0", "2*pi"}, "(1/4)*pi^2", "rho=(1/3)*sin(phi)^4, phi=(1/8)*pi, theta=(1/4)*pi^2", "", "pi^2/4"},
		{[]string{"x*y*exp(-x^2-y^2)", "y", "0", "oo", "x", "0", "oo"}, "1/4", "y=(1/2)*x*exp(-x^2), x=1/4", "", "1/4"},
		{[]string{"x*y", "x", "0", "y", "y", "0", "a"}, "(1/8)*a^4", "x=(1/2)*y^3, y=(1/8)*a^4", "", ""},
		{[]string{"1/x", "x", "1", "a", "y", "0", "1"}, "log(a)", "x=log(a), y=log(a)", "a > 0", ""},
		// One variable is the same as defint.
		{[]string{"x^2", "x", "0", "1"}, "1/3", "x=1/3", "", "1/3"},
	} {
		out := runMultint(t, tc.args...)
		var steps []string
		for _, s := range out.Steps {
			steps = append(steps, s.Variable+"="+s.Result)
			if s.ResultLaTeX == "" {
				t.Errorf("multint %q: step %s has no result_latex", tc.args, s.Variable)
			}
		}
		if out.Status != "ok" || out.Result != tc.result || out.ResultLaTeX == "" || strings.Join(steps, ", ") != tc.steps || strings.Join(out.Conditions, ", ") != tc.conditions {
			t.Errorf("multint %q: %+v, want %+v", tc.args, out, tc)
			continue
		}
		if tc.value == "" {
			if out.Value != nil {
				t.Errorf("multint %q: unexpected value %+v", tc.args, *out.Value)
			}
		} else if got, want := defintValue(t, out.defintOutput), algebraValue(t, tc.value, nil); cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("multint %q: value %v, want %v", tc.args, got, want)
		}
	}
	// A divergent integral ends the list of steps.
	out := runMultint(t, "1/x*y", "x", "0", "1", "y", "0", "1")
	if out.Status != "ok" || out.Result != "oo" || out.Convergence != "divergent" || len(out.Steps) != 1 || out.Value != nil {
		t.Errorf("a divergent inner integral: %+v", out)
	}
}

// A decline names the variable of the integral that failed.
func TestMultintDeclineNamesTheVariable(t *testing.T) {
	for _, tc := range []struct {
		args     []string
		variable string
	}{
		{[]string{"x^x", "x", "0", "1", "y", "0", "2"}, "x"},
		{[]string{"x*y^y", "x", "0", "1", "y", "0", "1"}, "y"},
		// The inner value log(2)/y... holds for y > 0 or y < 0, and y takes both signs.
		{[]string{"sqrt(x)", "x", "0", "y", "y", "-oo", "oo+1"}, ""},
	} {
		run := runAlgebraJSON(t, append([]string{"multint", "--output", "json", "--"}, tc.args...)...)
		if tc.variable == "" {
			if run.obj.Status == "ok" {
				t.Errorf("multint %q: %s", tc.args, run.raw)
			}
			continue
		}
		if run.err != nil || run.obj.Status != "unsupported" || run.obj.Result != "" || !strings.HasPrefix(run.obj.Error, "integrating over "+tc.variable+": ") {
			t.Errorf("multint %q: want a decline that names %s, got %s", tc.args, tc.variable, run.raw)
		}
	}
}

func TestMultintInputErrors(t *testing.T) {
	registerCatalogue()
	requireInputError(t, "multint", "x*y", "x", "0", "1", "y", "0")          // a bound is missing
	requireInputError(t, "multint", "x*y", "x", "0", "1", "x", "0", "1")     // a variable twice
	requireInputError(t, "multint", "x*y", "pi", "0", "1")                   // not a variable
	requireInputError(t, "multint", "x*y+", "x", "0", "1")                   // unreadable integrand
	requireInputError(t, "multint", "x*y", "x", "0", "1+")                   // unreadable bound
	requireInputError(t, "multint", "x*y", "x", "0", "1", "y", "0", "x")     // x is integrated by then
	requireInputError(t, "call", "iterated_integral(x*y, x, 0, 1, y, 0)")    // a bound is missing
	requireInputError(t, "call", "double_integral(x*y, x, 0, 1)")            // one variable
	requireInputError(t, "call", "iterated_integral(x*y, pi, 0, 1)")         // not a variable
	requireInputError(t, "call", "iterated_integral(x*y, x, 0, 1, y, 0, x)") // x is integrated by then
}

// The catalogue entries: value stays the exact text, the number is in numeric_value.
func TestCatalogueIteratedIntegrals(t *testing.T) {
	registerCatalogue()
	type output struct {
		Status       string         `json:"status"`
		Result       string         `json:"result"`
		ResultLaTeX  string         `json:"result_latex"`
		Value        any            `json:"value"`
		NumericValue *evalValueJSON `json:"numeric_value"`
		Conditions   []string       `json:"conditions"`
		CondLaTeX    []string       `json:"conditions_latex"`
		Convergence  string         `json:"convergence"`
	}
	call := func(text string) output {
		run := runAlgebraJSON(t, "call", "--output", "json", text)
		var out output
		if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
			t.Fatal(err)
		}
		return out
	}
	for text, want := range map[string]string{
		"iterated_integral(3*x^2+y^3, x, y^2, 2*y, y, 0, 2)":                            "1664/105",
		"double_integral(x*y, x, 0, 1, y, 0, 2)":                                        "1",
		"triple_integral(rho^2*sin(phi), rho, 0, sin(phi), phi, 0, pi, theta, 0, 2*pi)": "(1/4)*pi^2",
		"volume_integral(x*y*z, x, 0, 1, y, 0, 1, z, 0, 1)":                             "1/8",
	} {
		out := call(text)
		if out.Status != "ok" || out.Result != want || out.Value != want || out.ResultLaTeX == "" || out.NumericValue == nil {
			t.Errorf("%s: %+v, want %s", text, out, want)
		}
	}
	if out := call("iterated_integral(1/x, x, 1, a, y, 0, 1)"); out.Result != "log(a)" || strings.Join(out.Conditions, ", ") != "a > 0" || len(out.CondLaTeX) != 1 || out.NumericValue != nil {
		t.Errorf("with a parameter: %+v", out)
	}
	if out := call("double_integral(1/x, x, 0, 1, y, 0, 1)"); out.Result != "oo" || out.Convergence != "divergent" || out.NumericValue != nil {
		t.Errorf("divergent: %+v", out)
	}
	if out := requireUnsupported(t, "call", "iterated_integral(x^x, x, 0, 1, y, 0, 1)"); !strings.HasPrefix(out.Error, "integrating over x: ") {
		t.Errorf("declined: %q", out.Error)
	}
}

func TestReplIteratedIntegrals(t *testing.T) {
	for input, want := range map[string]string{
		"iterated_integral(3*x^2+y^3, x, y^2, 2*y, y, 0, 2)": "iterated_integral(3*x^2+y^3, x, y^2, 2*y, y, 0, 2) = 1664/105",
		"double_integral(1/x, x, 1, a, y, 0, 1)":             "double_integral(1/x, x, 1, a, y, 0, 1) = log(a)\nNote: this holds for a > 0.",
		"double_integral(1/x, x, 0, 1, y, 0, 1)":             "double_integral(1/x, x, 0, 1, y, 0, 1) = oo\nNote: the integral diverges.",
	} {
		out, handled, err := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if err != nil || !handled || strings.TrimSpace(out) != want {
			t.Errorf("%s: %q, %v, %v, want %q", input, out, handled, err, want)
		}
	}
}
