package cmd

import (
	"encoding/json"
	"strings"
	"testing"
)

// evalfRun is what `evalf` with the given arguments printed.
type evalfRun struct {
	Command string           `json:"command"`
	Input   string           `json:"input"`
	Status  string           `json:"status"`
	Result  *string          `json:"result"`
	Values  []evalAnswerJSON `json:"values"`
	Error   string           `json:"error"`
	Elapsed *float64         `json:"elapsed_seconds"`
	Version string           `json:"version"`
	exit    error
}

func evalfWith(t *testing.T, args ...string) evalfRun {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(append([]string{"evalf"}, args...))
	var out evalfRun
	raw := captureStdoutRepl(t, func() { out.exit = rootCmd.Execute() })
	if err := json.Unmarshal([]byte(raw), &out); err != nil {
		t.Fatalf("evalf %q: %v, printed %q", args, err, raw)
	}
	if out.Command != "evalf" || out.Input == "" || out.Result == nil || out.Elapsed == nil || out.Version == "" || out.Values == nil {
		t.Errorf("evalf %q: a field is missing in %s", args, raw)
	}
	if (out.Status == "error") != (out.exit != nil) || (out.Status == "ok") != (out.Error == "") {
		t.Errorf("evalf %q: status %q, error %q, exit %v", args, out.Status, out.Error, out.exit)
	}
	return out
}

// text is a value as re, re+im*i with the certain digits, the list of such texts, or "error".
func (v evalAnswerJSON) text() string {
	switch {
	case v.Error != "":
		return "error"
	case v.List != nil:
		parts := make([]string, len(*v.List))
		for i, entry := range *v.List {
			parts[i] = entry.text()
		}
		return "[" + strings.Join(parts, " ") + "]"
	case v.Im != "0.0":
		return v.Re + "," + v.Im
	}
	return v.Re
}

func TestEvalfDigits(t *testing.T) {
	for _, tc := range []struct {
		args   []string
		want   string
		digits int
		result string
	}{
		{[]string{"exp(pi*sqrt(163))", "--digits", "40", "--output", "json"}, "2.625374126407687439999999999992500725972e+17", 40,
			"2.625374126407687439999999999992500725972*10^(17)"},
		{[]string{"factorial(5)"}, "1.200000000000000000000000e+02", 25, "1.200000000000000000000000*10^(2)"},
		{[]string{"100!", "--digits", "5"}, "9.3326e+157", 5, "9.3326*10^(157)"},
		{[]string{"1e-7", "--digits", "5"}, "1.0000e-07", 5, "1.0000*10^(-7)"},
		{[]string{"2e", "--digits", "5"}, "5.4366e+00", 5, "5.4366"},
		{[]string{"--digits", "3", "--", "-3!"}, "-6.00e+00", 3, "-6.00"},
		{[]string{"3-4*i", "--digits", "2"}, "3.0e+00,-4.0e+00", 2, "3.0 - 4.0*i"},
		{[]string{"i/3", "--digits", "2"}, "0.0,3.3e-01", 2, "3.3*10^(-1)*i"},
	} {
		out := evalfWith(t, tc.args...)
		if out.Status != "ok" || len(out.Values) != 1 || out.Values[0].text() != tc.want || *out.Values[0].Digits != tc.digits || *out.Result != tc.result {
			t.Errorf("%q: %+v, result %q", tc.args, out, *out.Result)
		}
	}
	thousand := evalfWith(t, "pi", "--digits", "1000").Values[0]
	if *thousand.Digits != 1000 || len(thousand.Re) != len("3.e+00")+999 || !strings.HasSuffix(thousand.Re, "216420199e+00") {
		t.Errorf("pi to 1000 digits: %+v", thousand)
	}
}

func TestEvalfLists(t *testing.T) {
	for in, want := range map[string]string{
		"[sqrt(2), pi]":           "[1.4142e+00 3.1416e+00]",
		"[[1/3, pi], [e, 2]]":     "[[3.3333e-01 3.1416e+00] [2.7183e+00 2.0000e+00]]",
		"[1, tan(pi/2), [], [i]]": "[1.0000e+00 error [] [0.0,1.0000e+00]]",
	} {
		if out := evalfWith(t, in, "--digits", "5"); out.Status != "ok" || out.Values[0].text() != want {
			t.Errorf("%s: %s, %+v", in, out.Values[0].text(), out)
		}
	}
	points := writeEvalPoints(t, `[{"x":"1/4"},{"x":4}]`)
	if out := evalfWith(t, "[x, 1/x]", "--digits", "3", "--eval-points", points); len(out.Values) != 2 ||
		out.Values[0].text() != "[2.50e-01 4.00e+00]" || out.Values[1].text() != "[4.00e+00 2.50e-01]" || *out.Result != "" {
		t.Errorf("a list at two points: %+v", out)
	}
}

func TestEvalfStatus(t *testing.T) {
	for _, tc := range []struct {
		args           []string
		status, reason string // of the first value, or of the whole
	}{
		{[]string{"tan(pi/2)"}, "ok", "undefined"},
		{[]string{"oo"}, "ok", "infinite"},
		{[]string{"foo(2)"}, "unsupported", "unsupported function foo"},
		{[]string{"[foo(2), foo(3)]"}, "unsupported", ""},
		{[]string{"2+*"}, "error", "does not parse"},
		{[]string{"x+1"}, "error", "unbound symbol x"},
		{[]string{"pi", "--digits", "0"}, "error", "--digits"},
		{[]string{"pi", "--digits", "100001"}, "error", "--digits"},
		{[]string{"@/no/such/file"}, "error", "no such file"},
	} {
		out := evalfWith(t, tc.args...)
		reason := out.Error
		if len(out.Values) > 0 {
			reason += out.Values[0].Error
		}
		if out.Status != tc.status || !strings.Contains(reason, tc.reason) {
			t.Errorf("%q: status %q, %+v", tc.args, out.Status, out)
		}
	}
	bad := writeEvalPoints(t, `[{"x":"one"}]`)
	if out := evalfWith(t, "x", "--eval-points", bad); out.Status != "error" || !strings.Contains(out.Error, "one") {
		t.Errorf("a point that is no number: %+v", out)
	}
	mixed := writeEvalPoints(t, `[{"x":"inf"},{"x":"pi"},{"x":"0.1"}]`)
	if out := evalfWith(t, "sin(x)", "--eval-points", mixed, "--digits", "4"); out.Status != "ok" ||
		out.Values[0].Error != "the coordinate x is not finite" || out.Values[1].text() != "0.0" || out.Values[2].text() != "9.983e-02" {
		t.Errorf("points: %+v", out)
	}
	if out := evalfWith(t, "@"+writeTempText(t, "e.txt", "exp(1)\n"), "--digits", "3"); out.Values[0].text() != "2.72e+00" {
		t.Errorf("@path: %+v", out)
	}
	resetCommandFlags()
	rootCmd.SetArgs([]string{"evalf", "pi", "--output", "latex"})
	if raw := captureStdoutRepl(t, func() {
		if err := rootCmd.Execute(); err == nil || !strings.Contains(err.Error(), "--output") {
			t.Errorf("--output latex: %v", err)
		}
	}); raw != "" {
		t.Errorf("--output latex printed %q", raw)
	}
}
