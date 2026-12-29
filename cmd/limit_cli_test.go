package cmd

import (
	"encoding/json"
	"strings"
	"testing"
)

func TestLimitCLIDirection(t *testing.T) {
	for _, tc := range []struct{ expr, point, left, right string }{
		{"abs(x)/x", "0", "-1", "1"},
		{"exp(-1/x)", "0", "oo", "0"},
		{"1/x", "0", "-oo", "oo"},
		{"(x^2-25)/(x-5)", "5", "10", "10"},
		{"1/(x-3)^2", "3", "oo", "oo"},
		{"tan(x)", "pi/2", "oo", "-oo"},
		{"sqrt(x)", "0", "0", "0"},
		{"1/(x+2)", "-2", "-oo", "oo"},
	} {
		for _, side := range []struct{ flag, name, want string }{
			{"left", "left", tc.left}, {"right", "right", tc.right},
			{"-", "left", tc.left}, {"+", "right", tc.right},
		} {
			args := []string{"limit", tc.expr, "x"}
			if strings.HasPrefix(tc.point, "-") {
				args = append(args, "--")
			}
			args = append(args, tc.point, "--direction", side.flag, "--output", "json")
			run := runAlgebraJSON(t, args...)
			if run.err != nil || run.obj.Status != "ok" || run.obj.Result != side.want {
				t.Errorf("%v: want %s, got %s", args, side.want, run.raw)
			}
			checkLimitFields(t, run.raw, side.name, "", "")
		}
	}
}

// checkLimitFields requires absent keys for every unspecified field, even if null or empty.
func checkLimitFields(t *testing.T, raw, direction, left, right string) {
	t.Helper()
	var fields map[string]any
	if err := json.Unmarshal([]byte(raw), &fields); err != nil {
		t.Fatal(err)
	}
	for key, want := range map[string]string{"direction": direction, "left": left, "right": right} {
		if got, ok := fields[key]; ok != (want != "") || ok && got != want {
			t.Errorf("want %s=%q (empty means absent), got %s", key, want, raw)
		}
	}
}

func TestLimitCLITwoSided(t *testing.T) {
	for _, tc := range []struct{ expr, result, left, right string }{
		{"abs(x)/x", "undefined", "-1", "1"},
		{"exp(-1/x)", "undefined", "oo", "0"},
		{"1/x", "undefined", "-oo", "oo"},
		{"sin(1/x)", "undefined", "", ""},
		{"1/(1+e^(1/x))", "undefined", "1", "0"},
		{"tanh(1/x)", "undefined", "-1", "1"},
		{"atan(1/x)", "undefined", "-(1/2)*pi", "(1/2)*pi"},
		{"(sin(tan(x))-tan(sin(x)))/x^8", "undefined", "oo", "-oo"},
		{"sqrt(x)", "0", "", ""},
	} {
		run := runAlgebraJSON(t, "limit", tc.expr, "x", "0", "--output", "json")
		if run.err != nil || run.obj.Status != "ok" || run.obj.Result != tc.result {
			t.Errorf("%s: want %s, got %s", tc.expr, tc.result, run.raw)
		}
		checkLimitFields(t, run.raw, "", tc.left, tc.right)
	}
}

func TestLimitCLIDirectionErrors(t *testing.T) {
	for _, tc := range []struct{ point, dir, reason string }{
		{"oo", "right", "finite"}, {"-oo", "left", "finite"},
		{"0", "up", "--direction"}, {"0", "", "--direction"},
	} {
		run := runAlgebraJSON(t, "limit", "1/x", "x", "--", tc.point, "--direction", tc.dir, "--output", "json")
		if run.err == nil || run.obj.Status != "error" || !strings.Contains(run.obj.Error, tc.reason) {
			t.Errorf("%+v: got %s", tc, run.raw)
		}
	}
	run := runAlgebraJSON(t, "limit", "y/x", "x", "0", "--direction", "right", "--output", "json")
	if run.err != nil || run.obj.Status != "unsupported" || run.obj.Result != "" || run.obj.Error == "" {
		t.Errorf("unknown sign: %s", run.raw)
	}
	checkLimitFields(t, run.raw, "right", "", "")
}

func TestLimitCLIText(t *testing.T) {
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	for _, tc := range []struct{ dir, want string }{
		{"", "undefined"}, {"left", "-oo"}, {"right", "oo"},
	} {
		resetCommandFlags()
		args := []string{"limit", "1/x", "x", "0"}
		if tc.dir != "" {
			args = append(args, "--direction", tc.dir)
		}
		rootCmd.SetArgs(args)
		var err error
		got := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
		if err != nil || got != tc.want+"\n" {
			t.Errorf("%v: got %q, %v, want %q", args, got, err, tc.want)
		}
	}
}

// The cases of a limit that depends on a sign: in the JSON with status "unsupported", and below the reason in the text.
func TestLimitCLICases(t *testing.T) {
	run := runAlgebraJSON(t, "limit", "(1+k)*(-1+x)/1000", "k", "oo", "--output", "json")
	want := `"cases":[{"condition":"x > 1","result":"oo","condition_latex":"x > 1","result_latex":"\\infty"},` +
		`{"condition":"x < 1","result":"-oo","condition_latex":"x < 1","result_latex":"-\\infty"},` +
		`{"condition":"x = 1","result":"0","condition_latex":"x = 1","result_latex":"0"}]`
	if run.err != nil || run.obj.Status != "unsupported" || !strings.HasSuffix(run.obj.Error, "only under a condition on the symbols (x > 1)") ||
		!strings.Contains(string(run.raw), want) || strings.Contains(string(run.raw), "cases_complete") {
		t.Errorf("%v\n%s", run.err, run.raw)
	}
	run = runAlgebraJSON(t, "limit", "sqrt(a*x^2+1)", "x", "oo", "--output", "json")
	if !strings.Contains(string(run.raw), `"cases_complete":false`) || !strings.Contains(string(run.raw), `"condition":"a = 0","result":"1"`) {
		t.Errorf("%s", run.raw)
	}
	for _, args := range [][]string{{"limit", "sin(x)", "x", "oo"}, {"limit", "a*x", "x", "oo", "--assume", "a > 0"}, {"limit", "[a*x, x]", "x", "oo"}} {
		if run = runAlgebraJSON(t, append(args, "--output", "json")...); strings.Contains(string(run.raw), `"cases`) {
			t.Errorf("%v: %s", args, run.raw)
		}
	}
	text, err := runAlgebraText(t, "limit", "a*x", "x", "oo")
	if err != nil || !strings.HasSuffix(strings.TrimSpace(text), "(a > 0)\n  a > 0: oo\n  a < 0: -oo\n  a = 0: 0") {
		t.Errorf("text: %v\n%s", err, text)
	}
}
