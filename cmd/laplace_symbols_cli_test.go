package cmd

import (
	"encoding/json"
	"reflect"
	"strings"
	"testing"
)

// ilaplace and dsolve --vars with symbols: the field conditions, and the note in text output.
func TestTransformAndSystemConditions(t *testing.T) {
	output := func(args ...string) string {
		resetCommandFlags()
		t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
		rootCmd.SetArgs(args)
		return captureStdoutRepl(t, func() { _ = rootCmd.Execute() })
	}
	for _, tc := range []struct {
		args       []string
		result     string
		conditions []any
	}{
		{[]string{"ilaplace", "1/((s+a)*(s+b))", "s", "t"}, "(exp(-b*t) - exp(-a*t))/(a - b)", []any{"a != b"}},
		{[]string{"ilaplace", "1/((s+a)*(s+b))", "s", "t", "--assume", "a > b"}, "(exp(-b*t) - exp(-a*t))/(a - b)", nil},
		{[]string{"ilaplace", "exp(-a*s)/s", "s", "t", "--assume", "a > 0"}, "heaviside(t - a)", nil},
		{[]string{"dsolve", "x' = a*y", "y' = -a*x", "t", "--vars", "x,y"},
			"[x(t) = C1*cos(a*t) + C2*sin(a*t), y(t) = C2*cos(a*t) - C1*sin(a*t)]", nil},
		{[]string{"dsolve", "x' = y", "y' = -w^2*x", "t", "--vars", "x,y"},
			"[x(t) = C1*cos(w*t) + C2*sin(w*t)/w, y(t) = C2*cos(w*t) - C1*w*sin(w*t)]", []any{"w != 0"}},
	} {
		raw := output(append(tc.args, "--output", "json")...)
		var fields map[string]any
		if err := json.Unmarshal([]byte(raw), &fields); err != nil {
			t.Fatalf("%v: %v\n%s", tc.args, err, raw)
		}
		conditions, present := fields["conditions"]
		if fields["status"] != "ok" || fields["result"] != tc.result || present != (tc.conditions != nil) ||
			present && !reflect.DeepEqual(conditions, any(tc.conditions)) {
			t.Errorf("%v: got %s", tc.args, raw)
		}
	}
	run := runAlgebraJSON(t, "ilaplace", "exp(-a*s)/s", "s", "t", "--output", "json")
	if run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, `--assume "a > 0"`) {
		t.Errorf("a delay of unknown sign: %s", run.raw)
	}

	text := output("ilaplace", "1/((s+a)*(s+b))", "s", "t")
	if want := "(exp(-b*t) - exp(-a*t))/(a - b)\nNote: this holds for a != b.\n"; text != want {
		t.Errorf("text output: got %q, want %q", text, want)
	}
}
