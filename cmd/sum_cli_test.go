package cmd

import (
	"encoding/json"
	"reflect"
	"strings"
	"testing"
)

// sumObject is the JSON object of the sum command with the fields it may add.
type sumObject struct {
	Status      string   `json:"status"`
	Result      string   `json:"result"`
	Error       string   `json:"error"`
	Conditions  []string `json:"conditions"`
	Convergence string   `json:"convergence"`
}

func runSumJSON(t *testing.T, args ...string) (sumObject, map[string]json.RawMessage) {
	t.Helper()
	run := runAlgebraJSON(t, append(append([]string{"sum"}, args...), "--output", "json")...)
	var obj sumObject
	fields := map[string]json.RawMessage{}
	if err := json.Unmarshal([]byte(run.raw), &obj); err != nil {
		t.Fatalf("sum %v: %v\n%s", args, err, run.raw)
	}
	if err := json.Unmarshal([]byte(run.raw), &fields); err != nil {
		t.Fatalf("sum %v: %v\n%s", args, err, run.raw)
	}
	return obj, fields
}

// Sums that worked before hypergeometric terms were supported keep their JSON: the same result
// and the same set of fields, with neither "conditions" nor "convergence".
func TestSumCLIExistingOutputUnchanged(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"k^2", "k", "1", "n"}, "1/3*n^3 + 1/2*n^2 + 1/6*n"},
		{[]string{"1/(k-1)-1/(k+1)", "k", "2", "n"}, "-2*n/(n^2 + n) - 1/(n^2 + n) + 3/2"},
		{[]string{"1/(n*(n+1))", "n", "1", "9"}, "9/10"},
	} {
		obj, fields := runSumJSON(t, tc.args...)
		if obj.Status != "ok" || obj.Result != tc.want {
			t.Errorf("sum %v: status %q, result %q, want %q", tc.args, obj.Status, obj.Result, tc.want)
		}
		delete(fields, "result_latex") // the result once more, in LaTeX (algebra_latex_test.go)
		var names []string
		for _, name := range []string{"command", "input", "status", "result", "elapsed_seconds", "version"} {
			if _, ok := fields[name]; ok {
				names = append(names, name)
			}
		}
		if len(names) != 6 || len(fields) != 6 {
			t.Errorf("sum %v: the JSON fields changed: %v", tc.args, fields)
		}
		if text := strings.TrimRight(runCLIText(t, append([]string{"sum"}, tc.args...)), "\n"); text != tc.want {
			t.Errorf("sum %v: text %q, want %q", tc.args, text, tc.want)
		}
	}
}

func TestSumCLIConditions(t *testing.T) {
	for _, tc := range []struct {
		args        []string
		want        string
		conditions  []string
		convergence string
		text        string
	}{
		{[]string{"a*r^k", "k", "0", "n"}, "(a*r^(n+1) - a)/(r - 1)", []string{"r != 1"}, "",
			"(a*r^(n+1) - a)/(r - 1)\nNote: this holds for r != 1."},
		{[]string{"r^k", "k", "0", "oo"}, "-1/(r - 1)", []string{"abs(r) < 1"}, "convergent",
			"-1/(r - 1)\nNote: this holds for abs(r) < 1."},
		{[]string{"1/((k-3)*(k-2))", "k", "1", "n"}, "-1/(n - 2) - 1/2", []string{"n < 2"}, "",
			"-1/(n - 2) - 1/2\nNote: this holds for n < 2."},
		// No condition: the field is absent, and the text is the result alone.
		{[]string{"9*(1/10)^k", "k", "1", "oo"}, "1", nil, "convergent", "1"},
		{[]string{"k*3^(-k)", "k", "1", "oo"}, "3/4", nil, "convergent", "3/4"},
		{[]string{"1/k^2", "k", "1", "oo"}, "pi^2/6", nil, "convergent", "pi^2/6"},
		{[]string{"k*2^k", "k", "1", "n"}, "(n - 1)*2^(n+1) + 2", nil, "", "(n - 1)*2^(n+1) + 2"},
		{[]string{"k*factorial(k)", "k", "1", "n"}, "factorial(n+1) - 1", nil, "", "factorial(n+1) - 1"},
		// Divergence is a status-ok answer that says so.
		{[]string{"2^k", "k", "0", "oo"}, "oo", nil, "divergent",
			"oo\nNote: the series diverges; its partial sums tend to oo."},
		{[]string{"(-1)^(k+1)", "k", "1", "oo"}, "undefined", nil, "oscillating",
			"undefined\nNote: the series diverges; its partial sums have no limit."},
	} {
		obj, fields := runSumJSON(t, tc.args...)
		if obj.Status != "ok" || obj.Result != tc.want {
			t.Errorf("sum %v: status %q, result %q (%s), want %q", tc.args, obj.Status, obj.Result, obj.Error, tc.want)
		}
		if !reflect.DeepEqual(obj.Conditions, tc.conditions) {
			t.Errorf("sum %v: conditions %q, want %q", tc.args, obj.Conditions, tc.conditions)
		}
		if _, present := fields["conditions"]; present != (tc.conditions != nil) {
			t.Errorf("sum %v: \"conditions\" present = %v", tc.args, present)
		}
		if obj.Convergence != tc.convergence {
			t.Errorf("sum %v: convergence %q, want %q", tc.args, obj.Convergence, tc.convergence)
		}
		if _, present := fields["convergence"]; present != (tc.convergence != "") {
			t.Errorf("sum %v: \"convergence\" present = %v", tc.args, present)
		}
		if text := strings.TrimRight(runCLIText(t, append([]string{"sum"}, tc.args...)), "\n"); text != tc.text {
			t.Errorf("sum %v: text %q, want %q", tc.args, text, tc.text)
		}
	}
}

// The value of a known power series comes with its radius of convergence.
func TestSumCLIKnownSeries(t *testing.T) {
	for _, tc := range []struct{ term, from, to, result, conditions string }{
		{"x^k/k", "1", "oo", "-log(1-x)", "abs(x) < 1"},
		{"x^k/factorial(k)", "0", "oo", "exp(x)", ""},
		{"1/factorial(k)", "0", "oo", "e", ""},
		{"x^k/factorial(k)", "0", "3", "1 + x + x^2/2 + x^3/6", ""},
	} {
		obj, _ := runSumJSON(t, tc.term, "k", tc.from, tc.to)
		if obj.Status != "ok" || obj.Result != tc.result || strings.Join(obj.Conditions, ", ") != tc.conditions {
			t.Errorf("sum %s: %+v, want %s under %q", tc.term, obj, tc.result, tc.conditions)
		}
	}
}

// A declined sum is "unsupported" with an empty result, in JSON as before.
func TestSumCLIDeclined(t *testing.T) {
	for _, tc := range []struct {
		args   []string
		reason string
	}{
		{[]string{"factorial(k)", "k", "1", "n"}, "no closed form"},
		{[]string{"1/factorial(3*k)", "k", "1", "oo"}, "converges, but no closed form"},
		{[]string{"log(k)", "k", "1", "n"}, "not a hypergeometric term"},
		{[]string{"1/k^2", "k", "0", "oo"}, "singular"},
		{[]string{"x^k/factorial(3*k)", "k", "0", "oo"}, "convergence is not established"},
		{[]string{"x^k/factorial(k)", "k", "0", "150"}, "at most 100 terms"},
	} {
		obj, fields := runSumJSON(t, tc.args...)
		if obj.Status != "unsupported" || obj.Result != "" || !strings.Contains(obj.Error, tc.reason) {
			t.Errorf("sum %v: status %q, result %q, error %q; want unsupported with %q", tc.args, obj.Status, obj.Result, obj.Error, tc.reason)
		}
		if _, ok := fields["conditions"]; ok {
			t.Errorf("sum %v: a declined sum lists conditions", tc.args)
		}
		if _, ok := fields["convergence"]; ok {
			t.Errorf("sum %v: a declined sum reports convergence", tc.args)
		}
	}
}

// The help names the summand classes, the conditions and the three convergence words.
func TestSumCLIHelp(t *testing.T) {
	cmd, _, err := rootCmd.Find([]string{"sum"})
	if err != nil || cmd.Name() != "sum" {
		t.Fatalf("no sum command: %v", err)
	}
	for _, want := range []string{"hypergeometric", "factorial(k)", "\"conditions\"", "convergent", "divergent", "oscillating", "oo"} {
		if !strings.Contains(cmd.Long, want) {
			t.Errorf("the help of sum does not mention %s", want)
		}
	}
}
