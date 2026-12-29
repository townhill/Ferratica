package cmd

import (
	"encoding/json"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// runDiff runs `diff` with the flags given as name and value, which it puts back.
func runDiff(t *testing.T, flags map[string]string, args ...string) string {
	t.Helper()
	diffCmd, _, err := rootCmd.Find([]string{"diff"})
	if err != nil {
		t.Fatal(err)
	}
	for name, value := range flags {
		flag := diffCmd.Flags().Lookup(name)
		if err := flag.Value.Set(value); err != nil {
			t.Fatal(err)
		}
		changed := flag.Changed
		flag.Changed = true
		defer func() {
			flag.Changed = changed
			if name != "assume" {
				_ = flag.Value.Set(flag.DefValue)
			}
		}()
	}
	return captureStdoutRepl(t, func() { err = diffCmd.RunE(diffCmd, args) })
}

type diffReply struct {
	Status string                 `json:"status"`
	Result string                 `json:"result"`
	Steps  []*polynomial.DiffStep `json:"steps"`
}

// TestDiffStepsOutput: --steps adds the steps, before the result in text and as "steps" in JSON, and
// changes nothing else; a derivative without steps has no such field.
func TestDiffStepsOutput(t *testing.T) {
	for expr, has := range map[string]bool{"x^2*sin(x^3)": true, "x^x": true, "max(x,1)": true, "f(x)": false, "floor(x)": false, "[x,x^2]": false} {
		plain := runDiff(t, nil, expr, "x")
		text := runDiff(t, map[string]string{"steps": "true"}, expr, "x")
		if !strings.HasSuffix(text, plain) || (text != plain) != has {
			t.Errorf("%s: text with --steps\n%s\nand without\n%s", expr, text, plain)
		}
		out := runDiff(t, map[string]string{"steps": "true", "output": "json"}, expr, "x")
		var reply diffReply
		if err := json.Unmarshal([]byte(out), &reply); err != nil {
			t.Fatalf("%s: %v in %s", expr, err, out)
		}
		if reply.Status != "ok" || reply.Result != strings.TrimSpace(plain) || strings.Contains(out, `"steps"`) != has {
			t.Errorf("%s: JSON with --steps %s", expr, out)
		}
		if has && reply.Steps[len(reply.Steps)-1].Result != reply.Result {
			t.Errorf("%s: the steps lead to %s, the result is %s", expr, reply.Steps[len(reply.Steps)-1].Result, reply.Result)
		}
		if out = runDiff(t, map[string]string{"output": "json"}, expr, "x"); strings.Contains(out, `"steps"`) {
			t.Errorf("%s: steps that were not asked for: %s", expr, out)
		}
	}
}
