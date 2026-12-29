package cmd

import (
	"encoding/json"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// `integrate --steps --output json` and the time limit of a request with --steps.

func integrateOutput(t *testing.T, steps bool, output string, limit time.Duration, args ...string) (string, error) {
	t.Helper()
	stepsFlag, outputSyntaxFlag, timeLimitFlag = steps, output, limit
	var err error
	out := captureStdoutRepl(t, func() { err = integrateCmd.RunE(integrateCmd, args) })
	return out, err
}

func integrateObject(t *testing.T, steps bool, limit time.Duration, expr string) map[string]any {
	t.Helper()
	out, err := integrateOutput(t, steps, "json", limit, expr, "x")
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	var object map[string]any
	if err := json.Unmarshal([]byte(out), &object); err != nil {
		t.Fatalf("%s: %v in %q", expr, err, out)
	}
	return object
}

// TestIntegrateStepsJSONOnlyAddsSteps: the reply is that without --steps, and "steps".
func TestIntegrateStepsJSONOnlyAddsSteps(t *testing.T) {
	evalTestFlags(t)
	saved := stepsFlag
	t.Cleanup(func() { stepsFlag = saved })
	for expr, verdict := range map[string]string{
		"x*exp(x)": "elementary", "exp(-x^2)": "proved_not_elementary", "1/sqrt(x^4+1)": "undecided",
		"sqrt(1+x^2)": "undecided", "exp(exp(x))": "proved_not_elementary", "1/(x^5-x-1)": "elementary",
	} {
		plain, with := integrateObject(t, false, time.Minute, expr), integrateObject(t, true, time.Minute, expr)
		steps, ok := with["steps"].(map[string]any)
		if !ok || steps["verdict"] != verdict {
			t.Fatalf("%s: steps %v, want the verdict %s", expr, with["steps"], verdict)
		}
		if derivation, ok := steps["derivation"].([]any); !ok || (len(derivation) == 0) != (expr == "sqrt(1+x^2)") {
			t.Errorf("%s: derivation %v", expr, steps["derivation"])
		}
		if route, ok := plain["route"].(map[string]any); !ok || route["engine"] == "" {
			t.Errorf("%s: route %v", expr, plain["route"])
		}
		for _, object := range []map[string]any{plain, with} {
			delete(object, "elapsed_seconds")
			delete(object, "steps")
		}
		a, _ := json.Marshal(plain)
		b, _ := json.Marshal(with)
		if string(a) != string(b) {
			t.Errorf("%s: --steps changed the reply:\n%s\n%s", expr, a, b)
		}
	}
}

func TestIntegrateStepsJSONRefusals(t *testing.T) {
	evalTestFlags(t)
	savedSteps, savedTrace := stepsFlag, traceFlag
	t.Cleanup(func() { stepsFlag, traceFlag = savedSteps, savedTrace })
	for _, output := range []string{"json", "text"} {
		if _, err := integrateOutput(t, true, output, time.Minute, "[x, x^2]", "x"); err == nil || !strings.Contains(err.Error(), "take one integrand, not a list") {
			t.Errorf("--output %s: a list with --steps gives %v", output, err)
		}
	}
	traceFlag = "steps"
	if _, err := integrateOutput(t, true, "json", time.Minute, "x", "x"); err == nil || !strings.Contains(err.Error(), "--trace") {
		t.Errorf("--trace with JSON gives %v", err)
	}
}

// TestIntegrateStepsTimeLimit: a request whose time ran out keeps the reply without --steps, in both outputs.
func TestIntegrateStepsTimeLimit(t *testing.T) {
	evalTestFlags(t)
	saved := stepsFlag
	t.Cleanup(func() { stepsFlag = saved })
	object := integrateObject(t, true, time.Nanosecond, "x*exp(x)")
	steps := object["steps"].(map[string]any)
	if object["status"] != "undecided" || object["stopped_at_time_limit"] != true || steps["verdict"] != "undecided" ||
		!strings.Contains(steps["stopped_at"].(string), "time limit of 1ns") {
		t.Errorf("a stopped request gives %v", object)
	}
	// Text output has a limit only where the flag is given.
	flag := integrateCmd.Flags().Lookup("time-limit")
	flag.Changed = true
	defer func() { flag.Changed = false }()
	plain, err := integrateOutput(t, false, "text", time.Nanosecond, "x*exp(x)", "x")
	if err != nil {
		t.Fatal(err)
	}
	out, err := integrateOutput(t, true, "text", time.Nanosecond, "x*exp(x)", "x")
	if err != nil || !strings.HasSuffix(out, strings.TrimLeft(plain, "\n")) || !strings.Contains(out, "Not decided: the time limit of 1ns") {
		t.Errorf("text (%v):\n%s\nwithout --steps:\n%s", err, out, plain)
	}
}

// TestStepsAfterTheAnswer: the derivation gets the time that the answer left, and never changes the answer.
func TestStepsAfterTheAnswer(t *testing.T) {
	outcome, text, err := polynomial.IntegrateForSteps("x*exp(x)", "x", polynomial.AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	answer := timedAnswer{text: text, outcome: outcome}
	for _, c := range []struct {
		limit   time.Duration
		used    time.Duration
		verdict polynomial.StepsVerdict
	}{{0, 0, polynomial.StepsElementary}, {time.Hour, 0, polynomial.StepsElementary}, {time.Second, 2 * time.Second, polynomial.StepsUndecided}} {
		rep := stepsWithinTimeLimit(c.limit, time.Now().Add(-c.used), "x*exp(x)", "x", polynomial.AlgebraicLogDisplayExplicit, answer)
		if got := polynomial.StepsAsJSON(rep); got.Verdict != c.verdict || rep.ShipText != text || rep.Ship != outcome {
			t.Errorf("limit %v, used %v: verdict %q (%s), answer %q", c.limit, c.used, got.Verdict, got.StoppedAt, rep.ShipText)
		}
	}
}

// TestIntegrateStepsDefaultLimit: JSON output has the default limit with --steps, text output has none.
func TestIntegrateStepsDefaultLimit(t *testing.T) {
	evalTestFlags(t)
	saved := stepsFlag
	t.Cleanup(func() { stepsFlag = saved })
	stepsFlag, timeLimitFlag = true, defaultIntegrateTimeLimit
	for output, want := range map[string]time.Duration{"json": defaultIntegrateTimeLimit, "text": 0, "latex": 0} {
		outputSyntaxFlag = output
		if got := integrateTimeLimit(integrateCmd); got != want {
			t.Errorf("--output %s: the limit is %v, want %v", output, got, want)
		}
	}
}
