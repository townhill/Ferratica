package cmd

import (
	"errors"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// The time limit of `integrate` (integrate_time_limit.go): a search that is still running at the limit is
// reported as undecided with a note, never as an error and never as a verdict; one that finishes in time is
// returned unchanged.

func TestAnswerWithinTimeLimit(t *testing.T) {
	wantErr := errors.New("conversion error: unsupported function Zeta")
	for _, limit := range []time.Duration{0, -time.Second, time.Hour} {
		text, note, err := answerWithinTimeLimit(limit, func() (string, string, error) { return "log(x)", "a note", nil })
		if text != "log(x)" || note != "a note" || err != nil {
			t.Errorf("limit %v: a finished search was changed to (%q, %q, %v)", limit, text, note, err)
		}
		if _, _, err := answerWithinTimeLimit(limit, func() (string, string, error) { return "", "", wantErr }); !errors.Is(err, wantErr) {
			t.Errorf("limit %v: the error of a finished search was changed to %v", limit, err)
		}
	}
	release := make(chan struct{})
	defer close(release)
	started := time.Now()
	text, note, err := answerWithinTimeLimit(30*time.Millisecond, func() (string, string, error) {
		<-release
		return "log(x)", "", nil
	})
	if err != nil || text != polynomial.UndecidedIntegralText {
		t.Fatalf("a stopped search must be undecided, got (%q, %v)", text, err)
	}
	if !strings.Contains(note, "time limit of 30ms") || !strings.Contains(note, "not a verdict") {
		t.Errorf("the note does not name the limit and disclaim a verdict: %q", note)
	}
	if polynomial.IsNoElementaryAnswerOutput(text) && !strings.Contains(text, "Undecided") {
		t.Errorf("a stopped search reads as a proof: %q", text)
	}
	if waited := time.Since(started); waited > 5*time.Second {
		t.Errorf("the limit of 30ms was enforced after %v", waited)
	}
}

// TestIntegrateTimeLimitJSON: at the limit the command prints status "undecided" with the standard answer text and
// the note, and succeeds.
func TestIntegrateTimeLimitJSON(t *testing.T) {
	evalTestFlags(t)
	outputSyntaxFlag, timeLimitFlag = "json", time.Nanosecond
	evalPointsFlag = writeEvalPoints(t, `[{"x":0.5}]`)
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"x*exp(x)", "x"}) })
	if runErr != nil {
		t.Fatalf("a stopped search is not a failure of the command: %v", runErr)
	}
	got := decodeEvalOutput(t, out)
	if got.Status != "undecided" || got.Answer != polynomial.UndecidedIntegralText || got.Error != "" {
		t.Errorf("unexpected object for a stopped search: %+v", got)
	}
	if !strings.Contains(got.Note, "time limit") {
		t.Errorf("the note does not mention the limit: %q", got.Note)
	}
	if len(got.Values) != 1 || got.Values[0].Error == "" {
		t.Errorf("a stopped search has no answer to evaluate: want one value with an error, got %+v", got.Values)
	}
	// Without a limit, and with one that is not reached, the answer is the integrator's.
	for _, limit := range []time.Duration{0, time.Hour} {
		timeLimitFlag = limit
		out = captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"x*exp(x)", "x"}) })
		if got = decodeEvalOutput(t, out); runErr != nil || got.Status != "antiderivative" || got.Note != "" || len(got.Values) != 1 {
			t.Errorf("limit %v: unexpected object %+v (%v)", limit, got, runErr)
		}
	}
}

// TestIntegrateTimeLimitText: the text form prints the undecided answer and the note on its own line.
func TestIntegrateTimeLimitText(t *testing.T) {
	evalTestFlags(t)
	timeLimitFlag = time.Nanosecond
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"x*exp(x)", "x"}) })
	if runErr != nil {
		t.Fatalf("a stopped search is not a failure of the command: %v", runErr)
	}
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if len(lines) != 2 || !strings.HasSuffix(lines[0], "= "+polynomial.UndecidedIntegralText) || !strings.Contains(lines[1], "time limit of 1ns") {
		t.Errorf("unexpected output for a stopped search: %q", out)
	}
}

// TestIntegrateTimeLimitNotDefaultedUnderTrace: a traced run prints as it goes, so only an explicit limit stops it.
func TestIntegrateTimeLimitNotDefaultedUnderTrace(t *testing.T) {
	evalTestFlags(t)
	timeLimitFlag = defaultIntegrateTimeLimit
	if got := integrateTimeLimit(nil); got != defaultIntegrateTimeLimit {
		t.Errorf("an untraced run has the limit %v, want the default", got)
	}
	traceFlag = "on"
	if got := integrateTimeLimit(nil); got != 0 {
		t.Errorf("a traced run without the flag has the limit %v, want none", got)
	}
	traceFlag, stepsFlag = "", true
	if got := integrateTimeLimit(nil); got != 0 {
		t.Errorf("a steps run without the flag has the limit %v, want none", got)
	}
	if f := integrateCmd.Flags().Lookup("time-limit"); f == nil || f.DefValue != defaultIntegrateTimeLimit.String() {
		t.Errorf("the --time-limit flag is missing or has another default")
	}
}
