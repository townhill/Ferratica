package cmd

import (
	"strings"
	"testing"
)

const (
	testPendingNote = "Note: unverified (pending review): no check of this answer passed."
)

func runReplInputs(t *testing.T, inputs ...string) string {
	t.Helper()
	s := newReplSession()
	return captureStdoutRepl(t, func() {
		for _, in := range inputs {
			runReplLineGuarded(in, s.handleLine)
		}
	})
}

func TestReplUnverifiedNoteVerifiedAnswerHasNone(t *testing.T) {
	out := runReplInputs(t, "int(x*exp(x), x)")
	if strings.Contains(out, "Note:") {
		t.Fatalf("verified answer printed a note: %q", out)
	}
	if !strings.HasPrefix(out, "∫ x*exp(x) dx = ") || !strings.HasSuffix(out, "\n\n") {
		t.Fatalf("unexpected output: %q", out)
	}
	t.Logf("x*exp(x) REPL output: %q", out)
}

// The fourth root alone now certifies. This answer also uses sqrt(2),
// so the branch check still needs an intersection proof.
func TestReplUnverifiedNotePendingReviewExplicitInt(t *testing.T) {
	out := runReplInputs(t, "int(1/(1+4*x^4)^(1/4), x)")
	t.Logf("1/(1+4*x^4)^(1/4) REPL output: %q", out)
	lines := strings.Split(out, "\n")
	if len(lines) != 4 || !strings.HasPrefix(lines[0], "∫ ") || lines[1] != testPendingNote || lines[2] != "" || lines[3] != "" {
		t.Fatalf("want answer, note, blank line; got %q", out)
	}
}

func TestReplUnverifiedNotePendingReviewBareExpression(t *testing.T) {
	out := runReplInputs(t, "1/(1+4*x^4)^(1/4)")
	lines := strings.Split(out, "\n")
	if len(lines) != 4 || !strings.HasPrefix(lines[0], "∫ ") || lines[1] != testPendingNote || lines[2] != "" {
		t.Fatalf("want answer, note, blank line; got %q", out)
	}
}

func TestReplUnverifiedNoteLaTeXIsComment(t *testing.T) {
	out := runReplInputs(t, "output latex", "int(1/(1+4*x^4)^(1/4), x)")
	if !strings.Contains(out, "$\n% "+testPendingNote+"\n\n") {
		t.Fatalf("want a %% comment note line after the LaTeX answer; got %q", out)
	}
}

func TestIntegrateCommandUnverifiedNote(t *testing.T) {
	origSyntax, origMode, origTrace, origSteps := outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag
	defer func() {
		outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag = origSyntax, origMode, origTrace, origSteps
	}()
	outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag = "text", "explicit", "", false

	run := func(expr string) string {
		return captureStdoutRepl(t, func() {
			if err := integrateCmd.RunE(integrateCmd, []string{expr, "x"}); err != nil {
				t.Errorf("%s: %v", expr, err)
			}
		})
	}
	if out := run("x*exp(x)"); strings.Contains(out, "Note:") {
		t.Errorf("verified answer printed a note: %q", out)
	}
	out := run("1/(1+4*x^4)^(1/4)")
	lines := strings.Split(out, "\n")
	if len(lines) != 3 || lines[1] != testPendingNote || lines[2] != "" {
		t.Errorf("want answer line then note line; got %q", out)
	}
}
