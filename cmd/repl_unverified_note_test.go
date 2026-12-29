package cmd

import (
	"strings"
	"testing"
)

const (
	testPendingNote = "Note: unverified (pending review): no check of this answer passed."
	// A root sum over a*z^4 = 1, which no exact certificate reads. The former example, the Chebyshev
	// answer of 1/(1+4*x^4)^(1/4), is certified exactly since Ferratica-l006o.
	testPendingIntegrand = "1/(x*(a+b*x^4)^(1/4))"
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

func TestReplUnverifiedNotePendingReviewExplicitInt(t *testing.T) {
	out := runReplInputs(t, "int("+testPendingIntegrand+", x)")
	t.Logf("%s REPL output: %q", testPendingIntegrand, out)
	lines := strings.Split(out, "\n")
	if len(lines) != 4 || !strings.HasPrefix(lines[0], "∫ ") || lines[1] != testPendingNote || lines[2] != "" || lines[3] != "" {
		t.Fatalf("want answer, note, blank line; got %q", out)
	}
}

func TestReplUnverifiedNotePendingReviewBareExpression(t *testing.T) {
	out := runReplInputs(t, testPendingIntegrand)
	lines := strings.Split(out, "\n")
	if len(lines) != 4 || !strings.HasPrefix(lines[0], "∫ ") || lines[1] != testPendingNote || lines[2] != "" {
		t.Fatalf("want answer, note, blank line; got %q", out)
	}
}

func TestReplUnverifiedNoteLaTeXIsComment(t *testing.T) {
	out := runReplInputs(t, "output latex", "int("+testPendingIntegrand+", x)")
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
	out := run(testPendingIntegrand)
	lines := strings.Split(out, "\n")
	if len(lines) != 3 || lines[1] != testPendingNote || lines[2] != "" {
		t.Errorf("want answer line then note line; got %q", out)
	}
}
