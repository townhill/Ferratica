package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ep8cj: one panicking command used to end the whole REPL session.

func TestReplLineGuardedRecoversStringPanic(t *testing.T) {
	var quit bool
	out := captureStdoutRepl(t, func() {
		quit = runReplLineGuarded("boom", func(string) bool { panic("synthetic failure") })
	})
	if quit {
		t.Fatalf("a recovered panic must not quit the session")
	}
	for _, want := range []string{"Error:", "internal error", "synthetic failure"} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q lacks %q", out, want)
		}
	}
}

func TestReplLineGuardedRecoversRuntimeErrorPanic(t *testing.T) {
	var quit bool
	out := captureStdoutRepl(t, func() {
		quit = runReplLineGuarded("boom", func(string) bool {
			var empty []int
			return empty[0] == 0
		})
	})
	if quit {
		t.Fatalf("a recovered panic must not quit the session")
	}
	if !strings.Contains(out, "internal error") || !strings.Contains(out, "index out of range") {
		t.Fatalf("output %q lacks the runtime error", out)
	}
}

func TestReplLineGuardedPassesQuitThrough(t *testing.T) {
	for _, want := range []bool{true, false} {
		got := runReplLineGuarded("x", func(string) bool { return want })
		if got != want {
			t.Fatalf("quit = %v, want %v", got, want)
		}
	}
}

func TestReplRootSystemSeparatorOnlyLabelsDoNotPanic(t *testing.T) {
	names := []string{
		"root_system_data", "root_system_validate", "cartan_matrix", "root_system_cartan",
		"dynkin_diagram", "root_system_dynkin", "dual_root_system", "root_system_classification",
	}
	for _, name := range names {
		for _, arg := range []string{"x", "+"} {
			call := name + "(" + arg + ")"
			t.Run(call, func(t *testing.T) {
				defer func() {
					if r := recover(); r != nil {
						t.Fatalf("%s panicked: %v", call, r)
					}
				}()
				_, handled, err := executeStandaloneCommandRepl(call, polynomial.OutputSyntaxText, 50)
				if !handled {
					t.Fatalf("%s not handled", call)
				}
				if err == nil {
					t.Fatalf("%s returned no error", call)
				}
			})
		}
	}
}

func TestReplSessionSurvivesPanickingCommand(t *testing.T) {
	s := newReplSession()
	var quits [3]bool
	out := captureStdoutRepl(t, func() {
		quits[0] = runReplLineGuarded("root_system_data(x)", s.handleLine)
		quits[1] = runReplLineGuarded("diff(x^2, x)", s.handleLine)
		quits[2] = runReplLineGuarded("quit", s.handleLine)
	})
	if quits[0] || quits[1] {
		t.Fatalf("quit = %v, only the quit command may end the session", quits)
	}
	if !quits[2] {
		t.Fatalf("quit command did not end the session")
	}
	if !strings.Contains(out, "Error:") {
		t.Fatalf("output %q lacks an Error line for root_system_data(x)", out)
	}
	if !strings.Contains(out, "diff(x^2, x) = 2*x") {
		t.Fatalf("output %q lacks the diff answer", out)
	}
}
