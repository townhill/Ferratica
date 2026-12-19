package cmd

import (
	"os"
	"strings"
	"testing"
)

// cliHelpExampleSets are the commands whose help is built from cliExample values.
var cliHelpExampleSets = map[string][]cliExample{
	"ztrans":  ztransHelpExamples,
	"iztrans": iztransHelpExamples,
}

// runCLIText runs the program with args in text mode and returns what it prints.
func runCLIText(t *testing.T, args []string) string {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(args)
	var err error
	out := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
	if err != nil {
		t.Fatalf("%v: %v\n%s", args, err, out)
	}
	return out
}

// Every example in the help of ztrans and iztrans prints exactly what the help says, and the help
// shows each one, command and output on consecutive lines.
func TestCLIHelpExamplesRun(t *testing.T) {
	for name, examples := range cliHelpExampleSets {
		cmd, _, err := rootCmd.Find([]string{name})
		if err != nil || cmd.Name() != name {
			t.Fatalf("no %s command: %v", name, err)
		}
		if !strings.Contains(cmd.Long, helpExamples(examples)) {
			t.Errorf("the help of %s does not show its examples:\n%s", name, cmd.Long)
		}
		for _, e := range examples {
			for _, a := range e.args {
				if strings.ContainsAny(a, "\"$`\\!") {
					t.Errorf("%s: the argument %q needs more than double quotes in a shell", name, a)
				}
			}
			if !strings.Contains(cmd.Long, "\n  "+e.commandLine()+"\n    "+e.out+"\n") &&
				!strings.HasSuffix(cmd.Long, "\n  "+e.commandLine()+"\n    "+e.out) {
				t.Errorf("the help of %s lacks the example\n  %s\n    %s", name, e.commandLine(), e.out)
			}
			if got := strings.TrimSuffix(runCLIText(t, e.args), "\n"); got != e.out {
				t.Errorf("%s\n prints %q\n  help says %q", e.commandLine(), got, e.out)
			}
		}
	}
}

// The ztrans help's round trip: iztrans gives back the sequence that ztrans transformed.
func TestCLIHelpExamplesRoundTrip(t *testing.T) {
	last := ztransHelpExamples[len(ztransHelpExamples)-1]
	if last.args[0] != "iztrans" || last.args[1] != ztransRoundTrip.out || last.out != ztransRoundTrip.args[1] {
		t.Fatalf("the last ztrans example %v -> %q is not the inverse of %v -> %q",
			last.args, last.out, ztransRoundTrip.args, ztransRoundTrip.out)
	}
}

// manual.md shows the same examples, each as "$ command" followed by its output.
func TestCLIHelpExamplesInManual(t *testing.T) {
	data, err := os.ReadFile("../manual.md")
	if err != nil {
		t.Fatalf("cannot read manual.md: %v", err)
	}
	manual := string(data)
	for name, examples := range cliHelpExampleSets {
		for _, e := range examples {
			if want := "$ " + e.commandLine() + "\n" + e.out + "\n"; !strings.Contains(manual, want) {
				t.Errorf("manual.md lacks the %s example:\n%s", name, want)
			}
		}
	}
}
