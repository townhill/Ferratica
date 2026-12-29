package cmd

import (
	"bytes"
	"strings"
	"testing"
)

// executeRoot runs the program with these arguments and returns what it writes to the outputs of cobra.
func executeRoot(t *testing.T, args ...string) (stderr string, err error) {
	t.Helper()
	keepSilenceFlags(t)
	integrateCmd.SilenceErrors, integrateCmd.SilenceUsage = false, false // as when the program starts
	var out bytes.Buffer
	rootCmd.SetErr(&out)
	rootCmd.SetArgs(args)
	defer func() {
		limit := timeLimitFlag // the tests run without the default (TestMain)
		resetCommandFlags()
		timeLimitFlag = limit
		rootCmd.SetErr(nil)
		rootCmd.SetArgs(nil)
	}()
	printed := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
	if err != nil && printed != "" {
		t.Errorf("%v writes to standard output: %q", args, printed)
	}
	return out.String(), err
}

// TestUnknownFlagIsReported: one command of each kind says once, on standard error, that it does not know a flag.
func TestUnknownFlagIsReported(t *testing.T) {
	registerCatalogue()
	for _, args := range [][]string{
		{"diff", "x^2", "x"}, {"diff", "x^2", "x", "--output", "json"}, {"solve", "x", "x"}, {"ndsolve"}, // newAlgebraCommand
		{"integrate", "x", "x"}, {"int", "x"}, {"evalf", "x"}, // commands of their own
		{"repl"}, {"demo"}, {"call", "gcd(4,6)"}, {"commands"}, {}, // the REPL, its catalogue and the root
	} {
		for _, c := range []struct{ flag, message string }{{"--foo", "unknown flag: --foo"}, {"-Z", "unknown shorthand flag: 'Z' in -Z"}} {
			stderr, err := executeRoot(t, append(args, c.flag)...)
			if err == nil {
				t.Errorf("%v %s succeeds", args, c.flag)
			}
			if strings.Count(stderr, c.message) != 1 || !strings.HasPrefix(stderr, "Error: "+c.message) {
				t.Errorf("%v %s writes %q", args, c.flag, stderr)
			}
		}
	}
	// An error that cobra prints is still printed once.
	if stderr, err := executeRoot(t, "integrate"); err == nil || strings.Count(stderr, "Error:") != 1 {
		t.Errorf("integrate without arguments writes %q (%v)", stderr, err)
	}
}
