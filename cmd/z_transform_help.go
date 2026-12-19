package cmd

import (
	"regexp"
	"strings"
)

// cliExample is one help example: the arguments after the program name and the exact text the
// command prints for them in text mode. The help (helpExamples), the test that runs every example
// (TestCLIHelpExamplesRun) and the manual check (TestCLIHelpExamplesInManual) all read these
// values, so the help cannot show an output that the program does not print.
type cliExample struct {
	args []string
	out  string
}

// cliPlainArg is an argument that needs no shell quoting.
var cliPlainArg = regexp.MustCompile(`^[A-Za-z0-9_.-]+$`)

// commandLine renders the example as a shell command. The expression (the argument after the
// subcommand) and every argument that is not a plain word go in double quotes;
// TestCLIHelpExamplesRun checks that none holds a character that is special inside double quotes.
func (e cliExample) commandLine() string {
	parts := []string{"ferratica"}
	for i, a := range e.args {
		if i != 1 && cliPlainArg.MatchString(a) {
			parts = append(parts, a)
			continue
		}
		parts = append(parts, `"`+a+`"`)
	}
	return strings.Join(parts, " ")
}

// helpExamples renders examples for a command's help: each command on one line, what it prints
// on the next.
func helpExamples(examples []cliExample) string {
	var b strings.Builder
	b.WriteString("Examples, each followed by what it prints:")
	for _, e := range examples {
		b.WriteString("\n  " + e.commandLine() + "\n    " + e.out)
	}
	return b.String()
}

// The round trip in the ztrans help: the inverse transform of ztransRoundTrip's output gives its
// input back.
var ztransRoundTrip = cliExample{[]string{"ztrans", "n*3^n", "n", "z"}, "3*z/(z-3)^2"}

var ztransHelpExamples = []cliExample{
	{[]string{"ztrans", "n", "n", "z"}, "z/(z-1)^2"},
	{[]string{"ztrans", "a^n*cos(b*n)", "n", "z"}, "(-a*z*cos(b)+z^2)/(-2*a*z*cos(b)+a^2+z^2)"},
	ztransRoundTrip,
	{[]string{"iztrans", ztransRoundTrip.out, "z", "n"}, ztransRoundTrip.args[1]},
}

var iztransHelpExamples = []cliExample{
	// A simple pole.
	{[]string{"iztrans", "z/(z-2)", "z", "n"}, "2^n"},
	// A triple pole: Debnath and Bhatta, Example 12.5.6.
	{[]string{"iztrans", "z*(z+1)/(z-1)^3", "z", "n"}, "n^2"},
	// A conjugate pair, the primitive sixth roots of unity.
	{[]string{"iztrans", "z/(z^2-z+1)", "z", "n"}, "2/3*sqrt(3)*sin(pi/3*n)"},
	// Symbolic parameters.
	{[]string{"iztrans", "z/((z-a)*(z-b))", "z", "n"}, "1/(a-b)*a^n-1/(a-b)*b^n"},
	// A double pole at the origin: the Kronecker deltas, here 1 - delta(n) - delta(n-1) -
	// delta(n-2) = H(n-3).
	{[]string{"iztrans", "1/(z^2*(z-1))", "z", "n"}, "1-kroneckerdelta(n)-kroneckerdelta(n-1)-kroneckerdelta(n-2)"},
	// Not analytic at infinity, so not a unilateral transform.
	{[]string{"iztrans", "z^3/(z-1)^2", "z", "n"}, "unsupported: not the transform of a sequence with f(n) = 0 for n < 0: " +
		"the numerator has degree 3 in z and the denominator 2, but a unilateral Z-transform is analytic at infinity " +
		"(Debnath and Bhatta (12.3.3))"},
}
