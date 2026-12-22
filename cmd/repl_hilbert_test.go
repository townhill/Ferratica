package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The REPL form hilbert(expr[, t[, x]]) prints the same answers as the subcommand, with the
// variables defaulting to t and x.
func TestReplHilbert(t *testing.T) {
	cases := []struct{ input, want string }{
		{"hilbert(1/(t^2+1), t, x)", "hilbert(1/(t^2+1), t, x) = -x/(x^2 + 1)"},
		{"hilbert(1/(t^2+1))", "hilbert(1/(t^2+1)) = -x/(x^2 + 1)"},
		{"hilbert(t/(t^2+a^2))", "hilbert(t/(t^2+a^2)) = a*sgn(re(a))/(x^2 + a^2)"},
		{"hilbert(1/(s^2+2), s)", "hilbert(1/(s^2+2), s) = -sqrt(2)*x/(2*(x^2 + 2))"},
		{"hilbert(1/(s^2+2), s, y)", "hilbert(1/(s^2+2), s, y) = -sqrt(2)*y/(2*(y^2 + 2))"},
		{"hilbert((1+i)/(t-i))", "hilbert((1+i)/(t-i)) = (1 - i)/(x - i)"},
		{"hilbert(1/(1+t^4), t, x)", "hilbert(1/(1+t^4), t, x) = -sqrt(2)*(x^3 + x)/(2*(x^4 + 1))"},
	}
	for _, tc := range cases {
		out, matched, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if !matched || err != nil {
			t.Errorf("%s: matched %v, err %v", tc.input, matched, err)
			continue
		}
		if strings.TrimSpace(out) != tc.want {
			t.Errorf("%s:\n got %q\nwant %q", tc.input, out, tc.want)
		}
	}
}

func TestReplHilbertErrors(t *testing.T) {
	cases := []struct{ input, want string }{
		{"hilbert()", "usage: hilbert(expr[, t[, x]])"},
		{"hilbert(1/(t^2+1), t, x, y)", "usage: hilbert(expr[, t[, x]])"},
		{"hilbert(1/(t-1))", "pole on the real line"},
		{"hilbert(t^2/(t^2+1))", "does not decay"},
		{"hilbert(1/(t^4+2))", "extension of degree above 2"},
		{"hilbert(1/(t^2+1), t, t)", "are both t"},
		{"hilbert(1/(t^2+1), t, I)", "not a variable name"},
		{"hilbert(1/(t^2+1), t, 2y)", "invalid hilbert variable"},
		{"hilbert(x/(t^2+1), t, x)", "already contains the transform variable"},
		{"hilbert(a/(t^2+1), t, a)", "already contains the transform variable"},
	}
	for _, tc := range cases {
		out, matched, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if !matched {
			t.Errorf("%s: not handled as the hilbert command", tc.input)
			continue
		}
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: got %q, %v; want an error mentioning %q", tc.input, out, err, tc.want)
		}
	}
}

func TestReplHilbertHelp(t *testing.T) {
	text, ok := reservedCommandHelpText("hilbert")
	if !ok {
		t.Fatal("hilbert has no help card")
	}
	for _, want := range []string{"hilbert(expr[, t[, x]])", "hilbert(1/(t^2+1), t, x)", "-x/(x^2 + 1)", "help calculus"} {
		if !strings.Contains(text, want) {
			t.Errorf("help card lacks %q:\n%s", want, text)
		}
	}
	if replCommandTopics["hilbert"] != "calculus" || !replStandaloneCommands["hilbert"] {
		t.Error("hilbert is not registered as a calculus command")
	}
}
