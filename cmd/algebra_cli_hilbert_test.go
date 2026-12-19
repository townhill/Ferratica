package cmd

import (
	"os"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests of the hilbert subcommand, run as a client runs it. The answers are read back by the
// evaluator behind evalf, and compared with the formulas of Debnath-Bhatta (9.2.10) and Table
// B-7 at points where the table's condition holds. evalf has no sgn, re or im, so each sign is
// first replaced by its value under that condition. The polynomial package checks every answer,
// signs included, against a numerical principal value (polynomial/hilbert_transform_test.go).

func TestAlgebraCLIHilbert(t *testing.T) {
	for _, tc := range []struct {
		f, want string
		// table is the source's formula, valid at every point of points, where each sign
		// in under has the value given.
		table  string
		under  map[string]string
		points []map[string]complex128
	}{
		{f: "1/(t^2+1)", want: "-x/(x^2 + 1)", table: "-x/(x^2+1)",
			points: []map[string]complex128{{"x": 0.37}, {"x": -2.1}}},
		{f: "t/(t^2+a^2)", want: "a*sgn(re(a))/(x^2 + a^2)", table: "a/(x^2+a^2)", under: map[string]string{"sgn(re(a))": "1"},
			points: []map[string]complex128{{"x": 0.37, "a": 1.3}, {"x": -1.6, "a": complex(0.4, -2.2)}}},
		{f: "1/(t+a)", want: "i*sgn(im(a))/(x + a)", table: "i/(x+a)", under: map[string]string{"sgn(im(a))": "1"},
			points: []map[string]complex128{{"x": 0.8, "a": complex(-0.4, 0.9)}, {"x": -1.2, "a": complex(2, 0.1)}}},
		{f: "1/(t+a)", want: "i*sgn(im(a))/(x + a)", table: "-i/(x+a)", under: map[string]string{"sgn(im(a))": "(-1)"},
			points: []map[string]complex128{{"x": 0.8, "a": complex(0.6, -1.1)}}},
		{f: "1/(t^2+a^2)", want: "-x*sgn(re(a))/(a*(x^2 + a^2))", table: "-x/(a*(x^2+a^2))", under: map[string]string{"sgn(re(a))": "1"},
			points: []map[string]complex128{{"x": 1.1, "a": complex(0.7, 1.2)}}},
		{f: "a/(a^2+(t+b)^2)", table: "-(b+x)/(a^2+(b+x)^2)",
			under:  map[string]string{"sgn(re(a) + im(b))": "1", "sgn(re(a) - im(b))": "1"},
			points: []map[string]complex128{{"x": 1.1, "a": 1.5, "b": -0.4}, {"x": -0.3, "a": 0.6, "b": 2.2}}},
		{f: "1/(1+t^4)", want: "-sqrt(2)*(x^3 + x)/(2*(x^4 + 1))", table: "-x*(x^2+1)/(sqrt(2)*(x^4+1))",
			points: []map[string]complex128{{"x": 0.37}, {"x": -2.1}}},
		{f: "1/(t^2+1+2*i)", want: "-sqrt(1 + 2*i)*(1 - 2*i)*x/(5*(x^2 + 1 + 2*i))",
			table: "-x/(sqrt(1+2*i)*(x^2+1+2*i))", points: []map[string]complex128{{"x": 0.37}, {"x": -2.1}}},
	} {
		got := runAlgebraOK(t, "hilbert", tc.f, "t", "x", "--output", "json")
		if tc.want != "" && got.Result != tc.want {
			t.Errorf("hilbert %q = %q, want %q", tc.f, got.Result, tc.want)
		}
		result := got.Result
		for sign, value := range tc.under {
			result = strings.ReplaceAll(result, sign, value)
		}
		if strings.Contains(result, "sgn(") {
			t.Errorf("hilbert %q = %q: a sign is left after substituting %v", tc.f, got.Result, tc.under)
			continue
		}
		algebraAgreesAt(t, result, tc.table, tc.points)
	}
}

func TestAlgebraCLIHilbertDeclinesAndBadInput(t *testing.T) {
	for _, f := range []string{"1/(t-1)", "t^2/(t^2+1)", "1/(t^4+2)", "exp(t)/(t^2+1)", "1/(t^2+a)"} {
		requireUnsupported(t, "hilbert", f, "t", "x")
	}
	for _, args := range [][]string{
		{"hilbert", "1/(t^2+1)", "t", "t"},
		{"hilbert", "x/(t^2+1)", "t", "x"},
		{"hilbert", "", "t", "x"},
		{"hilbert", "1/(t^2+1)", "t", "I"},
		{"hilbert", "1/(t^2+1)", "I", "x"},
	} {
		run := runAlgebraJSON(t, append(args, "--output", "json")...)
		if run.err == nil || run.obj.Status != "error" {
			t.Errorf("%v: status %q, %v; want status error and a nonzero exit", args, run.obj.Status, run.err)
		}
	}
}

// The examples of `hilbert --help` (hilbertHelpExamples, their single source) print exactly what
// the help says, and the manual's Hilbert section shows the same commands and outputs.
func TestHilbertHelpExamplesRun(t *testing.T) {
	cmd, _, err := rootCmd.Find([]string{"hilbert"})
	if err != nil || cmd.Name() != "hilbert" {
		t.Fatalf("no hilbert command: %v", err)
	}
	manual, err := os.ReadFile("../manual.md")
	if err != nil {
		t.Fatalf("read the manual: %v", err)
	}
	if len(hilbertHelpExamples) < 4 {
		t.Fatalf("only %d help examples", len(hilbertHelpExamples))
	}
	for _, e := range hilbertHelpExamples {
		out, runErr := runAlgebraText(t, "hilbert", e.expr, "t", "x")
		if runErr != nil || out != e.output+"\n" {
			t.Errorf("%s\n prints %q (%v)\n help says %q", e.command(), out, runErr, e.output)
		}
		if shown := "  " + e.command() + "\n  " + e.output; !strings.Contains(cmd.Long, shown) {
			t.Errorf("the help does not show\n%s", shown)
		}
		if shown := "$ " + e.command() + "\n" + e.output + "\n"; !strings.Contains(string(manual), shown) {
			t.Errorf("manual.md does not show\n%s", shown)
		}
	}
	// The manual's REPL example, and the example on the REPL help card, print what they show.
	for _, input := range []string{"hilbert(1/(s^2+2), s, y)", replCommandHelpRegistry["hilbert"].Example} {
		out, _, runErr := executeStandaloneCommandRepl(input, polynomial.OutputSyntaxText)
		if runErr != nil {
			t.Fatalf("%s: %v", input, runErr)
		}
		if input == replCommandHelpRegistry["hilbert"].Example {
			if want := input + " = " + replCommandHelpRegistry["hilbert"].Output; strings.TrimSpace(out) != want {
				t.Errorf("REPL help card: %s prints %q, the card says %q", input, out, want)
			}
			continue
		}
		if shown := "> " + input + "\n" + strings.TrimSpace(out) + "\n"; !strings.Contains(string(manual), shown) {
			t.Errorf("manual.md does not show the REPL example\n%s", shown)
		}
	}
}
