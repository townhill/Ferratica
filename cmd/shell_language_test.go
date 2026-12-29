package cmd

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"ferratica/internal/program"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// ---- whole sessions ----

// line is a line of a session with what the shell answers. A want that begins with "!" is a part of an error.
type line struct{ in, want string }

func runSession(t *testing.T, evaluate bool, lines []line) {
	t.Helper()
	s := newReplSession()
	s.evaluate = evaluate
	for _, l := range lines {
		var out bytes.Buffer
		s.out = &out
		s.handleLine(l.in)
		got := strings.TrimSpace(out.String())
		if problem, ok := strings.CutPrefix(l.want, "!"); ok {
			if !strings.HasPrefix(got, "Error: ") || !strings.Contains(got, problem) {
				t.Errorf("%s\n got %s\nwant an error with %q", l.in, got, problem)
			}
		} else if got != l.want {
			t.Errorf("%s\n got %s\nwant %s", l.in, got, l.want)
		}
	}
}

func TestShellDefinitions(t *testing.T) {
	runSession(t, false, []line{
		{"a := 5", "a := 5"},
		{"f(x) := x^2+1", "f(x) := x^2+1"},
		{"a+1", "6"},
		{"a*x", "∫ 5*x dx = (5/2)*x^2"}, // a bare line is integrated, as always
		{"f(3)", "10"},
		{"diff(f(x), x)", "diff(x^2+1, x) = 2*x"},
		{"solve(f(x)=5, x)", "solve(x^2+1 = 5, x) = [-2, 2]"},
		{"defint(f(x),x,0,1)", "defint(x^2+1, x, 0, 1) = 4/3"},
		{"limit(f(x)/x^2,x,oo)", "limit((x^2+1)/x^2, x, oo) = 1"},
		{"M := [[1,2],[3,4]]", "M := [[1, 2], [3, 4]]"},
		{"det(M)", "det([[1, 2], [3, 4]]) = -2"},
		{"a := a+1", "a := 6"},
		{"b := b+1", "!b would be defined by itself"},
		{"c := 1+2", "c := 3"},
		{"simplify(c*x)", "simplify(3*x) = 3*x"},
		{"g(t) := a*t", "g(t) := 6*t"}, // evaluated when it is defined
		{"a := 100", "a := 100"},
		{"g(2)", "12"},
		{"clear(a)", "Cleared a."},
		{"clear(a)", "!a has no definition"},
		{"g(a)", "∫ 6*a dx = 6*a*x"},
		{"clear()", "Cleared all definitions."},
		{"definitions()", "There are no definitions."},
		{"a = 5", "!a comparison (=) is read only as a condition"},
	})
}

// The derivative of a function that is only named belongs to the equation.
func TestShellDifferentialEquations(t *testing.T) {
	const solution = "general_solution = y = C1/exp(-3*x)"
	s := newReplSession()
	for _, l := range []string{
		"dsolve(diff(y(x),x) = 3*y(x), y, x)", "a := 3", "dsolve(diff(y(x),x) = a*y(x), y, x)", "dsolve(y' = a*y, y, x)", "x := 7",
		"dsolve(diff(y(x),x) = a*y(x), y, x)", "y := 2", "dsolve(diff(y(x),x) - a*y(x) = 0, y, x)",
		"clear(y)", "y(t) := t^2", "dsolve(diff(y(x),x) - a*y(x) = 0, y, x)",
		"f(k) := do dsolve(diff(y(x),x) = k*y(x), y, x) end; f(3)",
	} {
		var out bytes.Buffer
		s.out = &out
		s.handleLine(l)
		if strings.Contains(l, "dsolve") && !strings.Contains(out.String(), solution) {
			t.Errorf("%s: %s", l, out.String())
		}
	}
}

// The names that belong to a construct of the engine keep their meaning when the session has a value for them.
func TestShellBoundNamesOfRootsAndRecurrences(t *testing.T) {
	s := newReplSession()
	s.evaluate = true
	for _, c := range [][2]string{
		{"r := RootOf(t^5-t-1, 0)", ""}, {"t := 3", ""}, {"a(n) := n^2", ""}, {"n := 4", ""}, {"c := 2", ""}, {"j := 1", ""},
		{"r^5 - r", "1"},
		{"RootOf(t^5-t-1, 0)^5 - RootOf(t^5-t-1, 0)", "1"},
		{"table(RootOf(t^5-t-1, k), k, 0, 1)", "[RootOf(t^5-t-1, 0), RootOf(t^5-t-1, 1)]"},
		{"RootOf(z^5-z-c, j)", "RootOf(z^5-z-2, 1)"},
		{"diff(r*x, x)", "RootOf(t^5-t-1, 0)"},
		{"RootOf(t^5+t-x, t)", "RootOf(t^5 + t - x, t)"},
		{"rsolve(a(n+1) = c*a(n), a, n)", "C1*2^n"},
	} {
		var out bytes.Buffer
		s.out = &out
		s.handleLine(c[0])
		if got := strings.ReplaceAll(out.String(), " ", ""); !strings.Contains(got, strings.ReplaceAll(c[1], " ", "")) || strings.Contains(got, "Error") {
			t.Errorf("%s: %s, want %s", c[0], out.String(), c[1])
		}
	}
}

func TestShellReservedNames(t *testing.T) {
	for _, name := range []string{"sin", "e", "pi", "i", "diff", "det", "simplify", "table", "clear", "while", "oo"} {
		runSession(t, false, []line{{name + " := 2", "!"}})
	}
	for _, name := range []string{"sin", "factor", "piecewise"} {
		runSession(t, false, []line{{name + "(x) := 2", "!cannot be defined"}})
	}
	runSession(t, false, []line{
		{"h(i) := i", "!"}, {"for i from 1 to 2 do i end", "!imaginary unit"}, {"for pi from 1 to 2 do 1 end", "!constant"},
	})
}

func TestShellLastResult(t *testing.T) {
	runSession(t, false, []line{
		{"%", "!there is no result yet"},
		{"diff(x^3,x)", "diff(x^3, x) = 3*x^2"},
		{"simplify(%^2)", "simplify((3*x^2)^2) = 9*x^4"},
		{"1/3", "0.33333333333333333333333333333333333333333333333333"},
		{"3*%", "1"}, // the value, not its digits
		{"int(x^2,x)", "∫ x^2 dx = (1/3)*x^3"},
		{"diff(%,x)", "diff(1/3*x^3, x) = x^2"},
		{"det([[1,2],[3,4]])", "det([[1,2],[3,4]]) = -2"},
		{"%+1", "-1"},
		{"%nonsense", "!write % * nonsense"},
	})
}

// A variable of a binding form hides a definition of the same name, and a value that mentions that name is not caught.
func TestShellShadowingAndCapture(t *testing.T) {
	runSession(t, true, []line{
		{"x := 3", "x := 3"},
		{"int(x^2, x)", "(1/3)*x^3"},
		{"int(x^2, x, 0, x)", "9"},
		{"defint(x, x, 0, x)", "defint(x, x, 0, 3) = 9/2"},
		{"sum(x, x, 1, 4)", "10"},
		{"product(x, x, 1, 4)", "24"},
		{"limit(x^2, x, 2)", "limit(x^2, x, 2) = 4"},
		{"table(x^2, x, 1, 3)", "[1, 4, 9]"},
		{"diff(x^2, x)", "diff(x^2, x) = 2*x"},
		{"f(x) := x+1", "f(x) := x+1"},
		{"f(10)", "11"},
		{"for x from 1 to 2 do x end", "2"},
		{"x", "3"},
		{"clear(x)", "Cleared x."},
		// The argument k is not the k of the sum, and so on.
		{"s(t) := do sum(t*k, k, 1, 3) end", "s(t) := do ... end"},
		{"s(k)", "6*k"},
		{"p(t) := do product(t+k, k, 1, 2) end", "p(t) := do ... end"},
		{"simplify(p(k) - (k+1)*(k+2))", "0"},
		{"q1(t) := do table(t*k, k, 1, 3) end", "q1(t) := do ... end"},
		{"q1(k)", "[k, 2*k, 3*k]"},
		{"j(t) := do int(t*x, x) end", "j(t) := do ... end"},
		{"j(x)", "1/2*x^3"},
		{"l(t) := do limit(t+x, x, 0) end", "l(t) := do ... end"},
		{"l(x)", "x"},
		{"u(y) := do local z; z := y; y := 1; z end", "u(y) := do ... end"},
		{"u(z)", "z"},
	})
}

func TestShellLists(t *testing.T) {
	runSession(t, false, []line{
		{"table(k^2,k,1,5)", "[1, 4, 9, 16, 25]"},
		{"map(sin,[0,pi/2])", "[0, 1]"},
		{"f(x) := x^2+1", "f(x) := x^2+1"},
		{"map(f,[1,2,3])", "[2, 5, 10]"},
		{"select(isprime,[1,2,3,4,5])", "[2, 3, 5]"},
		{"v := [10,20,30]", "v := [10, 20, 30]"},
		{"v[2]", "20"},
		{"v[4]", "!positions count from 1"},
		{"v[0]", "!positions count from 1"},
		{"[[1,2],[3,4]][2][1]", "3"},
		{"length(v)", "3"},
		{"big(n) := if(n>2, 1, 0)", "big(n) := piecewise(1, n > 2, 0)"},
		{"sum(big(k), k, 1, 10)", "8"},
		{"table(k,k,1,100000)", "!10000"},
	})
}

func TestShellConditionsAndLoops(t *testing.T) {
	runSession(t, false, []line{
		{"fact(n) := if(n<=0, 1, n*fact(n-1))", "fact(n) := piecewise(1, n <= 0, n*fact(n-1))"},
		{"fact(5)", "120"},
		{"fact(20)", "2432902008176640000"},
		{"fact(m)", "!is not decided"},
		{"fib(n) := if(n<2, n, fib(n-1)+fib(n-2))", "fib(n) := piecewise(n, n < 2, fib(n-1)+fib(n-2))"},
		{"table(fib(k), k, 1, 10)", "[1, 1, 2, 3, 5, 8, 13, 21, 34, 55]"},
		{"s := 0; for k from 1 to 10 do s := s + k end", "s := 0\n\n55"},
		{"for k from 10 to 1 by -3 do", ""},
		{"  s := s + k", ""},
		{"end", "77"},
		{"for k in [2,3] do s := s*k; s end", "462"},
		{"while s > 100 do s := s - 100 end", "62"},
		{"while w > 1 do 1 end", "!w > 1 is not decided"},
		{"if w > 1 then 1 end", "!w > 1 is not decided"},
		{"if s > 100 then 1 elif s = 62 then 2 else 3 end", "2"},
		{"gd(a,b) := do", ""},
		{"local t", ""},
		{"while b != 0 do t := b; b := mod(a,b); a := t end", ""},
		{"a", ""},
		{"end", "gd(a, b) := do ... end"},
		{"gd(48,18)", "6"},
		{"t", "∫ t dx = t*x"}, // local to gd
		{"k", "∫ k dx = k*x"}, // local to the loop
		{"rt(a) := do local r; r := 1; for k from 1 to 6 do r := (r + a/r)/2 end; r end", "rt(a) := do ... end"},
		{"abs(rt(2)^2-2) < 1/10^20", "!"}, // a comparison is no integrand
		{"if(abs(rt(2)^2-2) < 1/10^20, 1, 0)", "1"},
	})
}

func TestShellLimits(t *testing.T) {
	runSession(t, false, []line{
		{"up(n) := if(n>0, up(n+1), 0)", "up(n) := piecewise(up(n+1), n > 0, 0)"},
		{"up(1)", "!more than 1000 times"},
		{"up(-1)", "0"},
		{"never(n) := never(n+1)", "!without end"},
		{"a := 1", "a := 1"},
		{"while 1 > 0 do a := a+1 end", "!200000 steps"},
		{"if(a > 1, 1, 0)", "1"}, // the session goes on
	})
}

// ---- settings ----

func TestShellEvaluate(t *testing.T) {
	runSession(t, true, []line{
		{"1+1", "2"}, {"(x^2-1)/(x-1)", "x+1"}, {"int(x^2,x)", "(1/3)*x^3"}, {"a := 2", "a := 2"}, {"a*x+a*x", "4*x"},
	})
}

func TestShellOnlyCommands(t *testing.T) {
	runSession(t, false, []line{
		{"charpoly([[1,2],[3,4]],t)", "t^2 - 5*t - 2"},
		{"charpoly([[1,2],[3,4]])", "lambda^2 - 5*lambda - 2"}, // the flag of the call before is not kept
		{"solve([x+y=1,x-y=3],[x,y])", "x = 2, y = -1"},
		{"solve(x^2=4,x)", "solve(x^2=4, x) = [-2, 2]"},
		{"det()", "!requires exactly 1 argument"},
		{"det(@/etc/hosts)", "!"},
	})
}

// Every subcommand of the shell must have flags that withOwnFlags knows.
func TestShellCommandsHaveOwnFlags(t *testing.T) {
	for name, c := range algebraCommands {
		if _, err := withOwnFlags(c.Command); err != nil {
			t.Error(name, err)
		}
	}
}

func TestShellVariablesOfCommands(t *testing.T) {
	for call, want := range map[string]string{
		"diff(x^2, x, x)": "[1 2]", "int(x, x, 0, x)": "[1]", "gradient(x*y, [x,y])": "[1]", "laplace(t, t, s)": "[1 2]",
		"factor(x)": "[]", "dsolve(y'=y, y, x)": "[1 2]", "det(M)": "[]", "residue(1/z, z, 0)": "[1]",
	} {
		name, rest, _ := strings.Cut(strings.TrimSuffix(call, ")"), "(")
		args, err := splitTopLevelCSVArgs(rest)
		if err != nil {
			t.Fatal(err)
		}
		places := shellEngine{}.Variables(name, args)
		if places == nil {
			places = []int{}
		}
		if got := strings.ReplaceAll(string(mustJSON(t, places)), ",", " "); got != want {
			t.Errorf("%s: %s, want %s", call, got, want)
		}
	}
}

func mustJSON(t *testing.T, v any) []byte {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// ---- JSON ----

func jsonSession(t *testing.T, input string) []algebraJSON {
	t.Helper()
	c := &cobra.Command{}
	var b bytes.Buffer
	c.SetIn(strings.NewReader(input))
	c.SetOut(&b)
	if err := streamCatalogue(c); err != nil {
		t.Fatal(err)
	}
	return readObjects(t, b.String())
}

func readObjects(t *testing.T, text string) []algebraJSON {
	t.Helper()
	var out []algebraJSON
	for _, l := range strings.Split(strings.TrimSpace(text), "\n") {
		var o algebraJSON
		if err := json.Unmarshal([]byte(l), &o); err != nil {
			t.Fatalf("%s: %v", l, err)
		}
		out = append(out, o)
	}
	return out
}

func TestShellJSON(t *testing.T) {
	got := jsonSession(t, "a := 1/2\nf(x) := a*x\nf(4)\ndefinitions()\nfor k from 1 to 3 do\nk\nend\nx\nsimplify(1+1)\nc := 1; d := 2\nw[1\n"+
		"while q1>0 do 1 end\ndet([[a,0],[0,4]])\nwhile 1>0 do 1")
	if len(got) != 12 {
		t.Fatalf("%d objects: %s", len(got), mustJSON(t, got))
	}
	if d := got[0].Definition; d == nil || d.Name != "a" || d.Value != "1/2" || d.ValueLaTeX == "" || d.Function {
		t.Errorf("a: %s", mustJSON(t, got[0]))
	}
	if d := got[1].Definition; d == nil || !d.Function || len(d.Parameters) != 1 || d.Value != "1/2*x" {
		t.Errorf("f: %s", mustJSON(t, got[1]))
	}
	if len(got[3].Definitions) != 2 || len(got[7].Definitions) != 2 {
		t.Errorf("definitions: %s %s", mustJSON(t, got[3]), mustJSON(t, got[7]))
	}
	for i, want := range map[int]string{2: "2", 4: "3", 5: "(1/2)*x^2", 6: "2", 10: "2"} {
		if got[i].Result != want || got[i].Status != "ok" {
			t.Errorf("%s: %s, want %s", got[i].Input, mustJSON(t, got[i]), want)
		}
	}
	for i, want := range map[int]string{8: "error", 9: "unsupported", 11: "error"} {
		if got[i].Status != want || got[i].Error == "" {
			t.Errorf("%s: %s, want status %s", got[i].Input, mustJSON(t, got[i]), want)
		}
	}
}

// ---- the recorded session ----

// The files repl_session_* hold a session of the shell before it had a language. Every line that had an answer has the same one.
func TestShellRecordedSessionText(t *testing.T) {
	defer polynomial.ClearAssumptions()
	recorded := readTestdata(t, "repl_session_text.txt")
	_, recorded, _ = strings.Cut(recorded, "\n\n") // the banner
	// These lines had an error.
	for _, change := range [][2]string{
		{`Error: solve: invalid polynomial list: expected [...] or {...} list, got "x^2-4"`, "solve(x^2-4, x) = [-2, 2]"},
		{"Error: function list requires exactly 1 argument", "det([[1,2],[3,4]]) = -2"},
		{"Error: function list requires exactly 1 argument", "[4, 6]"},
		{"Error: function list requires exactly 1 argument", "det([[1,2],[3,4]]*[[0,1],[1,0]]) = 2"},
		{"Error: parse error: unexpected token ILLEGAL at 1:1", `Error: cannot read "%nonsense": % stands for the last result: write % * nonsense for a product`},
	} {
		if !strings.Contains(recorded, change[0]) {
			t.Fatalf("not in the record: %s", change[0])
		}
		recorded = strings.Replace(recorded, change[0], change[1], 1)
	}
	s := newReplSession()
	out := captureStdoutRepl(t, func() { // the traces are written there, whatever the output of the session is
		for _, l := range strings.Split(readTestdata(t, "repl_session_input.txt"), "\n") {
			if l = strings.TrimSpace(l); l != "" && s.handleLine(l) {
				break
			}
		}
	})
	got, want := strings.Split(strings.TrimSpace(out), "\n"), strings.Split(strings.TrimSpace(recorded), "\n")
	for i := range min(len(got), len(want)) {
		if strings.TrimRight(got[i], " ") != strings.TrimRight(want[i], " ") {
			t.Fatalf("output line %d\n got %s\nwant %s", i+1, got[i], want[i])
		}
	}
	if len(got) != len(want) {
		t.Fatalf("%d lines of output, want %d", len(got), len(want))
	}
}

func TestShellRecordedSessionJSON(t *testing.T) {
	defer polynomial.ClearAssumptions()
	c := &cobra.Command{}
	var b bytes.Buffer
	c.SetIn(strings.NewReader(readTestdata(t, "repl_session_input.txt")))
	c.SetOut(&b)
	if err := streamCatalogue(c); err != nil {
		t.Fatal(err)
	}
	got, want := jsonLines(t, b.String()), jsonLines(t, readTestdata(t, "repl_session_json.txt"))
	if len(got) != len(want) {
		t.Fatalf("%d objects, want %d", len(got), len(want))
	}
	same := 0
	for i := range want {
		if want[i]["error"] == "expected a registered standalone call, see call --list" || want[i]["input"] == "solve(x^2-4, x)" {
			continue // a line that only the plain shell read, and one that had an error
		}
		same++
		if g, w := string(mustJSON(t, got[i])), string(mustJSON(t, want[i])); g != w {
			t.Errorf("%v\n got %s\nwant %s", want[i]["input"], g, w)
		}
	}
	if same < 15 {
		t.Errorf("only %d lines were compared", same)
	}
}

func readTestdata(t *testing.T, name string) string {
	t.Helper()
	b, err := os.ReadFile(filepath.Join("testdata", name))
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

// jsonLines reads objects without their times and versions.
func jsonLines(t *testing.T, text string) []map[string]any {
	t.Helper()
	var out []map[string]any
	for _, l := range strings.Split(strings.TrimSpace(text), "\n") {
		var o map[string]any
		if err := json.Unmarshal([]byte(l), &o); err != nil {
			t.Fatal(err)
		}
		delete(o, "elapsed_seconds")
		delete(o, "version")
		if in, ok := o["integration"].(map[string]any); ok {
			delete(in, "elapsed_seconds")
			delete(in, "version")
		}
		out = append(out, o)
	}
	return out
}

// ---- interruption ----

func TestShellStoppedLineKeepsTheSession(t *testing.T) {
	s := newReplSession()
	s.handleLine("a := 5")
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, _, err := s.lang.Line(ctx, "a := 7", false); !errors.Is(err, program.ErrStopped) {
		t.Errorf("error %v", err)
	}
	s.lang = s.lang.Copy()
	outcomes, _, err := s.lang.Line(context.Background(), "a+0*1", false)
	if err != nil || len(outcomes) != 1 || outcomes[0].Result != "5" {
		t.Errorf("%v, %v", outcomes, err)
	}
}
