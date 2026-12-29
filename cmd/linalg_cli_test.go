package cmd

import (
	"encoding/json"
	"fmt"
	"math/cmplx"
	"regexp"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// linalgOutput is the JSON object of the matrix commands and of solve --vars as a client reads
// it. Every exact value is a string.
type linalgOutput struct {
	Command      string              `json:"command"`
	Input        json.RawMessage     `json:"input"`
	Status       string              `json:"status"`
	Result       string              `json:"result"`
	Error        string              `json:"error"`
	Matrix       [][]string          `json:"matrix"`
	Determinant  string              `json:"determinant"`
	Rank         *int                `json:"rank"`
	Pivots       []int               `json:"pivots"`
	Basis        json.RawMessage     `json:"basis"`
	Consistent   *bool               `json:"consistent"`
	Solutions    json.RawMessage     `json:"solutions"`
	Particular   json.RawMessage     `json:"particular"`
	Conditions   []string            `json:"conditions"`
	Variable     string              `json:"variable"`
	Coefficients []string            `json:"coefficients"`
	Variables    []string            `json:"variables"`
	Method       string              `json:"method"`
	Constants    []string            `json:"constants"`
	Free         [][]string          `json:"free"`
	Parameters   []string            `json:"parameters"`
	Eigenspaces  []linalgEigenOutput `json:"eigenspaces"`
}

type linalgEigenOutput struct {
	Eigenvalue            string     `json:"eigenvalue"`
	Multiplicity          int        `json:"multiplicity"`
	GeometricMultiplicity int        `json:"geometric_multiplicity"`
	Basis                 [][]string `json:"basis"`
}

type linalgRun struct {
	raw string
	obj linalgOutput
	err error
}

var linalgVolatile = regexp.MustCompile(`,"elapsed_seconds":[^,]*,"version":"[^"]*"`)

// runLinalgJSON runs the program with --output json and requires one JSON object on one line.
// raw has elapsed_seconds and version removed, so that it can be compared as a whole.
func runLinalgJSON(t *testing.T, args ...string) linalgRun {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(append(args, "--output", "json"))
	var run linalgRun
	out := captureStdoutRepl(t, func() { run.err = rootCmd.Execute() })
	if strings.Count(strings.TrimSpace(out), "\n") != 0 {
		t.Fatalf("%v: the JSON object is not on one line:\n%s", args, out)
	}
	if err := json.Unmarshal([]byte(out), &run.obj); err != nil {
		t.Fatalf("%v: the output is not the expected JSON object: %v\n%s", args, err, out)
	}
	if !linalgVolatile.MatchString(out) {
		t.Fatalf("%v: no elapsed_seconds and version: %s", args, out)
	}
	// The tests below pin the fields this file's subcommands had before the *_latex fields were
	// added beside them; those are tested in algebra_latex_test.go and removed here.
	run.raw = withoutLaTeXFields(t, strings.TrimSpace(linalgVolatile.ReplaceAllString(out, "")))
	return run
}

func runLinalgText(t *testing.T, args ...string) (string, error) {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(args)
	var err error
	out := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
	return strings.TrimRight(out, "\n"), err
}

// linalgWhole compares the whole JSON object, apart from elapsed_seconds and version.
func linalgWhole(t *testing.T, want string, args ...string) {
	t.Helper()
	run := runLinalgJSON(t, args...)
	if run.err != nil || run.raw != want {
		t.Errorf("%v:\n got %s\nwant %s\n(%v)", args, run.raw, want, run.err)
	}
}

func linalgUnsupported(t *testing.T, reason string, args ...string) {
	t.Helper()
	run := runLinalgJSON(t, args...)
	if run.err != nil || run.obj.Status != "unsupported" || !strings.Contains(run.obj.Error, reason) || run.obj.Result != "" {
		t.Errorf("%v: want unsupported with %q, got %s (%v)", args, reason, run.raw, run.err)
	}
	// A declined answer carries no part of an answer.
	for _, key := range []string{`"matrix"`, `"solutions"`, `"basis"`, `"particular"`, `"eigenspaces"`, `"consistent"`, `"rank"`, `"free"`, `"constants"`, `"solution_conditions"`} {
		if strings.Contains(run.raw, key) {
			t.Errorf("%v: a declined answer has %s: %s", args, key, run.raw)
		}
	}
}

func linalgInputError(t *testing.T, args ...string) {
	t.Helper()
	run := runLinalgJSON(t, args...)
	if run.err == nil || run.obj.Status != "error" || run.obj.Error == "" || strings.Contains(run.raw, "Usage:") {
		t.Errorf("%v: want status error and an error return, got %s (%v)", args, run.raw, run.err)
	}
}

func TestLinalgCLIInverse(t *testing.T) {
	linalgWhole(t, `{"command":"inverse","input":"[[1,2],[3,4]]","status":"ok","result":"[[-2, 1], [3/2, -1/2]]","matrix":[["-2","1"],["3/2","-1/2"]],"determinant":"-2"}`,
		"inverse", "--matrix", "[[1,2],[3,4]]")
	linalgWhole(t, `{"command":"inverse","input":"[[a,b],[c,d]]","status":"ok","result":"[[d/(a*d - b*c), -b/(a*d - b*c)], [-c/(a*d - b*c), a/(a*d - b*c)]]","conditions":["a*d - b*c != 0"],"matrix":[["d/(a*d - b*c)","-b/(a*d - b*c)"],["-c/(a*d - b*c)","a/(a*d - b*c)"]],"determinant":"a*d - b*c"}`,
		"inverse", "--matrix", "[[a,b],[c,d]]")
	// Singular: status unsupported, reason "singular", exit status 0.
	for _, m := range []string{"[[1,2],[2,4]]", "[[a,a],[b,b]]", "[[1,2,3],[4,5,6],[7,8,9]]"} {
		run := runLinalgJSON(t, "inverse", "--matrix", m)
		if run.err != nil || run.obj.Status != "unsupported" || run.obj.Error != "singular" || run.obj.Matrix != nil {
			t.Errorf("%s: %s (%v)", m, run.raw, run.err)
		}
	}
	linalgInputError(t, "inverse", "--matrix", "[[1,2,3],[4,5,6]]")
	linalgInputError(t, "inverse", "--matrix", "[[1,2],[3]]")
	linalgInputError(t, "inverse", "--matrix", "[]")
	linalgInputError(t, "inverse")
	linalgUnsupported(t, "could not be decided", "inverse", "--matrix", "[[log(4)-2*log(2),1],[0,1]]")

	text, err := runLinalgText(t, "inverse", "--matrix", "[[1,2],[3,4]]")
	if err != nil || text != "[[-2, 1], [3/2, -1/2]]" {
		t.Errorf("text: %q %v", text, err)
	}
	text, err = runLinalgText(t, "inverse", "--matrix", "[[a,1],[1,a]]")
	if err != nil || !strings.HasSuffix(text, "\nconditions: a + 1 != 0, a - 1 != 0") {
		t.Errorf("text with conditions: %q %v", text, err)
	}
	text, err = runLinalgText(t, "inverse", "--matrix", "[[1,2],[2,4]]")
	if err != nil || text != "unsupported: singular" {
		t.Errorf("singular text: %q %v", text, err)
	}
}

func TestLinalgCLIRREFAndNullspace(t *testing.T) {
	linalgWhole(t, `{"command":"rref","input":"[[1,2,5],[3,4,6]]","status":"ok","result":"[[1, 0, -4], [0, 1, 9/2]]","matrix":[["1","0","-4"],["0","1","9/2"]],"rank":2,"pivots":[0,1]}`,
		"rref", "--matrix", "[[1,2,5],[3,4,6]]")
	// Rank 0 and no pivot are a number and an empty array, not missing fields.
	linalgWhole(t, `{"command":"rref","input":"[[0,0],[0,0]]","status":"ok","result":"[[0, 0], [0, 0]]","matrix":[["0","0"],["0","0"]],"rank":0,"pivots":[]}`,
		"rref", "--matrix", "[[0,0],[0,0]]")
	// Pivot columns are zero-based.
	run := runLinalgJSON(t, "rref", "--matrix", "[[0,0,1],[0,0,2]]")
	if run.obj.Status != "ok" || len(run.obj.Pivots) != 1 || run.obj.Pivots[0] != 2 || *run.obj.Rank != 1 {
		t.Errorf("pivots: %s", run.raw)
	}
	// Symbolic pivots are reported, never assumed.
	run = runLinalgJSON(t, "rref", "--matrix", "[[a,b],[c,d]]")
	if run.obj.Status != "ok" || strings.Join(run.obj.Conditions, "; ") != "a != 0; a*d - b*c != 0" {
		t.Errorf("symbolic rref: %s", run.raw)
	}

	linalgWhole(t, `{"command":"nullspace","input":"[[1,2],[2,4]]","status":"ok","result":"[[-2, 1]]","basis":[["-2","1"]],"rank":1}`,
		"nullspace", "--matrix", "[[1,2],[2,4]]")
	// A trivial null space is an empty basis.
	linalgWhole(t, `{"command":"nullspace","input":"[[1,0],[0,1]]","status":"ok","result":"[]","basis":[],"rank":2}`,
		"nullspace", "--matrix", "[[1,0],[0,1]]")
	linalgInputError(t, "rref", "--matrix", "[[1,2],[3]]")
	linalgInputError(t, "nullspace", "--matrix", "1,2")
	linalgUnsupported(t, "could not be decided", "nullspace", "--matrix", "[[log(4)-2*log(2),1],[0,1]]")

	text, err := runLinalgText(t, "rref", "--matrix", "[[1,2],[2,4]]")
	if err != nil || text != "[[1, 2], [0, 0]]" {
		t.Errorf("rref text: %q %v", text, err)
	}
}

// linalgAgreesAt compares two expressions in one variable at a few values.
func linalgAgreesAt(t *testing.T, got, want, variable string) {
	t.Helper()
	for _, x := range []complex128{0.37, -2.5, complex(0.4, 1.3)} {
		p := map[string]complex128{variable: x}
		if g, w := algebraValue(t, got, p), algebraValue(t, want, p); cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("%q = %v but %q = %v at %v", got, g, want, w, x)
		}
	}
}

func TestLinalgCLICharpoly(t *testing.T) {
	linalgWhole(t, `{"command":"charpoly","input":"[[1,2],[3,4]]","status":"ok","result":"lambda^2 - 5*lambda - 2","variable":"lambda","coefficients":["-2","-5","1"]}`,
		"charpoly", "--matrix", "[[1,2],[3,4]]")
	run := runLinalgJSON(t, "charpoly", "--matrix", "[[1,2],[3,4]]", "--var", "t")
	if run.obj.Result != "t^2 - 5*t - 2" || run.obj.Variable != "t" {
		t.Errorf("--var t: %s", run.raw)
	}
	// The convention is the REPL's: det(lambda*I - A), monic.
	repl, handled, err := executeStandaloneCommandRepl("matrix_charpoly([[1,2],[3,4]])", polynomial.OutputSyntaxText)
	if err != nil || !handled {
		t.Fatalf("matrix_charpoly: %q %v %v", repl, handled, err)
	}
	linalgAgreesAt(t, runLinalgJSON(t, "charpoly", "--matrix", "[[1,2],[3,4]]").obj.Result, repl[strings.LastIndex(repl, "=")+1:], "lambda")
	linalgInputError(t, "charpoly", "--matrix", "[[a,1],[1,2]]", "--var", "a")
	linalgInputError(t, "charpoly", "--matrix", "[[1,2,3],[4,5,6]]")
	linalgInputError(t, "charpoly", "--matrix", "[[1,2],[3,4]]", "--var", "2x")
}

func linalgJSON(t *testing.T, v any) string {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func TestLinalgCLIEigenvectors(t *testing.T) {
	linalgWhole(t, `{"command":"eigenvectors","input":"[[-3,2],[2,-3]]","status":"ok","result":"[[-5, 1, [[-1, 1]]], [-1, 1, [[1, 1]]]]","eigenspaces":[{"eigenvalue":"-5","multiplicity":1,"geometric_multiplicity":1,"basis":[["-1","1"]]},{"eigenvalue":"-1","multiplicity":1,"geometric_multiplicity":1,"basis":[["1","1"]]}]}`,
		"eigenvectors", "--matrix", "[[-3,2],[2,-3]]")
	// Defective: one eigenvector for an eigenvalue of multiplicity 2.
	run := runLinalgJSON(t, "eigenvectors", "--matrix", "[[1,1],[0,1]]")
	if s := run.obj.Eigenspaces; run.obj.Status != "ok" || len(s) != 1 || s[0].Eigenvalue != "1" || s[0].Multiplicity != 2 ||
		s[0].GeometricMultiplicity != 1 || len(s[0].Basis) != 1 || strings.Join(s[0].Basis[0], ",") != "1,0" {
		t.Errorf("defective: %s", run.raw)
	}
	run = runLinalgJSON(t, "eigenvectors", "--matrix", "[[1,-1,0],[0,5,2],[0,0,-1]]")
	want := []linalgEigenOutput{{"-1", 1, 1, [][]string{{"-1/6", "-1/3", "1"}}}, {"1", 1, 1, [][]string{{"1", "0", "0"}}}, {"5", 1, 1, [][]string{{"-1/4", "1", "0"}}}}
	if run.obj.Status != "ok" || linalgJSON(t, run.obj.Eigenspaces) != linalgJSON(t, want) {
		t.Errorf("3x3: %s", run.raw)
	}
	// Complex eigenvalues keep the solver's sqrt(-1).
	run = runLinalgJSON(t, "eigenvectors", "--matrix", "[[0,1],[-1,0]]")
	want = []linalgEigenOutput{{"-sqrt(-1)", 1, 1, [][]string{{"sqrt(-1)", "1"}}}, {"sqrt(-1)", 1, 1, [][]string{{"-sqrt(-1)", "1"}}}}
	if run.obj.Status != "ok" || linalgJSON(t, run.obj.Eigenspaces) != linalgJSON(t, want) {
		t.Errorf("rotation: %s", run.raw)
	}
	// Symbols give conditions.
	run = runLinalgJSON(t, "eigenvectors", "--matrix", "[[a,1],[0,b]]")
	if run.obj.Status != "ok" || len(run.obj.Eigenspaces) != 2 || strings.Join(run.obj.Conditions, "; ") != "a - b != 0" {
		t.Errorf("symbolic: %s", run.raw)
	}
	// Eigenvalues without radicals are RootOf(x^5-x-1, k), in the order of the roots.
	run = runLinalgJSON(t, "eigenvectors", "--matrix", "[[0,0,0,0,1],[1,0,0,0,1],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]]")
	want = nil
	for k := range 5 {
		r := fmt.Sprintf("RootOf(x^5-x-1, %d)", k)
		want = append(want, linalgEigenOutput{r, 1, 1, [][]string{{"-1+" + r + "^4", r + "^3", r + "^2", r, "1"}}})
	}
	if run.obj.Status != "ok" || linalgJSON(t, run.obj.Eigenspaces) != linalgJSON(t, want) {
		t.Errorf("quintic: %s", run.raw)
	}
	linalgUnsupported(t, "x^5 - a*x - 1", "eigenvectors", "--matrix", "[[0,0,0,0,1],[1,0,0,0,a],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]]")
	linalgInputError(t, "eigenvectors", "--matrix", "[[1,2,3],[4,5,6]]")

	text, err := runLinalgText(t, "eigenvectors", "--matrix", "[[1,1],[0,1]]")
	if err != nil || text != "eigenvalue 1, multiplicity 2: [[1, 0]]" {
		t.Errorf("text: %q %v", text, err)
	}
}

// The three outcomes of a linear system are distinguished in the JSON.
func TestLinalgCLILinsolve(t *testing.T) {
	// Unique.
	linalgWhole(t, `{"command":"linsolve","input":{"matrix":"[[1,1],[1,-1]]","rhs":"[3,1]"},"status":"ok","result":"[2, 1]","solutions":[["2","1"]],"rank":2,"consistent":true}`,
		"linsolve", "--matrix", "[[1,1],[1,-1]]", "--rhs", "[3,1]")
	// None.
	linalgWhole(t, `{"command":"linsolve","input":{"matrix":"[[1,1],[2,2]]","rhs":"[3,7]"},"status":"ok","result":"[]","solutions":[],"rank":1,"consistent":false}`,
		"linsolve", "--matrix", "[[1,1],[2,2]]", "--rhs", "[3,7]")
	// Infinitely many: no "solutions", a particular solution and a basis.
	linalgWhole(t, `{"command":"linsolve","input":{"matrix":"[[1,1],[2,2]]","rhs":"[3,6]"},"status":"ok","result":"[3, 0] + c1*[-1, 1]","constants":["c1"],"basis":[["-1","1"]],"rank":1,"consistent":true,"particular":["3","0"]}`,
		"linsolve", "--matrix", "[[1,1],[2,2]]", "--rhs", "[3,6]")
	// c1 is a symbol of the input: the arbitrary constant takes the next free name.
	linalgWhole(t, `{"command":"linsolve","input":{"matrix":"[[1,1],[2,2]]","rhs":"[c1,2*c1]"},"status":"ok","result":"[c1, 0] + c2*[-1, 1]","constants":["c2"],"basis":[["-1","1"]],"rank":1,"consistent":true,"particular":["c1","0"]}`,
		"linsolve", "--matrix", "[[1,1],[2,2]]", "--rhs", "[c1,2*c1]")
	// Symbolic, with its condition.
	run := runLinalgJSON(t, "linsolve", "--matrix", "[[a,1],[1,1]]", "--rhs", "[1,2]")
	if run.obj.Status != "ok" || string(run.obj.Solutions) != `[["-1/(a - 1)","(2*a - 1)/(a - 1)"]]` || strings.Join(run.obj.Conditions, "; ") != "a - 1 != 0" {
		t.Errorf("symbolic: %s", run.raw)
	}
	// Over- and underdetermined.
	run = runLinalgJSON(t, "linsolve", "--matrix", "[[1,1],[1,-1],[2,0]]", "--rhs", "[3,1,4]")
	if string(run.obj.Solutions) != `[["2","1"]]` || !*run.obj.Consistent {
		t.Errorf("overdetermined: %s", run.raw)
	}
	run = runLinalgJSON(t, "linsolve", "--matrix", "[[1,1,1]]", "--rhs", "[3]")
	if run.obj.Solutions != nil || string(run.obj.Particular) != `["3","0","0"]` || string(run.obj.Basis) != `[["-1","1","0"],["-1","0","1"]]` {
		t.Errorf("underdetermined: %s", run.raw)
	}
	linalgInputError(t, "linsolve", "--matrix", "[[1,1],[1,-1]]", "--rhs", "[3,1,2]")
	linalgInputError(t, "linsolve", "--matrix", "[[1,1],[1,-1]]")
	linalgInputError(t, "linsolve", "--rhs", "[3,1]")
	linalgInputError(t, "linsolve", "--matrix", "[[1,1],[1]]", "--rhs", "[3,1]")

	for _, tc := range [][3]string{
		{"[[1,1],[1,-1]]", "[3,1]", "[2, 1]"},
		{"[[1,1],[2,2]]", "[3,7]", "no solution"},
		{"[[1,1],[2,2]]", "[3,6]", "[3, 0] + c1*[-1, 1]"},
	} {
		text, err := runLinalgText(t, "linsolve", "--matrix", tc[0], "--rhs", tc[1])
		if err != nil || text != tc[2] {
			t.Errorf("%v: %q %v", tc, text, err)
		}
	}
}

func TestLinalgCLISolveSystems(t *testing.T) {
	// Linear, unique: an array of objects keyed by unknown, in the order of --vars. "result" is
	// the same list on one line; the text output (below) has one line for each solution.
	linalgWhole(t, `{"command":"solve","input":["x + y = 3","x - y = 1"],"status":"ok","result":"[[2, 1]]","solutions":[{"x":"2","y":"1"}],"consistent":true,"variables":["x","y"],"method":"linear"}`,
		"solve", "x + y = 3", "x - y = 1", "--vars", "x,y")
	linalgWhole(t, `{"command":"solve","input":["x + y = 3","x - 2*y = 0"],"status":"ok","result":"[[1, 2]]","solutions":[{"y":"1","x":"2"}],"consistent":true,"variables":["y","x"],"method":"linear"}`,
		"solve", "x + y = 3", "x - 2*y = 0", "--vars", "y,x")
	// Linear, none.
	linalgWhole(t, `{"command":"solve","input":["x + y = 1","x + y = 2"],"status":"ok","result":"[]","solutions":[],"consistent":false,"variables":["x","y"],"method":"linear"}`,
		"solve", "x + y = 1", "x + y = 2", "--vars", "x,y")
	// Linear, infinitely many.
	linalgWhole(t, `{"command":"solve","input":["x + y = 1","2*x + 2*y = 2"],"status":"ok","result":"[1, 0] + c1*[-1, 1]","constants":["c1"],"basis":[{"x":"-1","y":"1"}],"consistent":true,"particular":{"x":"1","y":"0"},"variables":["x","y"],"method":"linear"}`,
		"solve", "x + y = 1", "2*x + 2*y = 2", "--vars", "x,y")
	// The arbitrary constant has a name of its own: with c1 on the right, in a coefficient, or as
	// an unknown.
	linalgWhole(t, `{"command":"solve","input":["x+y=c1","2*x+2*y=2*c1"],"status":"ok","result":"[c1, 0] + c2*[-1, 1]","constants":["c2"],"basis":[{"x":"-1","y":"1"}],"consistent":true,"particular":{"x":"c1","y":"0"},"variables":["x","y"],"method":"linear"}`,
		"solve", "x+y=c1", "2*x+2*y=2*c1", "--vars", "x,y")
	for _, tc := range [][]string{
		{"[1, 0] + c2*[-c1, 1]", "solve", "x + c1*y = 1", "--vars", "x,y"},
		{"[1, 0] + c2*[-1, 1]", "solve", "c1 + y = 1", "--vars", "c1,y"},
	} {
		if run := runLinalgJSON(t, tc[1:]...); run.obj.Result != tc[0] || strings.Join(run.obj.Constants, " ") != "c2" {
			t.Errorf("%v: %s", tc[1:], run.raw)
		}
	}
	// Polynomial.
	linalgWhole(t, `{"command":"solve","input":["x^2 + y^2 = 2","x = y"],"status":"ok","result":"[[-1, -1], [1, 1]]","solutions":[{"x":"-1","y":"-1"},{"x":"1","y":"1"}],"consistent":true,"variables":["x","y"],"method":"groebner"}`,
		"solve", "x^2 + y^2 = 2", "x = y", "--vars", "x,y")
	run := runLinalgJSON(t, "solve", "2*x - 2*y = 0", "3*y^2 - 2*x - 1 = 0", "--vars", "x,y")
	if string(run.obj.Solutions) != `[{"x":"-1/3","y":"-1/3"},{"x":"1","y":"1"}]` {
		t.Errorf("critical points: %s", run.raw)
	}
	// Symbolic: the two solutions are the whole set only under the conditions.
	run = runLinalgJSON(t, "solve", "a*x - b*x*y = 0", "d*x*y - c*y = 0", "--vars", "x,y")
	if run.obj.Status != "ok" || string(run.obj.Solutions) != `[{"x":"c/d","y":"a/b"},{"x":"0","y":"0"}]` ||
		strings.Join(run.obj.Conditions, "; ") != "a != 0; b != 0; c != 0; d != 0" {
		t.Errorf("symbolic system: %s", run.raw)
	}
	run = runLinalgJSON(t, "solve", "a*x + y = 1", "x + y = 2", "--vars", "x,y")
	if string(run.obj.Solutions) != `[{"x":"-1/(a - 1)","y":"(2*a - 1)/(a - 1)"}]` || strings.Join(run.obj.Conditions, "; ") != "a - 1 != 0" {
		t.Errorf("symbolic linear: %s", run.raw)
	}
	// Inconsistent polynomial system.
	run = runLinalgJSON(t, "solve", "x^2 + y^2 = 1", "x^2 + y^2 = 2", "--vars", "x,y")
	if run.obj.Status != "ok" || *run.obj.Consistent || string(run.obj.Solutions) != "[]" || run.obj.Result != "[]" {
		t.Errorf("inconsistent polynomial: %s", run.raw)
	}
	// One unknown with --vars has the same shape.
	linalgWhole(t, `{"command":"solve","input":"x^2 - 1","status":"ok","result":"[[-1], [1]]","solutions":[{"x":"-1"},{"x":"1"}],"consistent":true,"variables":["x"],"method":"groebner"}`,
		"solve", "x^2 - 1", "--vars", "x")

	// Families of solutions: a free unknown is its own value, and "free" names it.
	linalgWhole(t, `{"command":"solve","input":["x*y=0","x^2=0"],"status":"ok","result":"[[0, y]]","solutions":[{"x":"0","y":"y"}],"consistent":true,"free":[["y"]],"variables":["x","y"],"method":"groebner"}`,
		"solve", "x*y=0", "x^2=0", "--vars", "x,y")
	linalgWhole(t, `{"command":"solve","input":"x*y = z","status":"ok","result":"[[z/y, y, z], [x, 0, 0]]","solutions":[{"x":"z/y","y":"y","z":"z"},{"x":"x","y":"0","z":"0"}],"consistent":true,"free":[["y","z"],["x"]],"solution_conditions":[["y != 0"],[]],"variables":["x","y","z"],"method":"groebner"}`,
		"solve", "x*y = z", "--vars", "x,y,z")
	// A denominator, also one that removes every solution.
	linalgWhole(t, `{"command":"solve","input":["1/x+y=2","x-y=0"],"status":"ok","result":"[[1, 1]]","solutions":[{"x":"1","y":"1"}],"consistent":true,"variables":["x","y"],"method":"groebner"}`,
		"solve", "1/x+y=2", "x-y=0", "--vars", "x,y")
	linalgWhole(t, `{"command":"solve","input":["x/y = 0","x = y"],"status":"ok","result":"[]","solutions":[],"consistent":false,"variables":["x","y"],"method":"groebner"}`,
		"solve", "x/y = 0", "x = y", "--vars", "x,y")
	// Functions of the unknowns, with an integer parameter and a condition on it.
	linalgWhole(t, `{"command":"solve","input":["sin(x)/x=0","y=1"],"status":"ok","result":"[[2*n*pi, 1], [2*n*pi + pi, 1]]","solutions":[{"x":"2*n*pi","y":"1"},{"x":"2*n*pi + pi","y":"1"}],"parameters":["n"],"consistent":true,"solution_conditions":[["n != 0"],[]],"variables":["x","y"],"method":"substitution"}`,
		"solve", "sin(x)/x=0", "y=1", "--vars", "x,y")

	// Declined, each with no part of an answer.
	linalgUnsupported(t, "the equations tie x to sin(x)", "solve", "sin(x) + y = 1", "x - y = 0", "--vars", "x,y")
	linalgUnsupported(t, "the equations tie x to exp(x)", "solve", "exp(x)=y", "x+y=1", "--vars", "x,y")
	linalgUnsupported(t, "t^5 - a*t - 1", "solve", "x^5 - a*x - 1 = y", "y = 0", "--vars", "x,y")
	run = runLinalgJSON(t, "solve", "x^5 - x - 1 = y", "y = 0", "--vars", "x,y")
	for k := range 5 {
		if solution := fmt.Sprintf(`{"x":"RootOf(x^5-x-1, %d)","y":"0"}`, k); run.obj.Status != "ok" || strings.Count(string(run.obj.Solutions), solution) != 1 {
			t.Errorf("quintic system without %s: %s", solution, run.raw)
		}
	}

	linalgInputError(t, "solve", "x + y = 3", "--vars", "")
	linalgInputError(t, "solve", "x + y = 3", "--vars", "x,x")
	linalgInputError(t, "solve", "x + y = 3", "--vars", "x,2")
	linalgInputError(t, "solve", "x = 1 = 2", "--vars", "x")
	// The two forms are not mixed: a bare unknown would silently mean "x = 0".
	linalgInputError(t, "solve", "x^2 = 1", "x", "--vars", "x")

	text, err := runLinalgText(t, "solve", "x^2 + y^2 = 2", "x = y", "--vars", "x,y")
	if err != nil || text != "x = -1, y = -1\nx = 1, y = 1" {
		t.Errorf("text: %q %v", text, err)
	}
	for _, tc := range [][]string{
		{"x = 0, y free", "solve", "x*y=0", "x^2=0", "--vars", "x,y"},
		{"x = z/y, y free, z free (y != 0)\nx free, y = 0, z = 0", "solve", "x*y = z", "--vars", "x,y,z"},
		{"x = 2*n*pi, y = 1 (n != 0)\nx = 2*n*pi + pi, y = 1", "solve", "sin(x)/x=0", "y=1", "--vars", "x,y"},
		{"no solution", "solve", "x/y = 0", "x = y", "--vars", "x,y"},
		{"[x, y] = [c1, 0] + c2*[-1, 1]", "solve", "x+y=c1", "2*x+2*y=2*c1", "--vars", "x,y"},
	} {
		if text, err := runLinalgText(t, tc[1:]...); err != nil || text != tc[0] {
			t.Errorf("%v: %q %v", tc[1:], text, err)
		}
	}
	text, err = runLinalgText(t, "solve", "a*x + y = 1", "x + y = 2", "--vars", "x,y")
	if err != nil || text != "x = -1/(a - 1), y = (2*a - 1)/(a - 1)\nconditions: a - 1 != 0" {
		t.Errorf("text with conditions: %q %v", text, err)
	}
}

// The commands that existed before keep their output, byte for byte.
func TestLinalgCLIExistingCommandsUnchanged(t *testing.T) {
	linalgWhole(t, `{"command":"det","input":"[[a,b],[c,d]]","status":"ok","result":"a*d - b*c"}`,
		"det", "--matrix", "[[a,b],[c,d]]")
	linalgWhole(t, `{"command":"eigenvalues","input":"[[0,1],[-1,0]]","status":"ok","result":"[-sqrt(-1), sqrt(-1)]","solutions":["-sqrt(-1)","sqrt(-1)"]}`,
		"eigenvalues", "--matrix", "[[0,1],[-1,0]]")
	linalgWhole(t, `{"command":"eigenvalues","input":"[[1,2],[3,4]]","status":"ok","result":"[(5 + sqrt(33))/2, (5 - sqrt(33))/2]","solutions":["(5 + sqrt(33))/2","(5 - sqrt(33))/2"]}`,
		"eigenvalues", "--matrix", "[[1,2],[3,4]]")
	linalgWhole(t, `{"command":"groebner","input":["x^2+y^2-1","x-y"],"status":"ok","result":"[y^2 - 1/2, x - y]","basis":["y^2 - 1/2","x - y"]}`,
		"groebner", "x^2+y^2-1", "x-y", "--vars", "x,y", "--order", "lex")
	linalgWhole(t, `{"command":"solve","input":["x^2 = 4","x"],"status":"ok","result":"[-2, 2]","solutions":["-2","2"],"parameters":[]}`,
		"solve", "x^2 = 4", "x")
	linalgWhole(t, `{"command":"solve","input":["cos(x) = 1/2","x"],"status":"ok","result":"[2*n*pi + 1/3*pi, 2*n*pi - 1/3*pi]","solutions":["2*n*pi + 1/3*pi","2*n*pi - 1/3*pi"],"parameters":["n"]}`,
		"solve", "cos(x) = 1/2", "x")
	linalgWhole(t, `{"command":"solve","input":["sin(x)/x = 0","x"],"status":"ok","result":"[2*n*pi (n != 0), 2*n*pi + pi]","solutions":["2*n*pi","2*n*pi + pi"],"parameters":["n"],"conditions":["n != 0",""]}`,
		"solve", "sin(x)/x = 0", "x")
	linalgWhole(t, `{"command":"solve","input":["x + sin(x) = 1","x"],"status":"unsupported","result":"","error":"solve declined: the unknown occurs in several unrelated kernels"}`,
		"solve", "x + sin(x) = 1", "x")
	// Without --vars, solve still takes exactly an equation and an unknown.
	for _, args := range [][]string{{"solve", "x^2 = 4"}, {"solve", "x^2 = 4", "x", "y"}, {"solve"}} {
		run := runLinalgJSON(t, args...)
		if run.err == nil || run.obj.Status != "error" || run.obj.Error != `usage: ferratica solve ["lhs = rhs"] [x]` {
			t.Errorf("%v: %s (%v)", args, run.raw, run.err)
		}
	}
	for _, tc := range [][]string{
		{"-2", "det", "--matrix", "[[1,2],[3,4]]"},
		{"[2, 3]", "eigenvalues", "--matrix", "[[2,0],[0,3]]"},
		{"[-2, 2]", "solve", "x^2 = 4", "x"},
		{"[y^2 - x, x*y - 1, x^2 - y]", "groebner", "x*y-1", "x^2-y", "--vars", "x,y"},
	} {
		text, err := runLinalgText(t, tc[1:]...)
		if err != nil || text != tc[0] {
			t.Errorf("%v: %q %v", tc[1:], text, err)
		}
	}
}
