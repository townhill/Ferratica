package cmd

import (
	"encoding/json"
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
	"github.com/spf13/pflag"
)

// resetCommandFlags puts every flag of the root command and its subcommands back to its default.
// cobra keeps flag values between two Execute calls in one process; the real program runs once.
func resetCommandFlags() {
	reset := func(c *cobra.Command) {
		c.Flags().VisitAll(func(f *pflag.Flag) {
			if slice, ok := f.Value.(pflag.SliceValue); ok {
				_ = slice.Replace(nil)
			} else {
				_ = f.Value.Set(f.DefValue)
			}
			f.Changed = false
		})
	}
	reset(rootCmd)
	for _, c := range rootCmd.Commands() {
		reset(c)
	}
}

// algebraOutput is the JSON object as a client reads it.
type algebraOutput struct {
	Input          json.RawMessage `json:"input"`
	Status         string          `json:"status"`
	Result         string          `json:"result"`
	Error          string          `json:"error"`
	Unit           string          `json:"unit"`
	Factors        []factorJSON    `json:"factors"`
	Solutions      []string        `json:"solutions"`
	Parameters     []string        `json:"parameters"`
	Conditions     []string        `json:"conditions"`
	Constants      []string        `json:"constants"`
	Family         string          `json:"family"`
	Order          *int            `json:"order"`
	Singular       []string        `json:"singular_solutions"`
	Basis          []string        `json:"basis"`
	Terms          *int            `json:"terms"`
	Matrix         [][]string      `json:"matrix"`
	ResultLaTeX    string          `json:"result_latex"`
	ElapsedSeconds float64         `json:"elapsed_seconds"`
	Version        string          `json:"version"`
}

type algebraRun struct {
	raw string
	obj algebraOutput
	err error
}

// runAlgebraJSON runs the program with --output json and requires exactly one JSON object.
func runAlgebraJSON(t *testing.T, args ...string) algebraRun {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(args)
	var run algebraRun
	run.raw = captureStdoutRepl(t, func() { run.err = rootCmd.Execute() })
	dec := json.NewDecoder(strings.NewReader(run.raw))
	if err := dec.Decode(&run.obj); err != nil {
		t.Fatalf("%v: the output is not a JSON object: %v\n%s", args, err, run.raw)
	}
	if dec.More() {
		t.Fatalf("%v: more than one JSON value on stdout:\n%s", args, run.raw)
	}
	if strings.Count(strings.TrimSpace(run.raw), "\n") != 0 {
		t.Fatalf("%v: the JSON object is not on one line:\n%s", args, run.raw)
	}
	if run.obj.Version == "" || run.obj.ElapsedSeconds < 0 {
		t.Errorf("%v: missing version or elapsed_seconds: %s", args, run.raw)
	}
	return run
}

func runAlgebraOK(t *testing.T, args ...string) algebraOutput {
	t.Helper()
	run := runAlgebraJSON(t, args...)
	if run.err != nil || run.obj.Status != "ok" {
		t.Fatalf("%v: status %q, error %q, %v", args, run.obj.Status, run.obj.Error, run.err)
	}
	return run.obj
}

// algebraValue evaluates an answer the way evalf does.
func algebraValue(t *testing.T, expr string, point map[string]complex128) complex128 {
	t.Helper()
	ev, err := polynomial.NewAnswerEvaluator(expr, "")
	if err != nil {
		t.Fatalf("evalf cannot read %q: %v", expr, err)
	}
	v := ev.Eval(point)
	if v.Err != "" {
		t.Fatalf("%q has no value at %v: %s", expr, point, v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

var algebraTestPoints = []map[string]complex128{
	{"x": 0.37, "y": -1.21, "z": 0.83, "a": 0.61, "b": -0.47, "s": 1.7, "t": 0.9, "n": 2},
	{"x": 2.13, "y": 0.52, "z": -0.3, "a": 1.9, "b": 0.33, "s": 0.6, "t": 1.4, "n": -1},
	{"x": complex(0.4, 0.7), "y": 1.5, "z": 2.2, "a": -0.8, "b": 1.1, "s": complex(1.2, 0.5), "t": 0.3, "n": 0},
}

func algebraAgrees(t *testing.T, got, want string) {
	t.Helper()
	for _, p := range algebraTestPoints {
		g, w := algebraValue(t, got, p), algebraValue(t, want, p)
		if cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("%q = %v but %q = %v at %v", got, g, want, w, p)
		}
	}
}

func TestAlgebraCLIExpand(t *testing.T) {
	for _, tc := range []struct {
		expr  string
		terms int
	}{
		{"(x+y)^5", 6},
		{"(x+y+z)^6", 28},
		{"(x^2+3*x+1)^8*(x-1)^3", 20},
	} {
		got := runAlgebraOK(t, "expand", tc.expr, "--output", "json")
		if got.Terms == nil || *got.Terms != tc.terms || strings.Count(got.Result, " + ")+strings.Count(got.Result, " - ")+1 != tc.terms {
			t.Errorf("%s: want %d terms, got %s", tc.expr, tc.terms, got.Result)
		}
		if strings.ContainsAny(got.Result, "()") {
			t.Errorf("%s: not a flat sum: %s", tc.expr, got.Result)
		}
		algebraAgrees(t, got.Result, tc.expr)
	}
	big := runAlgebraOK(t, "expand", "(x+y+z+w)^20", "--output", "json")
	if big.Terms == nil || *big.Terms != 1771 {
		t.Errorf("(x+y+z+w)^20 has 1771 terms, got %v", big.Terms)
	}
}

func TestAlgebraCLIFactor(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		factors int
	}{
		{"x^4-1", 3},
		{"x^16-1", 5},
		{"x^10+x^5+1", 2},
		{"x^6-y^6", 4},
	} {
		got := runAlgebraOK(t, "factor", tc.expr, "--output", "json")
		if len(got.Factors) != tc.factors || got.Unit != "1" {
			t.Errorf("%s: want %d factors, got unit %q and %+v", tc.expr, tc.factors, got.Unit, got.Factors)
		}
		product := "(" + got.Unit + ")"
		for _, f := range got.Factors {
			if f.Multiplicity != 1 {
				t.Errorf("%s: multiplicity %d of %s", tc.expr, f.Multiplicity, f.Factor)
			}
			product += "*(" + f.Factor + ")"
		}
		algebraAgrees(t, product, tc.expr)
		algebraAgrees(t, got.Result, tc.expr)
	}
	got := runAlgebraOK(t, "factor", "--output", "json", "--", "-2*x^3*(y-1)^2")
	if got.Unit != "-2" || len(got.Factors) != 2 {
		t.Errorf("unit and multiplicities: %+v", got)
	}
	got = runAlgebraOK(t, "factor", "x^2+1", "--complex", "--output", "json")
	if len(got.Factors) != 2 {
		t.Errorf("x^2+1 over Q(i): %+v", got.Factors)
	}
	// A flag of an earlier run does not leak: over Q the polynomial is irreducible.
	if got = runAlgebraOK(t, "factor", "x^2+1", "--output", "json"); len(got.Factors) != 1 {
		t.Errorf("x^2+1 over Q: %+v", got.Factors)
	}
}

func TestAlgebraCLISimplify(t *testing.T) {
	for expr, want := range map[string]string{
		"(x^2-1)/(x-1)":        "x+1",
		"sin(x)^2+cos(x)^2":    "1",
		"tan(x)-sin(x)/cos(x)": "0",
		"cosh(x)^2-sinh(x)^2":  "1",
		"exp(log(x))":          "x",
	} {
		got := runAlgebraOK(t, "simplify", expr, "--output", "json")
		if strings.ReplaceAll(got.Result, " ", "") != want {
			t.Errorf("simplify(%s) = %q, want %s", expr, got.Result, want)
		}
	}
	got := runAlgebraOK(t, "simplify", "sqrt(x^2)", "--assume", "x > 0", "--output", "json")
	if got.Result != "x" {
		t.Errorf("sqrt(x^2) with x > 0: %q", got.Result)
	}
	if got = runAlgebraOK(t, "simplify", "sqrt(x^2)", "--output", "json"); got.Result == "x" {
		t.Errorf("sqrt(x^2) without an assumption must not become x")
	}
	if got = runAlgebraOK(t, "simplify", "sqrt((x+10)^2)", "--output", "json"); got.Result == "x + 10" {
		t.Errorf("sqrt((x+10)^2) without an assumption must not become x + 10")
	}
}

func TestAlgebraCLISolve(t *testing.T) {
	got := runAlgebraOK(t, "solve", "cos(x) = 1/2", "x", "--output", "json")
	if len(got.Solutions) != 2 || len(got.Parameters) != 1 || got.Parameters[0] != "n" {
		t.Fatalf("cos(x) = 1/2: %+v", got)
	}
	for j, base := range []float64{math.Pi / 3, -math.Pi / 3} {
		for _, n := range []float64{0, 1, -4} {
			v := algebraValue(t, got.Solutions[j], map[string]complex128{"n": complex(n, 0)})
			if cmplx.Abs(v-complex(base+2*math.Pi*n, 0)) > 1e-12 {
				t.Errorf("solution %s at n = %v: %v", got.Solutions[j], n, v)
			}
		}
	}
	got = runAlgebraOK(t, "solve", "x^2 - 5*x + 6 = 0", "x", "--output", "json")
	if strings.Join(got.Solutions, ",") != "2,3" || len(got.Parameters) != 0 {
		t.Errorf("x^2 - 5*x + 6: %+v", got)
	}
	// A cancelled denominator still excludes its zero.
	got = runAlgebraOK(t, "solve", "(x^2-1)/(x-1) = 2", "x", "--output", "json")
	if len(got.Solutions) != 0 {
		t.Errorf("(x^2-1)/(x-1) = 2 has no solution, got %+v", got.Solutions)
	}
	// Declined: status unsupported, exit status 0.
	run := runAlgebraJSON(t, "solve", "x + sin(x) = 1", "x", "--output", "json")
	if run.err != nil || run.obj.Status != "unsupported" || run.obj.Error == "" || run.obj.Solutions != nil {
		t.Errorf("x + sin(x) = 1: %s %v", run.raw, run.err)
	}
}

func TestAlgebraCLITransformsAndCalculus(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"laplace", "exp(-2*t)*sin(3*t)", "t", "s"}, "3/((s+2)^2+9)"},
		{[]string{"ilaplace", "1/(s^2+1)", "s", "t"}, "sin(t)"},
		{[]string{"apart", "x/(x^2-1)", "x"}, "1/(2*(x-1)) + 1/(2*(x+1))"},
		{[]string{"limit", "sin(x)/x", "x", "0"}, "1"},
		{[]string{"limit", "(1+1/x)^x", "x", "oo"}, "e"},
		{[]string{"gcd", "(x^2-1)*(x+2)", "(x+1)*(x+2)^2"}, "(x+1)*(x+2)"},
		{[]string{"gcd", "(x^2-1)*(x+2)", "(x+1)*(x+2)^2", "x"}, "(x+1)*(x+2)"},
		{[]string{"resultant", "x^2-a", "x^2-b", "x"}, "(a-b)^2"},
		{[]string{"discriminant", "a*x^2+b*x+z", "x"}, "b^2-4*a*z"},
		{[]string{"diff", "x^2*sin(a*x)", "x"}, "2*x*sin(a*x)+a*x^2*cos(a*x)"},
		{[]string{"subs", "a^2+x", "a=2*sin(b)"}, "4*sin(b)^2+x"},
		{[]string{"sum", "1/(n*(n+1))", "n", "1", "9"}, "9/10"},
		{[]string{"trigsimp", "sin(x)^2+cos(x)^2"}, "1"},
		{[]string{"det", "--matrix", "[[a,b],[x,y]]"}, "a*y-b*x"},
	} {
		got := runAlgebraOK(t, append(tc.args, "--output", "json")...)
		algebraAgrees(t, got.Result, tc.want)
	}
	// Not in the tables: declined, not answered with an internal variable times delta(t).
	if run := runAlgebraJSON(t, "ilaplace", "exp(-s^2)", "s", "t", "--output", "json"); run.err != nil || run.obj.Status != "unsupported" || run.obj.Result != "" {
		t.Errorf("ilaplace exp(-s^2): %s %v", run.raw, run.err)
	}
	if got := runAlgebraOK(t, "apart", "x/(x^2-1)", "x", "--output", "json"); !strings.Contains(got.Result, " + ") {
		t.Errorf("apart did not split: %s", got.Result)
	}
	if got := runAlgebraOK(t, "limit", "1/x^2", "x", "0", "--output", "json"); got.Result != "oo" {
		t.Errorf("limit 1/x^2 at 0: %q", got.Result)
	}
	if got := runAlgebraOK(t, "limit", "x/(x+1)", "x", "--output", "json", "--", "-oo"); got.Result != "1" {
		t.Errorf("limit at -oo: %q", got.Result)
	}
	got := runAlgebraOK(t, "factorint", "600851475143", "--output", "json")
	if len(got.Factors) != 4 || got.Factors[0].Factor != "71" || got.Factors[3].Factor != "6857" {
		t.Errorf("factorint: %+v", got.Factors)
	}
	got = runAlgebraOK(t, "eigenvalues", "--matrix", "[[2,0],[0,3]]", "--output", "json")
	if strings.Join(got.Solutions, ",") != "2,3" {
		t.Errorf("eigenvalues: %+v", got)
	}
}

func TestAlgebraCLISeries(t *testing.T) {
	got := runAlgebraOK(t, "series", "exp(x)", "x", "0", "6", "--output", "json")
	if strings.ContainsAny(got.Result, "O") {
		t.Errorf("the series carries an order term: %s", got.Result)
	}
	for _, x := range []float64{0.05, -0.1} {
		want := 0.0
		for k, term := 0, 1.0; k <= 6; k, term = k+1, term*x/float64(k+1) {
			want += term
		}
		if v := algebraValue(t, got.Result, map[string]complex128{"x": complex(x, 0)}); cmplx.Abs(v-complex(want, 0)) > 1e-14 {
			t.Errorf("series of exp(x) at %v: %v, want %v", x, v, want)
		}
	}
	got = runAlgebraOK(t, "series", "(exp(x)-1-x)/x^2", "x", "0", "2", "--output", "json")
	if got.Result != "1/2 + 1/6*x + 1/24*x^2" {
		t.Errorf("series of (exp(x)-1-x)/x^2: %s", got.Result)
	}
	got = runAlgebraOK(t, "series", "sin(cos(1+x))", "x", "0", "15", "--output", "json")
	v := algebraValue(t, got.Result, map[string]complex128{"x": 0.05})
	if want := math.Sin(math.Cos(1.05)); math.Abs(real(v)-want) > 1e-12 || math.Abs(imag(v)) > 1e-12 {
		t.Errorf("series of sin(cos(1+x)) at 0.05: %v, want %v", v, want)
	}
}

// "ramification" is in the JSON only for fractional powers.
func TestSeriesCLIRamification(t *testing.T) {
	for _, c := range []struct{ expr, result, field string }{
		{"sqrt(x)*exp(x)", "x^(1/2) + x^(3/2)", `"ramification":2`},
		{"[sqrt(x), x, x^(1/3)]", "[x^(1/2), x, x^(1/3)]", `"ramification":6`},
		{"exp(x)", "1 + x + 1/2*x^2", ""},
		{"cos(sqrt(x))", "1 - 1/2*x + 1/24*x^2", ""},
	} {
		got := runAlgebraJSON(t, "series", c.expr, "x", "0", "2", "--output", "json")
		if got.err != nil || got.obj.Result != c.result || !strings.Contains(string(got.raw), c.field) ||
			c.field == "" && strings.Contains(string(got.raw), "ramification") {
			t.Errorf("series of %s: %v\n%s", c.expr, got.err, got.raw)
		}
	}
}

func TestAlgebraCLIGroebner(t *testing.T) {
	got := runAlgebraOK(t, "groebner", "x^2+y^2-2", "x-y", "--vars", "x,y", "--output", "json")
	if strings.Join(got.Basis, "; ") != "x - y; y^2 - 1" {
		t.Errorf("basis: %v", got.Basis)
	}
	got = runAlgebraOK(t, "groebner", "x^2+y^2-2", "x-y", "--vars", "x,y", "--order", "lex", "--modulus", "5", "--output", "json")
	if strings.Join(got.Basis, "; ") != "y^2 - 1; x - y" {
		t.Errorf("lex basis over GF(5): %v", got.Basis)
	}
	// The first polynomial starts with a minus sign; the flags follow the polynomials.
	got = runAlgebraOK(t, "groebner", "--", "-x^2-y^2+2", "x-y", "--vars", "x,y", "--output", "json")
	if strings.Join(got.Basis, "; ") != "x - y; y^2 - 1" {
		t.Errorf("basis after --: %v", got.Basis)
	}
	run := runAlgebraJSON(t, "groebner", "x-y", "--output", "json")
	if run.err == nil || run.obj.Status != "error" {
		t.Errorf("groebner without --vars: %s %v", run.raw, run.err)
	}
	// Both engines give the same reduced basis, over Q and over GF(p).
	for _, method := range []string{"f4", "buchberger"} {
		for _, extra := range [][]string{nil, {"--modulus", "7"}, {"--order", "deglex"}} {
			args := append([]string{"groebner", "x^2+y^2-2", "x-y", "--vars", "x,y", "--method", method, "--output", "json"}, extra...)
			got = runAlgebraOK(t, args...)
			if strings.Join(got.Basis, "; ") != "x - y; y^2 - 1" {
				t.Errorf("%s %v: basis %v", method, extra, got.Basis)
			}
		}
	}
	run = runAlgebraJSON(t, "groebner", "x-y", "--vars", "x,y", "--method", "f5", "--output", "json")
	if run.err == nil || run.obj.Status != "error" {
		t.Errorf("groebner --method f5: %s %v", run.raw, run.err)
	}
}

// TestAlgebraCLIGroebnerHelp: the help text names the algorithm and says that the result over Q
// is checked probabilistically, not proved.
func TestAlgebraCLIGroebnerHelp(t *testing.T) {
	cmd, _, err := rootCmd.Find([]string{"groebner"})
	if err != nil || cmd.Name() != "groebner" {
		t.Fatalf("groebner command not found: %v", err)
	}
	for _, want := range []string{"F4", "Buchberger", "probabilistic check, not a proof", "--method"} {
		if !strings.Contains(cmd.Long, want) {
			t.Errorf("groebner help lacks %q", want)
		}
	}
}

// TestAlgebraCLIErrors: an input the program cannot read gives status "error", a one-line message
// and a non-nil error from Execute (exit status 1), and no usage text.
func TestAlgebraCLIErrors(t *testing.T) {
	for _, args := range [][]string{
		{"expand", "(x+"},
		{"factor", "x^^2"},
		{"simplify", "sin(x"},
		{"solve", "x = = 1", "x"},
		{"solve", "x^2 = 1", "2*x"},
		{"limit", "sin(x)/x", "x"},
		{"series", "exp(x)", "x", "0", "many"},
		{"laplace", "exp(-t)", "t"},
		{"gcd", "x+1"},
		{"expand"},
	} {
		run := runAlgebraJSON(t, append(args, "--output", "json")...)
		if run.err == nil || run.obj.Status != "error" || run.obj.Error == "" || strings.Contains(run.obj.Error, "\n") {
			t.Errorf("%v: want status error and an error return, got %s (%v)", args, run.raw, run.err)
		}
		if strings.Contains(run.raw, "Usage:") {
			t.Errorf("%v: usage text on stdout", args)
		}
	}
}

func TestAlgebraCLILeadingMinus(t *testing.T) {
	got := runAlgebraOK(t, "expand", "--output", "json", "--", "-(x+1)^2")
	algebraAgrees(t, got.Result, "-(x+1)^2")
	// Flags may also follow the expression after "--".
	got = runAlgebraOK(t, "expand", "--", "-(x+1)^2", "--output", "json")
	algebraAgrees(t, got.Result, "-x^2-2*x-1")
	got = runAlgebraOK(t, "solve", "--output", "json", "--", "-x^2 + 4 = 0", "x")
	if strings.Join(got.Solutions, ",") != "-2,2" {
		t.Errorf("-x^2 + 4 = 0: %+v", got.Solutions)
	}
	got = runAlgebraOK(t, "diff", "--", "-x^3", "x", "--output", "json")
	algebraAgrees(t, got.Result, "-3*x^2")
}

func TestAlgebraCLITextOutputAndVersion(t *testing.T) {
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	var runErr error
	rootCmd.SetArgs([]string{"expand", "(x+1)^2"})
	out := captureStdoutRepl(t, func() { runErr = rootCmd.Execute() })
	if runErr != nil || strings.TrimSpace(out) != "x^2 + 2*x + 1" {
		t.Errorf("text output: %q %v", out, runErr)
	}
	resetCommandFlags()
	rootCmd.SetArgs([]string{"--version"})
	rootCmd.SetOut(nil)
	out = captureStdoutRepl(t, func() { runErr = rootCmd.Execute() })
	if runErr != nil || strings.TrimSpace(out) != buildVersion() || buildVersion() == "" {
		t.Errorf("--version printed %q (%v), want %q", out, runErr, buildVersion())
	}
}

// e, i and pi are constants; any other identifier, such as par_e, is a symbol.
func TestAlgebraCLIConstantsAndSymbols(t *testing.T) {
	got := runAlgebraOK(t, "expand", "(par_e+e)^2", "--output", "json")
	if !strings.Contains(got.Result, "par_e^2") || *got.Terms != 3 {
		t.Errorf("par_e is a symbol and e a constant: %s", got.Result)
	}
	got = runAlgebraOK(t, "expand", "(x+i)*(x-i)", "--output", "json")
	if got.Result != "x^2 + 1" {
		t.Errorf("i^2 = -1: %s", got.Result)
	}
	got = runAlgebraOK(t, "limit", "sin(pi*x)/x", "x", "0", "--output", "json")
	if got.Result != "pi" {
		t.Errorf("limit sin(pi*x)/x: %s", got.Result)
	}
}
