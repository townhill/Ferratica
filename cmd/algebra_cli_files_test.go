package cmd

import (
	"encoding/json"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"ferratica/internal/f64eval"
	"ferratica/internal/loadbudget"
)

// The casbench throughput bench (bench I) drives the program one process per call on expressions
// far longer than one command-line argument may be (Linux's MAX_ARG_STRLEN is 131072 bytes), so
// they are passed as @path; it differentiates what expand prints, and it times a compiled float64
// evaluation. These tests run the same calls in-process.

// casbenchTree is a random expression tree as bench I builds them: fully parenthesised text over
// x, y, z, a, b, c, 1, 2, 3 with sin, cos, +, - and *, its depth logarithmic in its size.
type casbenchTree struct {
	op          byte // '+', '-', '*', 's' (sin), 'c' (cos), or 0 for a leaf
	atom        string
	left, right *casbenchTree
}

var casbenchTreeAtoms = []string{"x", "y", "z", "a", "b", "c", "1", "2", "3"}

func newCasbenchTree(rng *rand.Rand, leaves int) *casbenchTree {
	if leaves == 1 {
		return &casbenchTree{atom: casbenchTreeAtoms[rng.Intn(len(casbenchTreeAtoms))]}
	}
	k := 1 + rng.Intn(leaves-1)
	n := &casbenchTree{op: "+-*"[rng.Intn(3)], left: newCasbenchTree(rng, k), right: newCasbenchTree(rng, leaves-k)}
	if rng.Intn(4) == 0 {
		return &casbenchTree{op: "sc"[rng.Intn(2)], left: n}
	}
	return n
}

func (n *casbenchTree) write(b *strings.Builder) {
	switch n.op {
	case 0:
		b.WriteString(n.atom)
	case 's', 'c':
		b.WriteString(map[byte]string{'s': "sin(", 'c': "cos("}[n.op])
		n.left.write(b)
		b.WriteByte(')')
	default:
		b.WriteByte('(')
		n.left.write(b)
		b.WriteByte(n.op)
		n.right.write(b)
		b.WriteByte(')')
	}
}

func (n *casbenchTree) text() string {
	var b strings.Builder
	n.write(&b)
	return b.String()
}

// eval is the plain double value of the tree at p, with sin and cos correctly rounded, and a
// first-order bound on its distance from the exact value (running error analysis, unit roundoff
// 2^-53; sin and cos have slope at most 1).
func (n *casbenchTree) eval(p map[string]float64) (v, bound float64) {
	const u = 0x1p-53
	switch n.op {
	case 0:
		if x, ok := p[n.atom]; ok {
			return x, 0
		}
		return float64(n.atom[0] - '0'), 0
	case 's', 'c':
		a, ea := n.left.eval(p)
		if n.op == 's' {
			v = f64eval.Sin(a)
		} else {
			v = f64eval.Cos(a)
		}
		return v, ea + u*math.Abs(v)
	}
	l, el := n.left.eval(p)
	r, er := n.right.eval(p)
	switch n.op {
	case '+':
		v, bound = l+r, el+er
	case '-':
		v, bound = l-r, el+er
	default:
		v, bound = l*r, math.Abs(l)*er+math.Abs(r)*el+el*er
	}
	return v, bound + u*math.Abs(v)
}

var casbenchTreePoint = map[string]float64{"x": 0.37, "y": 0.83, "z": 1.21, "a": 0.9, "b": 1.3, "c": 0.7}

func writeTempText(t *testing.T, name, content string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

// evalfOutput is the object evalf prints.
type evalfOutput struct {
	Input  string `json:"input"`
	Values []struct {
		Re    string `json:"re"`
		Im    string `json:"im"`
		Error string `json:"error"`
	} `json:"values"`
	ElapsedSeconds float64 `json:"elapsed_seconds"`
}

// runEvalf runs `evalf expr --eval-points FILE` in-process and returns the real part of each value.
func runEvalf(t *testing.T, expr string, points []map[string]float64) ([]float64, evalfOutput) {
	t.Helper()
	data, _ := json.Marshal(points)
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs([]string{"evalf", expr, "--eval-points", writeEvalPoints(t, string(data))})
	var runErr error
	raw := captureStdoutRepl(t, func() { runErr = rootCmd.Execute() })
	var out evalfOutput
	if err := json.Unmarshal([]byte(raw), &out); err != nil || runErr != nil {
		t.Fatalf("evalf %s: %v %v\n%.300s", expr, runErr, err, raw)
	}
	values := make([]float64, len(out.Values))
	for i, v := range out.Values {
		if v.Error != "" {
			t.Fatalf("evalf %s: point %d: %s", expr, i, v.Error)
		}
		z := evalTestValue(t, v.Re, v.Im)
		if imag(z) != 0 {
			t.Fatalf("evalf %s: point %d has an imaginary part %v", expr, i, imag(z))
		}
		values[i] = real(z)
	}
	return values, out
}

// TestAlgebraCLIExprFromFile: every expression argument may be @path; "input" echoes @path.
func TestAlgebraCLIExprFromFile(t *testing.T) {
	poly := writeTempText(t, "poly.txt", "(x+1)^2\n")
	got := runAlgebraOK(t, "expand", "@"+poly, "--output", "json")
	if got.Result != "x^2 + 2*x + 1" || string(got.Input) != strconv.Quote("@"+poly) {
		t.Errorf("expand @file: input %s, result %q", got.Input, got.Result)
	}
	got = runAlgebraOK(t, "diff", "@"+poly, "x", "--output", "json")
	algebraAgrees(t, got.Result, "2*(x+1)")
	got = runAlgebraOK(t, "factor", "@"+writeTempText(t, "f.txt", "x^4-1"), "--output", "json")
	if len(got.Factors) != 3 {
		t.Errorf("factor @file: %+v", got.Factors)
	}
	got = runAlgebraOK(t, "simplify", "@"+writeTempText(t, "s.txt", "  sin(x)^2+cos(x)^2  "), "--output", "json")
	if got.Result != "1" {
		t.Errorf("simplify @file: %q", got.Result)
	}
	got = runAlgebraOK(t, "solve", "@"+writeTempText(t, "eq.txt", "x^2 = 4"), "x", "--output", "json")
	if strings.Join(got.Solutions, ",") != "-2,2" {
		t.Errorf("solve @file: %+v", got.Solutions)
	}
	// subs: the rule's value from a file (a=@path), and a whole rule from a file (@path).
	got = runAlgebraOK(t, "subs", "@"+writeTempText(t, "e.txt", "a^2+x"), "a=@"+writeTempText(t, "v.txt", "2*sin(b)"), "--output", "json")
	algebraAgrees(t, got.Result, "4*sin(b)^2+x")
	got = runAlgebraOK(t, "subs", "a^2+x", "@"+writeTempText(t, "rule.txt", "a=2*sin(b)\n"), "--output", "json")
	algebraAgrees(t, got.Result, "4*sin(b)^2+x")
	got = runAlgebraOK(t, "det", "--matrix", "@"+writeTempText(t, "m.txt", "[[a,b],[x,y]]"), "--output", "json")
	algebraAgrees(t, got.Result, "a*y-b*x")
	// An expression after "--" may be a file too.
	got = runAlgebraOK(t, "expand", "--", "@"+writeTempText(t, "neg.txt", "-(x+1)^2"), "--output", "json")
	algebraAgrees(t, got.Result, "-(x+1)^2")

	// integrate and evalf read files the same way.
	integrand := writeTempText(t, "integrand.txt", "x*exp(x)\n")
	outputSyntaxFlag, evalPointsFlag = "json", ""
	t.Cleanup(func() { outputSyntaxFlag = "text" })
	var runErr error
	raw := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"@" + integrand, "x"}) })
	var integrated struct{ Input, Status, Answer string }
	if err := json.Unmarshal([]byte(raw), &integrated); err != nil || runErr != nil || integrated.Status != "antiderivative" || integrated.Input != "x*exp(x)" {
		t.Fatalf("integrate @file: %v %s", runErr, raw)
	}
	values, _ := runEvalf(t, "@"+writeTempText(t, "answer.txt", integrated.Answer), []map[string]float64{{"x": 0.5}})
	if want := (0.5 - 1) * math.Exp(0.5); math.Abs(values[0]-want) > 1e-15 {
		t.Errorf("evalf @file of the antiderivative at 0.5: %v, want %v", values[0], want)
	}
}

// TestAlgebraCLIExprFromStdin: @- reads standard input, once per command.
func TestAlgebraCLIExprFromStdin(t *testing.T) {
	t.Cleanup(func() { rootCmd.SetIn(nil) })
	rootCmd.SetIn(strings.NewReader("x^3\n"))
	got := runAlgebraOK(t, "diff", "@-", "x", "--output", "json")
	algebraAgrees(t, got.Result, "3*x^2")

	rootCmd.SetIn(strings.NewReader("2*sin(b)"))
	got = runAlgebraOK(t, "subs", "a+x", "a=@-", "--output", "json")
	algebraAgrees(t, got.Result, "2*sin(b)+x")

	rootCmd.SetIn(strings.NewReader("a+x"))
	run := runAlgebraJSON(t, "subs", "@-", "a=@-", "--output", "json")
	if run.err == nil || run.obj.Status != "error" || !strings.Contains(run.obj.Error, "only once") {
		t.Errorf("@- twice: %s", run.raw)
	}
}

func TestAlgebraCLIExprFileErrors(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "missing.txt")
	requireInputError(t, "expand", "@"+missing)
	requireInputError(t, "expand", "@")
	requireInputError(t, "expand", "@"+writeTempText(t, "empty.txt", "\n"))
	requireInputError(t, "subs", "x+a", "a=@"+missing)
	requireInputError(t, "det", "--matrix", "@"+missing)
	// A long unreadable expression is not echoed whole in the message.
	text := strings.Repeat("(x+", 50000) + "1"
	run := runAlgebraJSON(t, "expand", "@"+writeTempText(t, "long.txt", text), "--output", "json")
	if run.obj.Status != "error" || len(run.obj.Error) > 1000 {
		t.Errorf("a %d-byte unreadable expression: status %q, a %d-byte message", len(text), run.obj.Status, len(run.obj.Error))
	}
}

// TestAlgebraCLILargeTreeSubsAndEvalf: subs and evalf of the bench's 100,000-leaf tree (over 500
// KB of text) through @path, the time growing about linearly from 1,000 to 100,000 leaves, and
// evalf agreeing with a plain double evaluation, within the rounding error of that evaluation.
func TestAlgebraCLILargeTreeSubsAndEvalf(t *testing.T) {
	rng := rand.New(rand.NewSource(17))
	type timing struct{ subs, evalf float64 }
	times := map[int]timing{}
	for _, leaves := range []int{1000, 10000, 100000} {
		tree := newCasbenchTree(rng, leaves)
		text := tree.text()
		if leaves == 100000 && len(text) < 500000 {
			t.Fatalf("the 100,000-leaf tree has %d bytes of text, want over 500 KB", len(text))
		}
		path := writeTempText(t, "tree.txt", text+"\n")

		started := time.Now()
		got := runAlgebraOK(t, "subs", "@"+path, "a=2*sin(b)", "--output", "json")
		subsTime := time.Since(started).Seconds()
		substituted := writeTempText(t, "subs.txt", got.Result)

		started = time.Now()
		values, _ := runEvalf(t, "@"+path, []map[string]float64{casbenchTreePoint})
		evalfTime := time.Since(started).Seconds()
		times[leaves] = timing{subsTime, evalfTime}

		want, bound := tree.eval(casbenchTreePoint)
		if math.Abs(values[0]-want) > 1e-8*math.Abs(want)+bound {
			t.Errorf("%d leaves: evalf %v, double %v (rounding bound %.2g)", leaves, values[0], want, bound)
		}
		t.Logf("%d leaves, %d bytes: subs %.3fs, evalf %.3fs; evalf %.17g, double %.17g, relative difference %.2g, rounding bound %.2g relative",
			leaves, len(text), subsTime, evalfTime, values[0], want, math.Abs(values[0]-want)/math.Abs(want), bound/math.Abs(want))

		// What subs printed reads back, with a = 2*sin(b).
		point := map[string]float64{}
		for k, v := range casbenchTreePoint {
			point[k] = v
		}
		point["a"] = 2 * f64eval.Sin(point["b"])
		wantSubs, boundSubs := tree.eval(point)
		boundSubs += 4 * math.Abs(wantSubs) * 0x1p-53 // a = 2*sin(b) is itself rounded
		subsValues, _ := runEvalf(t, "@"+substituted, []map[string]float64{casbenchTreePoint})
		if math.Abs(subsValues[0]-wantSubs) > 1e-8*math.Abs(wantSubs)+boundSubs {
			t.Errorf("%d leaves: evalf of the subs result %v, double %v (bound %.2g)", leaves, subsValues[0], wantSubs, boundSubs)
		}
	}
	// Linear growth: ten times the leaves may cost at most about 30 times the time (quadratic
	// growth would be 100 times). A small additive slack absorbs timer and GC noise.
	for _, op := range []string{"subs", "evalf"} {
		pick := func(tm timing) float64 {
			if op == "subs" {
				return tm.subs
			}
			return tm.evalf
		}
		small, large := pick(times[10000]), pick(times[100000])
		if large > 30*small+0.25 {
			t.Errorf("%s: %.3fs at 10,000 leaves but %.3fs at 100,000: not linear", op, small, large)
		}
		if budget := loadbudget.Scale(10 * time.Second).Seconds(); large > budget {
			t.Errorf("%s of 100,000 leaves took %.1fs (budget %.0fs)", op, large, budget)
		}
	}
}

// TestAlgebraCLIExpandResultThroughFile: what expand prints for (x+y+z+w)^32, about 206,000 bytes,
// is read back by evalf from a file.
func TestAlgebraCLIExpandResultThroughFile(t *testing.T) {
	got := runAlgebraOK(t, "expand", "(x+y+z+w)^32", "--output", "json")
	if got.Terms == nil || *got.Terms != 6545 || len(got.Result) < 131072 {
		t.Fatalf("(x+y+z+w)^32: %v terms, %d bytes", got.Terms, len(got.Result))
	}
	point := map[string]float64{"x": 0.37, "y": 0.83, "z": 1.21, "w": 0.9}
	values, _ := runEvalf(t, "@"+writeTempText(t, "expanded.txt", got.Result), []map[string]float64{point})
	want := math.Pow(0.37+0.83+1.21+0.9, 32)
	if math.Abs(values[0]-want) > 1e-12*want {
		t.Errorf("evalf of the expansion: %v, want %v", values[0], want)
	}
}

// TestAlgebraCLIDiffGeneralPower: d(f^g) = f^g*(g'*log(f) + g*f'/f), with the special cases that
// bring in no log and no division they do not need.
func TestAlgebraCLIDiffGeneralPower(t *testing.T) {
	for _, tc := range []struct {
		expr, want   string
		noLog, noDiv bool
	}{
		{"x^y", "y*x^(y-1)", true, true},
		{"z^x", "z^x*log(z)", false, true},
		{"e^(x^2)", "2*x*exp(x^2)", true, true},
		{"2^(3*x)", "3*log(2)*2^(3*x)", false, true},
		{"x^x", "x^x*(log(x)+1)", false, false},
		{"(x^2+1)^sin(x)", "(x^2+1)^sin(x)*(cos(x)*log(x^2+1) + 2*x*sin(x)/(x^2+1))", false, false},
		{"(x^y)^3", "3*y*x^(3*y-1)", true, true},
		{"x^(a+b)", "(a+b)*x^(a+b-1)", true, true},
		{"x^pi", "pi*x^(pi-1)", true, true},
		{"a^b", "0", true, true},
		{"sin(x)^x*x^2", "sin(x)^x*(log(sin(x)) + x*cos(x)/sin(x))*x^2 + 2*x*sin(x)^x", false, false},
	} {
		got := runAlgebraOK(t, "diff", tc.expr, "x", "--output", "json")
		algebraAgrees(t, got.Result, tc.want)
		if tc.noLog && strings.Contains(got.Result, "log") {
			t.Errorf("diff %s: an unneeded log in %s", tc.expr, got.Result)
		}
		if tc.noDiv && strings.Contains(got.Result, "/") {
			t.Errorf("diff %s: an unneeded division in %s", tc.expr, got.Result)
		}
	}
	requireUnsupported(t, "diff", "lambertw(x,2)^x", "x") // a base with no derivative
	requireInputError(t, "diff", "x^", "x")
	requireInputError(t, "diff", "x^y", "2*x")
}

// TestAlgebraCLIDiffExpandedPowerSum is bench I's case: expand (x^y+y^z+z^x)^50, which prints
// factors such as (x^y)^49*(z^x)^2, then diff of that text in x, read back by evalf at (1.1, 0.7,
// 1.3) and compared with the derivative of the unexpanded power and with a central difference.
func TestAlgebraCLIDiffExpandedPowerSum(t *testing.T) {
	expanded := runAlgebraOK(t, "expand", "(x^y+y^z+z^x)^50", "--output", "json")
	if expanded.Terms == nil || *expanded.Terms != 1326 || !strings.Contains(expanded.Result, "(x^y)^49*(z^x)") {
		t.Fatalf("(x^y+y^z+z^x)^50: %v terms: %.200s", expanded.Terms, expanded.Result)
	}
	started := time.Now()
	got := runAlgebraOK(t, "diff", "@"+writeTempText(t, "expanded.txt", expanded.Result), "x", "--output", "json")
	if elapsed := time.Since(started); elapsed > loadbudget.Scale(time.Second) {
		t.Errorf("diff of the expansion took %v", elapsed)
	}
	x, y, z := 1.1, 0.7, 1.3
	values, _ := runEvalf(t, "@"+writeTempText(t, "derivative.txt", got.Result), []map[string]float64{{"x": x, "y": y, "z": z}})
	s := math.Pow(x, y) + math.Pow(y, z) + math.Pow(z, x)
	exact := 50 * math.Pow(s, 49) * (y*math.Pow(x, y-1) + math.Pow(z, x)*math.Log(z))
	f := func(x float64) float64 { return math.Pow(math.Pow(x, y)+math.Pow(y, z)+math.Pow(z, x), 50) }
	const h = 1e-6
	central := (f(x+h) - f(x-h)) / (2 * h)
	if math.Abs(values[0]-exact) > 1e-12*math.Abs(exact) || math.Abs(values[0]-central) > 1e-5*math.Abs(central) {
		t.Errorf("derivative at (1.1, 0.7, 1.3): %v; exact %v, central difference %v", values[0], exact, central)
	}
}

// compileOutput is the object compile prints.
type compileOutput struct {
	Status         string            `json:"status"`
	Result         string            `json:"result"`
	Error          string            `json:"error"`
	Values         []json.RawMessage `json:"values"`
	CompileSeconds *float64          `json:"compile_seconds"`
	EvalSeconds    *float64          `json:"eval_seconds"`
	ElapsedSeconds float64           `json:"elapsed_seconds"`
	Version        string            `json:"version"`
}

func runCompile(t *testing.T, args ...string) (compileOutput, algebraRun) {
	t.Helper()
	run := runAlgebraJSON(t, append([]string{"compile"}, append(args, "--output", "json")...)...)
	var out compileOutput
	if err := json.Unmarshal([]byte(run.raw), &out); err != nil {
		t.Fatalf("compile %v: %v", args, err)
	}
	return out, run
}

// TestAlgebraCLICompileTrees is bench I's code generation case: the trees of 1,000 and 10,000
// leaves compiled once and called at 1,000 points, each value the plain double evaluation of the
// tree bit for bit, printed so that it reads back as the same float64.
func TestAlgebraCLICompileTrees(t *testing.T) {
	vars := []string{"x", "y", "z", "a", "b", "c"}
	rng := rand.New(rand.NewSource(5))
	points := make([][]float64, 1000)
	points[0] = []float64{0.37, 0.83, 1.21, 0.9, 1.3, 0.7}
	for i := 1; i < len(points); i++ {
		points[i] = make([]float64, len(vars))
		for j := range vars {
			points[i][j] = rng.Float64()*4 - 2
		}
	}
	data, _ := json.Marshal(points)
	pointsPath := writeTempText(t, "points.json", string(data))
	for _, leaves := range []int{1000, 10000} {
		tree := newCasbenchTree(rng, leaves)
		got, run := runCompile(t, "@"+writeTempText(t, "tree.txt", tree.text()), "--vars", strings.Join(vars, ","), "--points", pointsPath)
		if run.err != nil || got.Status != "ok" || len(got.Values) != len(points) {
			t.Fatalf("%d leaves: %.300s", leaves, run.raw)
		}
		if got.CompileSeconds == nil || got.EvalSeconds == nil || *got.EvalSeconds > got.ElapsedSeconds {
			t.Errorf("%d leaves: compile_seconds %v, eval_seconds %v, elapsed %v", leaves, got.CompileSeconds, got.EvalSeconds, got.ElapsedSeconds)
		}
		for i, p := range points {
			binding := map[string]float64{}
			for j, v := range vars {
				binding[v] = p[j]
			}
			want, _ := tree.eval(binding)
			var value *float64
			if err := json.Unmarshal(got.Values[i], &value); err != nil {
				t.Fatalf("value %d: %v", i, err)
			}
			if value == nil || *value != want {
				t.Fatalf("%d leaves, point %d: %s, want %.17g", leaves, i, got.Values[i], want)
			}
		}
		t.Logf("%d leaves: compile %.4fs, 1,000 calls %.4fs", leaves, *got.CompileSeconds, *got.EvalSeconds)
	}
}

func TestAlgebraCLICompileValuesAndErrors(t *testing.T) {
	points := writeTempText(t, "p.json", "[[2], [0], [-1], [0.25]]")
	got, run := runCompile(t, "1/x + sqrt(x)", "--vars", "x", "--points", points)
	if run.err != nil || got.Status != "ok" {
		t.Fatalf("%s", run.raw)
	}
	var texts []string
	for _, v := range got.Values {
		texts = append(texts, string(v))
	}
	want := []string{strconv.FormatFloat(0.5+math.Sqrt(2), 'g', 17, 64), "null", "null", "4.5"}
	if strings.Join(texts, " ") != strings.Join(want, " ") || got.Result != "["+strings.Join(want, ", ")+"]" {
		t.Errorf("values %v, result %q; want %v", texts, got.Result, want)
	}
	// Two variables in the order of --vars; the constants pi and e.
	got, _ = runCompile(t, "x - 2*y + pi*0 + e^0", "--vars", "y,x", "--points", writeTempText(t, "q.json", "[[1, 5]]"))
	if len(got.Values) != 1 || string(got.Values[0]) != "4" {
		t.Errorf("--vars y,x at [1, 5]: %s", got.Values)
	}

	// A value that only an intermediate overflow or underflow would lose: sech(720) = 2e^-720 is
	// a subnormal 4.06e-313 although cosh(720) overflows, and its log is ln 2 - 720.
	got, run = runCompile(t, "sech(x)", "--vars", "x", "--points", writeTempText(t, "h.json", "[[720], [-720]]"))
	var sech []float64
	if err := json.Unmarshal([]byte(got.Result), &sech); err != nil || len(sech) != 2 || !(sech[0] > 4.06e-313 && sech[0] < 4.07e-313) || sech[1] != sech[0] {
		t.Errorf("sech at 720 and -720: %s", run.raw)
	}
	// The subnormal carries about 36 significant bits (spacing 4.9e-324), so its log is within
	// 1.2e-11 of ln 2 - 720.
	got, run = runCompile(t, "log(sech(x))", "--vars", "x", "--points", writeTempText(t, "h1.json", "[[720]]"))
	var logSech []float64
	if err := json.Unmarshal([]byte(got.Result), &logSech); err != nil || len(logSech) != 1 || math.Abs(logSech[0]-(math.Ln2-720)) > 1.2e-11 {
		t.Errorf("log(sech(720)): %s, want ln 2 - 720", run.raw)
	}

	// A value that is not real stays missing through ^ (math.Pow(NaN, 0) would be 1).
	got, run = runCompile(t, "sqrt(x)^0 + 1^log(x)", "--vars", "x", "--points", writeTempText(t, "n.json", "[[-1], [4]]"))
	if got.Result != "[null, 2]" {
		t.Errorf("sqrt(x)^0 + 1^log(x) at -1 and 4: %s", run.raw)
	}

	// Declined: functions that evalf has not either, and the imaginary unit.
	for _, expr := range []string{"AiryAi(x)", "x + i", "gamma(1/2, x)"} {
		requireUnsupported(t, "compile", expr, "--vars", "x", "--points", points)
	}
	// Input errors.
	requireInputError(t, "compile", "x + q", "--vars", "x", "--points", points)
	requireInputError(t, "compile", "x + y", "--vars", "x,y", "--points", points) // points of one coordinate
	requireInputError(t, "compile", "x", "--vars", "x")
	requireInputError(t, "compile", "x", "--vars", "x,x", "--points", points)
	requireInputError(t, "compile", "x", "--vars", "x", "--points", writeTempText(t, "bad.json", `[["a"]]`))
	requireInputError(t, "compile", "x", "--vars", "x", "--points", writeTempText(t, "nul.json", `[[null]]`))
	requireInputError(t, "compile", "(x+", "--vars", "x", "--points", points)
}

// TestAlgebraCLIExprFileHelp: the root help and every command that reads expressions document @path.
func TestAlgebraCLIExprFileHelp(t *testing.T) {
	if !strings.Contains(rootCmd.Long, "@path") || !strings.Contains(rootCmd.Long, "@-") || !strings.Contains(rootCmd.Long, "compile") {
		t.Errorf("the root help does not document @path, @- and compile")
	}
	for _, c := range rootCmd.Commands() {
		switch c.Name() {
		case "repl", "demo", "help", "completion", "commands", "run": // take no expression
			continue
		}
		if !strings.Contains(c.Long, "@path") {
			t.Errorf("%s --help does not document @path", c.Name())
		}
	}
	c, _, _ := rootCmd.Find([]string{"compile"})
	if !strings.Contains(c.Long, "bytecode") || c.Flags().Lookup("vars") == nil || c.Flags().Lookup("points") == nil {
		t.Errorf("compile --help names its compiled form and its flags: %s", c.Long)
	}
}
