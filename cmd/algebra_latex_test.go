package cmd

import (
	"encoding/json"
	"os"
	"os/exec"
	"reflect"
	"sort"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The _latex fields of the algebra subcommands (algebra_latex.go).

// latexObject runs a subcommand with --output json and returns the object as a client decodes it.
func latexObject(t *testing.T, args ...string) (map[string]any, string) {
	t.Helper()
	raw := latexRaw(t, args...)
	var obj map[string]any
	if err := json.Unmarshal([]byte(raw), &obj); err != nil {
		t.Fatalf("%v: the output is not one JSON object: %v\n%s", args, err, raw)
	}
	checkLaTeXFields(t, strings.Join(args, " "), obj)
	return obj, raw
}

// latexRaw runs a subcommand with --output json and returns the line it printed.
func latexRaw(t *testing.T, args ...string) string {
	t.Helper()
	registerCatalogue()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(append(append([]string(nil), args...), "--output", "json"))
	raw := captureStdoutRepl(t, func() { _ = rootCmd.Execute() })
	if strings.Count(strings.TrimSpace(raw), "\n") != 0 {
		t.Fatalf("%v: the JSON object is not on one line:\n%s", args, raw)
	}
	return raw
}

// checkLaTeXFields checks what holds for every object: a _latex field has a partner of the same
// shape, and every string in it is bare LaTeX, with no delimiters around it and no mark of a node
// the printer could not write.
func checkLaTeXFields(t *testing.T, where string, obj map[string]any) {
	t.Helper()
	for key, value := range obj {
		switch v := value.(type) {
		case map[string]any:
			if !strings.HasSuffix(key, "_latex") {
				checkLaTeXFields(t, where+" "+key, v)
			}
		case []any:
			for _, item := range v {
				if m, ok := item.(map[string]any); ok && !strings.HasSuffix(key, "_latex") {
					checkLaTeXFields(t, where+" "+key, m)
				}
			}
		}
		if !strings.HasSuffix(key, "_latex") {
			continue
		}
		name := strings.TrimSuffix(key, "_latex")
		if name == "answer" {
			continue // integrate's own field
		}
		partner, found := obj[name]
		if !found {
			t.Errorf("%s: %s has no partner %s", where, key, name)
			continue
		}
		checkLaTeXShape(t, where+" "+key, partner, value)
	}
}

func checkLaTeXShape(t *testing.T, where string, text, latex any) {
	t.Helper()
	switch l := latex.(type) {
	case string:
		s, ok := text.(string)
		if !ok {
			t.Errorf("%s: LaTeX string %q for %v", where, l, text)
			return
		}
		if (s == "") != (l == "") {
			t.Errorf("%s: %q has the LaTeX %q", where, s, l)
		}
		trimmed := strings.TrimSpace(l)
		for _, mark := range []string{"$", `\(`, `\[`, `\)`, `\]`} {
			if strings.HasPrefix(trimmed, mark) || strings.HasSuffix(trimmed, mark) {
				t.Errorf("%s: %q has a math delimiter", where, l)
			}
		}
		if strings.Contains(l, "?") || strings.Contains(l, "\n") || strings.Contains(l, "List") {
			t.Errorf("%s: %q is not finished LaTeX", where, l)
		}
	case []any:
		s, ok := text.([]any)
		if !ok || len(s) != len(l) {
			t.Errorf("%s: %v does not have the shape of %v", where, latex, text)
			return
		}
		for i := range l {
			checkLaTeXShape(t, where, s[i], l[i])
		}
	case map[string]any:
		s, ok := text.(map[string]any)
		if !ok || len(s) != len(l) {
			t.Errorf("%s: %v does not have the shape of %v", where, latex, text)
			return
		}
		for k := range l {
			checkLaTeXShape(t, where, s[k], l[k])
		}
	default:
		t.Errorf("%s: unexpected value %v", where, latex)
	}
}

func stringList(v any) []string {
	items, _ := v.([]any)
	out := make([]string, len(items))
	for i, it := range items {
		out[i], _ = it.(string)
	}
	return out
}

// latexSubcommandCases has at least one successful result of every subcommand that gets LaTeX,
// with the LaTeX of its "result".
var latexSubcommandCases = []struct {
	args []string
	want string
}{
	{[]string{"apart", "x/(x^2-1)", "x"}, `\frac{1}{2 \cdot (x - 1)} + \frac{1}{2 \cdot (x + 1)}`},
	{[]string{"charpoly", "--matrix", "[[a,b],[c,d]]"}, `a \cdot d - a \cdot \lambda - b \cdot c - d \cdot \lambda + \lambda^{2}`},
	{[]string{"defint", "1/x", "x", "1", "2"}, `\log\left(2\right)`},
	{[]string{"det", "--matrix", "[[a,b],[c,x]]"}, `a \cdot x - b \cdot c`},
	{[]string{"diff", "x*sin(x)", "x"}, `\sin\left(x\right) + x \cdot \cos\left(x\right)`},
	{[]string{"critical", "x^2+y^2-2*x", "--vars", "x,y"}, `\left[\left[1, 0\right]\right]`},
	{[]string{"diff", "f(x)*g(x,y)", "x"}, `f'\left(x\right) \cdot g\left(x, y\right) + f\left(x\right) \cdot g^{(1,0)}\left(x, y\right)`},
	{[]string{"diff", "f(x)^2", "x^2"}, `2 \cdot (f'\left(x\right))^{2} + 2 \cdot f\left(x\right) \cdot f''\left(x\right)`},
	{[]string{"diff", "[x^2, x]", "x"}, `\left[2 \cdot x, 1\right]`},
	{[]string{"diff", "[[x^2, x], [1, y]]", "x"}, `\begin{bmatrix}2 \cdot x & 1 \\ 0 & 0\end{bmatrix}`},
	{[]string{"gradient", "x^2*y", "--vars", "x,y"}, `\begin{bmatrix}2 \cdot x \cdot y & x^{2}\end{bmatrix}`},
	{[]string{"hessian", "x^2*y", "--vars", "x,y"}, `\begin{bmatrix}2 \cdot y & 2 \cdot x \\ 2 \cdot x & 0\end{bmatrix}`},
	{[]string{"jacobian", "[x*y, x^2+y]", "--vars", "x,y"}, `\begin{bmatrix}y & x \\ 2 \cdot x & 1\end{bmatrix}`},
	{[]string{"diophantine", "3", "5", "1"}, `\left[2 + 5 \cdot k, -1 - 3 \cdot k\right]`},
	{[]string{"discriminant", "x^2+b*x+c", "x"}, `b^{2} - 4 \cdot c`},
	{[]string{"dsolve", "y' = t", "y", "t"}, `C_{1} + \frac{1}{2} \cdot t^{2}`},
	{[]string{"matrixexp", "--matrix", "[[0,1],[-1,0]]"}, `\begin{bmatrix}\cos\left(t\right) & \sin\left(t\right) \\ -\sin\left(t\right) & \cos\left(t\right)\end{bmatrix}`},
	{[]string{"eigenvalues", "--matrix", "[[2,0],[0,3]]"}, `\left[2, 3\right]`},
	{[]string{"eigenvectors", "--matrix", "[[-3,2],[2,-3]]"}, `\left[\left[-5, 1, \left[\left[-1, 1\right]\right]\right], \left[-1, 1, \left[\left[1, 1\right]\right]\right]\right]`},
	{[]string{"expand", "(a-1/2)^2*(b+1)"}, `a^{2} \cdot b + a^{2} - a \cdot b - a + \frac{1}{4} \cdot b + \frac{1}{4}`},
	{[]string{"factor", "12*k^3-5*k^2-6*k-1"}, `(3 \cdot k + 1) \cdot (4 \cdot k + 1) \cdot (k - 1)`},
	{[]string{"factorint", "360"}, `2^{3} \cdot 3^{2} \cdot 5`},
	{[]string{"gcd", "(x^2-1)*(x+2)", "(x+1)*(x+2)^2"}, `x^{2} + 3 \cdot x + 2`},
	{[]string{"groebner", "x^2+y^2-2", "x-y", "--vars", "x,y"}, `\left[x - y, y^{2} - 1\right]`},
	{[]string{"hilbert", "1/(t^2+1)", "t", "x"}, `\frac{-x}{x^{2} + 1}`},
	{[]string{"ilaplace", "1/(s^2+1)", "s", "t"}, `\sin\left(t\right)`},
	{[]string{"inverse", "--matrix", "[[1,2],[3,4]]"}, `\begin{bmatrix}-2 & 1 \\ \frac{3}{2} & \frac{-1}{2}\end{bmatrix}`},
	{[]string{"iztrans", "z/(z-2)", "z", "n"}, `2^{n}`},
	{[]string{"jordan", "--matrix", "[[3,1],[-1,1]]"}, `\left[\begin{bmatrix}1 & 1 \\ -1 & 0\end{bmatrix}, \begin{bmatrix}2 & 1 \\ 0 & 2\end{bmatrix}\right]`},
	{[]string{"orthogonalize", "--matrix", "[[3,4],[0,1]]"}, `\left[\left[\frac{3}{5}, \frac{4}{5}\right], \left[\frac{-4}{5}, \frac{3}{5}\right]\right]`},
	{[]string{"qr", "--matrix", "[[3,1],[4,3]]"}, `\left[\begin{bmatrix}\frac{3}{5} & \frac{-4}{5} \\ \frac{4}{5} & \frac{3}{5}\end{bmatrix}, \begin{bmatrix}5 & 3 \\ 0 & 1\end{bmatrix}\right]`},
	{[]string{"laplace", "exp(-2*t)*sin(3*t)", "t", "s"}, `\frac{3}{s^{2} + 4 \cdot s + 13}`},
	{[]string{"limit", "sin(x)/x", "x", "0"}, `1`},
	{[]string{"linsolve", "--matrix", "[[1,2],[3,4]]", "--rhs", "[3,1]"}, `\left[-5, 4\right]`},
	{[]string{"maximize", "x/(x^2+1)", "--vars", "x"}, `\frac{1}{2}`},
	{[]string{"minimize", "x*log(x)", "--vars", "x"}, `-e^{-1}`},
	{[]string{"nullspace", "--matrix", "[[1,2,3],[4,5,6]]"}, `\left[\left[1, -2, 1\right]\right]`},
	{[]string{"resultant", "x^2+a*x+1", "x^2+b*x+1", "x"}, `a^{2} - 2 \cdot a \cdot b + b^{2}`},
	{[]string{"rref", "--matrix", "[[1,2,3],[4,5,6]]"}, `\begin{bmatrix}1 & 0 & -1 \\ 0 & 1 & 2\end{bmatrix}`},
	{[]string{"series", "cos(x)", "x", "0", "6"}, `1 - \frac{1}{2} \cdot x^{2} + \frac{1}{24} \cdot x^{4} - \frac{1}{720} \cdot x^{6}`},
	{[]string{"simplify", "(x^2-1)/(x-1)"}, `x + 1`},
	{[]string{"rsolve", "a(n+2)=4*a(n+1)-4*a(n)", "a", "n"}, `2^{n} \cdot (C_{1} + C_{2} \cdot n)`},
	{[]string{"solve", "x^2=1", "x"}, `\left[-1, 1\right]`},
	{[]string{"subs", "x^2+a", "a=2*sin(b)"}, `x^{2} + 2 \cdot \sin\left(b\right)`},
	{[]string{"sum", "k^2", "k", "1", "n"}, `\frac{1}{3} \cdot n^{3} + \frac{1}{2} \cdot n^{2} + \frac{1}{6} \cdot n`},
	{[]string{"trigsimp", "2*sin(x)*cos(x)"}, `\sin\left(2 \cdot x\right)`},
	{[]string{"multint", "x*y", "x", "0", "y", "y", "0", "a"}, `\frac{1}{8} \cdot a^{4}`},
	{[]string{"ztrans", "2^n", "n", "z"}, `\frac{z}{z - 2}`},
}

// TestAlgebraLaTeXEverySubcommand: every subcommand is either one that gets LaTeX, and then has a
// case here, or one named below with the reason it does not. A subcommand added later fails this
// test until it is put in one of the two lists.
func TestAlgebraLaTeXEverySubcommand(t *testing.T) {
	without := map[string]string{
		"call":       "prints what the REPL prints, which is not always an expression; only the definite and iterated integrals have LaTeX",
		"compile":    "a list of float64 values",
		"nsolve":     "decimal numbers",
		"nintegrate": "a decimal number",
		"ndsolve":    "decimal numbers",
		"evalf":      "decimal numbers, in an object of its own",
		"integrate":  "has answer_latex",
		"repl":       "interactive",
		"run":        "a program: the LaTeX is that of its commands",
		"demo":       "not an operation",
		"completion": "not an operation",
		"help":       "not an operation",
		"commands":   "not an operation",
	}
	registerCatalogue()
	covered := map[string]bool{}
	cases := append(latexSubcommandCases[:len(latexSubcommandCases):len(latexSubcommandCases)], struct {
		args []string
		want string
	}{[]string{"fit", "a+b*x", "--vars", "x", "--parameters", "a,b", "--exact", "--data", writeTempText(t, "points.json", "[[0,1],[1,3],[2,4]]")},
		`\frac{7}{6} + \frac{3}{2} \cdot x`})
	for _, tc := range cases {
		covered[tc.args[0]] = true
		obj, _ := latexObject(t, tc.args...)
		if obj["status"] != "ok" {
			t.Errorf("%v: status %v, %v", tc.args, obj["status"], obj["error"])
			continue
		}
		if got := obj["result_latex"]; got != tc.want {
			t.Errorf("%v: result %q has result_latex %q, want %q", tc.args, obj["result"], got, tc.want)
		}
	}
	for _, c := range rootCmd.Commands() {
		name := c.Name()
		switch {
		case c.Hidden:
			if latexCommands[name] {
				t.Errorf("the hidden catalogue command %s is in latexCommands", name)
			}
		case latexCommands[name] && without[name] != "":
			t.Errorf("%s is in both lists", name)
		case latexCommands[name]:
			if !covered[name] {
				t.Errorf("%s gets LaTeX and has no case here", name)
			}
		case without[name] == "":
			t.Errorf("the subcommand %s is neither in latexCommands nor listed here as one without LaTeX", name)
		}
	}
	for name := range latexCommands {
		if c, _, err := rootCmd.Find([]string{name}); err != nil || c.Name() != name {
			t.Errorf("latexCommands names %s, which is not a subcommand", name)
		}
	}
}

// TestAlgebraLaTeXSolutions: "solutions_latex" is parallel to "solutions", entry by entry.
func TestAlgebraLaTeXSolutions(t *testing.T) {
	obj, _ := latexObject(t, "solve", "a*x^2+b*x+c=0", "x")
	want := []string{
		`\frac{-b + \sqrt{-4 \cdot a \cdot c + b^{2}}}{2 \cdot a}`,
		`\frac{-b - \sqrt{-4 \cdot a \cdot c + b^{2}}}{2 \cdot a}`,
	}
	if got := stringList(obj["solutions_latex"]); !reflect.DeepEqual(got, want) {
		t.Errorf("solutions_latex = %q, want %q", got, want)
	}
	if got := stringList(obj["solutions"]); len(got) != 2 || got[0] != "(-b + sqrt(-4*a*c + b^2))/(2*a)" {
		t.Errorf("solutions = %q changed", got)
	}
	if got, want := obj["result_latex"], `\left[`+want[0]+` \quad \left(a \neq 0\right), `+want[1]+` \quad \left(a \neq 0\right)\right]`; got != want {
		t.Errorf("result_latex = %q, want %q", got, want)
	}

	// Complex roots, as solve writes them, and a cube root.
	obj, _ = latexObject(t, "solve", "x^3-2=0", "x")
	want = []string{`\frac{-1 + \sqrt{-3}}{2} \cdot \sqrt[3]{2}`, `\frac{-1 - \sqrt{-3}}{2} \cdot \sqrt[3]{2}`, `\sqrt[3]{2}`}
	if got := stringList(obj["solutions_latex"]); !reflect.DeepEqual(got, want) {
		t.Errorf("solutions_latex = %q, want %q", got, want)
	}

	// No solution: the empty list, in both forms.
	obj, _ = latexObject(t, "solve", "exp(x)=0", "x")
	if got, ok := obj["solutions_latex"].([]any); !ok || len(got) != 0 || obj["result_latex"] != `\left[\,\right]` {
		t.Errorf("no solution: solutions_latex %v, result_latex %q", obj["solutions_latex"], obj["result_latex"])
	}
}

// TestAlgebraLaTeXGeneralSolution: the integer parameter keeps its name, pi is \pi, and a
// condition stands beside its solution in "result" and alone in "conditions_latex".
func TestAlgebraLaTeXGeneralSolution(t *testing.T) {
	obj, _ := latexObject(t, "solve", "cos(x)=1/2", "x")
	want := []string{`2 \cdot n \cdot \pi + \frac{1}{3} \cdot \pi`, `2 \cdot n \cdot \pi - \frac{1}{3} \cdot \pi`}
	if got := stringList(obj["solutions_latex"]); !reflect.DeepEqual(got, want) {
		t.Errorf("solutions_latex = %q, want %q", got, want)
	}
	if got := stringList(obj["parameters_latex"]); !reflect.DeepEqual(got, []string{"n"}) {
		t.Errorf("parameters_latex = %q", got)
	}
	if got := stringList(obj["parameters"]); !reflect.DeepEqual(got, []string{"n"}) {
		t.Errorf("parameters = %q changed", got)
	}
	if _, found := obj["conditions_latex"]; found {
		t.Errorf("conditions_latex without conditions: %v", obj["conditions_latex"])
	}

	obj, _ = latexObject(t, "solve", "sin(x)/x = 0", "x")
	if got, want := stringList(obj["conditions_latex"]), []string{`n \neq 0`, ""}; !reflect.DeepEqual(got, want) {
		t.Errorf("conditions_latex = %q, want %q", got, want)
	}
	if got, want := obj["result_latex"], `\left[2 \cdot n \cdot \pi \quad \left(n \neq 0\right), 2 \cdot n \cdot \pi + \pi\right]`; got != want {
		t.Errorf("result_latex = %q, want %q", got, want)
	}
	if got := obj["result"]; got != "[2*n*pi (n != 0), 2*n*pi + pi]" {
		t.Errorf("result = %q changed", got)
	}
}

// TestAlgebraLaTeXSystems: solutions of a system are objects by unknown, and so is their LaTeX;
// infinitely many solutions are a particular solution plus multiples of a basis.
func TestAlgebraLaTeXSystems(t *testing.T) {
	obj, raw := latexObject(t, "solve", "a*x - b*x*y = 0", "d*x*y - c*y = 0", "--vars", "x,y")
	if !strings.Contains(raw, `"solutions_latex":[{"x":"\\frac{c}{d}","y":"\\frac{a}{b}"},{"x":"0","y":"0"}]`) {
		t.Errorf("solutions_latex of a system: %s", raw)
	}
	if got, want := stringList(obj["conditions_latex"]), []string{`a \neq 0`, `b \neq 0`, `c \neq 0`, `d \neq 0`}; !reflect.DeepEqual(got, want) {
		t.Errorf("conditions_latex = %q", got)
	}
	if got, want := obj["result_latex"], `\left[\left[\frac{c}{d}, \frac{a}{b}\right], \left[0, 0\right]\right]`; got != want {
		t.Errorf("result_latex = %q, want %q", got, want)
	}

	obj, raw = latexObject(t, "solve", "x + y = 3", "2*x + 2*y = 6", "--vars", "x,y")
	if got, want := obj["result_latex"], `\left[3, 0\right] + c_{1} \cdot \left[-1, 1\right]`; got != want {
		t.Errorf("result_latex = %q, want %q", got, want)
	}
	if !strings.Contains(raw, `"particular_latex":{"x":"3","y":"0"}`) || !strings.Contains(raw, `"basis_latex":[{"x":"-1","y":"1"}]`) {
		t.Errorf("particular_latex and basis_latex: %s", raw)
	}

	obj, _ = latexObject(t, "linsolve", "--matrix", "[[1,2],[2,4]]", "--rhs", "[3,6]")
	if got, want := obj["result_latex"], `\left[3, 0\right] + c_{1} \cdot \left[-2, 1\right]`; got != want {
		t.Errorf("linsolve result_latex = %q, want %q", got, want)
	}
	obj, _ = latexObject(t, "linsolve", "--matrix", "[[1,2],[2,4]]", "--rhs", "[c1,2*c1]")
	if got, want := obj["result_latex"], `\left[c_{1}, 0\right] + c_{2} \cdot \left[-2, 1\right]`; got != want {
		t.Errorf("linsolve result_latex = %q, want %q", got, want)
	}
	if got := stringList(obj["constants_latex"]); !reflect.DeepEqual(got, []string{"c_{2}"}) {
		t.Errorf("linsolve constants_latex = %q", got)
	}
	// Families: one list of free unknowns and one of conditions for each solution.
	_, raw = latexObject(t, "solve", "x*y = z", "--vars", "x,y,z")
	for _, want := range []string{
		`"solutions_latex":[{"x":"\\frac{z}{y}","y":"y","z":"z"},{"x":"x","y":"0","z":"0"}]`,
		`"free_latex":[["y","z"],["x"]]`, `"solution_conditions_latex":[["y \\neq 0"],[]]`,
	} {
		if !strings.Contains(raw, want) {
			t.Errorf("no %s in %s", want, raw)
		}
	}
	obj, _ = latexObject(t, "linsolve", "--matrix", "[[1,2],[2,4]]", "--rhs", "[3,7]")
	if got := obj["result_latex"]; got != `\left[\,\right]` || obj["consistent"] != false {
		t.Errorf("inconsistent system: result_latex %q", got)
	}
}

// TestAlgebraLaTeXEigenvaluesAndBases covers the list of eigenvalues (complex ones as solve writes
// them), the eigenspaces, a Groebner basis and a null space.
func TestAlgebraLaTeXEigenvaluesAndBases(t *testing.T) {
	obj, _ := latexObject(t, "eigenvalues", "--matrix", "[[0,1],[-1,0]]")
	if got, want := stringList(obj["solutions_latex"]), []string{`-\sqrt{-1}`, `\sqrt{-1}`}; !reflect.DeepEqual(got, want) {
		t.Errorf("eigenvalues solutions_latex = %q, want %q", got, want)
	}
	obj, _ = latexObject(t, "eigenvalues", "--matrix", "[[a,b],[c,x]]")
	if got := stringList(obj["solutions_latex"]); len(got) != 2 || got[0] != `\frac{a + x + \sqrt{a^{2} - 2 \cdot a \cdot x + 4 \cdot b \cdot c + x^{2}}}{2}` {
		t.Errorf("symbolic eigenvalues: %q", got)
	}

	_, raw := latexObject(t, "eigenvectors", "--matrix", "[[a,1],[0,b]]")
	for _, want := range []string{
		`"eigenvalue":"b","multiplicity":1,"geometric_multiplicity":1,"basis":[["-1/(a - b)","1"]],"eigenvalue_latex":"b","basis_latex":[["\\frac{-1}{a - b}","1"]]`,
		`"conditions_latex":["a - b \\neq 0"]`,
	} {
		if !strings.Contains(raw, want) {
			t.Errorf("eigenvectors: no %s in %s", want, raw)
		}
	}

	obj, _ = latexObject(t, "groebner", "x*y-1", "x^2-y", "--vars", "x,y", "--order", "lex")
	if got, want := stringList(obj["basis_latex"]), []string{`y^{3} - 1`, `x - y^{2}`}; !reflect.DeepEqual(got, want) {
		t.Errorf("basis_latex = %q, want %q", got, want)
	}
	if got, want := stringList(obj["basis"]), []string{"y^3 - 1", "x - y^2"}; !reflect.DeepEqual(got, want) {
		t.Errorf("basis = %q changed", got)
	}

	_, raw = latexObject(t, "nullspace", "--matrix", "[[1,2,3],[4,5,6]]")
	if !strings.Contains(raw, `"basis_latex":[["1","-2","1"]]`) {
		t.Errorf("nullspace: %s", raw)
	}
	obj, raw = latexObject(t, "nullspace", "--matrix", "[[1,0],[0,1]]")
	if !strings.Contains(raw, `"basis_latex":[]`) || obj["result_latex"] != `\left[\,\right]` {
		t.Errorf("trivial null space: %s", raw)
	}

	_, raw = latexObject(t, "inverse", "--matrix", "[[a,b],[c,d]]")
	for _, want := range []string{
		`"matrix_latex":[["\\frac{d}{a \\cdot d - b \\cdot c}","\\frac{-b}{a \\cdot d - b \\cdot c}"],["\\frac{-c}{a \\cdot d - b \\cdot c}","\\frac{a}{a \\cdot d - b \\cdot c}"]]`,
		`"determinant_latex":"a \\cdot d - b \\cdot c"`,
	} {
		if !strings.Contains(raw, want) {
			t.Errorf("inverse: no %s in %s", want, raw)
		}
	}
	_, raw = latexObject(t, "charpoly", "--matrix", "[[1,2],[3,4]]", "--var", "t")
	if !strings.Contains(raw, `"coefficients_latex":["-2","-5","1"]`) {
		t.Errorf("charpoly: %s", raw)
	}
}

// TestAlgebraLaTeXFactorizations: the whole factorization in "result_latex", with its constant,
// signs and multiplicities and not expanded, and each factor in "factor_latex" beside its
// unchanged multiplicity.
func TestAlgebraLaTeXFactorizations(t *testing.T) {
	type factor struct {
		Factor       string `json:"factor"`
		FactorLaTeX  string `json:"factor_latex"`
		Multiplicity int    `json:"multiplicity"`
	}
	cases := []struct {
		args              []string
		result, unitLaTeX string
		factors           []factor
	}{
		{[]string{"factor", "12*k^3-5*k^2-6*k-1"}, `(3 \cdot k + 1) \cdot (4 \cdot k + 1) \cdot (k - 1)`, "1",
			[]factor{{"3*k + 1", `3 \cdot k + 1`, 1}, {"4*k + 1", `4 \cdot k + 1`, 1}, {"k - 1", `k - 1`, 1}}},
		// A negative constant and a repeated factor.
		{[]string{"factor", "--", "-2*x^3+4*x^2-2*x"}, `-2 \cdot x \cdot (x - 1)^{2}`, "-2",
			[]factor{{"x", "x", 1}, {"x - 1", "x - 1", 2}}},
		// A rational constant.
		{[]string{"factor", "3/2*x^2-3/2"}, `\frac{3}{2} \cdot (x + 1) \cdot (x - 1)`, `\frac{3}{2}`,
			[]factor{{"x + 1", "x + 1", 1}, {"x - 1", "x - 1", 1}}},
		// A factor of the denominator has a negative multiplicity.
		{[]string{"factor", "(x^2-1)/(x^2+2*x+1)^2"}, `\frac{x - 1}{(x + 1)^{3}}`, "1",
			[]factor{{"x - 1", "x - 1", 1}, {"x + 1", "x + 1", -3}}},
		// Several symbols.
		{[]string{"factor", "x^6-y^6"}, `(x + y) \cdot (x - y) \cdot (x^{2} + x \cdot y + y^{2}) \cdot (x^{2} - x \cdot y + y^{2})`, "1",
			[]factor{{"x + y", "x + y", 1}, {"x - y", "x - y", 1}, {"x^2 + x*y + y^2", `x^{2} + x \cdot y + y^{2}`, 1}, {"x^2 - x*y + y^2", `x^{2} - x \cdot y + y^{2}`, 1}}},
		// Over Q(i): the imaginary unit.
		{[]string{"factor", "x^2+1", "--complex"}, `(x + i) \cdot (x - i)`, "1",
			[]factor{{"x + i", "x + i", 1}, {"x - i", "x - i", 1}}},
		{[]string{"factorint", "360"}, `2^{3} \cdot 3^{2} \cdot 5`, "",
			[]factor{{"2", "2", 3}, {"3", "3", 2}, {"5", "5", 1}}},
	}
	for _, tc := range cases {
		obj, raw := latexObject(t, tc.args...)
		if got := obj["result_latex"]; got != tc.result {
			t.Errorf("%v: result_latex = %q, want %q", tc.args, got, tc.result)
		}
		if got, _ := obj["unit_latex"].(string); got != tc.unitLaTeX {
			t.Errorf("%v: unit_latex = %q, want %q", tc.args, got, tc.unitLaTeX)
		}
		var decoded struct {
			Factors []factor `json:"factors"`
		}
		if err := json.Unmarshal([]byte(raw), &decoded); err != nil || !reflect.DeepEqual(decoded.Factors, tc.factors) {
			t.Errorf("%v: factors = %+v, want %+v (%v)", tc.args, decoded.Factors, tc.factors, err)
		}
	}
}

// TestAlgebraLaTeXLimits: infinities are \infty and -\infty, and "undefined" has no LaTeX; the
// one-sided values of an undefined limit have theirs. "result" keeps the CLI spelling.
func TestAlgebraLaTeXLimits(t *testing.T) {
	cases := []struct {
		args                  []string
		result, latex         string
		leftLaTeX, rightLaTeX string
	}{
		{[]string{"limit", "(1+1/k)^k", "k", "oo"}, "exp(1)", `e^{1}`, "", ""},
		{[]string{"limit", "(x^2-1)/(x-1)", "x", "1"}, "2", "2", "", ""},
		{[]string{"limit", "1/x^2", "x", "0"}, "oo", `\infty`, "", ""},
		{[]string{"limit", "--", "-1/x^2", "x", "0"}, "-oo", `-\infty`, "", ""},
		{[]string{"limit", "1/x", "x", "0"}, "undefined", "", `-\infty`, `\infty`},
		{[]string{"limit", "abs(x)/x", "x", "0"}, "undefined", "", "-1", "1"},
		{[]string{"limit", "sin(1/x)", "x", "0"}, "undefined", "", "", ""},
	}
	for _, tc := range cases {
		obj, _ := latexObject(t, tc.args...)
		if obj["status"] != "ok" || obj["result"] != tc.result {
			t.Errorf("%v: status %v, result %q, want ok and %q", tc.args, obj["status"], obj["result"], tc.result)
		}
		for key, want := range map[string]string{"result_latex": tc.latex, "left_latex": tc.leftLaTeX, "right_latex": tc.rightLaTeX} {
			got, found := obj[key]
			if want == "" && found {
				t.Errorf("%v: %s = %q, want it absent", tc.args, key, got)
			}
			if want != "" && got != want {
				t.Errorf("%v: %s = %v, want %q", tc.args, key, got, want)
			}
		}
	}

	// A divergent series tends to an infinity; an oscillating one has no value.
	obj, _ := latexObject(t, "sum", "1/k", "k", "1", "oo")
	if obj["result"] != "oo" || obj["result_latex"] != `\infty` {
		t.Errorf("divergent sum: %v, %v", obj["result"], obj["result_latex"])
	}
	obj, _ = latexObject(t, "sum", "(-1)^k", "k", "0", "oo")
	if _, found := obj["result_latex"]; found || obj["result"] != "undefined" {
		t.Errorf("oscillating sum: %v, %v", obj["result"], obj["result_latex"])
	}
	obj, _ = latexObject(t, "sum", "r^k", "k", "0", "oo")
	if got := stringList(obj["conditions_latex"]); !reflect.DeepEqual(got, []string{`\left|r\right| < 1`}) || obj["result_latex"] != `\frac{-1}{r - 1}` {
		t.Errorf("geometric series: %q, %v", got, obj["result_latex"])
	}
}

// TestAlgebraLaTeXDSolve: constants C1, C2 as C_{1}, C_{2}, exponentials, sines and cosines, with
// the solution text unchanged.
func TestAlgebraLaTeXDSolve(t *testing.T) {
	obj, _ := latexObject(t, "dsolve", "16*y''+8*y'+145*y=0", "y", "t")
	const text = "C1*(exp(-1/4*t)*cos(3*t)) + C2*(exp(-1/4*t)*sin(3*t))"
	const latex = `C_{1} \cdot e^{\frac{-1}{4} \cdot t} \cdot \cos\left(3 \cdot t\right) + C_{2} \cdot e^{\frac{-1}{4} \cdot t} \cdot \sin\left(3 \cdot t\right)`
	if obj["result"] != text || obj["result_latex"] != latex {
		t.Errorf("result %q, result_latex %q", obj["result"], obj["result_latex"])
	}
	if got := stringList(obj["solutions_latex"]); !reflect.DeepEqual(got, []string{latex}) {
		t.Errorf("solutions_latex = %q", got)
	}
	if got := stringList(obj["constants_latex"]); !reflect.DeepEqual(got, []string{"C_{1}", "C_{2}"}) {
		t.Errorf("constants_latex = %q", got)
	}
	if got := stringList(obj["constants"]); !reflect.DeepEqual(got, []string{"C1", "C2"}) {
		t.Errorf("constants = %q changed", got)
	}

	// Variation of parameters: the result as the engine prints it, typeset as it is.
	obj, _ = latexObject(t, "dsolve", "y''+9*y=sec(3*t)", "y", "t")
	result, _ := obj["result"].(string)
	want := `C_{1} \cdot \cos\left(3 \cdot t\right) + C_{2} \cdot \sin\left(3 \cdot t\right) + \frac{1}{3} \cdot t \cdot \sin\left(3 \cdot t\right) - \frac{1}{18} \cdot \cos\left(3 \cdot t\right) \cdot \log\left(1 + \tan\left(3 \cdot t\right)^{2}\right)`
	if result != "C1*cos(3*t) + C2*sin(3*t) + 1/3*t*sin(3*t) - 1/18*cos(3*t)*log(1+tan(3*t)^2)" || obj["result_latex"] != want {
		t.Errorf("y'' + 9y = sec(3t): result %q, result_latex %q", result, obj["result_latex"])
	}

	// Two branches, a condition, a singular solution and no constants.
	obj, _ = latexObject(t, "dsolve", "y*y' = t", "y", "t")
	if got, want := obj["result_latex"], `\left[\sqrt{2 \cdot C_{1} + t^{2}}, -\sqrt{2 \cdot C_{1} + t^{2}}\right]`; got != want {
		t.Errorf("branches: result_latex = %q, want %q", got, want)
	}
	obj, _ = latexObject(t, "dsolve", "t^2*y'' - 5*t*y' + 9*y = 0", "y", "t")
	if got := stringList(obj["conditions_latex"]); !reflect.DeepEqual(got, []string{"t > 0"}) {
		t.Errorf("conditions_latex = %q", got)
	}
	obj, _ = latexObject(t, "dsolve", "y' + y/t = y^2", "y", "t")
	if got := stringList(obj["singular_solutions_latex"]); !reflect.DeepEqual(got, []string{"0"}) {
		t.Errorf("singular_solutions_latex = %q", got)
	}
	obj, raw := latexObject(t, "dsolve", "y' = -2*y", "y", "t", "--ic", "y(0) = 1")
	if !strings.Contains(raw, `"constants":[]`) || !strings.Contains(raw, `"constants_latex":[]`) || obj["result_latex"] != `e^{-2 \cdot t}` {
		t.Errorf("no constants: %s", raw)
	}

	// A system: each function with its solution.
	obj, raw = latexObject(t, "dsolve", "x' = y", "y' = -x", "t", "--vars", "x,y")
	want = `\left[x\left(t\right) = -C_{1} \cdot \sin\left(t\right) + C_{2} \cdot \cos\left(t\right), y\left(t\right) = -C_{1} \cdot \cos\left(t\right) - C_{2} \cdot \sin\left(t\right)\right]`
	if obj["result_latex"] != want || !strings.Contains(raw, `"solutions_latex":[{"x":"-C_{1} \\cdot \\sin\\left(t\\right) + C_{2} \\cdot \\cos\\left(t\\right)"`) {
		t.Errorf("system: %s", raw)
	}
}

// TestAlgebraLaTeXSeries: terms, exact coefficients, signs and powers, and no order term, which
// the result does not have either.
func TestAlgebraLaTeXSeries(t *testing.T) {
	obj, _ := latexObject(t, "series", "cos(x)", "x", "0", "6")
	if obj["result"] != "1 - 1/2*x^2 + 1/24*x^4 - 1/720*x^6" ||
		obj["result_latex"] != `1 - \frac{1}{2} \cdot x^{2} + \frac{1}{24} \cdot x^{4} - \frac{1}{720} \cdot x^{6}` {
		t.Errorf("series of cos: %q, %q", obj["result"], obj["result_latex"])
	}
	obj, _ = latexObject(t, "series", "log(x)", "x", "1", "4")
	latex, _ := obj["result_latex"].(string)
	if latex != `x - 1 - \frac{1}{2} \cdot (x - 1)^{2} + \frac{1}{3} \cdot (x - 1)^{3} - \frac{1}{4} \cdot (x - 1)^{4}` || strings.Contains(latex, "O") {
		t.Errorf("series of log at 1: %q", latex)
	}
}

// TestAlgebraLaTeXNotation: names and groupings where a wrong printing would change the meaning.
func TestAlgebraLaTeXNotation(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"subs", "C1*exp(-x)+C2", "x=pi/2"}, `C_{1} \cdot e^{-(\frac{\pi}{2})} + C_{2}`},
		{[]string{"subs", "x_1^2+alpha1*lambda", "x_1=y"}, `y^{2} + \alpha_{1} \cdot \lambda`},
		{[]string{"subs", "a/(b/c)-(a/b)/c+a^(b^c)-(a^b)^c", "a=a"}, `\frac{a}{\frac{b}{c}} - \frac{\frac{a}{b}}{c} + a^{b^{c}} - (a^{b})^{c}`},
		{[]string{"subs", "x^(-1/2)*(-x)^n-(-1)^n*(1/2)^n", "n=m"}, `x^{\frac{-1}{2}} \cdot (-x)^{m} - (-1)^{m} \cdot (\frac{1}{2})^{m}`},
		{[]string{"subs", "a-(b-c)-(b+c)*d", "a=a"}, `a - (b - c) - (b + c) \cdot d`},
		{[]string{"diff", "abs(x)", "x"}, `\frac{x}{\left|x\right|}`},
		{[]string{"diff", "exp(x)^2", "x"}, `2 \cdot e^{x} \cdot e^{x}`},
		{[]string{"diff", "exp(-x^2)*log(x)", "x"}, `-2 \cdot x \cdot e^{-(x^{2})} \cdot \log\left(x\right) + \frac{e^{-(x^{2})}}{x}`},
		{[]string{"diff", "gamma(x)", "x"}, `\Gamma\left(x\right) \cdot \psi\left(x\right)`},
		{[]string{"diff", "erf(x)", "x"}, `\frac{2 \cdot e^{-(x^{2})}}{\sqrt{\pi}}`},
		{[]string{"laplace", "erf(t)", "t", "s"}, `\frac{e^{\frac{s^{2}}{4}} \cdot \operatorname{erfc}\left(\frac{s}{2}\right)}{s}`},
		{[]string{"ilaplace", "exp(-2*s)/s", "s", "t"}, `\operatorname{heaviside}\left(t - 2\right)`},
		{[]string{"sum", "k*factorial(k)", "k", "1", "n"}, `\left(n + 1\right)! - 1`},
		{[]string{"sum", "1/k^2", "k", "1", "oo"}, `\frac{\pi^{2}}{6}`},
		{[]string{"subs", "binomial(n,k)*factorial(n)^2*cbrt(x)", "x=y"}, `\binom{n}{k} \cdot (n!)^{2} \cdot \sqrt[3]{y}`},
		{[]string{"subs", "RootOf(z^5 - z + 1, 0)*x", "x=y"}, `\operatorname{RootOf}\left(z^{5} - z + 1, 0\right) \cdot y`},
		{[]string{"iztrans", "z/(z^3-z-1)", "z", "n"}, `\sum_{r \,:\, r^{3} - r - 1 = 0} (\frac{-6}{23} \cdot r^{2} + \frac{9}{23} \cdot r + \frac{4}{23}) \cdot r^{n}`},
		{[]string{"iztrans", "z/(z^2+1)", "z", "n"}, `\sin\left(\frac{\pi}{2} \cdot n\right)`},
		{[]string{"defint", "x", "x", "a", "b"}, `-(\frac{1}{2}) \cdot a^{2} + \frac{1}{2} \cdot b^{2}`},
	} {
		obj, _ := latexObject(t, tc.args...)
		if got := obj["result_latex"]; got != tc.want {
			t.Errorf("%v: result %q has result_latex %q, want %q", tc.args, obj["result"], got, tc.want)
		}
	}
	obj, _ := latexObject(t, "defint", "sin(x)", "x", "0", "pi")
	if obj["antiderivative_latex"] != `-\cos\left(x\right)` || obj["result_latex"] != "2" {
		t.Errorf("defint: %v, %v", obj["antiderivative_latex"], obj["result_latex"])
	}
}

// TestAlgebraLaTeXJSONEscaping: a LaTeX backslash is one backslash in the decoded string and the
// two characters \\ in the JSON text; nothing is escaped twice.
func TestAlgebraLaTeXJSONEscaping(t *testing.T) {
	obj, raw := latexObject(t, "diff", "x*sin(x)", "x")
	if !strings.Contains(raw, `"result":"sin(x) + x*cos(x)","result_latex":"\\sin\\left(x\\right) + x \\cdot \\cos\\left(x\\right)"`) {
		t.Errorf("the JSON text: %s", raw)
	}
	latex, _ := obj["result_latex"].(string)
	if latex != `\sin\left(x\right) + x \cdot \cos\left(x\right)` || strings.Count(latex, `\`) != 7 {
		t.Errorf("decoded: %q", latex)
	}
	// < and > of a condition are not turned into \u003c and \u003e, as for the other fields.
	_, raw = latexObject(t, "sum", "r^k", "k", "0", "oo")
	if !strings.Contains(raw, `"conditions":["abs(r) < 1"]`) || !strings.Contains(raw, `"conditions_latex":["\\left|r\\right| < 1"]`) {
		t.Errorf("conditions: %s", raw)
	}
	// The root sum of the text result is the letter Σ, in UTF-8; its LaTeX is ASCII.
	obj, raw = latexObject(t, "iztrans", "z/(z^3-z-1)", "z", "n")
	if !strings.Contains(raw, "Σ_{r: r^3-r-1 = 0}") {
		t.Errorf("the text result lost its Σ: %s", raw)
	}
	if latex, _ := obj["result_latex"].(string); latex == "" || strings.ContainsFunc(latex, func(r rune) bool { return r > 0x7e }) {
		t.Errorf("result_latex is not ASCII: %q", latex)
	}
}

// TestAlgebraLaTeXAbsent: no _latex field without a result to typeset, and none for the numeric
// commands or the catalogue.
func TestAlgebraLaTeXAbsent(t *testing.T) {
	for _, args := range [][]string{
		{"solve", "x^5-a*x+1=0", "x"},              // unsupported
		{"diff", "lambertw(x,2)", "x"},             // unsupported
		{"inverse", "--matrix", "[[1,2],[2,4]]"},   // unsupported: singular
		{"diff", "x**", "x"},                       // error
		{"limit", "sin(1/x)", "x", "0"},            // ok, undefined
		{"nsolve", "x^3+x+1", "x"},                 // decimal roots
		{"nintegrate", "exp(-x^2)", "x", "0", "1"}, // a decimal value
		{"call", "gradient(x*y,[x,y])"},            // what the REPL prints
		{"gradient", "x*y", "[x,y]"},               // the same, without --vars
	} {
		raw := latexRaw(t, args...)
		if !strings.Contains(raw, `"status":`) || strings.Contains(raw, "_latex") {
			t.Errorf("%v: a _latex field, or no object, in %s", args, raw)
		}
	}
}

// TestAlgebraLaTeXLongResult: a result longer than polynomial.MaxResultLaTeXLength is complete and has
// no LaTeX.
func TestAlgebraLaTeXLongResult(t *testing.T) {
	obj, _ := latexObject(t, "expand", "(x+y+z+w)^20")
	result, _ := obj["result"].(string)
	if _, found := obj["result_latex"]; found || len(result) <= polynomial.MaxResultLaTeXLength || obj["terms"] != float64(1771) {
		t.Errorf("a result of %d bytes and %v terms has result_latex: %v", len(result), obj["terms"], found)
	}
	obj, _ = latexObject(t, "expand", "(x+y+z+w)^8")
	if latex, _ := obj["result_latex"].(string); !strings.HasPrefix(latex, `w^{8} + 8 \cdot w^{7} \cdot x`) {
		t.Errorf("a result of 165 terms: result_latex %.60q", latex)
	}
}

// TestAlgebraLaTeXTextOutputUnchanged: text output is the result as before, with no LaTeX in it.
func TestAlgebraLaTeXTextOutputUnchanged(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"diff", "x*sin(x)", "x"}, "sin(x) + x*cos(x)\n"},
		{[]string{"solve", "sin(x)/x = 0", "x"}, "[2*n*pi (n != 0), 2*n*pi + pi]\n"},
		{[]string{"limit", "1/x^2", "x", "0"}, "oo\n"},
		{[]string{"dsolve", "y' = t", "y", "t"}, "y(t) = C1 + (1/2)*t^2\n"},
		{[]string{"inverse", "--matrix", "[[1,2],[3,4]]"}, "[[-2, 1], [3/2, -1/2]]\n"},
		{[]string{"factor", "x^2+1", "--complex"}, "(x + i)*(x - i)\n"},
	} {
		got, err := runAlgebraText(t, tc.args...)
		if err != nil || got != tc.want {
			t.Errorf("%v: text output %q, %v; want %q", tc.args, got, err, tc.want)
		}
	}
}

// TestAlgebraLaTeXLeavesTheOtherFieldsAlone: without its _latex fields, the object is what it was:
// the same keys in the same order with the same values.
func TestAlgebraLaTeXLeavesTheOtherFieldsAlone(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string // the object without input, elapsed_seconds and version
	}{
		{[]string{"factor", "3/2*x^2-3/2"}, `"status":"ok","result":"(3/2)*(x + 1)*(x - 1)","unit":"3/2","factors":[{"factor":"x + 1","multiplicity":1},{"factor":"x - 1","multiplicity":1}]`},
		{[]string{"solve", "sin(x)/x = 0", "x"}, `"status":"ok","result":"[2*n*pi (n != 0), 2*n*pi + pi]","solutions":["2*n*pi","2*n*pi + pi"],"parameters":["n"],"conditions":["n != 0",""]`},
		{[]string{"dsolve", "y' = t", "y", "t"}, `"status":"ok","result":"C1 + (1/2)*t^2","solutions":["C1 + (1/2)*t^2"],"constants":["C1"],"family":"first_order_linear","order":1`},
		{[]string{"limit", "1/x", "x", "0"}, `"status":"ok","result":"undefined","left":"-oo","right":"oo"`},
		{[]string{"eigenvectors", "--matrix", "[[1,1],[0,1]]"}, `"status":"ok","result":"[[1, 2, [[1, 0]]]]","eigenspaces":[{"eigenvalue":"1","multiplicity":2,"geometric_multiplicity":1,"basis":[["1","0"]]}]`},
	} {
		if got := withoutLaTeXFields(t, latexRaw(t, tc.args...)); !strings.Contains(got, tc.want) {
			t.Errorf("%v: without its _latex fields the object is\n%s\nwhich does not hold\n%s", tc.args, got, tc.want)
		}
	}
}

// withoutLaTeXFields removes every "name_latex": value member from a JSON object, keeping the
// order of the others.
func withoutLaTeXFields(t *testing.T, raw string) string {
	t.Helper()
	var strip func(dec *json.Decoder, out *strings.Builder)
	strip = func(dec *json.Decoder, out *strings.Builder) {
		tok, err := dec.Token()
		if err != nil {
			t.Fatalf("%v in %s", err, raw)
		}
		switch delim := tok.(type) {
		case json.Delim:
			out.WriteString(delim.String())
			first := true
			for dec.More() {
				var key string
				if delim == '{' {
					k, _ := dec.Token()
					key, _ = k.(string)
				}
				var member strings.Builder
				if delim == '{' {
					quoted, _ := json.Marshal(key)
					member.Write(quoted)
					member.WriteByte(':')
				}
				strip(dec, &member)
				if strings.HasSuffix(key, "_latex") {
					continue
				}
				if !first {
					out.WriteByte(',')
				}
				first = false
				out.WriteString(member.String())
			}
			closing, _ := dec.Token()
			out.WriteString(closing.(json.Delim).String())
		default:
			text, _ := json.Marshal(tok)
			out.Write(text)
		}
	}
	dec := json.NewDecoder(strings.NewReader(raw))
	dec.UseNumber()
	var out strings.Builder
	strip(dec, &out)
	return out.String()
}

// TestAlgebraLaTeXRendersInKaTeX renders every LaTeX string of the cases of this file with KaTeX,
// in strict mode and with errors thrown, so that an undefined command or a syntax error fails. It
// needs node and a KaTeX module, which the engine does not depend on: it runs when BL_KATEX_MODULE
// names the module (a directory such as .../node_modules/katex) and is skipped otherwise.
func TestAlgebraLaTeXRendersInKaTeX(t *testing.T) {
	module := os.Getenv("BL_KATEX_MODULE")
	if module == "" {
		t.Skip("BL_KATEX_MODULE is not set")
	}
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node is not in PATH")
	}
	commands := [][]string{
		{"solve", "a*x^2+b*x+c=0", "x"}, {"solve", "cos(x)=1/2", "x"}, {"solve", "sin(x)/x = 0", "x"}, {"solve", "x^3-2=0", "x"},
		{"solve", "exp(x)=0", "x"}, {"solve", "x^4+x+1=0", "x"},
		{"solve", "a*x - b*x*y = 0", "d*x*y - c*y = 0", "--vars", "x,y"}, {"solve", "x + y = 3", "2*x + 2*y = 6", "--vars", "x,y"},
		{"solve", "x*y = z", "--vars", "x,y,z"}, {"solve", "sin(x)/x = 0", "y = 1", "--vars", "x,y"},
		{"dsolve", "16*y''+8*y'+145*y=0", "y", "t"}, {"dsolve", "y''+9*y=sec(3*t)", "y", "t"}, {"dsolve", "y*y' = t", "y", "t"},
		{"dsolve", "y' + y/t = y^2", "y", "t"}, {"dsolve", "y'''' + y = 0", "y", "t"}, {"dsolve", "x' = y", "y' = -x", "t", "--vars", "x,y"},
		{"factor", "--", "-2*x^3+4*x^2-2*x"}, {"factor", "x^2+1", "--complex"}, {"factor", "(x^2-1)/(x^2+2*x+1)^2"},
		{"limit", "1/x", "x", "0"}, {"limit", "--", "-1/x^2", "x", "0"}, {"limit", "(1+1/k)^k", "k", "oo"},
		{"sum", "r^k", "k", "0", "oo"}, {"sum", "k*factorial(k)", "k", "1", "n"}, {"sum", "a*r^k", "k", "0", "n"},
		{"iztrans", "z/(z^3-z-1)", "z", "n"}, {"iztrans", "1/(z^2-z-1)", "z", "n"}, {"ilaplace", "exp(-2*s)/s", "s", "t"},
		{"laplace", "erf(t)", "t", "s"}, {"diff", "gamma(x)", "x"}, {"diff", "abs(x)", "x"}, {"diff", "x^x", "x"},
		{"subs", "x_1^2+alpha1*lambda+$v", "y=y"}, {"subs", "binomial(n,k)*factorial(n)^2*cbrt(x)*exp(x)^2", "x=y"},
		{"subs", "RootOf(z^5 - z + 1, 0)*Hypergeometric1F1(1/2, 3/2, x^2)*Ei(x)*li(x)*Si(x)", "x=y"},
		{"inverse", "--matrix", "[[a,b],[c,d]]"}, {"eigenvectors", "--matrix", "[[0,1],[-1,0]]"}, {"eigenvectors", "--matrix", "[[a,1],[0,b]]"},
		{"linsolve", "--matrix", "[[1,2],[2,4]]", "--rhs", "[3,6]"}, {"nullspace", "--matrix", "[[1,0],[0,1]]"},
		{"defint", "x", "x", "a", "b"}, {"expand", "(x+y+z)^6"},
	}
	for _, tc := range latexSubcommandCases {
		commands = append(commands, tc.args)
	}
	seen := map[string]bool{}
	var collect func(v any, latex bool)
	collect = func(v any, latex bool) {
		switch x := v.(type) {
		case string:
			if latex && x != "" {
				seen[x] = true
			}
		case []any:
			for _, item := range x {
				collect(item, latex)
			}
		case map[string]any:
			for key, item := range x {
				collect(item, latex || strings.HasSuffix(key, "_latex"))
			}
		}
	}
	for _, args := range commands {
		obj, _ := latexObject(t, args...)
		if obj["status"] != "ok" {
			t.Errorf("%v: status %v, %v", args, obj["status"], obj["error"])
		}
		collect(obj, false)
	}
	formulas := make([]string, 0, len(seen))
	for f := range seen {
		formulas = append(formulas, f)
	}
	sort.Strings(formulas)
	input, _ := json.Marshal(formulas)
	const script = `
const katex = require(process.argv[1]);
const formulas = JSON.parse(require('fs').readFileSync(0, 'utf8'));
let bad = 0;
for (const f of formulas) {
  for (const options of [{throwOnError: true, strict: 'error', displayMode: true}, {throwOnError: true, strict: 'error'}]) {
    try { katex.renderToString(f, options); } catch (e) { bad++; console.log('FAIL ' + JSON.stringify(f) + ': ' + e.message); break; }
  }
}
console.log('katex ' + katex.version + ': ' + formulas.length + ' formulas, ' + bad + ' failed');
process.exit(bad ? 1 : 0);`
	cmd := exec.Command(node, "-e", script, module)
	cmd.Stdin = strings.NewReader(string(input))
	out, err := cmd.CombinedOutput()
	t.Logf("%s", out)
	if err != nil {
		t.Errorf("KaTeX did not render every formula: %v", err)
	}
	if len(formulas) < 100 {
		t.Errorf("only %d formulas were collected", len(formulas))
	}
}
