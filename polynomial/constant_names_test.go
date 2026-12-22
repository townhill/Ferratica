package polynomial

import (
	"math"
	"math/cmplx"
	"reflect"
	"strings"
	"testing"
)

func TestUnusedConstantNames(t *testing.T) {
	for _, tc := range []struct {
		texts []string
		want  string
	}{
		{[]string{"x + y"}, "c1 c2 c3"},
		{[]string{"c1*x", "c3"}, "c2 c4 c5"},
		{[]string{"c12 + xc1 + c1x + C1"}, "c1 c2 c3"}, // other names that only contain c1
		{[]string{"2*c1^c2"}, "c3 c4 c5"},
	} {
		if got := strings.Join(unusedConstantNames(3, tc.texts...), " "); got != tc.want {
			t.Errorf("%q: %s, want %s", tc.texts, got, tc.want)
		}
	}
	if got := unusedConstantNames(0, "x"); len(got) != 0 {
		t.Errorf("no constant wanted, got %q", got)
	}
}

// exTestAffine checks particular + sum t_i*v_i at a point where every symbol of the input, among
// them any c1, c2, ..., has a value of its own.
func exTestAffine(t *testing.T, name string, equations, vars []string, got *SystemSolution) {
	t.Helper()
	if len(got.Constants) != len(got.Basis) {
		t.Fatalf("%s: constants %q for %d basis vectors", name, got.Constants, len(got.Basis))
	}
	used := identifiersIn(append(append([]string(nil), equations...), vars...)...)
	seen := map[string]bool{}
	for _, c := range got.Constants {
		if used[c] || seen[c] {
			t.Errorf("%s: the constant %s is in use already", name, c)
		}
		seen[c] = true
	}
	point := map[string]complex128{"a": 0.61, "b": 1.7, "c1": 2.3, "c2": -0.9, "c3": 1.1, "c5": 0.4}
	at := map[string]complex128{}
	for k, v := range point {
		at[k] = v
	}
	for j, v := range got.Variables {
		value := exTestValue(t, got.Particular[j], point)
		for i, b := range got.Basis {
			value += complex(1.5+float64(i), 0) * exTestValue(t, b[j], point)
		}
		at[v] = value
	}
	for _, eq := range equations {
		if r := exTestResidual(t, eq, at); !exTestClose(r, 0) {
			t.Errorf("%s: the family leaves %v in %q", name, r, eq)
		}
	}
}

// The arbitrary constants never have a name that the input uses: as a coefficient, on the right
// side, or as an unknown.
func TestSolveSystemConstantNames(t *testing.T) {
	for _, tc := range []struct {
		name      string
		equations []string
		vars      string
		want      string
	}{
		{"no clash", []string{"x + y = 1", "2*x + 2*y = 2"}, "x,y", "c1"},
		{"right side", []string{"x + y = c1", "2*x + 2*y = 2*c1"}, "x,y", "c2"},
		{"coefficient", []string{"x + c1*y = 1"}, "x,y", "c2"},
		{"unknown", []string{"c1 + y = 1"}, "c1,y", "c2"},
		{"unknown that no equation contains", []string{"y = 1"}, "c1,y", "c2"},
		{"several", []string{"c1 + y + z = c3"}, "c1,y,z", "c2 c4"},
		{"two in the middle", []string{"x + y + z = c2 + c3"}, "x,y,z", "c1 c4"},
	} {
		vars := strings.Split(tc.vars, ",")
		got, err := SolveSystemStrings(tc.equations, vars)
		if err != nil {
			t.Errorf("%s: %v", tc.name, err)
			continue
		}
		if strings.Join(got.Constants, " ") != tc.want {
			t.Errorf("%s: constants %q, want %s", tc.name, got.Constants, tc.want)
		}
		exTestAffine(t, tc.name, tc.equations, vars, got)
	}
}

func TestLinearSolveConstantNames(t *testing.T) {
	for _, tc := range []struct {
		matrix, rhs string
		want        []string
	}{
		{"[[1,1],[2,2]]", "[3,6]", []string{"c1"}},
		{"[[1,1],[2,2]]", "[c1,2*c1]", []string{"c2"}},
		{"[[1,c1],[2,2*c1]]", "[1,2]", []string{"c2"}},
		{"[[c2,1,1]]", "[c1]", []string{"c3", "c4"}},
	} {
		got, err := LinearSolveExact(tc.matrix, tc.rhs)
		if err != nil {
			t.Errorf("%s %s: %v", tc.matrix, tc.rhs, err)
			continue
		}
		if !reflect.DeepEqual(got.Constants, tc.want) {
			t.Errorf("%s %s: constants %q, want %q", tc.matrix, tc.rhs, got.Constants, tc.want)
		}
	}
}

// answerLine returns the value of the "key = value" line of an answer of several lines.
func answerLine(t *testing.T, answer, key string) string {
	t.Helper()
	for _, line := range strings.Split(answer, "\n") {
		if rest, ok := strings.CutPrefix(line, key+" = "); ok {
			return rest
		}
	}
	t.Fatalf("no line %q in:\n%s", key, answer)
	return ""
}

// intCallArgs returns the arguments of the first int(...) in text, split at the commas that
// stand outside parentheses: the integrand, the variable and the two limits.
func intCallArgs(t *testing.T, text string) []string {
	t.Helper()
	start := strings.Index(text, "int(")
	if start < 0 {
		t.Fatalf("no int(...) in %q", text)
	}
	var args []string
	depth, from := 0, start+len("int(")
	for i := from; i < len(text); i++ {
		switch text[i] {
		case '(':
			depth++
		case ')':
			if depth == 0 {
				return append(args, strings.TrimSpace(text[from:i]))
			}
			depth--
		case ',':
			if depth == 0 {
				args = append(args, strings.TrimSpace(text[from:i]))
				from = i + 1
			}
		}
	}
	t.Fatalf("int(...) is not closed in %q", text)
	return nil
}

// midpointIntegral integrates the expression over variable from 0 to upper with the other
// symbols at point. With m > 1 it substitutes variable = upper - v^m first, which removes a
// singularity (upper - variable)^(-a), a < 1 with a*m a whole number, at the upper end.
func midpointIntegral(t *testing.T, integrand, variable string, upper float64, m int, point map[string]complex128) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(integrand, "")
	if err != nil {
		t.Fatalf("cannot read %q: %v", integrand, err)
	}
	at := map[string]complex128{}
	for name, value := range point {
		at[name] = value
	}
	const steps = 4000
	vMax := math.Pow(upper, 1/float64(m))
	h := vMax / steps
	var sum complex128
	for k := 0; k < steps; k++ {
		v := (float64(k) + 0.5) * h
		at[variable] = complex(upper-math.Pow(v, float64(m)), 0)
		got := ev.Eval(at)
		if got.Err != "" {
			t.Fatalf("%q has no value at %v: %s", integrand, at, got.Err)
		}
		re, _ := got.Re.Float64()
		im, _ := got.Im.Float64()
		sum += complex(re, im) * complex(float64(m)*math.Pow(v, float64(m-1)), 0)
	}
	return sum * complex(h, 0)
}

func testNear(a, b complex128, tol float64) bool {
	return cmplx.Abs(a-b) <= tol*(1+cmplx.Abs(a)+cmplx.Abs(b))
}

func TestFirstUnusedSymbol(t *testing.T) {
	for _, tc := range []struct {
		used       []string
		candidates []string
		want       string
	}{
		{nil, []string{"tau", "sigma"}, "tau"},
		{[]string{"tau"}, []string{"tau", "sigma"}, "sigma"},
		{[]string{"tau", "sigma"}, []string{"tau", "sigma"}, "tau1"},
		{[]string{"tau", "sigma", "tau1"}, []string{"tau", "sigma"}, "tau2"},
		{[]string{"xi"}, []string{"xi", "u"}, "u"},
		{[]string{"s"}, []string{"s"}, "s1"},
		{[]string{"s1"}, []string{"s"}, "s"},
	} {
		used := map[string]bool{}
		for _, name := range tc.used {
			used[name] = true
		}
		got := firstUnusedSymbol(used, tc.candidates...)
		if got != tc.want {
			t.Errorf("firstUnusedSymbol(%v, %v) = %q, want %q", tc.used, tc.candidates, got, tc.want)
		}
		if !used[got] {
			t.Errorf("firstUnusedSymbol(%v, %v) did not record %q as used", tc.used, tc.candidates, got)
		}
	}

	// Two symbols made up for one answer are different.
	used := identifiersIn("tau*exp(t)")
	first, second := firstUnusedSymbol(used, "tau", "sigma"), firstUnusedSymbol(used, "tau", "sigma")
	if first != "sigma" || second != "tau1" {
		t.Errorf("two made-up symbols beside tau: %q and %q, want sigma and tau1", first, second)
	}
}

func TestMadeUpSymbol(t *testing.T) {
	used := identifiersIn("s*t")

	got, err := madeUpSymbol("cmd", "transform variable", "", used, "s")
	if err != nil || got != "s1" {
		t.Fatalf("with no name given: %q, %v, want s1", got, err)
	}
	got, err = madeUpSymbol("cmd", "transform variable", " p ", used, "s")
	if err != nil || got != "p" || !used["p"] {
		t.Fatalf("with the unused name p given: %q, %v, used[p] = %v", got, err, used["p"])
	}

	// A name that is given is never changed: one that the input writes is an error, and so is
	// one that an earlier made-up symbol of the same answer took.
	for _, given := range []string{"s", "t", "p", "s1"} {
		got, err := madeUpSymbol("cmd", "transform variable", given, used, "s")
		if err == nil {
			t.Errorf("the used name %s was accepted as %q", given, got)
			continue
		}
		for _, want := range []string{"cmd: ", "already uses " + given, "transform variable"} {
			if !strings.Contains(err.Error(), want) {
				t.Errorf("error for the used name %s = %q, want it to contain %q", given, err, want)
			}
		}
	}
	for _, given := range []string{"2*s", "s+1", "1s", "f(s)"} {
		if got, err := madeUpSymbol("cmd", "transform variable", given, used, "s"); err == nil || !strings.Contains(err.Error(), "is not a variable name") {
			t.Errorf("madeUpSymbol(%q) = %q, %v, want an error: it is not a variable name", given, got, err)
		}
	}
}

// sameValueUnderRenaming checks two answers that should differ only in the name of a parameter
// and in the name of the answer's variable: control, read with the names (parameter, variable),
// and renamed, read with renamedNames, must have the same value at every test point.
func sameValueUnderRenaming(t *testing.T, label, control string, names [2]string, renamed string, renamedNames [2]string) {
	t.Helper()
	for _, at := range [][2]complex128{{3, 2}, {0.7, 1.9}, {2.5, 0.4}} {
		want := exTestValue(t, control, map[string]complex128{names[0]: at[0], names[1]: at[1]})
		got := exTestValue(t, renamed, map[string]complex128{renamedNames[0]: at[0], renamedNames[1]: at[1]})
		if !exTestClose(got, want) {
			t.Errorf("%s: %q is %v at %s = %v, %s = %v, but %q is %v at %s = %v, %s = %v", label,
				renamed, got, renamedNames[0], at[0], renamedNames[1], at[1],
				control, want, names[0], at[0], names[1], at[1])
		}
	}
}

func TestTransformOutputVariable(t *testing.T) {
	for _, tc := range []struct {
		given, inputVar string
		texts           []string
		want            string // "" when the name is refused
	}{
		{"", "t", []string{"exp(2*t)"}, "s"},
		{"", "t", []string{"s*t"}, "s1"},
		{"", "t", []string{"s1*s*t"}, "s2"},
		{"", "t", []string{"s(t)"}, "s1"},             // a function name is a name of the input too
		{"", "t", []string{"S*t + as + s_0"}, "s"},    // only the whole name counts
		{"", "s", []string{"exp(-s)"}, "s1"},          // the variable of the input itself
		{"", "s", []string{"1"}, "s1"},                // even when the input does not show it
		{"", "t", []string{"sin(t)", "[s, 1]"}, "s1"}, // every text is read
		{"p", "t", []string{"s*t"}, "p"},
		{"s", "t", []string{"exp(2*t)"}, "s"},
		{" s ", "t", []string{"exp(2*t)"}, "s"},
		{"s", "t", []string{"s*t"}, ""},
		{"p", "t", []string{"p*sin(t)"}, ""},
		{"t", "t", []string{"1"}, ""},
		{"2s", "t", []string{"t"}, ""},
	} {
		got, err := transformOutputVariable("laplace", "transform variable", tc.given, "s", tc.inputVar, tc.texts...)
		if tc.want == "" {
			if err == nil {
				t.Errorf("given %q for %v: got %q, want an error", tc.given, tc.texts, got)
			}
			continue
		}
		if err != nil || got != tc.want {
			t.Errorf("given %q for %v: got %q, %v; want %q", tc.given, tc.texts, got, err, tc.want)
		}
	}
	_, err := transformOutputVariable("laplace", "transform variable", "s", "s", "t", "s*t")
	if err == nil || !strings.Contains(err.Error(), "laplace: the input already uses s") || !strings.Contains(err.Error(), "transform variable") {
		t.Errorf("the error does not name the command, the name and its role: %v", err)
	}
}
