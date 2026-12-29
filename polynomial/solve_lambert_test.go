package polynomial

import (
	"errors"
	"math/big"
	"regexp"
	"strings"
	"testing"

	"ferratica/ast"
)

// solveTestValue substitutes the values of env for symbols and parses the text.
func solveTestValue(t *testing.T, text string, env map[string]string) ast.Expr {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("cannot read %q: %v", text, err)
	}
	for name, value := range env {
		v, err := parseStandaloneExpr(value)
		if err != nil {
			t.Fatalf("cannot read %q: %v", value, err)
		}
		e = substituteSymbolAST(e, name, v)
	}
	return e
}

// solveTestSmall reports whether the enclosure of abs(e) lies below 1e-25.
func solveTestSmall(t *testing.T, e ast.Expr) bool {
	t.Helper()
	_, hi, ok := solveBallEnds(ast.NewCall("abs", e))
	return ok && hi.Cmp(big.NewFloat(1e-25)) < 0
}

func solveTestSame(t *testing.T, a, b string, env map[string]string) bool {
	t.Helper()
	return solveTestSmall(t, ast.NewSub(solveTestValue(t, a, env), solveTestValue(t, b, env)))
}

var solveTestRelation = regexp.MustCompile(` (<=|>=|<|>|=) `)

// solveTestSamePieces compares interval texts such as "a < x <= b": the same relations, and bounds of the same value.
func solveTestSamePieces(t *testing.T, got, want []string, env map[string]string) bool {
	t.Helper()
	if len(got) != len(want) {
		return false
	}
	for i := range got {
		g, w := solveTestRelation.Split(got[i], -1), solveTestRelation.Split(want[i], -1)
		if len(g) != len(w) || strings.Join(solveTestRelation.FindAllString(got[i], -1), "") != strings.Join(solveTestRelation.FindAllString(want[i], -1), "") {
			return false
		}
		for j := range g {
			if g[j] != w[j] && (strings.HasSuffix(g[j], " real") || strings.HasSuffix(w[j], " real") || !solveTestSame(t, g[j], w[j], env)) {
				return false
			}
		}
	}
	return true
}

// solveTestSatisfies substitutes each solution, at several members of its family, in lhs - rhs.
func solveTestSatisfies(t *testing.T, equation string, res *SolveResult, env map[string]string) {
	t.Helper()
	lhs, rhs, err := splitEquation(equation)
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range res.Solutions {
		for _, member := range []string{"-2", "-1", "0", "1", "3"} {
			at := map[string]string{}
			for k, v := range env {
				at[k] = v
			}
			for _, p := range res.Parameters {
				at[p] = member
			}
			x := ast.Format(solveTestValue(t, s, at))
			at["x"] = "(" + x + ")"
			if !solveTestSmall(t, solveTestValue(t, "("+lhs+") - ("+rhs+")", at)) {
				t.Errorf("%s: the solution %s (member %s) does not satisfy the equation", equation, s, member)
			}
			if len(res.Parameters) == 0 {
				break
			}
		}
	}
}

func TestSolveLambertEquationsOfTheTable(t *testing.T) {
	for _, c := range []struct {
		equation   string
		want       []string
		parameters int
	}{
		{"x*exp(x) = 3", []string{"lambertw(n, 3)"}, 1},
		{"x + exp(x) = 2", []string{"2 - lambertw(n, exp(2))"}, 1},
		{"2^x = 3*x", []string{"-lambertw(n, -log(2)/3)/log(2)"}, 1},
		{"x*log(x) = 2", []string{"exp(lambertw(2))"}, 0},
		{"x^x = 2", []string{"exp(lambertw(log(2) + 2*pi*i*n))"}, 1},
		// Variations: a shifted linear factor, a scaled exponent, a square, the exponential on the other side.
		{"(2*x + 1)*exp(3*x) = 5", []string{"lambertw(n, 15*exp(3/2)/2)/3 - 1/2"}, 1},
		{"x*exp(-x) = 1/5", []string{"-lambertw(n, -1/5)"}, 1},
		{"exp(x) = 5*x", []string{"-lambertw(n, -1/5)"}, 1},
		{"x^2*exp(x) = 2", []string{"2*lambertw(n, sqrt(2)/2)", "2*lambertw(n, -sqrt(2)/2)"}, 1},
		{"x*log(x) = -1/5", []string{"exp(lambertw(-1/5))", "exp(lambertw(-1, -1/5))"}, 0},
	} {
		res, err := SolveEquationString(c.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if len(res.Parameters) != c.parameters || len(res.Solutions) != len(c.want) {
			t.Errorf("%s: solutions %q with parameters %q, want %q", c.equation, res.Solutions, res.Parameters, c.want)
			continue
		}
		for _, want := range c.want {
			found := false
			for _, got := range res.Solutions {
				same := true
				for _, member := range []string{"-1", "0", "2"} {
					env := map[string]string{"n": member}
					for _, p := range res.Parameters {
						env[p] = member
					}
					same = same && solveTestSame(t, got, want, env)
				}
				found = found || same
			}
			if !found {
				t.Errorf("%s: solutions %q, want %s among them", c.equation, res.Solutions, want)
			}
		}
		solveTestSatisfies(t, c.equation, res, nil)
	}
}

func TestSolveLambertKeepsThePrincipalFormWithOneArgument(t *testing.T) {
	res, err := SolveEquationString("x*log(x) = 2", "x")
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Solutions) != 1 || res.Solutions[0] != "exp(lambertw(2))" {
		t.Errorf("x*log(x) = 2: %q, want exp(lambertw(2))", res.Solutions)
	}
	res, err = SolveEquationString("x*exp(x) = 3", "x")
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Solutions) != 1 || res.Solutions[0] != "lambertw(n, 3)" || len(res.Parameters) != 1 || res.Parameters[0] != "n" {
		t.Errorf("x*exp(x) = 3: %q with %q, want lambertw(n, 3) with n", res.Solutions, res.Parameters)
	}
	if v := digitsValueOfConstant(t, "lambertw(1, 3)"); v.Err != "" {
		t.Errorf("lambertw(1, 3) has no value: %s", v.Err)
	}
}

// digitsValueOfConstant evaluates a constant to 20 digits with the digits evaluator.
func digitsValueOfConstant(t *testing.T, expr string) DigitsValue {
	t.Helper()
	ev, err := NewDigitsEvaluator(expr, "")
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return ev.Eval(nil, 20)
}

func TestSolveLambertWithASymbolOnTheRight(t *testing.T) {
	res, err := SolveEquationString("x*exp(x) = a", "x")
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Solutions) != 2 || len(res.Conditions) != 2 || res.Conditions[0] != "a != 0" || res.Conditions[1] != "a = 0" || res.Solutions[1] != "0" {
		t.Fatalf("x*exp(x) = a: %q under %q, want lambertw(n, a) (a != 0) and 0 (a = 0)", res.Solutions, res.Conditions)
	}
	for _, member := range []string{"-1", "0", "1"} {
		if !solveTestSame(t, res.Solutions[0], "lambertw(n, a)", map[string]string{"n": member, "a": "7/3"}) {
			t.Errorf("x*exp(x) = a: %s, want lambertw(n, a)", res.Solutions[0])
		}
	}
	// The value 0 has the one solution 0: lambertw(n, 0) is finite on the principal branch only.
	res, err = SolveEquationString("x*exp(x) = 0", "x")
	if err != nil || len(res.Solutions) != 1 || res.Solutions[0] != "0" || len(res.Parameters) != 0 {
		t.Errorf("x*exp(x) = 0: %v, %v, want the one solution 0", res, err)
	}
}

func TestSolveLambertRealSolutions(t *testing.T) {
	for _, c := range []struct {
		equation string
		want     []string // in increasing order
	}{
		{"x*exp(x) = 3", []string{"lambertw(3)"}},
		{"x*exp(x) = -1/5", []string{"lambertw(-1, -1/5)", "lambertw(-1/5)"}},
		{"x*exp(x) = -exp(-1)", []string{"-1"}}, // the two real branches meet
		{"x*exp(x) = -1", []string{}},           // below -1/e
		{"x*exp(x) = 0", []string{"0"}},
		{"2^x = 3*x", []string{"-lambertw(-log(2)/3)/log(2)", "-lambertw(-1, -log(2)/3)/log(2)"}},
		{"2^x = x^2", []string{"-2*lambertw(log(2)/2)/log(2)", "2", "4"}},
		{"x*log(x) = 2", []string{"exp(lambertw(2))"}},
		{"x^x = 2", []string{"exp(lambertw(log(2)))"}},
		{"exp(x) = x + 2", []string{"-2 - lambertw(-exp(-2))", "-2 - lambertw(-1, -exp(-2))"}},
	} {
		res, err := SolveEquationString(c.equation, "x")
		if err == nil {
			err = res.UseRealSolutions()
		}
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if len(res.Solutions) != len(c.want) || len(res.Parameters) != 0 {
			t.Errorf("%s: real solutions %q, want %q", c.equation, res.Solutions, c.want)
			continue
		}
		for i, want := range c.want {
			if !solveTestSame(t, res.Solutions[i], want, nil) {
				t.Errorf("%s: real solution %d is %s, want %s", c.equation, i, res.Solutions[i], want)
			}
		}
		solveTestSatisfies(t, c.equation, res, nil)
	}
	// The rational solutions are written as numbers.
	res, err := SolveEquationString("2^x = x^2", "x")
	if err == nil {
		err = res.UseRealSolutions()
	}
	if err != nil || len(res.Solutions) != 3 || res.Solutions[1] != "2" || res.Solutions[2] != "4" {
		t.Errorf("2^x = x^2: %v, %v, want 2 and 4 written as numbers", res, err)
	}
	// The values of the specification.
	for text, want := range map[string]string{
		"-lambertw(-log(2)/3)/log(2)":     "0.457822",
		"-lambertw(-1, -log(2)/3)/log(2)": "3.313178",
		"-2*lambertw(log(2)/2)/log(2)":    "-0.766664",
	} {
		diff := ast.NewSub(solveTestValue(t, text, nil), solveTestValue(t, want, nil))
		if _, hi, ok := solveBallEnds(ast.NewCall("abs", diff)); !ok || hi.Cmp(big.NewFloat(1e-6)) > 0 {
			t.Errorf("%s is not %s to six places", text, want)
		}
	}
	// A symbol on the right: the conditions say where each real branch has a value.
	res, err = SolveEquationString("x*exp(x) = a", "x")
	if err == nil {
		err = res.UseRealSolutions()
	}
	if err != nil || len(res.Solutions) != 2 || res.Conditions[0] != "a >= -exp(-1)" || res.Conditions[1] != "a > -exp(-1) and a < 0" {
		t.Errorf("x*exp(x) = a for real x: %v, %v", res, err)
	}
}

func TestSolveLambertDeclines(t *testing.T) {
	for equation, reason := range map[string]string{
		"a*x*exp(x) = 1":          "symbol a",
		"x*exp(a*x) = 1":          "symbol a",
		"x*log(x) = a":            "strip",
		"x = cos(x)":              "",
		"x*exp(x) = sin(x)":       "",
		"x^3*exp(x) = 1":          "",
		"x*exp(x) + x = 1":        "",
		"x*exp(x^2) = 1":          "",
		"exp(x) + exp(2*x)*x = 1": "",
	} {
		res, err := SolveEquationString(equation, "x")
		if !errors.Is(err, ErrSolveDeclined) || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %v, %v, want it declined with %q", equation, res, err, reason)
		}
	}
}

func TestSolveLambertLeavesOtherEquationsAlone(t *testing.T) {
	for equation, want := range map[string][]string{
		"x^2 = 4":                 {"-2", "2"},
		"abs(x-1) + abs(x+2) = 5": {"-3", "2"},
		"x*exp(2) = 3":            {"3*exp(-2)"},
	} {
		res, err := SolveEquationString(equation, "x")
		if err != nil || len(res.Solutions) != len(want) {
			t.Errorf("%s: %v, %v, want %q", equation, res, err, want)
			continue
		}
		for _, w := range want {
			found := false
			for _, got := range res.Solutions {
				found = found || solveTestSame(t, got, w, nil)
			}
			if !found {
				t.Errorf("%s: %q, want %s among them", equation, res.Solutions, w)
			}
		}
	}
	res, err := SolveEquationString("sin(x) = 1/2", "x")
	if err != nil || len(res.Parameters) != 1 || len(res.Solutions) == 0 || strings.Contains(strings.Join(res.Solutions, " "), "lambertw") {
		t.Errorf("sin(x) = 1/2: %v, %v", res, err)
	} else {
		solveTestSatisfies(t, "sin(x) = 1/2", res, nil)
	}
	res, err = SolveEquationString("exp(x) = 2", "x")
	if err != nil || len(res.Parameters) != 1 || len(res.Solutions) != 1 {
		t.Errorf("exp(x) = 2: %v, %v", res, err)
	}
}

func TestAssumesRealUnknown(t *testing.T) {
	for _, c := range []struct {
		assumptions []string
		want        bool
	}{
		{[]string{"x real"}, true},
		{[]string{"x positive"}, true},
		{[]string{"x > 0"}, true},
		{[]string{"0 < x < 1"}, true},
		{[]string{"a > x + 1"}, true},
		{[]string{"y real"}, false},
		{[]string{"x nonzero"}, false},
		{[]string{"x != 1"}, false},
		{[]string{"a > 0"}, false},
		{nil, false},
	} {
		if got := AssumesRealUnknown("x", c.assumptions); got != c.want {
			t.Errorf("AssumesRealUnknown(x, %q) = %v, want %v", c.assumptions, got, c.want)
		}
	}
}
