package cmd

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
	"ferratica/polynomial"
)

// Ferratica-3s89r: diff, ilaplace, apart and diophantine printed correct values in an
// untidy form (2*x^1*sin(x)+x^2*cos(x), sin(1*t), 1/(2*(x - 1)) + -1/(2*(x + 1)),
// [4 + (5)*k, -2 - (3)*k]). These tests pin the new text, in JSON, in text output and in the REPL,
// and check exactly that it has the value of the old text.

// cliExactlyEqual reports whether before and after are the same function: their difference is zero
// in the integrator's differential field over variable. A call to u (the unit step), which the field
// builder does not read, becomes a symbol named after its text, so two steps that print differently
// count as different.
func cliExactlyEqual(t *testing.T, before, after, variable string) bool {
	t.Helper()
	parsed, errs := parser.Parse("(" + before + ") - (" + after + ")")
	if len(errs) > 0 {
		t.Fatalf("cannot read (%s) - (%s): %v", before, after, errs)
	}
	names := map[string]string{}
	var abstract func(e ast.Expr) ast.Expr
	abstract = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: abstract(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: abstract(n.Left), Right: abstract(n.Right)}
		case *ast.CallExpr:
			if n.Callee != nil && n.Callee.Name == "u" {
				key := ast.Format(n)
				if _, seen := names[key]; !seen {
					names[key] = fmt.Sprintf("stepcall%d", len(names))
				}
				return &ast.Symbol{Name: names[key]}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = abstract(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	rf, err := polynomial.NewFieldBuilder(variable).BuildNormalized(abstract(parsed))
	if err != nil {
		t.Fatalf("the field builder cannot read (%s) - (%s): %v", before, after, err)
	}
	return rf.IsZero()
}

// jsonArgs puts --output json before the operands, so that a "--" among them (for a leading minus
// sign) does not turn the flag into an operand.
func jsonArgs(args []string) []string {
	return append([]string{args[0], "--output", "json"}, args[1:]...)
}

// cliTidyCases are real runs: old is what the command printed at 68dcf6698, want what it prints now.
var cliTidyCases = []struct {
	args      []string
	variable  string
	old, want string
}{
	{[]string{"diff", "x^2*sin(x)", "x"}, "x", "2*x^1*sin(x)+x^2*cos(x)", "2*x*sin(x) + x^2*cos(x)"},
	{[]string{"diff", "--", "-a*x^3+b*x", "x"}, "x", "-a*3*x^2+b", "-3*a*x^2 + b"},
	{[]string{"diff", "(x^2+1)/(x-1)", "x"}, "x", "(2*x^1*(x-1)-(x^2+1))/(x-1)^2", "(2*x*(x - 1) - (x^2 + 1))/(x - 1)^2"},
	{[]string{"diff", "x^3-2*x^2+x-7", "x"}, "x", "3*x^2-2*2*x^1+1", "3*x^2 - 4*x + 1"},
	{[]string{"diff", "sqrt(x^2+1)", "x"}, "x", "2*x/(2*sqrt(x^2+1))", "x/sqrt(x^2 + 1)"},
	{[]string{"diff", "cos(3*x)", "x"}, "x", "3*-sin(3*x)", "-3*sin(3*x)"},
	{[]string{"diff", "atan(x/a)", "x"}, "x", "1/a/(1+(x/a)^2)", "1/(a*(1 + (x/a)^2))"},
	{[]string{"diff", "exp(2*x)*log(x)", "x"}, "x", "2*exp(2*x)*log(x)+exp(2*x)*(1/x)", "2*exp(2*x)*log(x) + exp(2*x)/x"},
	{[]string{"diff", "sin(x)^2", "x"}, "x", "2*sin(x)^1*cos(x)", "2*sin(x)*cos(x)"},
	{[]string{"diff", "a*x+b", "x"}, "x", "a", "a"},
	{[]string{"diff", "5", "x"}, "x", "0", "0"},
	{[]string{"ilaplace", "1/(s^2+1)", "s", "t"}, "t", "sin(1*t)", "sin(t)"},
	{[]string{"ilaplace", "1/(s^2+4)", "s", "t"}, "t", "(1/2)*(sin(2*t))", "(1/2)*sin(2*t)"},
	{[]string{"ilaplace", "s/(s^2+1)", "s", "t"}, "t", "cos(1*t)", "cos(t)"},
	{[]string{"ilaplace", "1/(s-1)", "s", "t"}, "t", "exp((1)*t)", "exp(t)"},
	{[]string{"ilaplace", "1/((s+1)^2+1)", "s", "t"}, "t", "exp((-1)*t)*sin(1*t)", "exp(-t)*sin(t)"},
	{[]string{"ilaplace", "1/(s^2-1)", "s", "t"}, "t", "(1/2)*(exp((1)*t)) + (-1/2)*(exp((-1)*t))", "(1/2)*exp(t) - (1/2)*exp(-t)"},
	{[]string{"ilaplace", "1/(s*(s^2+1))", "s", "t"}, "t", "1 - (cos(1*t))", "1 - cos(t)"},
	{[]string{"ilaplace", "2/s^3", "s", "t"}, "t", "(2)*((1/2)*(t^2))", "t^2"},
	{[]string{"ilaplace", "exp(-2*s)/s", "s", "t"}, "t", "heaviside(t-2)", "heaviside(t - 2)"},
	{[]string{"ilaplace", "(s+2)/(s^2+2*s+5)", "s", "t"}, "t", "exp(-t)*(cos(2*t) + (1/2)*sin(2*t))", "exp(-t)*(cos(2*t) + (1/2)*sin(2*t))"},
	{[]string{"ilaplace", "1/s^2", "s", "t"}, "t", "t", "t"},
	{[]string{"apart", "1/(x^2-1)", "x"}, "x", "1/(2*(x - 1)) + -1/(2*(x + 1))", "1/(2*(x - 1)) - 1/(2*(x + 1))"},
	{[]string{"apart", "--", "-1/(x^2-1)", "x"}, "x", "-1/(2*(x - 1)) + 1/(2*(x + 1))", "-1/(2*(x - 1)) + 1/(2*(x + 1))"},
	{[]string{"apart", "1/((x-1)^2*(x+1))", "x"}, "x", "1/(4*(x + 1)) + -1/(4*(x - 1)) + 1/(2*(x - 1)^2)", "1/(4*(x + 1)) - 1/(4*(x - 1)) + 1/(2*(x - 1)^2)"},
	{[]string{"apart", "1/(x^2-a^2)", "x"}, "x", "(-1 / (2*a))/(x + a) + (1 / (2*a))/(x - a)", "-1/(2*a*(x + a)) + 1/(2*a*(x - a))"},
	{[]string{"apart", "1/(x^3-x)", "x"}, "x", "1/(2*(x + 1)) + 1/(2*(x - 1)) + -1/x", "1/(2*(x + 1)) + 1/(2*(x - 1)) - 1/x"},
	{[]string{"apart", "x^2/(x-1)", "x"}, "x", "x + 1 + 1/(x - 1)", "x + 1 + 1/(x - 1)"},
	{[]string{"apart", "1/(x^2+1)", "x"}, "x", "1/(x^2 + 1)", "1/(x^2 + 1)"},
}

func TestAlgebraCLITidyOutput(t *testing.T) {
	for _, tc := range cliTidyCases {
		got := runAlgebraOK(t, jsonArgs(tc.args)...)
		if got.Result != tc.want {
			t.Errorf("%v: %q, want %q", tc.args, got.Result, tc.want)
			continue
		}
		if strings.ReplaceAll(tc.old, " ", "") == strings.ReplaceAll(got.Result, " ", "") {
			continue // the check cannot read heaviside
		}
		if !cliExactlyEqual(t, tc.old, got.Result, tc.variable) {
			t.Errorf("%v: %q has another value than the old %q", tc.args, got.Result, tc.old)
		}
	}
}

// TestAlgebraCLITidyTextOutput: the text output prints the same string as the JSON result.
func TestAlgebraCLITidyTextOutput(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"diff", "x^2*sin(x)", "x"}, "2*x*sin(x) + x^2*cos(x)"},
		{[]string{"ilaplace", "1/(s^2+1)", "s", "t"}, "sin(t)"},
		{[]string{"apart", "1/(x^2-1)", "x"}, "1/(2*(x - 1)) - 1/(2*(x + 1))"},
		{[]string{"diophantine", "6", "10", "4"}, "[4 + 5*k, -2 - 3*k]"},
	} {
		resetCommandFlags()
		rootCmd.SetArgs(tc.args)
		var err error
		out := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
		rootCmd.SetArgs(nil)
		resetCommandFlags()
		if err != nil || !strings.Contains(out, tc.want) {
			t.Errorf("%v as text: %q, %v; want it to contain %q", tc.args, out, err, tc.want)
		}
	}
}

func TestAlgebraCLITidyDiophantine(t *testing.T) {
	for _, tc := range []struct {
		args              []string
		oldX, oldY        string
		wantX, wantY, res string
	}{
		{[]string{"6", "10", "4"}, "4 + (5)*k", "-2 - (3)*k", "4 + 5*k", "-2 - 3*k", "[4 + 5*k, -2 - 3*k]"},
		{[]string{"3", "5", "1"}, "2 + (5)*k", "-1 - (3)*k", "2 + 5*k", "-1 - 3*k", "[2 + 5*k, -1 - 3*k]"},
		{[]string{"--", "-3", "5", "1"}, "-2 + (5)*k", "-1 + (3)*k", "-2 + 5*k", "-1 + 3*k", "[-2 + 5*k, -1 + 3*k]"},
		{[]string{"--", "3", "-5", "1"}, "2 - (5)*k", "1 - (3)*k", "2 - 5*k", "1 - 3*k", "[2 - 5*k, 1 - 3*k]"},
		{[]string{"--", "12", "18", "-6"}, "1 + (3)*k", "-1 - (2)*k", "1 + 3*k", "-1 - 2*k", "[1 + 3*k, -1 - 2*k]"},
		{[]string{"4", "6", "0"}, "0 + (3)*k", "0 - (2)*k", "3*k", "-2*k", "[3*k, -2*k]"},
		{[]string{"0", "5", "10"}, "k", "2", "k", "2", "[k, 2]"},
		{[]string{"7", "0", "14"}, "2", "-k", "2", "-k", "[2, -k]"},
	} {
		got := runAlgebraOK(t, jsonArgs(append([]string{"diophantine"}, tc.args...))...)
		if got.Result != tc.res || len(got.Solutions) != 2 || got.Solutions[0] != tc.wantX || got.Solutions[1] != tc.wantY ||
			strings.Join(got.Parameters, ",") != "k" {
			t.Errorf("diophantine %v: result %q, solutions %q, parameters %q", tc.args, got.Result, got.Solutions, got.Parameters)
			continue
		}
		if !cliExactlyEqual(t, tc.oldX, tc.wantX, "k") || !cliExactlyEqual(t, tc.oldY, tc.wantY, "k") {
			t.Errorf("diophantine %v: [%s, %s] has another value than [%s, %s]", tc.args, tc.wantX, tc.wantY, tc.oldX, tc.oldY)
		}
	}
}

// TestReplTidyOutput: the REPL prints apart, ilaplace, inverse_laplace and linear_diophantine in
// the same form as the subcommands.
func TestReplTidyOutput(t *testing.T) {
	for _, tc := range []struct{ input, want string }{
		{"apart(1/(x^2-1), x)", "1/(2*(x - 1)) - 1/(2*(x + 1))"},
		{"apart(1/(x^2-a^2), x)", "-1/(2*a*(x + a)) + 1/(2*a*(x - a))"},
		{"ilaplace(1/(s^2+1), s, t)", "sin(t)"},
		{"inverse_laplace(1/(s^2-1), s, t)", "(1/2)*exp(t) - (1/2)*exp(-t)"},
		{"inverse_laplace(1/(s+2), s, t)", "exp(-2*t)"},
		{"ilaplace(2/s^3, s, t)", "t^2"},
		{"linear_diophantine(6, 10, 14)", "x = 14 + 5*k, y = -7 - 3*k, k in Z"},
		{"linear_diophantine(4, 6, 0)", "x = 3*k, y = -2*k, k in Z"},
	} {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil || !handled {
			t.Fatalf("%s: handled %v, error %v", tc.input, handled, err)
		}
		if !strings.HasSuffix(strings.TrimSpace(out), "= "+tc.want) {
			t.Errorf("%s printed %q, want it to end with %q", tc.input, out, "= "+tc.want)
		}
	}
}
