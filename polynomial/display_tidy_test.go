package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// tidyOracleUnknownCalls are functions the field builder rejects. The value check replaces each
// call to one of them by a symbol, one symbol per call text: two calls that print differently get
// different symbols, so the abstraction can fail a check but never pass a wrong one.
var tidyOracleUnknownCalls = map[string]bool{"u": true, "kroneckerdelta": true, "delta": true}

// tidyExactlyEqual reports whether before and after are the same function: their difference is
// zero in the differential field the integrator builds over variable, an exact computation. The
// texts are read by the parser alone, so the check does not go through the code under test.
func tidyExactlyEqual(t *testing.T, before, after, variable string) bool {
	t.Helper()
	parsed, errs := parser.Parse("(" + before + ") - (" + after + ")")
	if len(errs) > 0 {
		t.Fatalf("cannot read (%s) - (%s): %v", before, after, errs)
	}
	names := map[string]string{}
	abstracted := mapExprAST(parsed, func(e ast.Expr) ast.Expr {
		call, ok := e.(*ast.CallExpr)
		if !ok || call.Callee == nil || !tidyOracleUnknownCalls[call.Callee.Name] {
			return e
		}
		key := ast.Format(call)
		if _, seen := names[key]; !seen {
			names[key] = fmt.Sprintf("tidycall%d", len(names))
		}
		return &ast.Symbol{Name: names[key]}
	})
	rf, err := NewFieldBuilder(variable).BuildNormalized(abstracted)
	if err != nil {
		t.Fatalf("the field builder cannot read (%s) - (%s): %v", before, after, err)
	}
	return rf.IsZero()
}

// TestTidyDisplayString pins the display form of the text the command-line subcommands printed
// before Ferratica-3s89r (diff, ilaplace and apart), with the general cases around it
// (negative coefficients, parameters, zero terms, nested sums and quotients, powers), and checks
// exactly that each reprinted text has the value of its input.
func TestTidyDisplayString(t *testing.T) {
	for _, tc := range []struct{ in, want, variable string }{
		// diff
		{"2*x^1*sin(x)+x^2*cos(x)", "2*x*sin(x) + x^2*cos(x)", "x"},
		{"-a*3*x^2+b", "-3*a*x^2 + b", "x"},
		{"2*exp(2*x)*log(x)+exp(2*x)*(1/x)", "2*exp(2*x)*log(x) + exp(2*x)/x", "x"},
		{"(2*x^1*(x-1)-(x^2+1))/(x-1)^2", "(2*x*(x - 1) - (x^2 + 1))/(x - 1)^2", "x"},
		{"2*sin(x)^1*cos(x)", "2*sin(x)*cos(x)", "x"},
		{"3*x^2-2*2*x^1+1", "3*x^2 - 4*x + 1", "x"},
		{"2*x/(2*sqrt(x^2+1))", "x/sqrt(x^2 + 1)", "x"},
		{"x^x*(log(x)+x/x)", "x^x*(log(x) + x/x)", "x"},
		{"3*-sin(3*x)", "-3*sin(3*x)", "x"},
		{"1/a/(1+(x/a)^2)", "1/(a*(1 + (x/a)^2))", "x"},
		{"-1/x^2", "-1/x^2", "x"},
		// ilaplace
		{"sin(1*t)", "sin(t)", "t"},
		{"(1/2)*(sin(2*t))", "(1/2)*sin(2*t)", "t"},
		{"exp((-1)*t)*sin(1*t)", "exp(-t)*sin(t)", "t"},
		{"exp((1)*t)", "exp(t)", "t"},
		{"(1/2)*(exp((1)*t)) + (-1/2)*(exp((-1)*t))", "(1/2)*exp(t) - (1/2)*exp(-t)", "t"},
		{"1 - (cos(1*t))", "1 - cos(t)", "t"},
		{"(2)*((1/2)*(t^2))", "t^2", "t"},
		{"u(t-2)", "u(t - 2)", "t"},
		{"((tan(t) - tan(t)^2 + 1)*exp(-t))/(tan(t)^2 + 1)", "(tan(t) - tan(t)^2 + 1)*exp(-t)/(tan(t)^2 + 1)", "t"},
		// apart
		{"1/(2*(x - 1)) + -1/(2*(x + 1))", "1/(2*(x - 1)) - 1/(2*(x + 1))", "x"},
		{"(-1 / (2*a))/(x + a) + (1 / (2*a))/(x - a)", "-1/(2*a*(x + a)) + 1/(2*a*(x - a))", "x"},
		{"1/(4*(x + 1)) + -1/(4*(x - 1)) + 1/(2*(x - 1)^2)", "1/(4*(x + 1)) - 1/(4*(x - 1)) + 1/(2*(x - 1)^2)", "x"},
		{"-x/(x^2 + 1) + 1/x", "-x/(x^2 + 1) + 1/x", "x"},
		{"x + 1 + 1/(x - 1)", "x + 1 + 1/(x - 1)", "x"},
		// signs
		{"a + -b", "a - b", "x"},
		{"a - -b", "a + b", "x"},
		{"a - (-3)*b", "a + 3*b", "x"},
		{"-(a + b)", "-(a + b)", "x"},
		{"x - -(a + b)", "x + a + b", "x"},
		{"x + (y + z)", "x + y + z", "x"},
		{"x + (y - z)", "x + y - z", "x"},
		{"x - (y - z)", "x - (y - z)", "x"},
		{"x - (y + -z)", "x - (y - z)", "x"},
		{"--x", "x", "x"},
		{"-(-2)*x", "2*x", "x"},
		{"x*(-y)*(-z)", "x*y*z", "x"},
		{"-x*y/(-z)", "x*y/z", "x"},
		// zero terms and ones
		{"0 + x*1 + 0*y", "x", "x"},
		{"x - 0", "x", "x"},
		{"1*x^1/1", "x", "x"},
		{"0", "0", "x"},
		{"-0", "0", "x"},
		// numbers
		{"-3", "-3", "x"},
		{"1/2", "1/2", "x"},
		{"-1/2", "-1/2", "x"},
		{"x - 1/2", "x - 1/2", "x"},
		{"(-1/2)*x", "-(1/2)*x", "x"},
		{"2/3*x/(4/5)", "(5/6)*x", "x"},
		{"6*x/(4*y)", "3*x/(2*y)", "x"},
		{"x/(y/2)", "2*x/y", "x"},
		{"a/(b/c)", "a*c/b", "x"},
		{"0.5*x", "(1/2)*x", "x"},
		// powers
		{"(-2)^x", "(-2)^x", "x"},
		{"-2^x", "-2^x", "x"},
		{"(-x)^3", "(-x)^3", "x"},
		{"x^(-1)", "x^(-1)", "x"},
		{"x^(1/2)", "x^(1/2)", "x"},
		{"(1/2)^x", "(1/2)^x", "x"},
		{"x^(a+b)", "x^(a + b)", "x"},
		{"x^(2*a)", "x^(2*a)", "x"},
		{"(x+1)^(1*2)", "(x + 1)^2", "x"},
		{"x^y^z", "x^(y^z)", "x"},
		{"(a*x)^2", "(a*x)^2", "x"},
		// calls and parameters
		{"sin((-1)*a*x)", "sin(-a*x)", "x"},
		{"log(x + -1)", "log(x - 1)", "x"},
		{"sqrt(a + -b)*1", "sqrt(a - b)", "x"},
	} {
		got := TidyDisplayString(tc.in)
		if got != tc.want {
			t.Errorf("TidyDisplayString(%q) = %q, want %q", tc.in, got, tc.want)
			continue
		}
		if again := TidyDisplayString(got); again != got {
			t.Errorf("TidyDisplayString is not idempotent on %q: %q", got, again)
		}
		if !tidyExactlyEqual(t, tc.in, got, tc.variable) {
			t.Errorf("TidyDisplayString(%q) = %q has another value", tc.in, got)
		}
	}
}

// TestTidyDisplayOracleTamperControl shows that the exact value check fails a wrong reprint: one
// sign, one coefficient, one exponent and one call argument changed.
func TestTidyDisplayOracleTamperControl(t *testing.T) {
	for _, tc := range []struct{ in, wrong, variable string }{
		{"2*x^1*sin(x)+x^2*cos(x)", "2*x*sin(x) - x^2*cos(x)", "x"},
		{"(2)*((1/2)*(t^2))", "2*t^2", "t"},
		{"1/(2*(x - 1)) + -1/(2*(x + 1))", "1/(2*(x - 1)) - 1/(2*(x + 1))^2", "x"},
		{"u(t-2)", "u(t + 2)", "t"},
	} {
		if tidyExactlyEqual(t, tc.in, tc.wrong, tc.variable) {
			t.Errorf("the value check accepts %q for %q", tc.wrong, tc.in)
		}
	}
}

// TestTidyDisplayStringLeavesOtherText: text the parser does not read, such as a root sum or a
// family of integers, comes back unchanged, and so does a division by a literal zero, apart from
// its children.
func TestTidyDisplayStringLeavesOtherText(t *testing.T) {
	for _, s := range []string{
		"",
		"x arbitrary integer, y arbitrary integer",
		"x = 4 + 5*k, y = -2 - 3*k, k in Z",
		"Σ_{r: r^3 + r + 1 = 0} r^n/(3*r^2 + 1)",
		"Non-elementary integral",
	} {
		if got := TidyDisplayString(s); got != s {
			t.Errorf("TidyDisplayString(%q) = %q, want it unchanged", s, got)
		}
	}
	if got := TidyDisplayString("1*x/(0*y)"); got != "x/0" {
		t.Errorf("TidyDisplayString(1*x/(0*y)) = %q, want x/0", got)
	}
}

// TestTidyDisplayStringLargeSum: the parser's left-deep sum of 4000 terms prints back without
// parentheses (cmd's diff of a 1326-term expansion runs the pass on every answer).
func TestTidyDisplayStringLargeSum(t *testing.T) {
	var terms []string
	for i := 1; i <= 4000; i++ {
		terms = append(terms, fmt.Sprintf("%d*x^%d*1", i, i))
	}
	got := TidyDisplayString(strings.Join(terms, " + -"))
	if strings.Contains(got, "(") || strings.Count(got, " - ") != 3999 || !strings.HasPrefix(got, "x - 2*x^2 - 3*x^3") {
		t.Fatalf("TidyDisplayString of a 4000-term sum: %.120s", got)
	}
}

// TestTidyDisplayStringComplexUnitAndOtherCalls: the imaginary unit is a literal of the parser and
// prints as i; a call of several arguments prints them spaced. The field builder reads neither
// atan2 nor every complex form, so these are pinned without the value check.
func TestTidyDisplayStringComplexUnitAndOtherCalls(t *testing.T) {
	for in, want := range map[string]string{
		"(1)*i*x + -i":          "i*x - i",
		"x^i":                   "x^i",
		"2*i/(1*x)":             "2*i/x",
		"atan2(-1*y, 1*x)":      "atan2(-y, x)",
		"[1*x, -1*y, 0 + z]":    "[x, -y, z]",
		"besselj(0, (2)*x)*1":   "besselj(0, 2*x)",
		"f(x)^1 + -(1/2)*g(-x)": "f(x) - (1/2)*g(-x)",
	} {
		if got := TidyDisplayString(in); got != want {
			t.Errorf("TidyDisplayString(%q) = %q, want %q", in, got, want)
		}
	}
}

// TestLinearDiophantineStringForms pins the family text of LinearDiophantineString (its
// coefficients were printed in parentheses, 4 + (5)*k, before Ferratica-3s89r), checks
// that each family solves a*x + b*y = c for k = -3..3, and checks exactly that the old text and the
// new have the same value.
func TestLinearDiophantineStringForms(t *testing.T) {
	for _, tc := range []struct {
		a, b, c       int64
		want, oldText string
	}{
		{6, 10, 4, "x = 4 + 5*k, y = -2 - 3*k, k in Z", "x = 4 + (5)*k, y = -2 - (3)*k, k in Z"},
		{3, 5, 1, "x = 2 + 5*k, y = -1 - 3*k, k in Z", "x = 2 + (5)*k, y = -1 - (3)*k, k in Z"},
		{-3, 5, 1, "x = -2 + 5*k, y = -1 + 3*k, k in Z", "x = -2 + (5)*k, y = -1 + (3)*k, k in Z"},
		{3, -5, 1, "x = 2 - 5*k, y = 1 - 3*k, k in Z", "x = 2 - (5)*k, y = 1 - (3)*k, k in Z"},
		{4, 6, 0, "x = 3*k, y = -2*k, k in Z", "x = 0 + (3)*k, y = 0 - (2)*k, k in Z"},
		{-4, -6, 0, "x = -3*k, y = 2*k, k in Z", "x = 0 - (3)*k, y = 0 + (2)*k, k in Z"},
		{0, 5, 10, "x = k, y = 2, k in Z", "x = k, y = 2, k in Z"},
		{7, 0, 14, "x = 2, y = -k, k in Z", "x = 2, y = -k, k in Z"},
		{1, 1, 1, "x = k, y = 1 - k, k in Z", "x = k, y = 1 - k, k in Z"},
		{12, 18, -6, "x = 1 + 3*k, y = -1 - 2*k, k in Z", "x = 1 + (3)*k, y = -1 - (2)*k, k in Z"},
	} {
		got, err := LinearDiophantineString(fmt.Sprint(tc.a), fmt.Sprint(tc.b), fmt.Sprint(tc.c))
		if err != nil || got != tc.want {
			t.Errorf("LinearDiophantineString(%d, %d, %d) = %q, %v; want %q", tc.a, tc.b, tc.c, got, err, tc.want)
			continue
		}
		gotX, gotY := diophantineSides(t, got)
		oldX, oldY := diophantineSides(t, tc.oldText)
		if !tidyExactlyEqual(t, oldX, gotX, "k") || !tidyExactlyEqual(t, oldY, gotY, "k") {
			t.Errorf("%d, %d, %d: %q has another value than %q", tc.a, tc.b, tc.c, got, tc.oldText)
		}
		for k := int64(-3); k <= 3; k++ {
			x, y := diophantineAt(t, gotX, k), diophantineAt(t, gotY, k)
			lhs := new(big.Rat).Add(new(big.Rat).Mul(big.NewRat(tc.a, 1), x), new(big.Rat).Mul(big.NewRat(tc.b, 1), y))
			if lhs.Cmp(big.NewRat(tc.c, 1)) != 0 {
				t.Errorf("%d, %d, %d at k = %d: x = %s, y = %s give %s", tc.a, tc.b, tc.c, k, x, y, lhs)
			}
		}
	}
	if got, err := LinearDiophantineString("2", "4", "3"); err != nil || got != "no solution" {
		t.Errorf("2x + 4y = 3: %q, %v", got, err)
	}
}

func diophantineSides(t *testing.T, family string) (string, string) {
	t.Helper()
	parts := strings.Split(family, ", ")
	if len(parts) != 3 || !strings.HasPrefix(parts[0], "x = ") || !strings.HasPrefix(parts[1], "y = ") {
		t.Fatalf("not a family: %q", family)
	}
	return strings.TrimPrefix(parts[0], "x = "), strings.TrimPrefix(parts[1], "y = ")
}

func diophantineAt(t *testing.T, side string, k int64) *big.Rat {
	t.Helper()
	parsed, errs := parser.Parse(side)
	if len(errs) > 0 {
		t.Fatalf("cannot read %q: %v", side, errs)
	}
	at := mapExprAST(parsed, func(e ast.Expr) ast.Expr {
		if s, ok := e.(*ast.Symbol); ok && s.Name == "k" {
			return ast.NewNumberLiteral(big.NewRat(k, 1))
		}
		return e
	})
	v, ok := evalNumericRationalConstant(at)
	if !ok {
		t.Fatalf("%q at k = %d is not a number", side, k)
	}
	return v
}
