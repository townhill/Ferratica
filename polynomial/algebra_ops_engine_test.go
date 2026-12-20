package polynomial

import (
	"fmt"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// Engine-level tests of the Z-transform (z_transform.go) and of the explicit dsolve
// (dsolve_cli.go). The command-line tests in cmd/algebra_cli_ops_test.go check the results end
// to end; these cover the steps in between.

func opsEval(t *testing.T, expr string, point map[string]complex128) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(expr, "")
	if err != nil {
		t.Fatalf("cannot read %q: %v", expr, err)
	}
	v := ev.Eval(point)
	if v.Err != "" {
		t.Fatalf("%q has no value at %v: %s", expr, point, v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

func opsAgree(t *testing.T, got, want string, points ...map[string]complex128) {
	t.Helper()
	for _, p := range points {
		g, w := opsEval(t, got, p), opsEval(t, want, p)
		if cmplx.Abs(g-w) > 1e-9*(1+cmplx.Abs(w)) {
			t.Errorf("%q = %v but %q = %v at %v", got, g, want, w, p)
		}
	}
}

func TestAffineInSymbol(t *testing.T) {
	point := map[string]complex128{"n": 1.7, "a": 0.6, "b": -1.3}
	for _, tc := range []struct {
		expr string
		ok   bool
	}{
		{"n", true}, {"3", true}, {"a", true}, {"2*n + 1", true}, {"-(n/3 - a)", true},
		{"a*n + b*n - 4", true}, {"(n + 1)/b", true}, {"n*a*2", true},
		{"n^2", false}, {"n*n", false}, {"1/n", false}, {"sin(n)", false}, {"a^n", false}, {"(n+1)*(n+2)", false},
	} {
		parsed, err := parseStandaloneExpr(tc.expr)
		if err != nil {
			t.Fatal(err)
		}
		p, q, ok := affineInSymbol(parsed, "n")
		if ok != tc.ok {
			t.Errorf("affineInSymbol(%s) ok = %v, want %v", tc.expr, ok, tc.ok)
			continue
		}
		if !ok {
			continue
		}
		if containsVariable(p, "n") || containsVariable(q, "n") {
			t.Errorf("affineInSymbol(%s) = (%s, %s) still contains n", tc.expr, ast.Format(p), ast.Format(q))
		}
		opsAgree(t, "("+ast.Format(p)+")*n + ("+ast.Format(q)+")", tc.expr, point)
	}
}

// The expansion rewrites the sequence by exact identities, so the sum of its terms is the
// sequence again at every integer n.
func TestZTransformExpansionIsExact(t *testing.T) {
	for _, f := range []string{
		"(n+1)^3", "sin(n)*sin(2*n)", "sin(n)*cos(2*n)", "cos(n)*sin(2*n)", "cos(n)*cos(2*n)",
		"sin(b*n + a)", "cos(b*n - a)", "sinh(n/2 + a)", "cosh(a*n)", "2^(3*n - 1)", "exp(2 - n)",
		"n^2*a^n*sin(b*n)^2", "(2^n + n)^2/5^n", "1/(3*2^n)", "(a^n)^(-2)", "sin(n)^3*cos(n)",
	} {
		parsed, err := parseStandaloneExpr(f)
		if err != nil {
			t.Fatal(err)
		}
		terms, err := ztExpand(parsed, "n")
		if err != nil {
			t.Errorf("ztExpand(%s): %v", f, err)
			continue
		}
		parts := []string{"0"}
		for _, term := range ztCollect(terms) {
			part := fmt.Sprintf("(%s)*n^%d", ast.Format(term.coeff), term.deg)
			if term.base != nil {
				part += "*(" + ast.Format(term.base) + ")^n"
			}
			switch term.trig {
			case ztSin:
				part += "*sin((" + ast.Format(term.freq) + ")*n)"
			case ztCos:
				part += "*cos((" + ast.Format(term.freq) + ")*n)"
			}
			parts = append(parts, part)
		}
		for _, n := range []complex128{0, 1, 2, 5} {
			opsAgree(t, strings.Join(parts, " + "), f, map[string]complex128{"n": n, "a": 0.6, "b": -1.3})
		}
	}
}

func TestZTransformStringShapes(t *testing.T) {
	for _, tc := range []struct{ f, want string }{
		{"n", "z/(z-1)^2"},
		{"1", "z/(z-1)"},
		{"2^n", "z/(z-2)"},
		{"0", "0"},
		{"n - n", "0"},
		{"sin(n)^2 + cos(n)^2", "z/(z-1)"},
	} {
		got, err := ZTransformString(tc.f, "n", "z")
		if err != nil || got != tc.want {
			t.Errorf("ZTransformString(%q) = %q, %v; want %q", tc.f, got, err, tc.want)
		}
	}
	// Other names for the two variables.
	got, err := ZTransformString("k*3^k", "k", "w")
	if err != nil {
		t.Fatal(err)
	}
	opsAgree(t, got, "3*w/(w-3)^2", map[string]complex128{"w": 5.5}, map[string]complex128{"w": complex(1, 4)})

	for _, bad := range []struct{ f, n, z string }{
		{"n", "n", "n"}, {"z*n", "n", "z"}, {"1/n", "n", "z"}, {"gamma(n)", "n", "z"},
		{"n^(1/2)", "n", "z"}, {"n^a", "n", "z"}, {"sin(n)/cos(n)", "n", "z"}, {"(n+1)^100", "n", "z"},
		{"abs(n)", "n", "z"}, {"2^(n^2)", "n", "z"},
	} {
		if got, err := ZTransformString(bad.f, bad.n, bad.z); err == nil {
			t.Errorf("ZTransformString(%q, %s, %s) = %q, want an error", bad.f, bad.n, bad.z, got)
		}
	}
}

func TestParseODEConditionString(t *testing.T) {
	for _, tc := range []struct {
		in   string
		want ODECondition
	}{
		{"y(0) = 1", ODECondition{0, "0", "1"}},
		{"y'(0)=0", ODECondition{1, "0", "0"}},
		{" y''( pi/2 ) = a + 1 ", ODECondition{2, "pi/2", "a + 1"}},
		{"y((1+2)) = exp(1)", ODECondition{0, "(1+2)", "exp(1)"}},
	} {
		got, err := ParseODEConditionString(tc.in, "y")
		if err != nil || got != tc.want {
			t.Errorf("ParseODEConditionString(%q) = %+v, %v; want %+v", tc.in, got, err, tc.want)
		}
	}
	for _, bad := range []string{"y0 = 1", "y(0)", "z(0) = 1", "y(0) = ", "y() = 1", "y(0 = 1", "y'(1+) = 2", "1 = y(0)"} {
		if got, err := ParseODEConditionString(bad, "y"); err == nil {
			t.Errorf("ParseODEConditionString(%q) = %+v, want an error", bad, got)
		}
	}
}

// Every branch dsolveInvertImplicit returns satisfies the relation it was given.
func TestDSolveInvertImplicit(t *testing.T) {
	point := map[string]complex128{"x": 0.3, "C1": 0.2}
	for _, tc := range []struct {
		implicit string
		branches int
	}{
		{"y = x + C1", 1},
		{"-(y^(-1)) = (1/2)*x^2 + C1", 1},
		{"(1/2)*y^2 = (1/2)*x^2 + C1", 2},
		{"arctan(y) = x + C1", 1},
		{"log(y) = x + C1", 1},
		{"exp(y) = x + C1 + 2", 1},
		{"x + C1 = 3*y - 2", 1},
		{"2/(y + 1) = x + C1", 1},
		{"log((y - 2)/(y - 1)) = x + C1", 1},
		{"3 - y^3/5 = x + C1", 1},
		{"2*y + 3*y - 1 = x + C1", 1},
		{"sqrt(y) = x + C1", 1},
		{"y^4 = x + C1 + 1", 2},
	} {
		branches, ok := dsolveInvertImplicit(tc.implicit, "y")
		if !ok || len(branches) != tc.branches {
			t.Errorf("dsolveInvertImplicit(%q) = %q, %v; want %d branch(es)", tc.implicit, branches, ok, tc.branches)
			continue
		}
		lhs, rhs, _ := splitTopLevelEquality(tc.implicit)
		for _, branch := range branches {
			if strings.Contains(branch, "y") {
				t.Errorf("dsolveInvertImplicit(%q): the branch %s still contains y", tc.implicit, branch)
				continue
			}
			substituted, err := SubsExprString("("+lhs+") - ("+rhs+")", map[string]string{"y": "(" + branch + ")"})
			if err != nil {
				t.Fatal(err)
			}
			if r := opsEval(t, substituted, point); cmplx.Abs(r) > 1e-9 {
				t.Errorf("dsolveInvertImplicit(%q): the branch %s leaves a residual %v", tc.implicit, branch, r)
			}
		}
	}
	for _, implicit := range []string{
		"y + exp(y) = x + C1", // y twice, not linear
		"y*log(y) = x",
		"gamma(y) = x",
		"y^(1/2)*y = x",
		"2^y = x",
		"y = x + y^2",
		"x + C1",
	} {
		if branches, ok := dsolveInvertImplicit(implicit, "y"); ok {
			t.Errorf("dsolveInvertImplicit(%q) = %q, want it declined", implicit, branches)
		}
	}
}

func TestDSolveDetString(t *testing.T) {
	for _, tc := range []struct {
		m    [][]string
		want string
	}{
		{[][]string{{"a"}}, "a"},
		{[][]string{{"a", "b"}, {"c", "d"}}, "a*d - b*c"},
		{[][]string{{"2", "0", "1"}, {"1", "3", "2"}, {"1", "1", "1"}}, "0"},
		{[][]string{{"a", "b", "c"}, {"0", "d", "b"}, {"0", "0", "c"}}, "a*d*c"},
	} {
		opsAgree(t, dsolveDetString(tc.m), tc.want, map[string]complex128{"a": 0.7, "b": -1.9, "c": 2.3, "d": 0.4})
	}
}

// The check is what stands between a wrong candidate and the user: it must reject a function
// that does not solve the equation, and a solution that misses a condition.
func TestDSolveCheckSolutionRejects(t *testing.T) {
	residual, depName, err := dsolveResidual("y'' + y = 0", "y", "t")
	if err != nil {
		t.Fatal(err)
	}
	if err := dsolveCheckSolution(residual, depName, "t", "C1*cos(t) + C2*sin(t)", nil); err != nil {
		t.Errorf("the general solution was rejected: %v", err)
	}
	for _, wrong := range []string{"C1*cos(2*t)", "exp(t)", "t", "cos(t) + t^2/1000000", "C1*cosh(t)"} {
		if err := dsolveCheckSolution(residual, depName, "t", wrong, nil); err == nil {
			t.Errorf("%s was accepted as a solution of y'' + y = 0", wrong)
		}
	}
	conditions := []ODECondition{{0, "0", "1"}, {1, "0", "0"}}
	if err := dsolveCheckSolution(residual, depName, "t", "cos(t)", conditions); err != nil {
		t.Errorf("cos(t) was rejected for y(0) = 1, y'(0) = 0: %v", err)
	}
	for _, wrong := range []string{"sin(t)", "2*cos(t)", "cos(t) + sin(t)"} {
		if err := dsolveCheckSolution(residual, depName, "t", wrong, conditions); err == nil {
			t.Errorf("%s was accepted for y(0) = 1, y'(0) = 0", wrong)
		}
	}
	// A candidate that cannot be evaluated is not accepted either.
	if err := dsolveCheckSolution(residual, depName, "t", "int(cos(t), t)", nil); err == nil {
		t.Error("an unevaluated integral was accepted")
	}
	// A nonlinear equation: both branches of the solution, and a function that is not one.
	residual, depName, err = dsolveResidual("y' = x/y", "y", "x")
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{"sqrt(x^2 + 2*C1)", "-sqrt(x^2 + 2*C1)"} {
		if err := dsolveCheckSolution(residual, depName, "x", s, nil); err != nil {
			t.Errorf("%s was rejected for y' = x/y: %v", s, err)
		}
	}
	if err := dsolveCheckSolution(residual, depName, "x", "x^2/2 + C1", nil); err == nil {
		t.Error("x^2/2 + C1 was accepted for y' = x/y")
	}
}

func TestDSolveExplicitString(t *testing.T) {
	// No conditions: the general solution with its constants.
	got, err := DSolveExplicitString("y' + 2*y = 0", "y", "t", nil)
	if err != nil || len(got.Solutions) != 1 || strings.Join(got.Constants, ",") != "C1" || got.Type != "first_order_linear" {
		t.Fatalf("y' + 2*y = 0: %+v, %v", got, err)
	}
	opsAgree(t, got.Solutions[0], "C1*exp(-2*t)", map[string]complex128{"t": 0.7, "C1": 1.3})

	// y(x) notation for the function, and a condition away from 0.
	got, err = DSolveExplicitString("diff(y(x), x) = 3*y(x)", "y(x)", "x", []ODECondition{{0, "1", "2"}})
	if err != nil || len(got.Solutions) != 1 || len(got.Constants) != 0 {
		t.Fatalf("y' = 3*y, y(1) = 2: %+v, %v", got, err)
	}
	opsAgree(t, got.Solutions[0], "2*exp(3*(x - 1))", map[string]complex128{"x": 0.4}, map[string]complex128{"x": 1.6})

	// A periodic condition: tan(C1) = 1 has many solutions, and one is taken.
	got, err = DSolveExplicitString("y' = y^2 + 1", "y", "x", []ODECondition{{0, "0", "1"}})
	if err != nil || len(got.Solutions) != 1 {
		t.Fatalf("y' = y^2 + 1, y(0) = 1: %+v, %v", got, err)
	}
	opsAgree(t, got.Solutions[0], "tan(x + pi/4)", map[string]complex128{"x": 0.2}, map[string]complex128{"x": -0.5})

	for _, tc := range []struct {
		ode        string
		conditions []ODECondition
	}{
		{"y' = sin(x*y)", nil},
		{"y''''' = y' + y", nil},
		{"y = x", nil},
		// Inconsistent: y(0) = 1 forces y'(0) = 1.
		{"y' = y", []ODECondition{{0, "0", "1"}, {1, "0", "2"}}},
		{"y' = C1*y", nil},
		// No solution through this point: x = 0 is a singular point of the equation.
		{"y' + y/x = 0", []ODECondition{{0, "0", "1"}}},
	} {
		if got, err := DSolveExplicitString(tc.ode, "y", "x", tc.conditions); err == nil {
			t.Errorf("DSolveExplicitString(%q, %v) = %+v, want an error", tc.ode, tc.conditions, got)
		}
	}
	if err := CheckODEString("y' = ", "y", "x"); err == nil {
		t.Error("CheckODEString accepted an equation without a right-hand side")
	}
	if err := CheckODEString("y'' + y = sin(x)", "y", "x"); err != nil {
		t.Errorf("CheckODEString: %v", err)
	}
}
