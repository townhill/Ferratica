package polynomial

import (
	"math"
	"math/cmplx"
	"slices"
	"strings"
	"testing"

	"ferratica/ast"
)

// realValueAt evaluates text at variable = x, with heaviside read as a step. The points used are off
// the steps.
func realValueAt(t *testing.T, text, variable string, x float64) float64 {
	t.Helper()
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatal(err)
	}
	text = ast.Format(mapExprAST(parsed, func(e ast.Expr) ast.Expr {
		c, ok := e.(*ast.CallExpr)
		if !ok || c.Callee.Name != "heaviside" {
			return e
		}
		if realValueAt(t, ast.Format(c.Args[0]), variable, x) > 0 {
			return listInteger(1)
		}
		return listInteger(0)
	}))
	z, ok := dsolveNumericValue(text, variable, map[string]complex128{variable: complex(x, 0), "a": 1.5, "k": 0.7})
	if !ok || math.Abs(imag(z)) > 1e-9 {
		t.Fatalf("%s has no real value at %s = %v: %v", text, variable, x, z)
	}
	return real(z)
}

func odeConditions(t *testing.T, name string, texts []string) []ODECondition {
	t.Helper()
	var out []ODECondition
	for _, text := range texts {
		c, err := ParseODEConditionString(text, name)
		if err != nil {
			t.Fatal(err)
		}
		out = append(out, c)
	}
	return out
}

func TestDSolveImpulses(t *testing.T) {
	zero := []string{"x(0) = 0", "x'(0) = 0"}
	for _, c := range []struct {
		equation   string
		conditions []string
		want       string // equal to the solution at the points
		solution   string // its text, when it is fixed
		needs      []string
	}{
		{"x''+x=dirac(t-1)", zero, "sin(t-1)*heaviside(t-1)", "heaviside(t - 1)*sin(t - 1)", nil},
		{"x''+x=delta(t-1)", zero, "sin(t-1)*heaviside(t-1)", "heaviside(t - 1)*sin(t - 1)", nil},
		{"x''+x'+x=dirac(t)", zero, "2/sqrt(3)*exp(-t/2)*sin(sqrt(3)/2*t)*heaviside(t)", "", []string{"conditions just before t = 0"}},
		{"x''+x'+x=dirac(t)+heaviside(t-2*pi)", zero, "2/sqrt(3)*exp(-t/2)*sin(sqrt(3)/2*t)*heaviside(t) + heaviside(t-2*pi)*(1-exp(-(t-2*pi)/2)*(cos(sqrt(3)/2*(t-2*pi))+sin(sqrt(3)/2*(t-2*pi))/sqrt(3)))", "", []string{"conditions just before t = 0"}},
		{"x''+4*x=dirac(2*t-2)", zero, "1/4*sin(2*(t-1))*heaviside(t-1)", "", nil},
		{"x''+x=dirac(t-1)-dirac(t-2)", zero, "sin(t-1)*heaviside(t-1)-sin(t-2)*heaviside(t-2)", "", nil},
		{"x''+x=cos(t)*dirac(t-pi)+t", zero, "t-sin(t)-sin(t-pi)*heaviside(t-pi)", "", nil},
		{"x'+2*x=k*dirac(t-3)", []string{"x(0) = 1"}, "exp(-2*t)+k*exp(6-2*t)*heaviside(t-3)", "", nil},
		// Conditions beyond the impulse: 0 after it, so the motion before it ends there.
		{"x''+x=dirac(t-1)", []string{"x(2) = 0", "x'(2) = 0"}, "sin(t-1)*(heaviside(t-1)-1)", "", nil},
		// A coefficient with t: t*x' + x = (t*x)'.
		{"t*x'+x=dirac(t-1)", []string{"x(2) = 1"}, "(1+heaviside(t-1))/t", "", nil},
	} {
		sol, err := DSolveExplicitString(c.equation, "x", "t", odeConditions(t, "x", c.conditions))
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if len(sol.Solutions) != 1 || len(sol.Constants) != 0 {
			t.Errorf("%s: %+v", c.equation, sol)
			continue
		}
		for _, x := range []float64{0.31, 0.83, 1.37, 2.41, 3.77, 6.9, 8.2} {
			if got, want := realValueAt(t, sol.Solutions[0], "t", x), realValueAt(t, c.want, "t", x); math.Abs(got-want) > 1e-9*(1+math.Abs(want)) {
				t.Errorf("%s: %s is %v at %v, want %v", c.equation, sol.Solutions[0], got, x, want)
			}
		}
		if c.solution != "" && sol.Solutions[0] != c.solution {
			t.Errorf("%s: %s, want %s", c.equation, sol.Solutions[0], c.solution)
		}
		if !slices.Equal(sol.ValidWhere, c.needs) {
			t.Errorf("%s: conditions %q, want %q", c.equation, sol.ValidWhere, c.needs)
		}
	}
	// The general solution keeps its constants.
	if sol, err := DSolveExplicitString("x''+x=dirac(t-1)", "x", "t", nil); err != nil || len(sol.Constants) != 2 {
		t.Errorf("the general solution: %+v, %v", sol, err)
	}
	for equation, reason := range map[string]string{
		"x'+dirac(t)*x=0":              "without x",
		"x'=dirac(t-1)^2":              "not linear in",
		"x'=exp(dirac(t-1))":           "inside another function",
		"x''+x=dirac(t-a)":             "is not known",
		"x''+x=dirac(t^2-1)":           "not linear in t",
		"(1+heaviside(t))*x'=dirac(t)": "without the impulses",
		"x'=heaviside(t)*dirac(t)":     "continuous",
	} {
		var given []string
		if strings.Contains(equation, "a") && strings.Contains(equation, "t-a") {
			given = zero
		}
		if sol, err := DSolveExplicitString(equation, "x", "t", odeConditions(t, "x", given)); err == nil || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %+v, %v; want a reason with %q", equation, sol, err, reason)
		}
	}
}

func TestLaplaceImpulses(t *testing.T) {
	for expr, want := range map[string]string{
		"dirac(t-2*pi)":      "exp(-2*pi*s)",
		"dirac(t-pi)":        "exp(-pi*s)",
		"dirac(t-sqrt(2))":   "exp(-sqrt(2)*s)",
		"cos(t)*dirac(t-pi)": "-exp(-pi*s)",
		"dirac(t+pi)+t":      "1/s^2",
		"dirac(t)*cos(t)":    "1",
		"dirac(2*t-3*pi)*t":  "3*pi/4*exp(-3*pi/2*s)",
		"dirac(t-2)":         "exp(-2*s)",
	} {
		got, err := LaplaceString(expr, "t", "s")
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		for _, s := range []complex128{0.7, 1.9, complex(0.4, 1.1)} {
			a, okA := dsolveNumericValue(got, "s", map[string]complex128{"s": s})
			b, okB := dsolveNumericValue(want, "s", map[string]complex128{"s": s})
			if !okA || !okB || cmplx.Abs(a-b) > 1e-12 {
				t.Errorf("%s: %s, want %s", expr, got, want)
			}
		}
	}
	if got, err := LaplaceString("dirac(t-a)", "t", "s"); err == nil {
		t.Errorf("the transform for an a of unknown sign: %s", got)
	}
}

func TestDefiniteImpulses(t *testing.T) {
	for _, c := range [][4]string{ // integrand, bounds, value
		{"dirac(x)", "-1", "1", "1"},
		{"dirac(x-1)*cos(x)", "0", "2", "cos(1)"},
		{"dirac(x-1)*cos(x)+x", "2", "0", "-2-cos(1)"},
		{"dirac(x-3)", "0", "1", "0"},
		{"delta(2*x-1)", "0", "1", "1/2"},
		{"dirac(1-2*x)", "0", "1", "1/2"},
		{"dirac(x-3)*exp(-x)", "0", "oo", "exp(-3)"},
		{"dirac(x-pi)*x+dirac(x)", "-oo", "oo", "1+pi"},
		{"dirac(x-1)*heaviside(x)", "0", "2", "1"},
		{"dirac(x-1)*sign(x-3)*x", "0", "2", "-1"},
	} {
		report, err := DefiniteIntegrateReport(c[0], "x", c[1], c[2])
		if err != nil {
			t.Errorf("%v: %v", c, err)
			continue
		}
		if report.Method != DefiniteMethodImpulses || !symbolicIsZero("("+report.Value+")-("+c[3]+")") {
			t.Errorf("%v: %s by %s", c, report.Value, report.Method)
		}
	}
	for _, c := range [][4]string{ // integrand, bounds, a word of the reason
		{"dirac(x)", "0", "1", "end of the interval"},
		{"dirac(x-1)", "0", "1", "end of the interval"},
		{"dirac(x-a)", "0", "1", "not known"},
		{"dirac(x)/x", "-1", "1", "continuous"},
		{"dirac(x)*heaviside(x)", "-1", "1", "continuous"},
		{"dirac(x)*heaviside(x-a)", "-1", "1", "continuous"},
		{"dirac(x)*floor(x)", "-1", "1", "continuous"},
		{"dirac(x)^2", "-1", "1", "not linear"},
	} {
		if report, err := DefiniteIntegrateReport(c[0], "x", c[1], c[2]); err == nil || !strings.Contains(err.Error(), c[3]) {
			t.Errorf("%v: %+v, %v", c, report, err)
		}
	}
}

func TestIntegrateImpulses(t *testing.T) {
	for expr, want := range map[string]string{
		"dirac(x)":           "heaviside(x)",
		"dirac(x-1)*x^2":     "heaviside(x - 1)",
		"delta(2*x-1)*x+x^2": "(1/3)*x^3 + (1/4)*heaviside(x - 1/2)",
	} {
		if got, err := IntegrateString(expr, "x"); err != nil || got != want {
			t.Errorf("%s: %s, %v; want %s", expr, got, err, want)
		}
	}
	if got, err := IntegrateString("f(x)*dirac(x-1)", "x"); err == nil {
		t.Errorf("f need not be continuous at 1: %s", got)
	}
}

// Results print an impulse as dirac, and all three names are read.
func TestImpulseName(t *testing.T) {
	for _, name := range []string{"dirac", "delta", "impulse"} {
		if got, err := LaplaceString(name+"(t-3)", "t", "s"); err != nil || got != "exp(-(3)*s)" {
			t.Errorf("%s: %s, %v", name, got, err)
		}
	}
	if got, err := InverseLaplaceString("exp(-s)", "s", "t"); err != nil || got != "dirac(t - 1)" {
		t.Errorf("the inverse transform: %s, %v", got, err)
	}
	if got, err := DiffExprString("heaviside(x)", "x"); err != nil || got != "dirac(x)" {
		t.Errorf("the derivative of a step: %s, %v", got, err)
	}
	if got, ok := ConditionLaTeX("conditions just before t = 0"); !ok || got != `\text{conditions just before } t = 0` {
		t.Errorf("the condition in LaTeX: %s", got)
	}
}

// The symbols that stand for impulses, derivatives and unknown functions inside are never those of the input.
func TestPlaceholdersAvoidInputSymbols(t *testing.T) {
	for _, c := range [][2]string{
		{"Z_1+dirac(x-1)", "Z_1*x + heaviside(x - 1)"},
		{"Z_1*dirac(x-1)+Z_2*dirac(x-2)", "heaviside(x - 1)*Z_1 + heaviside(x - 2)*Z_2"},
		{"Z_1*Z_11*dirac(x-1)", "heaviside(x - 1)*Z_11*Z_1"},
	} {
		got, err := IntegrateString(c[0], "x")
		if err != nil || got != c[1] {
			t.Errorf("integrate %s: %s, %v; want %s", c[0], got, err, c[1])
		}
	}
	report, err := DefiniteIntegrateReport("Z_1+dirac(x-1)", "x", "0", "2")
	if err != nil || !symbolicIsZero("("+report.Value+")-(2*Z_1+1)") {
		t.Errorf("defint: %+v, %v; want 2*Z_1 + 1", report, err)
	}
	for _, c := range [][2]string{
		{"y'+Y_0*y=dirac(t-1)", "C1/exp(t*Y_0) + heaviside(t - 1)*exp(-Y_0*(t - 1))"},
		{"y''+y=Z_1*dirac(t-1)+dirac(t-2)", "C1*cos(t) + C2*sin(t) + heaviside(t - 1)*Z_1*sin(t - 1) + heaviside(t - 2)*sin(t - 2)"},
		{"y'+p(t)*y=Z_1*q(t)", "exp(-int(p(t), t))*(C1 + int(Z_1*q(t)*exp(int(p(t), t)), t))"},
		{"y'+Y_0*p(t)*y=q(t)", "exp(-int(Y_0*p(t), t))*(C1 + int(q(t)*exp(int(Y_0*p(t), t)), t))"},
	} {
		got, err := DSolveExplicitString(c[0], "y", "t", nil)
		if err != nil || len(got.Solutions) != 1 || got.Solutions[0] != c[1] {
			t.Errorf("dsolve %s: %+v, %v; want %s", c[0], got, err, c[1])
		}
	}
}
