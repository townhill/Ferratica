package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

func diffText(t *testing.T, expr string, vars ...string) string {
	t.Helper()
	res, err := DiffPartialString(expr, vars)
	if err != nil {
		t.Errorf("diff %s by %v: %v", expr, vars, err)
		return ""
	}
	return res.Text
}

func TestDiffPartialStrings(t *testing.T) {
	for _, tc := range []struct {
		expr string
		vars string
		want string
	}{
		{"x^2*y", "x y", "2*x"},
		{"x^3", "x x", "6*x"},
		{"x^3", "x x x x", "0"},
		{"exp(x*y)*sin(y)", "x x y", "x*y^2*exp(x*y)*sin(y) + 2*y*exp(x*y)*sin(y) + y^2*exp(x*y)*cos(y)"},
		{"x/(x^2+1)", "x x", "(2*x^3 - 6*x)/(x^2 + 1)^3"},
		{"x^n", "x x", "n^2*x^(n - 2) - n*x^(n - 2)"},
		// Undefined functions: product rule, chain rule, several arguments.
		{"f(x)*g(x)", "x", "Derivative(1)(f)(x)*g(x) + f(x)*Derivative(1)(g)(x)"},
		{"f(g(x))", "x", "Derivative(1)(f)(g(x))*Derivative(1)(g)(x)"},
		{"f(g(x))", "x x", "Derivative(2)(f)(g(x))*Derivative(1)(g)(x)^2 + Derivative(1)(f)(g(x))*Derivative(2)(g)(x)"},
		{"f(x,y)", "x", "Derivative(1, 0)(f)(x, y)"},
		{"f(x,y)", "x y y", "Derivative(1, 2)(f)(x, y)"},
		{"f(g(x),y)", "x y", "Derivative(1, 1)(f)(g(x), y)*Derivative(1)(g)(x)"},
		{"f(x,y(x))", "x", "Derivative(1, 0)(f)(x, y(x)) + Derivative(0, 1)(f)(x, y(x))*Derivative(1)(y)(x)"},
		{"f(3)", "x", "0"},
		{"f(y)", "x", "0"},
		// Implicit differentiation, and the result read back.
		{"x^2+y(x)^2", "x", "2*x + 2*y(x)*Derivative(1)(y)(x)"},
		{"2*x + 2*y(x)*Derivative(1)(y)(x)", "x", "2 + 2*Derivative(1)(y)(x)^2 + 2*y(x)*Derivative(2)(y)(x)"},
		{"Derivative(1, 0)(f)(x, y)", "y x", "Derivative(2, 1)(f)(x, y)"},
		// Lists and matrices, entry by entry.
		{"[x^2, x]", "x", "[2*x, 1]"},
		{"[x^2*y, sin(x), 3]", "x y", "[2*x, 0, 0]"},
		{"[[x^2, x*y], [1, sin(x)]]", "x", "[[2*x, y], [0, cos(x)]]"},
	} {
		if got := diffText(t, tc.expr, strings.Fields(tc.vars)...); got != tc.want {
			t.Errorf("diff %s by %s = %s, want %s", tc.expr, tc.vars, got, tc.want)
		}
	}
}

// Two orders of differentiation give the same text, not only the same function.
func TestDiffPartialMixedOrders(t *testing.T) {
	for _, expr := range []string{
		"exp(x*y)*sin(y)", "sin(sqrt(x^2+y^2+1))", "x^y", "log(x^2+y)/(x+y)", "f(x*y, g(x))", "atan(y/x)", "x^3*y^2-x*y",
	} {
		first := diffText(t, expr, "x", "y")
		if other := diffText(t, expr, "y", "x"); other != first {
			t.Errorf("%s: by x, y %s, by y, x %s", expr, first, other)
		}
		if a, b := diffText(t, expr, "x", "y", "x"), diffText(t, expr, "x", "x", "y"); a != b {
			t.Errorf("%s: by x, y, x %s, by x, x, y %s", expr, a, b)
		}
	}
}

// The collected derivative has the values of the one obtained by the first-derivative code run
// again on its own output, at real and at complex points: a rewriting that needs a condition on a
// branch would show at one of them.
func TestDiffPartialAgainstRepeatedFirstDerivative(t *testing.T) {
	points := []map[string]complex128{
		{"x": 0.7, "y": 1.3}, {"x": -1.6, "y": 0.4}, {"x": -0.8, "y": -2.1},
		{"x": complex(-0.9, 1.7), "y": complex(1.1, -0.6)}, {"x": complex(-1.3, -0.4), "y": complex(-0.7, 2.2)},
	}
	for _, expr := range []string{
		"exp(x*y)*sin(y)", "sin(sqrt(x^2+y^2+1))", "x^y", "sqrt(x^2)*y", "(x*y)^(3/2)", "sqrt(x)*sqrt(y)*x",
		"log(x*y)^2", "(x^2)^(1/3)*y", "exp(x)^y", "atan(x*y)*tan(x)", "x/(x^2+y^2)^2", "asin(x/3)*cosh(y)",
		"1/(sqrt(x)+sqrt(y))", "x^x*y", "cot(x+y)", "((x+1)^2)^(1/4)*y^2",
	} {
		for _, by := range [][]string{{"x", "x"}, {"x", "y"}, {"y", "x", "x"}} {
			want := expr
			for _, v := range by {
				var err error
				if want, err = DiffExprString(want, v); err != nil {
					t.Fatalf("%s: %v", expr, err)
				}
			}
			got := diffText(t, expr, by...)
			compared := 0
			for _, at := range points {
				a, okA := systemValue(got, at)
				b, okB := systemValue(want, at)
				if !okA || !okB || cmplx.IsNaN(b) || cmplx.IsInf(b) {
					continue
				}
				compared++
				if cmplx.Abs(a-b) > 1e-9*(1+cmplx.Abs(b)) {
					t.Errorf("%s by %v at %v: %v, want %v\n%s", expr, by, at, a, b, got)
				}
			}
			if compared < 3 {
				t.Errorf("%s by %v: only %d points compared", expr, by, compared)
			}
		}
	}
}

// With one variable and nothing new in the expression, the text is that of the older path.
func TestDiffPartialOneVariableUnchanged(t *testing.T) {
	for _, tc := range [][2]string{
		{"sgn(x)", "2*delta(x)"}, {"abs(x)", "x/abs(x)"}, {"i^2*x", "i^2"}, {"polylog(2,x)", "-log(1 - x)/x"},
		{"e^x", "e^x"}, {"a_1*x", "a_1"}, {"exp(x*y)*sin(y)", "y*exp(x*y)*sin(y)"},
		{"besselj(n,x)", "(1/2)*(BesselJ(n - 1, x) - BesselJ(n + 1, x))"},
	} {
		if got := diffText(t, tc[0], "x"); got != tc[1] {
			t.Errorf("diff %s = %s, want %s", tc[0], got, tc[1])
		}
	}
}

func TestDiffPartialDeclines(t *testing.T) {
	for _, tc := range [][2]string{
		{"floor(x)", "floor"}, {"floor(x)*f(x)", "floor"}, {"x(x+1)", "both a symbol and a function"},
		{"2*[x, 1]", "a list inside an expression"}, {"gamma(x, y)", "gamma"}, {"f(x)*lambertw(x)", "lambertw"},
	} {
		res, err := DiffPartialString(tc[0], []string{"x"})
		if err == nil || !strings.Contains(err.Error(), tc[1]) {
			t.Errorf("diff %s: %v, %v; want an error with %q", tc[0], res, err, tc[1])
		}
	}
	many := make([]string, dcMaxOrder+1)
	for i := range many {
		many[i] = "x"
	}
	if _, err := DiffPartialString("exp(x)", many); err == nil {
		t.Error("an order above the limit is accepted")
	}
}

func TestGradientHessianJacobianStrings(t *testing.T) {
	xy := []string{"x", "y"}
	gradient, err := GradientStrings("x^2*y", xy)
	if err != nil || vectorJoin(gradient) != "2*x*y; x^2" {
		t.Errorf("gradient: %v, %v", gradient, err)
	}
	hessian, err := HessianStrings("x^3*y^2-x*y", xy)
	if err != nil || rowsJoin(hessian) != "6*x*y^2; 6*x^2*y - 1 | 6*x^2*y - 1; 2*x^3" {
		t.Errorf("hessian: %v, %v", hessian, err)
	}
	jacobian, err := JacobianStrings("[x*y, x^2+y, 1]", xy)
	if err != nil || rowsJoin(jacobian) != "y; x | 2*x; 1 | 0; 0" {
		t.Errorf("jacobian: %v, %v", jacobian, err)
	}
	if row, err := JacobianStrings("x^2*y", xy); err != nil || rowsJoin(row) != vectorJoin(gradient) {
		t.Errorf("the Jacobian of one function is not its gradient: %v, %v", row, err)
	}
	if _, err := HessianStrings("floor(x)*y", xy); err == nil {
		t.Error("hessian of floor(x)*y is accepted")
	}
}

// Example 3.60 of Mathematica by Example: sin(sqrt(x^2+y^2+1)).
func TestHessianExample360(t *testing.T) {
	const s = "sqrt(x^2 + y^2 + 1)"
	const u = "(x^2 + y^2 + 1)"
	gradient, err := GradientStrings("sin(sqrt(x^2+y^2+1))", []string{"x", "y"})
	if err != nil || vectorJoin(gradient) != "x*cos("+s+")/"+s+"; y*cos("+s+")/"+s {
		t.Errorf("gradient: %v, %v", gradient, err)
	}
	mixed := "-x*y*sin(" + s + ")/" + u + " - x*y*cos(" + s + ")/" + u + "^(3/2)"
	pure := func(v string) string {
		return "cos(" + s + ")/" + s + " - " + v + "^2*sin(" + s + ")/" + u + " - " + v + "^2*cos(" + s + ")/" + u + "^(3/2)"
	}
	hessian, err := HessianStrings("sin(sqrt(x^2+y^2+1))", []string{"x", "y"})
	want := pure("x") + "; " + mixed + " | " + mixed + "; " + pure("y")
	if err != nil || rowsJoin(hessian) != want {
		t.Errorf("hessian: %v\ngot  %s\nwant %s", err, rowsJoin(hessian), want)
	}
}

func TestDirectionalDerivativeStrings(t *testing.T) {
	xy := []string{"x", "y"}
	for _, tc := range [][3]string{
		{"[3,4]", "(6/5)*x*y + (4/5)*x^2", ""},
		{"[-6,8]", "(4/5)*x^2 - (6/5)*x*y", ""},
		{"[1,1]", "sqrt(2)*x*y + (1/2)*sqrt(2)*x^2", ""},
		{"[a,b]", "2*a*x*y/sqrt(a^2 + b^2) + b*x^2/sqrt(a^2 + b^2)", "a^2 + b^2 != 0"},
	} {
		res, err := DirectionalDerivativeStrings("x^2*y", tc[0], xy)
		if err != nil || res.Derivative != tc[1] || strings.Join(res.Conditions, "; ") != tc[2] {
			t.Errorf("direction %s: %+v, %v", tc[0], res, err)
		}
	}
	for _, direction := range []string{"[0,0]", "[1]", "[1,2,3]", "3"} {
		if res, err := DirectionalDerivativeStrings("x^2*y", direction, xy); err == nil {
			t.Errorf("direction %s is accepted: %+v", direction, res)
		}
	}
}

func vectorJoin(v []string) string { return strings.Join(v, "; ") }

func rowsJoin(rows [][]string) string {
	out := make([]string, len(rows))
	for i, r := range rows {
		out[i] = vectorJoin(r)
	}
	return strings.Join(out, " | ")
}

// Every route differentiates the absolute value of a radical correctly: D|u| = u*u'/|u| needs a real u, and sqrt(x)
// is not real for x < 0. cbrt has the principal value of the power 1/3.
func TestDiffPartialRadicalForms(t *testing.T) {
	gradient, err := GradientStrings("abs(sqrt(x))+y", []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	hessian, err := HessianStrings("abs(sqrt(x))+y", []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	jacobian, err := JacobianStrings("[abs(sqrt(x)), y]", []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	first, second := "x/(2*abs(x)^(3/2))", "-1/(4*abs(x)^(3/2))"
	for _, tc := range []struct{ name, got, want string }{
		{"diff", diffText(t, "abs(sqrt(x))", "x"), first},
		{"diff of a list", strings.Trim(diffText(t, "[abs(sqrt(x))]", "x"), "[]"), first},
		{"gradient", gradient[0], first},
		{"jacobian", jacobian[0][0], first},
		{"second derivative", diffText(t, "abs(sqrt(x))", "x", "x"), second},
		{"hessian", hessian[0][0], second},
		{"cbrt", diffText(t, "cbrt(x)", "x"), "1/3*x^(-2/3)"},
		{"cbrt twice", diffText(t, "cbrt(x)", "x", "x"), "-2/9*x^(-5/3)"},
	} {
		for _, at := range []complex128{-1.5, 0.7} {
			if d := differenceAt(t, tc.got, tc.want, at); !(d < 1e-12) {
				t.Errorf("%s = %s, differs from %s by %g at %v", tc.name, tc.got, tc.want, d, at)
			}
		}
	}
}

// differenceAt is |a-b| at a real x. The evaluator has no abs, so |u| is written sqrt(u^2): the
// arguments of abs here are real.
func differenceAt(t *testing.T, a, b string, x complex128) float64 {
	t.Helper()
	parsed, err := parseStandaloneExpr("(" + a + ")-(" + b + ")")
	if err != nil {
		t.Fatal(err)
	}
	text := ast.Format(mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		if isAbsLikeCall(n) {
			return ast.NewCall("sqrt", ast.NewPower(n.(*ast.CallExpr).Args[0], ast.NewNumberLiteral(big.NewRat(2, 1))))
		}
		return n
	}))
	v, ok := systemValue(text, map[string]complex128{"x": x})
	if !ok {
		t.Fatalf("%s has no value at %v", text, x)
	}
	return cmplx.Abs(v)
}
