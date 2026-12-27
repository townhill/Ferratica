package polynomial

import (
	"fmt"
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

// solveRow is one equation, the values of its symbols at which the solutions are put into it, and what
// solve should say.
type solveRow struct {
	equation, unknown string
	solutions         []string
	conditions        []string // nil: none needed
	at                map[string]complex128
}

func checkSolveRow(t *testing.T, r solveRow) {
	t.Helper()
	got, err := SolveEquationString(r.equation, r.unknown)
	if err != nil {
		t.Errorf("%s: %v", r.equation, err)
		return
	}
	want := r.conditions
	if want == nil {
		want = make([]string, len(r.solutions))
	}
	if !slices.Equal(got.Solutions, r.solutions) || !slices.Equal(got.Conditions, want) {
		t.Errorf("%s: %q with %q, want %q with %q", r.equation, got.Solutions, got.Conditions, r.solutions, want)
	}
	lhs, rhs, _ := splitEquation(r.equation)
	for _, s := range got.Solutions {
		for _, n := range []complex128{-1, 0, 2} {
			at := map[string]complex128{}
			for k, v := range r.at {
				at[k] = v
			}
			for _, p := range got.Parameters {
				at[p] = n
			}
			x, ok := systemValue(s, at)
			if !ok {
				t.Errorf("%s: %s has no value", r.equation, s)
				continue
			}
			at[r.unknown] = x
			if v, ok := systemValue("("+lhs+")-("+rhs+")", at); !ok || cmplx.Abs(v) > 1e-10 {
				t.Errorf("%s at %v: %v (%v)", r.equation, at, v, ok)
			}
		}
	}
}

func TestSolveStatesWhatTheSymbolsNeed(t *testing.T) {
	at := map[string]complex128{"a": 1.3, "b": 0.7, "c": 0.4, "r": 2, "v": 5, "x": 1.1}
	for _, r := range []solveRow{
		{"1/x = a", "x", []string{"1/a"}, []string{"a != 0"}, at},
		{"y/(y+1) = c", "y", []string{"c/(1 - c)"}, []string{"c != 1"}, at},
		{"(x^2-a^2)/(x-a) = 0", "x", []string{"-a"}, []string{"a != 0"}, at},
		{"v = pi*r^2/h", "h", []string{"pi*r^2/v"}, []string{"v != 0 and r != 0"}, at},
		{"(y/x)/(y/x+1) = c*x", "y", []string{"c*x^2/(1 - c*x)"}, []string{"c*x != 1 and x != 0"}, at},
		{"a*x = b", "x", []string{"b/a"}, []string{"a != 0"}, at},
		{"x/a = b", "x", []string{"a*b"}, []string{"a != 0"}, at},
		{"(x-a)*(x-b)/(x-a) = 0", "x", []string{"b"}, []string{"a != b"}, at},
		{"1/(1+1/x) = a", "x", []string{"a/(1 - a)"}, []string{"a != 1 and a != 0"}, at},
		{"1/(x-a) = 1/(x-b)", "x", []string{}, nil, at},
		{"1/sin(x) = a", "x", []string{"2*n*pi + arcsin(1/a)", "2*n*pi + pi - arcsin(1/a)"}, []string{"a != 0", "a != 0"}, at},
		{"exp(x)/(exp(x)+1) = c", "x", []string{"2*i*n*pi + log(-c/(c - 1))"}, []string{"c != 1 and c != 0"}, at},
	} {
		checkSolveRow(t, r)
	}
}

func TestSolveSumsOfLogarithms(t *testing.T) {
	at := map[string]complex128{"a": 1.3, "b": 0.7, "c": 0.4, "k": 2, "alpha": 0.3, "t": 0.9}
	negative := map[string]complex128{"a": -1.3, "b": -0.7, "c": 0.4, "k": -2, "alpha": 0.3, "t": -0.9}
	for _, values := range []map[string]complex128{at, negative} {
		for _, r := range []solveRow{
			{"log(y)-log(y-1) = t", "y", []string{"exp(t)/(exp(t) - 1)"}, []string{"t real and t != 0"}, values},
			{"k*(log(y)/(k*alpha)-log(-k+y)/(k*alpha)) = c+t", "y", []string{"k*exp(alpha*c + alpha*t)/(exp(alpha*c + alpha*t) - 1)"},
				[]string{"alpha real and c real and k real and t real and alpha != 0 and c + t != 0 and k != 0"}, values},
			{"log(x)+log(x-1) = t", "x", []string{"(1 + sqrt(4*exp(t) + 1))/(2)"}, []string{"t real"}, values},
			{"2*log(x) = t", "x", []string{"exp(1/2*t)"}, []string{"t real"}, values},
			{"log(x)-log(1-x) = a+b*t", "x", []string{"exp(b*t + a)/(exp(b*t + a) + 1)"}, []string{"a real and b real and t real"}, values},
			{"log(x)+log(x-1) = log(2)", "x", []string{"2"}, nil, nil},
			{"log(x)+log(x+1) = log(6)", "x", []string{"2"}, nil, nil},
		} {
			checkSolveRow(t, r)
		}
	}
	// log(x-a) + log(x+a) = b needs x > abs(a), which one of the two roots may not have; i*t is not real.
	for _, equation := range []string{"log(x-a)+log(x+a) = b", "log(x)-log(x-1) = i*t"} {
		if got, err := SolveEquationString(equation, "x"); err == nil {
			t.Errorf("%s: %q, want it declined", equation, got.Solutions)
		}
	}
}

func TestSolveCircularFunctionsOfMultiples(t *testing.T) {
	for _, r := range []solveRow{
		{"cos(2*x) = sin(x)", "x", []string{"2*n*pi - 1/2*pi", "2*n*pi + 1/6*pi", "2*n*pi + 5/6*pi"}, nil, nil},
		{"sin(2*x) = cos(x)", "x", []string{"2*n*pi + 1/2*pi", "2*n*pi - 1/2*pi", "2*n*pi + 1/6*pi", "2*n*pi + 5/6*pi"}, nil, nil},
		{"tan(2*x) = tan(x)", "x", []string{"2*n*pi", "2*n*pi + pi"}, nil, nil},
		{"sin(x/2) = cos(x)", "x", []string{"4*n*pi - pi", "4*n*pi + 1/3*pi", "4*n*pi + 5/3*pi"}, nil, nil},
		{"cos(2*x)+cos(x) = 0", "x", []string{"2*n*pi + pi", "2*n*pi + 1/3*pi", "2*n*pi - 1/3*pi"}, nil, nil},
	} {
		checkSolveRow(t, r)
	}
	if got, err := SolveEquationString("sin(2*x) = 2*sin(x)*cos(x)", "x"); err == nil || !strings.Contains(err.Error(), "holds identically") {
		t.Errorf("an identity: %v, %v", got, err)
	}
}

func TestSolveSystemsWithConstantsOfFunctions(t *testing.T) {
	for _, c := range []struct {
		equations  []string
		want       []string
		conditions []string
	}{
		{[]string{"a*cos(2)+b = 1", "a-b = 0"}, []string{"1/(cos(2)+1)", "1/(cos(2)+1)"}, nil},
		{[]string{"a*cos(0)+b = 1", "a-b = 0"}, []string{"1/2", "1/2"}, nil},
		{[]string{"a*log(2)+b*c = 1", "a-b = 0"}, []string{"1/(c+log(2))", "1/(c+log(2))"}, []string{"c+log(2) != 0"}},
	} {
		got, err := SolveSystemStrings(c.equations, []string{"a", "b"})
		if err != nil || len(got.Solutions) != 1 || !slices.Equal(got.Solutions[0], c.want) || !slices.Equal(got.Conditions, c.conditions) {
			t.Errorf("%q: %+v, %v, want %q", c.equations, got, err, c.want)
		}
	}
	quadratic, err := SolveSystemStrings([]string{"sin(1)*x+y = 1", "x*y = 2"}, []string{"x", "y"})
	if err != nil || len(quadratic.Solutions) != 2 {
		t.Fatalf("sin(1)*x+y = 1, x*y = 2: %+v, %v", quadratic, err)
	}
	for _, row := range quadratic.Solutions {
		x, _ := systemValue(row[0], nil)
		y, _ := systemValue(row[1], nil)
		if cmplx.Abs(cmplx.Sin(1)*x+y-1) > 1e-12 || cmplx.Abs(x*y-2) > 1e-12 {
			t.Errorf("%q does not solve sin(1)*x+y = 1, x*y = 2", row)
		}
	}
	// The coefficient is 0 although no two of its terms are equal, so the symbols do not stand for it: the
	// solution is not a = 0, b = 1.
	got, err := SolveSystemStrings([]string{"(cos(1)^2+sin(1)^2-1)*a = 0", "a+b = 1"}, []string{"a", "b"})
	if err != nil || fmt.Sprint(got.Particular, got.Basis, got.Constants) != "[1 0] [[-1 1]] [c1]" || got.Conditions != nil {
		t.Errorf("a coefficient that is 0: %+v, %v", got, err)
	}
}

func TestSolveLineThroughAnEllipse(t *testing.T) {
	equations := []string{"x^2/a^2+y^2/b^2 = 1", "y = m*x"}
	got, err := SolveSystemStrings(equations, []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	if want := []string{"a != 0", "a^2*m^2 + b^2 != 0", "b != 0"}; !slices.Equal(got.Conditions, want) {
		t.Errorf("conditions %q, want %q", got.Conditions, want)
	}
	if want := [][]string{{"a*b/sqrt(a^2*m^2+b^2)", "a*b*m/sqrt(a^2*m^2+b^2)"}, {"-a*b/sqrt(a^2*m^2+b^2)", "-a*b*m/sqrt(a^2*m^2+b^2)"}}; len(got.Solutions) != 2 || !slices.Equal(got.Solutions[0], want[0]) || !slices.Equal(got.Solutions[1], want[1]) {
		t.Errorf("solutions %q, want %q", got.Solutions, want)
	}
	for _, row := range got.Solutions {
		at := map[string]complex128{"a": 1.5, "b": -0.7, "m": 0.4}
		x, _ := systemValue(row[0], at)
		y, _ := systemValue(row[1], at)
		if d := x*x/(1.5*1.5) + y*y/(0.7*0.7) - 1; cmplx.Abs(d) > 1e-12 || cmplx.Abs(y-0.4*x) > 1e-12 {
			t.Errorf("%q is not on both curves: %v, %v", row, x, y)
		}
	}
}
