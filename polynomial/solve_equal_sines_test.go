package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

func TestSolveEqualSines(t *testing.T) {
	for _, c := range []struct {
		equation string
		want     []string
	}{
		{"sin(x-pi/4) = cos(x)", []string{"n*pi + 3/8*pi"}},
		{"sin(x+pi/3) = cos(2*x)", []string{"2/3*n*pi + 1/18*pi", "2*n*pi - 1/6*pi"}},
		{"sin(4*x) = sin(3*x)", []string{"2*n*pi", "2/7*n*pi + 1/7*pi"}},
		{"sin(5*x) = cos(3*x)", []string{"1/4*n*pi + 1/16*pi", "n*pi + 1/4*pi"}},
		{"cos(12*x) = cos(5*x)", []string{"2/7*n*pi", "2/17*n*pi"}},
		{"sin(100*x) = sin(99*x)", []string{"2*n*pi", "2/199*n*pi + 1/199*pi"}},
		{"sin(x) = -sin(2*x+1)", []string{"2/3*n*pi - 1/3", "2*n*pi - pi - 1"}},
		{"2*cos(x+1) + 2*cos(x) = 0", []string{"n*pi + 1/2*pi - 1/2"}},
		{"sin(x/2+1) = cos(x)", []string{"4/3*n*pi + 1/3*pi - 2/3", "4*n*pi - pi + 2"}},
		{"sin(sqrt(2)*x) = sin(x)", []string{"2*n*pi/(sqrt(2) - 1)", "2*n*pi/(sqrt(2) + 1) + pi/(sqrt(2) + 1)"}},
		{"sin(x+pi/3)/cos(2*x) = 1", []string{"2/3*n*pi + 1/18*pi", "2*n*pi - 1/6*pi"}},
		// one of the two families holds the other
		{"cos(13*x+13) = cos(x+1)", []string{"1/6*n*pi - 1", "1/7*n*pi - 1"}},
		{"cos(13*x+13) = cos(12*x+12)", []string{"2/25*n*pi - 1"}},
	} {
		res, err := SolveEquationString(c.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if !slices.Equal(res.Solutions, c.want) || !slices.Equal(res.Parameters, []string{"n"}) || strings.Join(res.Conditions, "") != "" {
			t.Errorf("%s: %q, %q, %q, want %q", c.equation, res.Solutions, res.Parameters, res.Conditions, c.want)
		}
		requireAllRealRoots(t, c.equation, res.Solutions, nil)
	}
}

// requireAllRealRoots checks that every member of the families solves the equation, and that every point of
// [-7, 7] where the two sides cross or touch is a member.
func requireAllRealRoots(t *testing.T, equation string, families []string, at map[string]complex128) {
	t.Helper()
	lhs, rhs, err := splitEquation(equation)
	if err != nil {
		t.Fatal(err)
	}
	with := func(name string, value float64) map[string]complex128 {
		point := map[string]complex128{name: complex(value, 0)}
		for k, v := range at {
			point[k] = v
		}
		return point
	}
	difference, err := NewAnswerEvaluator("("+lhs+")-("+rhs+")", "")
	if err != nil {
		t.Fatal(err)
	}
	f := func(x float64) (float64, bool) {
		v := difference.Eval(with("x", x))
		if v.Err != "" {
			return 0, false
		}
		y, _ := v.Re.Float64()
		return y, true
	}
	var members []float64
	for _, family := range families {
		ev, err := NewAnswerEvaluator(family, "")
		if err != nil {
			t.Fatal(err)
		}
		for n := -500; n <= 500; n++ {
			v := ev.Eval(with("n", float64(n)))
			x, _ := v.Re.Float64()
			if math.Abs(x) > 8 {
				continue
			}
			members = append(members, x)
			if y, ok := f(x); !ok || math.Abs(y) > 1e-9 {
				t.Errorf("%s: %s with n = %d leaves %g", equation, family, n, y)
			}
		}
	}
	const step = 1.0 / 512
	for x := -7.0; x < 7; x += step {
		a, ok1 := f(x)
		b, ok2 := f(x + step)
		if !ok1 || !ok2 || a*b > 0 || math.Abs(a-b) > 1 { // no root, or a pole
			continue
		}
		if !slices.ContainsFunc(members, func(m float64) bool { return m > x-1e-9 && m < x+step+1e-9 }) {
			t.Errorf("%s: no solution given for the root near %g", equation, x)
		}
	}
}

func TestSolveEqualSinesWithSymbols(t *testing.T) {
	at := map[string]complex128{"a": 1.7, "b": 0.6}
	for _, c := range []struct {
		equation        string
		want, condition []string
	}{
		{"sin(a*x) = cos(b*x)", []string{"2*n*pi/(a + b) + 1/2*pi/(a + b)", "2*n*pi/(a - b) + 1/2*pi/(a - b)"}, []string{"a + b != 0", "a != b"}},
		// for a = 1, and in the next one for sin(a/2) = 0, every x is a solution
		{"sin(a*x) = sin(x)", []string{"2*n*pi/(a - 1)", "2*n*pi/(a + 1) + pi/(a + 1)"}, []string{"a != 1", "a != 1 and a != -1"}},
		{"sin(x+a) = sin(x)", []string{"n*pi - 1/2*a + 1/2*pi"}, []string{"sin(1/2*a) != 0"}},
		{"sin(a*x) = cos(a*x+b)", []string{"n*pi/a - 1/2*b/a + 1/4*pi/a"}, []string{"sin(1/2*b+1/4*pi) != 0 and a != 0"}},
		{"cos(x+a) = cos(2*x+b)", []string{"2*n*pi + a - b", "2/3*n*pi - 1/3*a - 1/3*b"}, []string{"", ""}},
		{"a*sin(x+pi/3) = a*cos(2*x)", []string{"2/3*n*pi + 1/18*pi", "2*n*pi - 1/6*pi"}, []string{"a != 0", "a != 0"}},
		{"sin(a*x) = cos(a*x)", []string{"n*pi/a + 1/4*pi/a"}, []string{"a != 0"}},
	} {
		res, err := SolveEquationString(c.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if !slices.Equal(res.Solutions, c.want) || !slices.Equal(res.Conditions, c.condition) {
			t.Errorf("%s: %q, %q, want %q, %q", c.equation, res.Solutions, res.Conditions, c.want, c.condition)
		}
		requireAllRealRoots(t, c.equation, res.Solutions, at)
	}
	// A caller that is not told of the conditions gets no solutions that need them.
	if res, err := solveEquationRoots("a*sin(x+pi/3) = a*cos(2*x)", "x"); err == nil {
		t.Errorf("solutions without their condition a != 0: %q", res.Solutions)
	}
}

// The complex solutions of sin(i*x) = sin(x) are of the same form.
func TestSolveEqualSinesComplex(t *testing.T) {
	res, err := SolveEquationString("sin(i*x) = sin(x)", "x")
	if err != nil || len(res.Solutions) != 2 || strings.Join(res.Conditions, "") != "" {
		t.Fatalf("%+v, %v", res, err)
	}
	for _, family := range res.Solutions {
		for n := -2; n <= 2; n++ {
			x, ok := systemValue(family, map[string]complex128{"n": complex(float64(n), 0)})
			if size := cmplx.Abs(cmplx.Sin(1i*x) - cmplx.Sin(x)); !ok || size > 1e-9*(1+cmplx.Abs(cmplx.Sin(x))) {
				t.Errorf("%s, n = %d: %v", family, n, size)
			}
		}
	}
}

func TestSolveEqualSinesDeclined(t *testing.T) {
	for equation, reason := range map[string]string{
		"sin(x+pi) = -sin(x)":     "holds identically",
		"sin(x+pi/2) = cos(x)":    "holds identically",
		"sin(x^2) = sin(x)":       "different arguments", // not linear
		"sin(x+1) = 2*cos(x)":     "different arguments",
		"sin(x+1) = cos(2*x) + x": "unrelated kernels",
	} {
		res, err := SolveEquationString(equation, "x")
		if !errors.Is(err, ErrSolveDeclined) || !strings.Contains(fmt.Sprint(err), reason) {
			t.Errorf("%s: %+v, %v", equation, res, err)
		}
	}
}

// What the other methods solve keeps its form.
func TestSolveEqualSinesComeLast(t *testing.T) {
	for equation, want := range map[string][]string{
		"sin(2*x) = cos(x)": {"2*n*pi + 1/2*pi", "2*n*pi - 1/2*pi", "2*n*pi + 1/6*pi", "2*n*pi + 5/6*pi"},
		"cos(2*x) = cos(x)": {"2*n*pi + 2/3*pi", "2*n*pi - 2/3*pi", "2*n*pi"},
	} {
		if res, err := SolveEquationString(equation, "x"); err != nil || !slices.Equal(res.Solutions, want) {
			t.Errorf("%s: %+v, %v, want %q", equation, res, err, want)
		}
	}
}
