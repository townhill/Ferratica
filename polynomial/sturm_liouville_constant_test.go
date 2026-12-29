package polynomial

import (
	"fmt"
	"math"
	"strings"
	"testing"
)

// slLine is the value of a line of the reply.
func slLine(t *testing.T, reply, name string) string {
	t.Helper()
	for _, line := range strings.Split(reply, "\n") {
		if value, ok := strings.CutPrefix(line, name+" = "); ok {
			return value
		}
	}
	t.Fatalf("no line %q in\n%s", name, reply)
	return ""
}

func TestSturmLiouvilleConstant(t *testing.T) {
	const op = "-(diff(y(x),x,2))"
	for _, c := range []struct{ operator, weight, conditions, lower, upper, values, functions, norm string }{
		{op, "1", "[dirichlet, dirichlet]", "0", "p", "(n*pi/p)^2, n = 1, 2, 3, ...", "sin(n*pi*x/p)", "p/2"},
		{op, "1", "[neumann, neumann]", "0", "p", "(n*pi/p)^2, n = 0, 1, 2, ...", "cos(n*pi*x/p)", "p/2 for n >= 1, and p for n = 0"},
		{op, "1", "[dirichlet, neumann]", "0", "p", "((2*n-1)*pi/(2*p))^2, n = 1, 2, 3, ...", "sin((2*n-1)*pi*x/(2*p))", "p/2"},
		{op, "1", "[neumann, dirichlet]", "0", "p", "((2*n-1)*pi/(2*p))^2, n = 1, 2, 3, ...", "cos((2*n-1)*pi*x/(2*p))", "p/2"},
		{op, "1", "[dirichlet, dirichlet]", "a", "b", "(n*pi/(b - a))^2, n = 1, 2, 3, ...", "sin(n*pi*(x - a)/(b - a))", "(b - a)/2"},
		{"-3*diff(y(x),x,2)", "2", "[dirichlet, neumann]", "1", "3", "3/2*((2*n-1)*pi/4)^2, n = 1, 2, 3, ...", "sin((2*n-1)*pi*(x - 1)/4)", "2"},
		{"-k*diff(y(x),x,2)", "w", "[neumann, neumann]", "0", "pi", "(k/w)*n^2, n = 0, 1, 2, ...", "cos(n*x)", "w*pi/2 for n >= 1, and w*pi for n = 0"},
		{op + "-4*y(x)", "1", "[neumann, dirichlet]", "0", "1", "((2*n-1)*pi/2)^2 - 4, n = 1, 2, 3, ...", "cos((2*n-1)*pi*x/2)", "1/2"},
	} {
		got, err := SturmLiouvilleSolveString(c.operator, c.weight, c.conditions, "x", c.lower, c.upper)
		if err != nil {
			t.Errorf("%+v: %v", c, err)
			continue
		}
		if v := slLine(t, got, "eigenvalues"); v != c.values {
			t.Errorf("%+v: eigenvalues %s", c, v)
		}
		if v := slLine(t, got, "eigenfunctions"); v != c.functions {
			t.Errorf("%+v: eigenfunctions %s", c, v)
		}
		if v := slLine(t, got, "normalization"); !strings.HasSuffix(v, ") = "+c.norm) {
			t.Errorf("%+v: normalization %s", c, v)
		}
	}
}

// TestSturmLiouvilleConstantNumerically puts numbers in the answers: the equation, both conditions, the integral of the square and
// the orthogonality.
func TestSturmLiouvilleConstantNumerically(t *testing.T) {
	for _, conditions := range [][2]string{{"dirichlet", "dirichlet"}, {"neumann", "neumann"}, {"dirichlet", "neumann"}, {"neumann", "dirichlet"}} {
		for _, c := range []struct {
			k, q, w, a, b      string
			kv, qv, wv, av, bv float64
		}{
			{"1", "0", "1", "0", "2", 1, 0, 1, 0, 2},
			{"5/2", "-3", "4", "-1", "1/2", 2.5, -3, 4, -1, 0.5},
			{"2", "1/3", "pi", "pi/2", "2*pi", 2, 1.0 / 3, math.Pi, math.Pi / 2, 2 * math.Pi},
			{"sqrt(2)", "7", "1/5", "1", "1+sqrt(3)", math.Sqrt2, 7, 0.2, 1, 1 + math.Sqrt(3)},
		} {
			got, err := SturmLiouvilleSolveString("-("+c.k+")*diff(y(x),x,2)+("+c.q+")*y(x)", c.w, "["+conditions[0]+", "+conditions[1]+"]", "x", c.a, c.b)
			if err != nil {
				t.Errorf("%v %+v: %v", conditions, c, err)
				continue
			}
			value := func(text string, n int, x float64) float64 {
				e, err := parseStandaloneExpr(text)
				if err != nil {
					t.Fatalf("%q: %v", text, err)
				}
				v, err := evalNumericExprFloat64(e, map[string]float64{"n": float64(n), "x": x})
				if err != nil {
					t.Fatalf("%q: %v", text, err)
				}
				return v
			}
			values, range_, _ := strings.Cut(slLine(t, got, "eigenvalues"), ", n = ")
			function := slLine(t, got, "eigenfunctions")
			line := slLine(t, got, "normalization")
			norm, normZero, hasZero := strings.Cut(line[strings.LastIndex(line, "^2, x, "):], " for n >= 1, and ")
			_, norm, _ = strings.Cut(norm, ") = ")
			first := int(range_[0] - '0')
			if hasZero != (first == 0) {
				t.Errorf("%v: n from %d and normalization %s", conditions, first, line)
			}
			simpson := func(f func(float64) float64) float64 {
				const steps = 2000
				h, sum := (c.bv-c.av)/steps, f(c.av)+f(c.bv)
				for i := 1; i < steps; i++ {
					sum += float64(2+2*(i%2)) * f(c.av+float64(i)*h)
				}
				return sum * h / 3
			}
			name := fmt.Sprintf("%v %+v", conditions, c)
			for n := first; n < first+3; n++ {
				lambda, y := value(values, n, 0), func(x float64) float64 { return value(function, n, x) }
				const h = 1e-4
				x := c.av + 0.3*(c.bv-c.av)
				if second := (y(x+h) - 2*y(x) + y(x-h)) / (h * h); math.Abs(-c.kv*second+c.qv*y(x)-lambda*c.wv*y(x)) > 1e-3 {
					t.Errorf("%s, n = %d: the equation does not hold", name, n)
				}
				for i, x := range []float64{c.av, c.bv} {
					end := y(x)
					if conditions[i] == "neumann" {
						end = (y(x+h) - y(x-h)) / (2 * h)
					}
					if math.Abs(end) > 1e-6 {
						t.Errorf("%s, n = %d: the condition at %v does not hold: %v", name, n, x, end)
					}
				}
				want := norm
				if n == 0 {
					want = strings.TrimSuffix(normZero, " for n = 0")
				}
				if square := simpson(func(x float64) float64 { return c.wv * y(x) * y(x) }); math.Abs(square-value(want, n, 0)) > 1e-8 {
					t.Errorf("%s, n = %d: the integral of the square is %v, not %s", name, n, square, want)
				}
				if mixed := simpson(func(x float64) float64 { return y(x) * value(function, n+1, x) }); math.Abs(mixed) > 1e-8 {
					t.Errorf("%s, n = %d: not orthogonal to the next: %v", name, n, mixed)
				}
			}
		}
	}
}

// TestSturmLiouvilleDeclines: a problem that was read and is not solved is declined, and what cannot be read is an error.
func TestSturmLiouvilleDeclines(t *testing.T) {
	const op, both = "-(diff(y(x),x,2))", "[dirichlet, dirichlet]"
	for _, c := range []struct {
		operator, weight, conditions, lower, upper, why string
		declined                                        bool
	}{
		{"diff(y(x),x,2)", "1", both, "0", "1", "k > 0", true},
		{op, "-1", both, "0", "1", "weight must be positive", true},
		{op, "0", both, "0", "1", "non-zero", true},
		{op, "exp(x)", both, "0", "1", "rational", true},
		{op, "1", both, "1", "0", "less than", true},
		{op, "1", both, "a", "a", "less than", true},
		{op, "1", both, "0", "oo", "finite", true},
		{op, "1", "[periodic, periodic]", "0", "1", "periodic", true},
		{op + "+x*y(x)", "1", both, "0", "1", "recognizes", true},
		{"diff(y(x),x)", "1", both, "0", "1", "second order", true},
		{"-(diff((1-x^2)*diff(y(x),x),x))", "1", "[regular, regular]", "0", "1", "[-1, 1]", true},
		{op, "1", "[dirichlet]", "0", "1", "exactly two", false},
		{op, "1+", both, "0", "1", "weight", false},
	} {
		_, err := SturmLiouvilleSolveString(c.operator, c.weight, c.conditions, "x", c.lower, c.upper)
		if err == nil || !strings.Contains(err.Error(), c.why) || IsDeclined(err) != c.declined {
			t.Errorf("%+v: %v (declined %v)", c, err, IsDeclined(err))
		}
	}
}
