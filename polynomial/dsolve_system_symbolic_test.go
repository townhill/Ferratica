package polynomial

import (
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

func TestDSolveLinearSystemWithSymbols(t *testing.T) {
	for _, tc := range []struct {
		equations, functions, conditions, assume, want, needs []string
	}{
		{equations: []string{"x' = a*x", "y' = b*y"}, want: []string{"C1*exp(a*t)", "C2*exp(b*t)"}},
		{equations: []string{"x' = a*y", "y' = -a*x"},
			want: []string{"C1*cos(a*t) + C2*sin(a*t)", "C2*cos(a*t) - C1*sin(a*t)"}},
		{equations: []string{"x' = a*x + y", "y' = a*y"}, want: []string{"exp(a*t)*(C1 + C2*t)", "C2*exp(a*t)"}},
		// The kind of the solution depends on the symbols: the assumptions or a condition.
		{equations: []string{"x' = a*y", "y' = b*x"}, needs: []string{"a*b > 0"},
			want: []string{"C1*cosh(sqrt(a*b)*t) + C2*a*sinh(sqrt(a*b)*t)/sqrt(a*b)", "C1*b*sinh(sqrt(a*b)*t)/sqrt(a*b) + C2*cosh(sqrt(a*b)*t)"}},
		{equations: []string{"x' = a*y", "y' = b*x"}, assume: []string{"a > 0", "b < 0"},
			want: []string{"C1*cos(sqrt(-a*b)*t) + C2*a*sin(sqrt(-a*b)*t)/sqrt(-a*b)", "C1*b*sin(sqrt(-a*b)*t)/sqrt(-a*b) + C2*cos(sqrt(-a*b)*t)"}},
		{equations: []string{"x' = y", "y' = -2*c*y - w^2*x"}, assume: []string{"w > c", "c > 0"},
			want: []string{"exp(-c*t)*(C1*cos(sqrt(w^2 - c^2)*t) + (C1*c + C2)*sin(sqrt(w^2 - c^2)*t)/sqrt(w^2 - c^2))",
				"exp(-c*t)*(C2*cos(sqrt(w^2 - c^2)*t) - (C1*w^2 + C2*c)*sin(sqrt(w^2 - c^2)*t)/sqrt(w^2 - c^2))"}},
		// Forcing terms, also in resonance.
		{equations: []string{"x' = y", "y' = -x + sin(w*t)"}, needs: []string{"w != -1", "w != 1"},
			want: []string{"C1*cos(t) + C2*sin(t) - sin(w*t)/(w^2 - 1)", "C2*cos(t) - C1*sin(t) - w*cos(w*t)/(w^2 - 1)"}},
		{equations: []string{"x' = a*x + (1+t)*exp(a*t)", "y' = b"}, want: []string{"exp(a*t)*(C1 + t + t^2/2)", "C2 + b*t"}},
		{equations: []string{"x' = y + a", "y' = -x"}, want: []string{"C1*cos(t) + C2*sin(t)", "C2*cos(t) - C1*sin(t) - a"}},
		// Conditions at one point, which may be a symbol.
		{equations: []string{"x' = a*y", "y' = -a*x"}, conditions: []string{"x(c) = 1", "y(c) = v"},
			want: []string{"cos(a*(t - c)) + v*sin(a*(t - c))", "v*cos(a*(t - c)) - sin(a*(t - c))"}},
	} {
		t.Run(strings.Join(tc.equations, ", ")+" "+strings.Join(tc.assume, ","), func(t *testing.T) {
			if tc.assume != nil {
				withAssumed(t, tc.assume...)
			}
			got, err := DSolveLinearSystemString(tc.equations, []string{"x", "y"}, "t", tc.conditions)
			if err != nil {
				t.Fatal(err)
			}
			if !slices.Equal(got.Solutions, tc.want) || !slices.Equal(got.Conditions, tc.needs) {
				t.Errorf("got  %q %q\nwant %q %q", got.Solutions, got.Conditions, tc.want, tc.needs)
			}
		})
	}
}

// The derivative of each solution, taken by a central difference, agrees with the right-hand side.
func TestDSolveLinearSystemWithSymbolsSubstitution(t *testing.T) {
	for _, tc := range []struct {
		right      []string // of x1', x2', ...
		conditions []string
	}{
		{[]string{"a*x1 + b*x2", "c*x1 + d*x2"}, nil},
		{[]string{"a*x1 + b*x2 + d*exp(-t)", "-b*x1 + a*x2 + cos(w*t+c)"}, nil},
		{[]string{"-a*x1", "a*x1 - b*x2", "b*x2 - c*x3", "c*x3"}, []string{"x1(0) = d", "x2(0) = 0", "x3(0) = 0", "x4(0) = 0"}},
		{[]string{"a*x1", "x1 + b*x2 + t*exp(c*t)", "x2 + c*x3"}, nil},
		{[]string{"x2", "-w^2*x1 + t^2*sin(w*t)"}, []string{"x1(1) = a", "x2(1) = b"}},
		{[]string{"a*x2", "b*x1", "x1 + c*x3 + 1"}, nil},
	} {
		var equations, functions []string
		for i, r := range tc.right {
			functions = append(functions, "x"+string(rune('1'+i)))
			equations = append(equations, functions[i]+"' = "+r)
		}
		got, err := DSolveLinearSystemString(equations, functions, "t", tc.conditions)
		if err != nil {
			t.Errorf("%v: %v", equations, err)
			continue
		}
		point := map[string]complex128{"a": 0.7, "b": 1.3, "c": 0.4, "d": -0.6, "w": 1.7, "C1": 0.9, "C2": -1.1, "C3": 0.5, "C4": 2}
		at := func(x float64, expr string) complex128 {
			point["t"] = complex(x, 0)
			for i, f := range functions {
				point[f] = ilTestValue(t, got.Solutions[i], point)
			}
			return ilTestValue(t, expr, point)
		}
		const h = 1e-4
		for i, r := range tc.right {
			slope := (at(0.8+h, functions[i]) - at(0.8-h, functions[i])) / (2 * h)
			if want := at(0.8, r); cmplx.Abs(slope-want) > 1e-6*(1+cmplx.Abs(want)) {
				t.Errorf("%v: %s' = %v, want %v\n%q", equations, functions[i], slope, want, got.Solutions)
			}
		}
	}
}

func TestDSolveLinearSystemWithSymbolsDeclines(t *testing.T) {
	for _, tc := range []struct {
		equations, conditions []string
		reason                string
	}{
		{[]string{"x' = -a*x + a*z", "y' = a*x - a*y", "z' = b*y"}, nil, "of degree 3 in r: with symbols, eigenvalues are found from factors of degree 1 and 2"},
		{[]string{"x' = a*x + tan(t)", "y' = a*y"}, nil, "forcing term tan(t) of equation 1"},
		{[]string{"x' = a*x + heaviside(t-1)", "y' = a*y"}, nil, "forcing term heaviside(t - 1) of equation 1"},
		{[]string{"x' = a*t*x", "y' = a*y"}, nil, "not linear with constant rational coefficients"},
		{[]string{"x' = a*y", "y' = -a*x"}, []string{"x(0) = 1", "y(1) = 0"}, "at the same point"},
		{[]string{"x' = a*y", "y' = -a*x"}, []string{"x(0) = 1", "x(0) = 2"}, "inconsistent"},
	} {
		functions := []string{"x", "y", "z"}[:len(tc.equations)]
		got, err := DSolveLinearSystemString(tc.equations, functions, "t", tc.conditions)
		if err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%v: got %v, %v; want a reason with %q", tc.equations, got, err, tc.reason)
		}
	}
}
