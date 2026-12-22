package polynomial

import (
	"errors"
	"math"
	"strings"
	"testing"
)

// nsolveSystemStart reads "x=1,y=2".
func nsolveSystemStart(s string) map[string]string {
	start := map[string]string{}
	for _, part := range strings.Split(s, ",") {
		if name, value, ok := strings.Cut(part, "="); ok {
			start[name] = value
		}
	}
	return start
}

// The system of Example 2.49, x^2+4xy+y^2 = 4 and 5x^2-4xy+2y^2 = 8, has the solutions (0, 2),
// (4, 1)*sqrt(4/33) and their negatives. Two starting points lead to two of them.
func TestNSolveSystemExample249(t *testing.T) {
	equations := []string{"x^2+4*x*y+y^2 = 4", "5*x^2-4*x*y+2*y^2 = 8"}
	s := math.Sqrt(4.0 / 33)
	for _, tc := range []struct {
		start string
		want  []float64
	}{
		{"x=-1,y=-0.25", []float64{-4 * s, -s}},
		{"x=1,y=0.25", []float64{4 * s, s}},
		{"x=0.1,y=2.5", []float64{0, 2}},
	} {
		got, err := NSolveSystemStrings(equations, []string{"x", "y"}, nsolveSystemStart(tc.start))
		if err != nil {
			t.Errorf("%s: %v", tc.start, err)
			continue
		}
		for j := range tc.want {
			if math.Abs(got.Values[j]-tc.want[j]) > 4e-16*math.Max(1, math.Abs(tc.want[j])) {
				t.Errorf("%s: %s = %v, want %v", tc.start, got.Variables[j], got.Values[j], tc.want[j])
			}
		}
		if got.Residual > 1e-14 || got.Method != NSolveMethodNewton || got.Iterations < 1 {
			t.Errorf("%s: residual %g, method %s, %d iterations", tc.start, got.Residual, got.Method, got.Iterations)
		}
	}
}

func TestNSolveSystemSolutions(t *testing.T) {
	for _, tc := range []struct {
		equations   string
		vars, start string
		want        []float64
	}{
		{"exp(x) = y; x + y = 1", "x,y", "x=1,y=1", []float64{0, 1}},
		{"cos(x) = x", "x", "x=pi/4", []float64{0.7390851332151607}},
		{"3*x-cos(y*z)-1/2; x^2-81*(y+1/10)^2+sin(z)+53/50; exp(-x*y)+20*z+(10*pi-3)/3", "x,y,z", "x=1/10,y=1/10,z=-1/10", []float64{0.5, 0, -math.Pi / 6}},
		{"abs(x) = 3; x + y = 1", "x,y", "x=1,y=1", []float64{3, -2}},
		// Units that differ by many orders of magnitude.
		{"10^6*(x-1) = 0; 10^-6*(y-10^9) = 0", "x,y", "x=0,y=0", []float64{1, 1e9}},
		{"x*y = 10^-20; x = y", "x,y", "x=10^-9,y=2*10^-9", []float64{1e-10, 1e-10}},
		// x is 0 only up to the rounding of y = sqrt(2).
		{"x + y^2 = 2; y^2 = 2", "x,y", "x=1,y=1", []float64{0, math.Sqrt2}},
	} {
		got, err := NSolveSystemStrings(strings.Split(tc.equations, ";"), strings.Split(tc.vars, ","), nsolveSystemStart(tc.start))
		if err != nil {
			t.Errorf("%s: %v", tc.equations, err)
			continue
		}
		size := nsolveLargest(tc.want)
		for j := range tc.want {
			if math.Abs(got.Values[j]-tc.want[j]) > 1e-15*size {
				t.Errorf("%s: %s = %v, want %v", tc.equations, got.Variables[j], got.Values[j], tc.want[j])
			}
		}
	}
}

// What the iteration does not establish is declined with the reason, never printed.
func TestNSolveSystemDeclined(t *testing.T) {
	for _, tc := range []struct{ equations, vars, start, reason string }{
		{"x^2 + y^2 = -1; x = y", "x,y", "x=1,y=2", "no real solution was established"},
		{"exp(-x) = 0; y = 1", "x,y", "x=1,y=0", "did not converge in 200 iterations"},
		// exp(-800) is below the range of float64 and still not 0.
		{"exp(-x) = 0; y = 1", "x,y", "x=800,y=0", "no real solution was established"},
		{"1/x = 0; y = 1", "x,y", "x=1,y=0", "did not converge"},
		{"x^2 + 10^-30 = 0; y = 1", "x,y", "x=1,y=0", "no real solution was established"},
		{"x^2 + 10^-30 = 0; y = 1", "x,y", "x=10^-15,y=1", "no real solution was established"},
		{"x^2+4*x*y+y^2 = 4; 5*x^2-4*x*y+2*y^2 = 8", "x,y", "x=0,y=0", "singular"},
		{"x + y = 1; 2*x + 2*y = 3", "x,y", "x=1,y=1", "singular"},
		{"x^2+y^2+z^2 = 3; x*y*z = 1; x+y+z = 3", "x,y,z", "x=6/5,y=9/10,z=1", "singular"}, // a multiple solution
		{"log(x) = y; y = 1", "x,y", "x=-1,y=1", "equation 1 has no value at x = -1, y = 1"},
		{"x + y = 1", "x,y", "x=1,y=1", "as many equations as unknowns: there are 1 and 2"},
		{"x = 1; x^2 = 1", "x,y", "x=1,y=1", "no equation contains y"},
	} {
		got, err := NSolveSystemStrings(strings.Split(tc.equations, ";"), strings.Split(tc.vars, ","), nsolveSystemStart(tc.start))
		if err == nil || errors.Is(err, ErrNumericInput) || !strings.Contains(err.Error(), tc.reason) || got != nil {
			t.Errorf("%s from %s: want declined with %q, got %+v, %v", tc.equations, tc.start, tc.reason, got, err)
		}
	}
}

func TestNSolveSystemInputErrors(t *testing.T) {
	for _, tc := range []struct{ equations, vars, start, reason string }{
		{"x = 1; y = 1", "x,y", "x=1", "no value for y"},
		{"x = 1; y = 1", "x,y", "x=1,y=2,z=3", "names z"},
		{"x = 1; y = 1", "x,y", "x=1,y=a", "the symbol a"},
		{"x = a; y = 1", "x,y", "x=1,y=1", "the symbol a has no numeric value"},
		{"x = 1; y = (", "x,y", "x=1,y=1", "equation 2"},
		{"x = 1; x = 1", "x,x", "x=1", "named twice"},
	} {
		_, err := NSolveSystemStrings(strings.Split(tc.equations, ";"), strings.Split(tc.vars, ","), nsolveSystemStart(tc.start))
		if !errors.Is(err, ErrNumericInput) || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s from %s: want an input error with %q, got %v", tc.equations, tc.start, tc.reason, err)
		}
	}
}
