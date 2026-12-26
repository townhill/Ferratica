package polynomial

import (
	"errors"
	"math"
	"slices"
	"strings"
	"testing"
)

func TestNumericCriticalPoints(t *testing.T) {
	const largest, smallest, unknown = "local_maximum", "local_minimum", "undecided"
	type point struct {
		at, value float64
		kind      string
	}
	for _, c := range []struct {
		f, lo, hi string
		points    []point
		excluded  []string
	}{
		{"exp(-2*(x-2)^2)+exp(-(x-4)^2)", "0", "6", []point{{2.019624476951338, 1.0190337420646298, largest},
			{2.9216726119855023, 0.49548625334443896, smallest}, {3.998644440520845, 1.000337281555304, largest}}, nil},
		{"sin(x)", "0", "2*pi", []point{{math.Pi / 2, 1, largest}, {3 * math.Pi / 2, -1, smallest}}, nil},
		{"x^3-3*x", "1", "3", []point{{1, -2, smallest}}, nil}, // at an end
		{"exp(x)+x", "0", "1", nil, nil},                       // none
		{"x^2*exp(x)", "-3", "1", []point{{-2, 4 * math.Exp(-2), largest}, {0, 0, smallest}}, nil},
		{"abs(x^2-1)", "-3", "3", []point{{0, 1, largest}}, []string{"x = -1", "x = 1"}},
		{"x*abs(x)", "-1", "1", []point{{0, 0, unknown}}, nil}, // f' is 0 there, and f'' has two values
		{"besselj(0,x)", "0", "10", []point{{0, 1, largest}, {3.8317059702075125, -0.402759395702553, smallest}, {7.015586669815619, 0.30011575252613254, largest}}, nil},
		{"gamma(x)", "1/2", "4", []point{{1.4616321449683622, 0.8856031944108887, smallest}}, nil},
		{"sin(x)/x", "-5", "5", []point{{-4.493409457909064, -0.21723362821122166, smallest}, {4.493409457909064, -0.21723362821122166, smallest}}, nil},
	} {
		got, err := NumericCriticalPoints(c.f, "x", c.lo, c.hi)
		if err != nil {
			t.Errorf("%s: %v", c.f, err)
			continue
		}
		if len(got.Numeric) != len(c.points) || !slices.Equal(got.Excluded, c.excluded) {
			t.Errorf("%s from %s to %s: %+v without a derivative at %v, want %v and %v", c.f, c.lo, c.hi, got.Numeric, got.Excluded, c.points, c.excluded)
			continue
		}
		for i, p := range got.Numeric {
			w := c.points[i]
			if math.Abs(p.At-w.at) > 1e-14*(1+math.Abs(w.at)) || math.Abs(p.Value-w.value) > 1e-14*(1+math.Abs(w.value)) || p.Classification != w.kind || p.Residual > 1e-14 {
				t.Errorf("%s: %+v, want %+v", c.f, p, w)
			}
			if sign := map[string]float64{largest: -1, smallest: 1}[w.kind]; sign != 0 && p.Second*sign <= 0 {
				t.Errorf("%s: the second derivative at %v is %v", c.f, p.At, p.Second)
			}
		}
	}
}

// Between the points that are listed f' keeps its sign, so f goes one way only.
func TestNumericCriticalPointsAreComplete(t *testing.T) {
	for _, f := range []string{"sin(x)+sin(3*x)/2+x/5", "x*cos(x^2)", "exp(-x)*sin(5*x)", "log(x+4)*cos(2*x)", "x^5-7*x^3+4*x-cos(4*x)"} {
		got, err := NumericCriticalPoints(f, "x", "-3", "3")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			continue
		}
		problem := OptimizeProblem{Expr: f, Variables: []string{"x"}}
		values := newPointChecker(t, problem).f
		from := -3.0
		for i := range len(got.Numeric) + 1 {
			to := 3.0
			if i < len(got.Numeric) {
				to = got.Numeric[i].At
			}
			up, down := false, false
			const steps = 2000
			for k := range steps {
				a, b := values.Eval([]float64{from + (to-from)*float64(k)/steps}), values.Eval([]float64{from + (to-from)*float64(k+1)/steps})
				up, down = up || b > a+1e-13, down || b < a-1e-13
			}
			if up && down {
				t.Errorf("%s goes up and down between %v and %v, and has %d points", f, from, to, len(got.Numeric))
			}
			from = to
		}
	}
}

func TestNumericCriticalPointsDecline(t *testing.T) {
	for _, c := range []struct {
		f, lo, hi, why string
		input          bool
	}{
		{"a*x+sin(x)", "0", "1", "a has no value", false},
		{"sin(x)^3", "2", "4", "is not decided", false}, // f' and f'' are 0 at pi
		{"x^2", "1", "0", "is empty", true},
		{"x^2", "0", "b", "", true},
	} {
		got, err := NumericCriticalPoints(c.f, "x", c.lo, c.hi)
		if err == nil || !strings.Contains(err.Error(), c.why) || errors.Is(err, ErrNumericInput) != c.input {
			t.Errorf("%s from %s to %s: %+v, %v; want %q", c.f, c.lo, c.hi, got, err, c.why)
		}
	}
}

// The exact points are those of critical, as far as they lie in the interval.
func TestCriticalPointsBetween(t *testing.T) {
	for _, c := range []struct{ f, lo, hi, want string }{
		{"x^4-x^2", "0", "1", "0, sqrt(1/2)"}, {"x^4-x^2", "0", "sqrt(2)/2", "0, sqrt(1/2)"}, {"x^4-x^2", "1/10", "7/10", ""}, {"x^3-3*x", "1", "sqrt(5)", "1"},
	} {
		got, err := CriticalPointsBetween(c.f, "x", c.lo, c.hi)
		if err != nil {
			t.Errorf("%s: %v", c.f, err)
			continue
		}
		var at []string
		for _, p := range got.Exact {
			at = append(at, p.Coordinates[0])
		}
		if strings.Join(at, ", ") != c.want {
			t.Errorf("%s from %s to %s: %v, want %s", c.f, c.lo, c.hi, at, c.want)
		}
	}
}
