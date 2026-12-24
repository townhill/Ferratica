package odesolve

import (
	"errors"
	"math"
	"testing"
)

// fn makes the systems of a problem from f.
func fn(n int, f func(t float64, y, d []float64), breaks ...Break) func() *System {
	return func() *System { return &System{N: n, F: f, Breaks: breaks} }
}

// at are the initial values v at t.
func at(t float64, v ...float64) []Condition {
	var out []Condition
	for i, x := range v {
		out = append(out, Condition{i, t, x})
	}
	return out
}

func times(s *Solution, count int) []float64 {
	out := make([]float64, count)
	for i := range out {
		out[i] = s.From + (s.To-s.From)*float64(i)/float64(count-1)
	}
	return out
}

func oscillator(_ float64, y, d []float64) { d[0], d[1] = y[1], -y[0] }

// TestAgainstExactSolutions checks the solution at 400 places, that its error is below ten times the
// estimate, and what is said about the method and the end.
func TestAgainstExactSolutions(t *testing.T) {
	jump := Break{math.Nextafter(1, 0), 1}
	pair := func(a, va, b, vb float64) []Condition { return []Condition{{0, a, va}, {0, b, vb}} }
	for _, c := range []struct {
		name             string
		p                Problem
		exact            func(t float64) float64
		error            float64 // allowed
		method, boundary string
		from, to         *Stop
	}{
		{"both ways", Problem{System: fn(2, oscillator), B: 10, Conditions: at(3, math.Sin(3), math.Cos(3))},
			math.Sin, 1e-8, MethodDopri, "", nil, nil},
		{"from the right end", Problem{System: fn(2, oscillator), B: 10, Conditions: at(10, math.Sin(10), math.Cos(10))},
			math.Sin, 1e-8, MethodDopri, "", nil, nil},
		{"decay", Problem{System: fn(1, func(_ float64, y, d []float64) { d[0] = -y[0] }), B: 1000, Conditions: at(0, 1)},
			func(t float64) float64 { return math.Exp(-t) }, 1e-8, MethodRadau, "", nil, nil},
		{"stiff", Problem{System: fn(1, func(t float64, y, d []float64) { d[0] = -1000 * (y[0] - math.Cos(t)) }), B: 10, Conditions: at(0, 0)},
			func(t float64) float64 {
				return (1e6*math.Cos(t) + 1e3*math.Sin(t) - 1e6*math.Exp(-1000*t)) / (1e6 + 1)
			}, 1e-8, MethodRadau, "", nil, nil},
		{"jump", Problem{System: fn(1, func(t float64, y, d []float64) {
			if d[0] = -y[0]; t < 1 {
				d[0]++
			}
		}, jump), B: 3, Conditions: at(0, 0)},
			func(t float64) float64 {
				if t < 1 {
					return 1 - math.Exp(-t)
				}
				return (1 - math.Exp(-1)) * math.Exp(1-t)
			}, 1e-9, MethodDopri, "", nil, nil},
		{"logarithm", Problem{System: fn(1, func(t float64, _, d []float64) { d[0] = 1 / (t - 1) }), B: 2, Conditions: at(0, 1)},
			func(t float64) float64 { return 1 + math.Log(1-t) }, 1e-3, MethodDopri, "", nil, &Stop{Unbounded, 0}},
		{"boundary", Problem{System: fn(2, oscillator), B: math.Pi / 2, Conditions: pair(0, 0, math.Pi/2, 1), DerivativeOf: []int{-1, 0}},
			math.Sin, 1e-10, MethodDopri, MethodShooting, nil, nil},
		{"boundary inside the interval", Problem{System: fn(2, oscillator), A: -1, B: 3, Conditions: pair(0, 0, 1, math.Sin(1)), DerivativeOf: []int{-1, 0}},
			math.Sin, 1e-9, MethodDopri, MethodShooting, nil, nil},
		{"boundary, nonlinear", Problem{System: fn(2, func(_ float64, y, d []float64) { d[0], d[1] = y[1], 1.5*y[0]*y[0] }),
			B: 1, Conditions: pair(0, 4, 1, 1), DerivativeOf: []int{-1, 0}},
			func(t float64) float64 { return 4 / ((1 + t) * (1 + t)) }, 1e-9, MethodDopri, MethodShooting, nil, nil},
		// The solutions of these part by e^100 and e^1000: one piece cannot meet the second condition.
		{"boundary layers", Problem{System: fn(2, func(_ float64, y, d []float64) { d[0], d[1] = y[1], 100*y[0] }),
			B: 10, Conditions: pair(0, 1, 10, 1), DerivativeOf: []int{-1, 0}},
			func(t float64) float64 { return (math.Exp(-10*t) + math.Exp(10*t-100)) / (1 + math.Exp(-100)) },
			1e-9, MethodDopri, MethodMultipleShooting, nil, nil},
		{"thin boundary layers", Problem{System: fn(2, func(_ float64, y, d []float64) { d[0], d[1] = y[1], 1e6*y[0] }),
			B: 1, Conditions: pair(0, 1, 1, 1), DerivativeOf: []int{-1, 0}},
			func(t float64) float64 { return math.Exp(-1000*t) + math.Exp(1000*t-1000) },
			1e-9, MethodDopri, MethodMultipleShooting, nil, nil},
	} {
		t.Run(c.name, func(t *testing.T) {
			c.p.Tolerance = 1e-9
			s, err := c.p.Solve()
			if err != nil {
				t.Fatal(err)
			}
			if s.Method != c.method || s.Boundary != c.boundary {
				t.Errorf("method %s, %q", s.Method, s.Boundary)
			}
			for i, stops := range [][2]*Stop{{s.StopFrom, c.from}, {s.StopTo, c.to}} {
				if (stops[0] == nil) != (stops[1] == nil) || stops[0] != nil && *stops[0] != *stops[1] {
					t.Errorf("stop %d is %v, not %v", i, stops[0], stops[1])
				}
			}
			at := times(s, 401)
			worst, y := 0.0, make([]float64, s.n)
			for _, x := range at {
				s.Eval(x, y)
				worst = math.Max(worst, math.Abs(y[0]-c.exact(x)))
			}
			if estimate := s.ErrorEstimate(at)[0]; worst > c.error || worst > 10*estimate {
				t.Errorf("error %g, estimated %g, allowed %g", worst, estimate, c.error)
			}
		})
	}
}

// TestStops checks where solutions end, and the reason.
func TestStops(t *testing.T) {
	for _, c := range []struct {
		name  string
		p     Problem
		to    float64
		close float64
		kind  Kind
	}{
		{"pole", Problem{System: fn(1, func(_ float64, y, d []float64) { d[0] = y[0] * y[0] }), B: 2, Conditions: at(0, 1)}, 1, 1e-6, Unbounded},
		{"zero of a denominator", Problem{System: fn(1, func(_ float64, y, d []float64) { d[0] = -1 / y[0] }), B: 2, Conditions: at(0, 1)}, 0.5, 1e-6, Steep},
		{"square root", Problem{System: fn(1, func(t float64, _, d []float64) { d[0] = math.Sqrt(1 - t) }), B: 2, Conditions: at(0, 1)}, 1, 1e-12, NotReal},
		{"beyond float64", Problem{System: fn(1, func(_ float64, y, d []float64) { d[0] = y[0] }), B: 1000, Conditions: at(0, 1)}, 709.78, 5, TooLarge},
	} {
		c.p.Tolerance = 1e-9
		s, err := c.p.Solve()
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		if s.StopTo == nil || s.StopTo.Kind != c.kind || math.Abs(s.To-c.to) > c.close {
			t.Errorf("%s: stopped at %v, %+v", c.name, s.To, s.StopTo)
		}
	}
	p := Problem{System: fn(1, func(_ float64, y, d []float64) { d[0] = y[0] * y[0] }), A: -3, B: 0.5, Conditions: at(0.25, -1), Tolerance: 1e-9}
	if s, err := p.Solve(); err != nil || s.StopFrom == nil || s.StopFrom.Kind != Unbounded || math.Abs(s.From+0.75) > 1e-6 || s.To != 0.5 {
		t.Errorf("backwards: %+v, %v", s, err)
	}
	p = Problem{System: fn(1, func(t float64, _, d []float64) { d[0] = math.Log(t) }), A: -1, B: 1, Conditions: at(-0.5, 1), Tolerance: 1e-9}
	var none *NoValueError
	if _, err := p.Solve(); !errors.As(err, &none) || none.Time != -0.5 {
		t.Errorf("no value at the start: %v", err)
	}
}

// TestStiffOverALongTime is the Van der Pol equation with the parameter 1000, whose solution jumps after a
// slow part. It takes the explicit method millions of steps.
func TestStiffOverALongTime(t *testing.T) {
	p := Problem{System: fn(2, func(_ float64, y, d []float64) { d[0], d[1] = y[1], 1000*(1-y[0]*y[0])*y[1]-y[0] }),
		B: 3000, Conditions: at(0, 2, 0), Tolerance: 1e-9}
	s, err := p.Solve()
	if err != nil {
		t.Fatal(err)
	}
	if s.Method != MethodRadau || s.To != 3000 || s.Steps > 20000 {
		t.Errorf("%s to %g in %d steps", s.Method, s.To, s.Steps)
	}
	if e := s.ErrorEstimate(times(s, 401)); e[0] > 1e-5 {
		t.Errorf("error estimates %g", e)
	}
}

// TestBoundaryWithoutAnswer has problems without a solution, with more than one, and with one that the conditions fix
// only by the 40th digit of a slope. None of them may have an answer.
func TestBoundaryWithoutAnswer(t *testing.T) {
	bratu := func(_ float64, y, d []float64) { d[0], d[1] = y[1], -5*math.Exp(y[0]) }
	front := func(_ float64, y, d []float64) { d[0], d[1] = y[1], -100*y[0]*y[1] }
	for _, c := range []struct {
		name string
		p    Problem
		err  error
	}{
		{"none", Problem{System: fn(2, oscillator), B: math.Pi, Conditions: []Condition{{0, 0, 0}, {0, math.Pi, 1}}}, ErrNotDetermined},
		{"infinitely many", Problem{System: fn(2, oscillator), B: math.Pi, Conditions: []Condition{{0, 0, 0}, {0, math.Pi, 0}}}, ErrNotDetermined},
		{"none, nonlinear", Problem{System: fn(2, bratu), B: 1, Conditions: []Condition{{0, 0, 0}, {0, 1, 0}}}, ErrNotFound},
		{"front", Problem{System: fn(2, front), A: -1, B: 1, Conditions: []Condition{{0, -1, -1}, {0, 1, 1}}}, ErrNotFound},
	} {
		c.p.Tolerance, c.p.DerivativeOf = 1e-9, []int{-1, 0}
		if _, err := c.p.Solve(); err != c.err {
			t.Errorf("%s: %v", c.name, err)
		}
	}
}

// TestGuess has a problem with two solutions, y” = -exp(y) with y(0) = y(1) = 0, and slopes near each.
func TestGuess(t *testing.T) {
	for _, slope := range []float64{0.5, 11} {
		p := Problem{System: fn(2, func(_ float64, y, d []float64) { d[0], d[1] = y[1], -math.Exp(y[0]) }),
			B: 1, Conditions: []Condition{{0, 0, 0}, {0, 1, 0}}, DerivativeOf: []int{-1, 0}, Tolerance: 1e-9, Guess: map[int]float64{1: slope}}
		s, err := p.Solve()
		if err != nil {
			t.Fatal(err)
		}
		// The solutions are -2 log(cosh((t-1/2) k/2) / cosh(k/4)) for the roots k of k = sqrt(2) cosh(k/4).
		k := slope
		for range 60 {
			k -= (k - math.Sqrt2*math.Cosh(k/4)) / (1 - math.Sqrt2/4*math.Sinh(k/4))
		}
		y := make([]float64, 2)
		if s.Eval(0, y); math.Abs(y[1]-k*math.Tanh(k/4)) > 1e-8 {
			t.Errorf("from the slope %g: %.12g, not %.12g", slope, y[1], k*math.Tanh(k/4))
		}
	}
}

// TestSearchIsBounded has a right side that jumps where the solution crosses a value, with no solution to find. Most steps are
// rejected there, and they count too.
func TestSearchIsBounded(t *testing.T) {
	p := &Problem{
		System: func() *System {
			return &System{N: 2, F: func(_ float64, y, dy []float64) {
				dy[0], dy[1] = y[1], math.Floor(math.Log(y[0]*y[0]))
			}}
		},
		A: 0, B: 2, Tolerance: 1e-9, DerivativeOf: []int{-1, 0},
		Conditions: []Condition{{Component: 0, Time: 0, Value: 2}, {Component: 0, Time: 2, Value: 2}},
	}
	r := p.run(searchTolerance, 50)
	if _, _, err := r.search(); err != ErrNotFound {
		t.Errorf("search: %v", err)
	}
	if r.work > shootingMostWork+1000 {
		t.Errorf("work %d, more than %d", r.work, shootingMostWork)
	}
	if r.limited {
		t.Error("the limit is still on after the search")
	}
}
