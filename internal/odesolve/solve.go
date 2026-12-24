package odesolve

import (
	"errors"
	"fmt"
	"math"
	"sort"
)

// Condition is y[Component](Time) = Value.
type Condition struct {
	Component   int
	Time, Value float64
}

// Problem is a system with as many conditions as it has components, on the interval from A to B.
type Problem struct {
	// System makes the system. It is called once for each goroutine.
	System func() *System
	A, B   float64
	// Conditions are all in the interval. At one time they are initial values, and at several boundary values.
	Conditions []Condition
	// Tolerance is that of a step, relative and absolute.
	Tolerance float64
	// DerivativeOf says of which component each is the derivative, -1 for none. It gives a first guess for
	// boundary values.
	DerivativeOf []int
	// Guess holds first values for components without a condition at the first time that has one. With
	// a guess no other is tried.
	Guess map[int]float64
}

// The names of the methods.
const (
	MethodDopri            = "dormand-prince-5(4)"
	MethodRadau            = "radau-iia-5"
	MethodShooting         = "shooting"
	MethodMultipleShooting = "multiple-shooting"
)

// Solution is the solution of a Problem.
type Solution struct {
	// From and To are the ends of the solution, A and B if it was not stopped.
	From, To float64
	// StopFrom and StopTo say why it was, and are nil if it was not.
	StopFrom, StopTo *Stop
	// Method is that of the steps, and Boundary that of the boundary values, "" for initial values.
	Method, Boundary string
	Steps            int
	n                int
	fine, coarse     *trajectory
}

// Eval writes the solution at t, between From and To, to y.
func (s *Solution) Eval(t float64, y []float64) { s.fine.eval(t, y) }

// ErrorEstimate is the largest difference of the two solutions at the times, for each component. The rounding of
// the values is added.
func (s *Solution) ErrorEstimate(times []float64) []float64 {
	largest, a, b := make([]float64, s.n), make([]float64, s.n), make([]float64, s.n)
	for _, t := range times {
		s.fine.eval(t, a)
		s.coarse.eval(t, b)
		for i := range largest {
			largest[i] = math.Max(largest[i], math.Abs(a[i]-b[i])+2*epsilon*math.Abs(a[i]))
		}
	}
	return largest
}

// NoValueError says that f has no real value at the time of the conditions.
type NoValueError struct{ Time float64 }

func (e *NoValueError) Error() string {
	return fmt.Sprintf("the right side has no real value at %g", e.Time)
}

// The failures of a boundary value problem.
var (
	// ErrNotDetermined: the conditions leave a direction open, or contradict each other.
	ErrNotDetermined = errors.New("the conditions do not determine one solution")
	// ErrNotFound: the search did not converge.
	ErrNotFound = errors.New("no solution was found")
)

// trajectory is the solution of one run: paths side by side, in increasing order of time.
type trajectory struct {
	paths []*Path
}

func (p *Path) low() float64  { return math.Min(p.Start, p.End) }
func (p *Path) high() float64 { return math.Max(p.Start, p.End) }

func (r *trajectory) from() float64 { return r.paths[0].low() }
func (r *trajectory) to() float64   { return r.paths[len(r.paths)-1].high() }

func (r *trajectory) eval(t float64, y []float64) {
	k := sort.Search(len(r.paths)-1, func(k int) bool { return r.paths[k].high() >= t })
	r.paths[k].Eval(t, y)
}

// stopFrom and stopTo are the stops of the outer paths.
func (r *trajectory) stopFrom() *Stop {
	if p := r.paths[0]; p.Aim < p.Start {
		return p.Stop
	}
	return nil
}

func (r *trajectory) stopTo() *Stop {
	if p := r.paths[len(r.paths)-1]; p.Aim > p.Start {
		return p.Stop
	}
	return nil
}

func (r *trajectory) stiff() bool {
	for _, p := range r.paths {
		if p.stiff {
			return true
		}
	}
	return false
}

// run is one of the two runs of a problem.
type run struct {
	*Problem
	system    *System
	tolerance float64
	longest   float64
	stiff     bool
	// work counts the evaluations of f, N each, and of its partial derivatives, N*N each. While limited is set
	// no path goes on beyond shootingMostWork.
	work    int
	limited bool
}

func (p *Problem) run(tolerance, parts float64) *run {
	r := &run{Problem: p, tolerance: tolerance, longest: (p.B - p.A) / parts}
	s := *p.System()
	f, jacobian := s.F, s.Jacobian
	s.F = func(t float64, y, dy []float64) {
		r.work += s.N
		f(t, y, dy)
	}
	if jacobian != nil {
		s.Jacobian = func(t float64, y, J []float64) {
			r.work += s.N * s.N
			jacobian(t, y, J)
		}
	}
	s.exhausted = func() bool { return r.limited && r.work > shootingMostWork }
	r.system = &s
	return r
}

// initial continues the values y at t to both ends of the interval.
func (r *run) initial(t float64, y []float64) (*trajectory, error) {
	value := make([]float64, r.system.N)
	for _, end := range []float64{r.A, r.B} {
		if end == t {
			continue
		}
		seg := r.system.segments(t, end)[0]
		if r.system.F(seg.inside(t), y, value); !allFinite(value) {
			return nil, &NoValueError{Time: t}
		}
	}
	out := &trajectory{}
	if t > r.A {
		out.paths = append(out.paths, r.system.integrate(t, y, r.A, r.tolerance, r.longest, r.stiff))
	}
	if t < r.B {
		out.paths = append(out.paths, r.system.integrate(t, y, r.B, r.tolerance, r.longest, r.stiff))
	}
	return out, nil
}

// agreement is the difference of the two runs, relative to the size of the solution there and at its start, up to
// which a place near a stop is kept.
const agreement = 1e-3

// Solve solves the problem.
func (p *Problem) Solve() (*Solution, error) {
	n := p.System().N
	if len(p.Conditions) != n {
		return nil, fmt.Errorf("%d conditions for %d components", len(p.Conditions), n)
	}
	out := &Solution{n: n}
	single := true
	for _, c := range p.Conditions {
		single = single && c.Time == p.Conditions[0].Time
	}
	var err error
	if single {
		start := make([]float64, n)
		for _, c := range p.Conditions {
			start[c.Component] = c.Value
		}
		coarse := p.run(p.Tolerance, 100)
		if out.coarse, err = coarse.initial(p.Conditions[0].Time, start); err != nil {
			return nil, err
		}
		fine := p.run(p.Tolerance/10, 137)
		fine.stiff = out.coarse.stiff()
		if out.fine, err = fine.initial(p.Conditions[0].Time, start); err != nil {
			return nil, err
		}
	} else if err = p.boundary(out); err != nil {
		return nil, err
	}
	if out.Method = MethodDopri; out.fine.stiff() {
		out.Method = MethodRadau
	}
	for _, path := range out.fine.paths {
		out.Steps += path.Steps()
	}
	times := p.conditionTimes()
	out.From, out.StopFrom = p.end(out, times[0], p.A, out.fine.from(), out.coarse.from(), out.fine.stopFrom(), out.coarse.stopFrom())
	out.To, out.StopTo = p.end(out, times[len(times)-1], p.B, out.fine.to(), out.coarse.to(), out.fine.stopTo(), out.coarse.stopTo())
	return out, nil
}

// end is the end of the solution on the side of start that aim is on: aim, or the last place before the first
// stop of the two runs where they still agree. A solution that grows without bound does so at places that differ
// between the runs by the error, and next to them its values are not known.
func (p *Problem) end(s *Solution, start, aim, fine, coarse float64, stopFine, stopCoarse *Stop) (float64, *Stop) {
	if stopFine == nil && stopCoarse == nil {
		return aim, nil
	}
	stop, last := stopFine, fine
	if stop == nil {
		stop = stopCoarse
	}
	if math.Abs(coarse-start) < math.Abs(fine-start) {
		last = coarse
	}
	allowed := math.Max(agreement, 10*p.Tolerance)
	a, b, first := make([]float64, s.n), make([]float64, s.n), make([]float64, s.n)
	s.fine.eval(start, first)
	place := last
	for back := 0x1p-50; ; back *= 2 {
		s.fine.eval(place, a)
		s.coarse.eval(place, b)
		difference, size := 0.0, 0.0
		for i := range a {
			difference = math.Max(difference, math.Abs(a[i]-b[i]))
			size = math.Max(size, math.Max(math.Abs(a[i]), math.Abs(first[i])))
		}
		if difference <= allowed*size || difference <= p.Tolerance || back >= 1 {
			return place, stop
		}
		place = last - back*(last-start)
	}
}
