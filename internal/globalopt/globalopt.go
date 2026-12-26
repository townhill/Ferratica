// Package globalopt finds the least value of a function over a box of real numbers under conditions, with a proof by interval
// arithmetic where it can give one.
//
// THE PROBLEM is a program (package interval) whose first root is the function f. The next roots are the
// inequalities g <= 0 and then the equations h = 0. A point belongs to the set when it lies in the box, satisfies all of these, and f
// has a real value there.
//
// THE UPPER BOUND of the least value comes from points of the set. Newton steps from many starting points find local minima
// (local.go), also on the corners of functions like abs (corner.go) and at the borders between cases (border.go, sides.go). For the best
// of them interval arithmetic proves that a point of the set lies there (certify.go): that the inequalities hold, and that the
// equations have a common solution in a tiny box.
//
// THE LOWER BOUND comes from a branch and bound (search.go). The box is cut into parts. For each part a bound for f on
// the points of the set in it is proved (bound.go), and a part whose bound is above the upper bound is dropped. The search is
// over when no part has a bound that is less than the upper bound minus the tolerance. This is a proof: every number that it
// rests on is the end of an interval that was rounded outward.
//
// STRICT CONDITIONS. The search works on the closed set. Whether the value is attained, or belongs to an edge that is not in the
// set, is asked at the end (edge.go).
//
// SOURCES. The method is that of E. Hansen and G. W. Walster, Global Optimization Using Interval Analysis, 2nd ed. (2004). The
// existence test for equations is Theorem 5.1.8 of A. Neumaier, Interval Methods for Systems of Equations (1990). The
// bounds with multipliers are proved where they are used.
//
// When the time is over first, or the lower bound does not come near, the result is the best point found, with Proved false.
package globalopt

import (
	"math"
	"slices"
	"time"

	"ferratica/internal/interval"
)

// Problem asks for the least value of a function.
type Problem struct {
	Program                 *interval.Program
	Variables               int
	Inequalities, Equations int
	// StrictInequality says that g < 0 is asked for; nil for none.
	StrictInequality []bool
	// Outer is a box that holds the set, with infinite ends for no bound. Inner is the same with ends that belong
	// to the set: they differ where a bound is no float64, and where it is strict.
	Outer, Inner []interval.Interval
	// StrictLow and StrictHigh say that the end is not in the set.
	StrictLow, StrictHigh []bool
	// Start asks for a local minimum near this point instead of the least value.
	Start []float64
	// ValueOnly saves the work of finding every place with the least value.
	ValueOnly bool
	// Deadline ends the search.
	Deadline time.Time
}

// AddEnd takes a condition on one variable into the box: x[k] >= at for the side 1, <= for -1, = for 0. at holds the exact
// number.
func (p *Problem) AddEnd(k int, at interval.Interval, side int, strict bool) {
	outer, inner := &p.Outer[k], &p.Inner[k]
	if side >= 0 {
		if at.Hi > inner.Lo || at.Hi == inner.Lo && strict {
			p.StrictLow[k] = strict
			inner.Lo = at.Hi
			if strict {
				inner.Lo = math.Nextafter(at.Hi, math.Inf(1))
			}
		}
		outer.Lo = math.Max(outer.Lo, at.Lo)
	}
	if side <= 0 {
		if at.Lo < inner.Hi || at.Lo == inner.Hi && strict {
			p.StrictHigh[k] = strict
			inner.Hi = at.Lo
			if strict {
				inner.Hi = math.Nextafter(at.Lo, math.Inf(-1))
			}
		}
		outer.Hi = math.Min(outer.Hi, at.Hi)
	}
}

// Outcome says what kind of answer a Result is.
type Outcome int

const (
	// Found: Value and Points are set.
	Found Outcome = iota
	// Infeasible: it is proved that the set has no point.
	Infeasible
	// Failed: there is no answer, for the Reason.
	Failed
)

// Result is the answer.
type Result struct {
	Outcome Outcome
	Reason  string
	// Value is the least value found, at the Points. Proved says that no point of the set has a value below Bound, which
	// is Value up to the tolerance.
	Value, Bound float64
	Proved       bool
	Points       []Point
	// AllPoints says that every point with the least value is at one of the Points.
	AllPoints bool
	// AtCorner says that the least value is proved to belong to corners of the box alone, whose coordinates are the exact ends
	// that AddEnd was given.
	AtCorner bool
	// Approached is set, and Points is empty, when the value belongs to a point on the edge of a strict condition.
	Approached []float64
	// TimeOut says that the search was ended by the deadline.
	TimeOut bool
	Boxes   int
}

// Point is a place with the least value.
type Point struct {
	X []float64
	// Residual is the largest amount by which a condition, or the first-order condition for a minimum, fails there.
	Residual float64
	// OnEdge says that a condition is tight there.
	OnEdge bool
}

// Tolerance is how far Value may be from Bound, relative to Value, in a proved result.
const Tolerance = 1e-10

type solver struct {
	Problem
	wide, thin *interval.Evaluator
	bend       *interval.Corners // of thin, while a search is at a corner; nil when f and the conditions have none
	rounded    bool              // the corners are rounded off
	push       []float64         // at the borders with a jump, while they are held; nil in general
	below      float64           // this and the next are set by lowSides
	hollow     []float64
	minima     []*minimum
	best       *minimum // the one with the least certified value
	upper      float64  // a number that the least value does not exceed: the certified value of best
	spread     float64  // a typical distance between values of f
	boxes      int
	random     uint64
}

// Solve searches for the least value.
func Solve(p Problem) Result {
	s := &solver{Problem: p, wide: p.Program.NewEvaluator(), thin: p.Program.NewEvaluator(), bend: p.Program.NewCorners(), upper: math.Inf(1), random: 0x9E3779B97F4A7C15}
	for k := range p.Inner {
		if p.Outer[k].IsEmpty() || p.Inner[k].IsEmpty() && p.Outer[k].IsPoint() {
			return Result{Outcome: Infeasible}
		}
		if p.Inner[k].IsEmpty() {
			return Result{Outcome: Failed, Reason: "the conditions leave a variable no float64 value"}
		}
	}
	if p.Start != nil {
		return s.near(p.Start)
	}
	return s.search()
}

func (s *solver) late() bool { return !s.Deadline.IsZero() && time.Now().After(s.Deadline) }

func (s *solver) uniform() float64 {
	s.random ^= s.random << 13
	s.random ^= s.random >> 7
	s.random ^= s.random << 17
	return float64(s.random>>11) * 0x1p-53
}

// settled is the value of f at x. ok is false when rounding errors leave it open, as they do for floor(x+1/3) at 2/3: neither the value
// before the step nor the one after it can be ruled out, and a number between the two would be no value of f.
func (s *solver) settled(x []float64) (value float64, ok bool) {
	v := s.thin.Evaluate(points(x), 0)[0]
	return v.Range.Mid(), v.Total && v.Range.Finite() && v.Range.Hi-v.Range.Lo <= 1e-6*(1+math.Abs(v.Range.Mid()))
}

// offStep is the point with the least value among those right beside x where the value is settled. It is nil when the value is settled
// at x, and when no such point is found.
func (s *solver) offStep(x []float64) []float64 {
	if v := s.at(x, 0); !v.ok {
		return nil
	}
	if _, ok := s.settled(x); ok {
		return nil
	}
	var best []float64
	least := math.Inf(1)
	for t := 1e-16; t < 1e-9 && best == nil; t *= 4 {
		for i := range 2 * len(x) {
			next := slices.Clone(x)
			next[i/2] += t * float64(1-2*(i%2)) * (1 + math.Abs(x[i/2]))
			s.clamp(next)
			if f, ok := s.settled(next); ok && f < least && s.violationOf(s.at(next, 0).c) <= feasibleEnough {
				best, least = next, f
			}
		}
	}
	return best
}

// near is the local minimum near a point.
func (s *solver) near(start []float64) Result {
	if x := s.offStep(start); x != nil {
		start = x
	}
	m := s.local(start)
	for range 20 {
		if m == nil || m.away || m.violation > feasibleEnough || s.late() {
			break
		}
		lower := s.downhill(m)
		if lower == nil {
			break
		}
		if next := s.local(lower); next != nil && (next.away || better(next, m, 0)) {
			m = next
		} else {
			break
		}
	}
	if m == nil {
		return Result{Outcome: Failed, Reason: "the function has no real value at the starting point"}
	}
	if m.away {
		return Result{Outcome: Failed, Reason: "from the starting point the values go on without an end that the search finds"}
	}
	if m.violation > feasibleEnough {
		return Result{Outcome: Failed, Reason: "the search from the starting point does not reach a point where the conditions hold"}
	}
	if !s.late() && s.downhill(m) != nil {
		return Result{Outcome: Failed, Reason: "the search from the starting point stands still where the function has smaller and larger values near by"}
	}
	if !m.open {
		if x := s.offStep(m.x); x != nil {
			v := s.at(x, 0)
			m.x, m.value, m.violation = x, v.f, s.violationOf(v.c)
		}
		s.certify(m)
		if _, ok := s.settled(m.x); !ok {
			return Result{Outcome: Failed, Reason: "the search from the starting point ends at a step of the function, where rounding errors leave its value open"}
		}
		if s.stuck(m) {
			return Result{Outcome: Failed, Reason: "the search from the starting point stands still at the border between cases of the function, where the conditions for a best value do not hold"}
		}
	}
	return s.report([]*minimum{m}, Result{Bound: math.Inf(-1), TimeOut: s.late()})
}

// downhill is a point of the set to which f falls from the end of a search, nil when none is found. The values are proved by intervals,
// so that rounding errors do not make one. A search can end at such a place when it starts at a maximum or at a saddle, where the
// gradient is 0, or when it stands still. The way there does not go over a hill: around a minimum f rises first, however narrow the
// hill is, and lower values beyond it belong to another minimum.
func (s *solver) downhill(m *minimum) []float64 {
	const (
		first = 1e-12 // relative to the size of the coordinates
		near  = 1e-4
		far   = 0.1
		pace  = 1.2
	)
	value := func(x []float64, order int) (f interval.Value, ok bool) {
		v := s.thin.Evaluate(points(x), order)
		if !v[0].Total || !v[0].Range.Finite() {
			return f, false
		}
		for i := range s.Inequalities + s.Equations {
			c := v[i+1]
			if !c.Total || !(c.Range.Hi <= 0) || i >= s.Inequalities && c.Range.Lo < 0 {
				return f, false
			}
		}
		return v[0], true
	}
	v := s.thin.Evaluate(points(m.x), 1)[0]
	if !v.Total {
		return nil
	}
	here := v.Range
	if m.open {
		here = interval.Point(m.value)
	}
	least := here.Lo - Tolerance*(1+math.Abs(here.Lo))
	steepest, size := make([]float64, len(m.x)), 0.0
	for k, g := range v.Gradient {
		steepest[k] = -middle(g) * (1 + math.Abs(m.x[k]))
		size = math.Max(size, math.Abs(steepest[k]))
	}
	var d []float64
	for i := range 10*len(m.x) + 1 {
		last := d
		d = make([]float64, len(m.x))
		switch {
		case i == 0 && size == 0:
			continue
		case i == 0:
			for k := range d {
				d[k] = steepest[k] / size
			}
		case i <= 2*len(m.x):
			d[(i-1)/2] = float64(1 - 2*(i%2))
		case i%2 == 0: // near a maximum, f can rise a little along one of the two
			for k := range d {
				d[k] = -last[k]
			}
		default:
			for k := range d {
				d[k] = 2*s.uniform() - 1
			}
		}
		step := func(t float64) []float64 {
			x := slices.Clone(m.x)
			for k := range x {
				x[k] += t * d[k] * (1 + math.Abs(x[k]))
			}
			s.clamp(x)
			return x
		}
		if halfway, ok := value(step(near/2), 0); !ok || !(halfway.Range.Hi < here.Lo) {
			continue
		}
		if there, ok := value(step(near), 0); !ok || !(there.Range.Hi < least) {
			continue
		}
		var lowest []float64
		now := here
		for t := first; t <= far; t *= pace {
			x := step(t)
			next, ok := value(x, 1)
			if !ok {
				if t < near/2 {
					continue // rounding errors at the edge of the set
				}
				break
			}
			slope := interval.Point(0)
			for k, g := range next.Gradient {
				slope = interval.Add(slope, interval.Mul(g, interval.Point(d[k]*(1+math.Abs(m.x[k])))))
			}
			falls := next.Range.Hi < now.Lo
			if falls {
				lowest, now = x, next.Range
			}
			if slope.Lo > 0 || next.Range.Lo > now.Hi || t > near && !falls {
				break
			}
		}
		if lowest != nil && now.Hi < least {
			return lowest
		}
	}
	return nil
}

// report fills in the points.
func (s *solver) report(minima []*minimum, r Result) Result {
	r.Outcome, r.Boxes = Found, s.boxes
	r.Value = minima[0].value
	for _, m := range minima {
		if m.open {
			if r.Approached == nil {
				r.Approached = slices.Clone(m.x)
			}
			continue
		}
		at, strict, onEdge, moved := s.place(m)
		if len(strict) > 0 {
			if r.Approached == nil {
				r.Approached = s.edgeOf(at, strict)
			}
			continue
		}
		r.AllPoints = r.AllPoints && !moved
		if !slices.ContainsFunc(r.Points, func(p Point) bool { return sameValues(p.X, at.x) }) {
			r.Points = append(r.Points, Point{X: at.x, Residual: at.residual, OnEdge: onEdge})
		}
	}
	if len(r.Points) > 0 {
		r.Approached = nil
	}
	return r
}

// sameValues reports that two points differ by no more than the search can tell.
func sameValues(a, b []float64) bool {
	for k := range a {
		if math.Abs(a[k]-b[k]) > 1e-7*(1+math.Abs(b[k])) {
			return false
		}
	}
	return true
}

// edgeOf is the point of the closed set for a minimum on strict edges.
func (s *solver) edgeOf(m *minimum, strict []edge) []float64 {
	x := slices.Clone(m.x)
	for _, e := range strict {
		if e.variable < 0 {
			continue
		}
		if x[e.variable] = s.Outer[e.variable].Lo; e.upper {
			x[e.variable] = s.Outer[e.variable].Hi
		}
	}
	return x
}
