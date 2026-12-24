// Package odesolve solves initial and boundary value problems for y' = f(t, y), with y a vector of
// float64 numbers, for the CLI's ndsolve command.
//
// THE METHODS. A problem starts with the explicit Runge-Kutta method of Dormand and Prince, of order 5 with
// an embedded error estimate and an interpolant of order 4 (dopri.go). Where its steps are limited by
// stability, or are far shorter than those of the implicit Radau IIA method of order 5, the problem is stiff, and
// that method solves it from the start (radau.go). Boundary conditions are met by shooting, over several pieces of the
// interval where one is too sensitive (shooting.go).
//
// THE ERROR ESTIMATE. Every problem is solved twice, the second time with a tenth of the tolerance and other
// steps. The second solution is the result, and its difference from the first the estimate of the error,
// which for a method of order p is close to the error of the first. It is an estimate and not a bound:
// something in f that is narrower than the steps of both runs, at least a hundredth and a 137th of the interval,
// can be missed by both.
//
// WHERE THE SOLUTION STOPS. Both methods shorten a step that they cannot take. When no step that changes
// t is short enough the solution ends there, and Stop says what was seen on the way (stop.go). Nothing is
// ever extrapolated beyond that place.
//
// JUMPS. The places where a condition on t changes are given as Breaks. A step ends at each, and f is evaluated
// on its own side only.
//
// Sources: J. R. Dormand, P. J. Prince, A family of embedded Runge-Kutta formulae, J. Comp. Appl. Math. 6
// (1980), 19-26; E. Hairer, S. P. Nørsett, G. Wanner, Solving Ordinary Differential Equations I, 2nd ed.
// (1993), sections II.4 to II.6; E. Hairer, G. Wanner, Solving Ordinary Differential Equations II, 2nd ed.
// (1996), sections IV.2 and IV.8. The books are not in the repository. The tests check every coefficient by what
// it has to satisfy: the order conditions of the methods, of the error estimates and of the interpolants.
package odesolve

import (
	"math"
	"sort"
)

const epsilon = 0x1p-52

// System is y' = f(t, y). Its functions may keep state between calls: one System is used by one goroutine.
type System struct {
	N int
	// F writes f(t, y) to dy. An entry that is not finite says that f has no real value there.
	F func(t float64, y, dy []float64)
	// Jacobian writes the partial derivatives of f_i by y_j to J[i*N+j]. It may be nil, and an entry may
	// be NaN: they are then taken by differences.
	Jacobian func(t float64, y, J []float64)
	// Breaks are the places where f changes its form, in increasing order.
	Breaks []Break
	// exhausted, when set, reports that a search has done all the work it may. A path then ends.
	exhausted func() bool
}

// Break is a place where a condition on t changes: it is constant on the numbers before it up to Before, and on
// those after it from After on. The two are neighbours but for a few roundings.
type Break struct{ Before, After float64 }

func (b Break) at() float64 { return b.Before + (b.After-b.Before)/2 }

// segment is a part of the interval without a break inside. f is evaluated at times between lo and hi.
type segment struct{ from, to, lo, hi float64 }

// segments cuts the way from one time to another, in either direction, at the breaks.
func (s *System) segments(from, to float64) []segment {
	low, high := math.Min(from, to), math.Max(from, to)
	cuts := []segment{{from: low, to: high, lo: low, hi: high}}
	for _, b := range s.Breaks {
		last := &cuts[len(cuts)-1]
		at := b.at()
		switch {
		case b.After <= low || b.Before >= high:
		case at <= low:
			last.lo = math.Max(last.lo, b.After)
		case at >= high:
			last.hi = math.Min(last.hi, b.Before)
		default:
			cuts = append(cuts, segment{from: at, to: high, lo: b.After, hi: high})
			last = &cuts[len(cuts)-2]
			last.to, last.hi = at, b.Before
		}
	}
	if from > to {
		for i, j := 0, len(cuts)-1; i < j; i, j = i+1, j-1 {
			cuts[i], cuts[j] = cuts[j], cuts[i]
		}
		for i := range cuts {
			cuts[i].from, cuts[i].to = cuts[i].to, cuts[i].from
		}
	}
	return cuts
}

// inside keeps a time on the side of the breaks that the segment is on.
func (g segment) inside(t float64) float64 { return math.Max(g.lo, math.Min(t, g.hi)) }

func allFinite(v []float64) bool {
	for _, x := range v {
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return false
		}
	}
	return true
}

// maxSteps bounds the steps of one path.
const maxSteps = 400000

// longInterval is a length beyond which that of the interval says nothing about short steps: a solution that
// needs steps of 0.01 needs them on [0, 1e20] as well. A first step far too long is worse than a failure: the
// implicit method takes y' = y to 0 in it.
const longInterval = 1e6

// Path is a solution on one side of its starting time.
type Path struct {
	n     int
	stiff bool // the steps are those of radau.go
	Start float64
	// Aim is the time that was asked for.
	Aim float64
	// End is the time reached. Stop is nil when it is Aim.
	End  float64
	Stop *Stop
	// watch sees the values at the end of each step. Only the last step is then kept.
	watch func(y []float64)
	from  float64   // start of the first step kept
	count int       // of the steps taken
	ends  []float64 // of the steps
	data  []float64 // of the steps: stride numbers each, from which the interpolant is computed
	y0    []float64
}

func (p *Path) stride() int {
	if p.stiff {
		return radauStride * p.n
	}
	return dopriStride * p.n
}

// Steps is the number of steps taken.
func (p *Path) Steps() int { return p.count }

// step makes room for the data of a step that ends at the time and with the values given, and returns what to append them to.
func (p *Path) step(end float64, y []float64) []float64 {
	if p.watch != nil {
		p.watch(y)
		if len(p.ends) == 1 {
			p.from = p.ends[0]
			p.ends, p.data = p.ends[:0], p.data[:0]
		}
	}
	p.ends, p.End = append(p.ends, end), end
	p.count++
	return p.data
}

// Eval writes the solution at t, between Start and End, to y.
func (p *Path) Eval(t float64, y []float64) {
	if len(p.ends) == 0 {
		copy(y, p.y0)
		return
	}
	forward := p.Aim > p.Start
	k := sort.Search(len(p.ends), func(k int) bool {
		if forward {
			return p.ends[k] >= t
		}
		return p.ends[k] <= t
	})
	k = min(k, len(p.ends)-1)
	from := p.from
	if k > 0 {
		from = p.ends[k-1]
	}
	theta := (t - from) / (p.ends[k] - from)
	data := p.data[k*p.stride() : (k+1)*p.stride()]
	if p.stiff {
		radauInterpolate(data, theta, y)
	} else {
		dopriInterpolate(data, theta, y)
	}
}

// integrate solves the system from (start, y0) to the time to. With stiff the implicit method is used, and
// without it when the explicit one finds the problem stiff.
func (s *System) integrate(start float64, y0 []float64, to, tolerance, longest float64, stiff bool) *Path {
	return s.path(start, y0, to, tolerance, longest, stiff, nil)
}

func (s *System) path(start float64, y0 []float64, to, tolerance, longest float64, stiff bool, watch func(y []float64)) *Path {
	g := &integration{
		System: s, tolerance: tolerance, longest: longest, segments: s.segments(start, to),
		direction: math.Copysign(1, to-start), least: 1e-18 * math.Min(math.Abs(to-start), longInterval), most: maxSteps,
	}
	// An interval of a few neighbouring numbers is one step.
	g.longest = math.Max(g.longest, 16*math.Max(g.shortest(start), g.shortest(to)))
	run := func(stiff bool) *Path {
		return &Path{n: s.N, stiff: stiff, watch: watch, Start: start, from: start, End: start, Aim: to, y0: append([]float64(nil), y0...)}
	}
	if start == to {
		return run(false)
	}
	if !stiff {
		p := run(false)
		if g.dopri(p); !g.foundStiff {
			p.Stop.look(s, p)
			return p
		}
	}
	p := run(true)
	g.radau(p)
	p.Stop.look(s, p)
	return p
}

// integration is what the two methods share.
type integration struct {
	*System
	tolerance  float64 // relative and absolute
	longest    float64 // step
	least      float64 // step, for t near 0
	direction  float64 // 1 or -1
	segments   []segment
	most       int // steps
	foundStiff bool
}

// enough says that the path has as many steps as it may, or that the search it belongs to has done its work.
func (g *integration) enough(p *Path) bool {
	return p.count >= g.most || g.exhausted != nil && g.exhausted()
}

// shortest is the size of a step that is not worth taking: t + h would have few digits of h. It is never 0: a
// step halved again and again becomes 0, which is below it, and so comes to an end.
func (g *integration) shortest(t float64) float64 {
	return math.Max(4*epsilon*math.Abs(t), math.Max(g.least, math.SmallestNonzeroFloat64))
}

// norm is the largest entry of v, each divided by the error allowed in that component.
func (g *integration) norm(v, y, z []float64) float64 {
	largest := 0.0
	for i, x := range v {
		r := math.Abs(x) / (g.tolerance * (1 + math.Max(math.Abs(y[i]), math.Abs(z[i]))))
		if r > largest || math.IsNaN(r) {
			largest = r
		}
	}
	return largest
}

// firstStep is the size of a first step for a method whose error estimate has the order given (Hairer,
// Nørsett, Wanner, section II.4): the solution and its first two derivatives give its scale. Where the solution is
// 0 but for roundings that scale is meaningless, and the step has a lower bound: one that is too long is only
// rejected, and one that is too short to be taken would be the end of the solution.
func (g *integration) firstStep(seg segment, y, f []float64, order float64) float64 {
	most := math.Min(g.longest, math.Abs(seg.to-seg.from))
	least := math.Max(1e-12*math.Min(most, longInterval), 16*g.shortest(seg.from))
	return math.Min(math.Max(g.scaleStep(seg, y, f, order), least), most)
}

func (g *integration) scaleStep(seg segment, y, f []float64, order float64) float64 {
	n := g.N
	d0, d1 := g.norm(y, y, y), g.norm(f, y, y)
	most := math.Min(g.longest, math.Abs(seg.to-seg.from))
	h := 1e-6 * most
	if d0 > 1e-5 && d1 > 1e-5 {
		h = math.Min(0.01*d0/d1, most)
	}
	y1, f1 := make([]float64, n), make([]float64, n)
	for i := range y1 {
		y1[i] = y[i] + g.direction*h*f[i]
	}
	g.F(seg.inside(seg.from+g.direction*h), y1, f1)
	if !allFinite(f1) {
		return 1e-3 * h
	}
	for i := range f1 {
		f1[i] = (f1[i] - f[i]) / h
	}
	h1 := math.Max(1e-6*most, 1e-3*h)
	if d := math.Max(d1, g.norm(f1, y, y)); d > 1e-15 {
		h1 = math.Pow(0.01/d, 1/order)
	}
	return math.Min(math.Min(100*h, h1), most)
}
