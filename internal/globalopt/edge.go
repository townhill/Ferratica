package globalopt

import (
	"math"
	"slices"

	"ferratica/internal/interval"
)

// Is the least value attained? A minimum of the closed set may lie on the edge of a strict condition, which does not belong to
// the set. Then the value is only approached. To be near such an edge says nothing: (x - 1e-10)^2 has its least value for x > 0
// inside the set, x^2 has none.
//
// So the function decides. Take the line through the minimum x that leads away from the edge and along which the other
// conditions that hold the minimum in place keep their values to first order. On it the Lagrangian
//
//	L = f + sum of multiplier * condition, without the condition of the edge,
//
// agrees with f on the set up to third order, as grad L has no part along those conditions. When L is larger nearer to the
// edge than it is at x, or decreases there on the way to x, the minimum lies apart from the edge. When L is constant along
// the line, other points of the set have the same value. Otherwise the value belongs to the edge, if that is very near or if L
// decreases from x on the way to it: a search for a flat minimum on the edge, as of x^4, may end some way before it.

// edge is an end of the box or the edge of an inequality.
type edge struct {
	variable   int  // whose end it is, -1 for an inequality
	upper      bool // the upper end
	inequality int
	strict     bool // it does not belong to the set
}

const (
	// edgeWidth is how near an edge a point has to be to lie on it when nothing speaks against that, relative to the size of its
	// coordinates.
	edgeWidth = 1e-9
	// flatWidth is the same for a strict edge toward which the function decreases.
	flatWidth = 1e-3
)

// edges are the strict ends of the box and the edges of the inequalities.
func (s *solver) edges() []edge {
	var out []edge
	for k := range s.Variables {
		if s.StrictLow[k] {
			out = append(out, edge{variable: k, strict: true})
		}
		if s.StrictHigh[k] {
			out = append(out, edge{variable: k, upper: true, strict: true})
		}
	}
	for i := range s.Inequalities {
		out = append(out, edge{variable: -1, inequality: i, strict: i < len(s.StrictInequality) && s.StrictInequality[i]})
	}
	return out
}

// room is the distance of a minimum from an edge, relative to the size of the coordinates.
func (s *solver) room(m *minimum, e edge) float64 {
	if e.variable < 0 {
		return m.room[e.inequality]
	}
	x, inner := m.x[e.variable], s.Inner[e.variable]
	if e.upper {
		return (inner.Hi - x) / (1 + math.Abs(x))
	}
	return (x - inner.Lo) / (1 + math.Abs(x))
}

// place finds the edges that a minimum lies on: strict holds the ones that do not belong to the set, and onEdge reports any other. Where
// the function is constant away from a strict edge, it goes to a point inside the set with the same value, and moved is true.
func (s *solver) place(m *minimum) (at *minimum, strict []edge, onEdge, moved bool) {
	at = m
	for _, e := range s.edges() {
		room := s.room(at, e)
		if room > flatWidth || !e.strict && room > edgeWidth {
			continue
		}
		w := s.wayFrom(at, e)
		if w.apart() || room > edgeWidth && !w.falls() {
			continue
		}
		if !e.strict {
			onEdge = true
		} else if inside := w.level(); inside != nil {
			at, moved = inside, true
		} else {
			strict = append(strict, e)
		}
	}
	for k, x := range at.x {
		onEdge = onEdge || !s.StrictLow[k] && x <= s.Inner[k].Lo || !s.StrictHigh[k] && x >= s.Inner[k].Hi
	}
	return at, strict, onEdge, moved
}

// way is the line through a minimum away from an edge.
type way struct {
	s     *solver
	m     *minimum
	e     edge
	d     []float64 // m.x - d lies on the edge; nil when it is not known
	unit  []float64 // the direction of d, with 1 for its largest part: d itself may be as small as 5e-324
	slack float64   // how well d is known, relative to it
	fixed bool      // the other conditions leave no such line
}

func (s *solver) wayFrom(m *minimum, e edge) *way {
	w := &way{s: s, m: m, e: e, slack: 1e-3}
	v := s.thin.Evaluate(points(m.x), 1)
	gradient := func(i int) []float64 {
		g := make([]float64, s.Variables)
		for k := range g {
			if (m.x[k] > s.Inner[k].Lo && m.x[k] < s.Inner[k].Hi) || k == e.variable {
				g[k] = middle(v[i+1].Gradient[k])
			}
		}
		return g
	}
	// The way from the edge, and the distance to it in terms of the condition.
	normal, distance := make([]float64, s.Variables), 0.0
	switch {
	case e.variable < 0:
		c := v[e.inequality+1].Range
		if !(c.Hi < 0) || c.Width() > -c.Hi/4 {
			return w
		}
		normal, distance = gradient(e.inequality), -c.Mid()
		for k := range normal {
			normal[k] = -normal[k]
		}
		w.slack += c.Width() / distance
	case e.upper:
		normal[e.variable], distance = -1, s.Outer[e.variable].Hi-m.x[e.variable]
	default:
		normal[e.variable], distance = 1, m.x[e.variable]-s.Outer[e.variable].Lo
	}
	// Without its part along the gradients of the other conditions that hold the minimum, by the method of Gram and Schmidt.
	size := dot(normal, normal)
	d := slices.Clone(normal)
	var base [][]float64
	for i, mi := range m.multipliers {
		if i < s.Inequalities && (mi <= 0 || !m.tight[i] || e.variable < 0 && i == e.inequality) {
			continue
		}
		g := gradient(i)
		long := dot(g, g)
		for range 2 {
			for _, b := range base {
				subtract(g, b)
			}
		}
		if rest := dot(g, g); rest > 1e-20*long {
			for k := range g {
				g[k] /= math.Sqrt(rest)
			}
			base = append(base, g)
		}
	}
	for range 2 {
		for _, b := range base {
			subtract(d, b)
		}
	}
	reach := dot(d, normal)
	if !(size > 0) || size-size != 0 {
		return w
	}
	if reach <= 1e-20*size {
		w.fixed = true
		return w
	}
	longest := 0.0
	for _, v := range d {
		longest = math.Max(longest, math.Abs(v))
	}
	w.d, w.unit = make([]float64, len(d)), make([]float64, len(d))
	for k, v := range d {
		w.d[k], w.unit[k] = v*(distance/reach), v/longest
	}
	return w
}

func dot(a, b []float64) float64 {
	sum := 0.0
	for k := range a {
		sum += a[k] * b[k]
	}
	return sum
}

// subtract takes the part along the unit vector b away from a.
func subtract(a, b []float64) {
	part := dot(a, b)
	for k := range a {
		a[k] -= part * b[k]
	}
}

func points(x []float64) []interval.Interval {
	box := make([]interval.Interval, len(x))
	for k, v := range x {
		box[k] = interval.Point(v)
	}
	return box
}

// lagrangian encloses L on a box, and its derivative along the way from the edge. Either is the whole line when it is not known.
func (w *way) lagrangian(box []interval.Interval) (value, slope interval.Interval) {
	v := w.s.thin.Evaluate(box, 1)
	add := func(i int, factor float64) {
		if !v[i].Total {
			value = interval.Whole
		}
		if !v[i].Lipschitz {
			slope = interval.Whole
		}
		value = interval.Add(value, interval.Mul(interval.Point(factor), v[i].Range))
		for k, d := range w.unit {
			slope = interval.Add(slope, interval.Mul(interval.Mul(interval.Point(factor), interval.Point(d)), v[i].Gradient[k]))
		}
	}
	add(0, 1)
	for i, factor := range w.m.multipliers {
		if factor != 0 && (w.e.variable >= 0 || i != w.e.inequality) {
			add(i+1, factor)
		}
	}
	return value, slope
}

// toward is a box around the point at the share of the way from the minimum to the edge; with the share 1 it holds a point of the edge.
func (w *way) toward(share float64) []interval.Interval {
	const rounding = 0x1p-50
	box := make([]interval.Interval, len(w.d))
	for k, d := range w.d {
		x := w.m.x[k]
		at, r := x-share*d, rounding*(math.Abs(x)+math.Abs(d))+w.slack*math.Abs(d)
		box[k] = interval.Interval{Lo: at - r, Hi: at + r}
		if d == 0 {
			box[k] = interval.Point(x)
		}
	}
	if k := w.e.variable; k >= 0 && share == 1 {
		if w.e.upper {
			box[k] = interval.Interval{Lo: w.s.Inner[k].Hi, Hi: w.s.Outer[k].Hi}
		} else {
			box[k] = interval.Interval{Lo: w.s.Outer[k].Lo, Hi: w.s.Inner[k].Lo}
		}
	}
	return box
}

// apart reports that the minimum does not belong to the edge.
func (w *way) apart() bool {
	if w.fixed {
		return w.m.upper < math.Inf(1) // the point of the set that certify has found
	}
	if w.d == nil {
		return false
	}
	here, _ := w.lagrangian(points(w.m.x))
	for _, share := range []float64{1, 0.5} {
		value, slope := w.lagrangian(w.toward(share))
		if value.Lo > here.Hi || !slope.IsEmpty() && slope.Hi < 0 {
			return true
		}
	}
	return false
}

// falls reports that L decreases from the minimum on the way to the edge.
func (w *way) falls() bool {
	if w.d == nil {
		return false
	}
	box := w.toward(0.5)
	for k, x := range w.m.x {
		box[k] = interval.Hull(box[k], interval.Point(x))
	}
	_, slope := w.lagrangian(box)
	return slope.Lo > 0
}

// level is a point inside the set, farther from the edge, when the function is constant on the way there; nil otherwise.
func (w *way) level() *minimum {
	if w.d == nil {
		return nil
	}
	start := w.toward(1)
	for t := 1.0; t > 1e-12; t /= 4 {
		x, box := slices.Clone(w.m.x), slices.Clone(start)
		for k, d := range w.unit {
			if d != 0 {
				x[k] = x[k] - w.d[k] + t*d
			}
			box[k] = interval.Hull(box[k], interval.Point(x[k]))
		}
		upper, ok := w.s.witness(x)
		if !ok {
			continue
		}
		if _, slope := w.lagrangian(box); slope != (interval.Interval{}) {
			continue
		}
		if out := w.s.describe(x, w.m.multipliers); out != nil {
			out.upper = upper
			return out
		}
	}
	return nil
}
