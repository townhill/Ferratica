package globalopt

import (
	"math"
	"slices"
	"strconv"

	"ferratica/internal/interval"
)

// minimum is a local minimum that the search has found.
type minimum struct {
	x           []float64
	value       float64
	multipliers []float64 // of the inequalities and then of the equations: grad f + sum of multiplier * grad = 0
	violation   float64   // the largest amount by which a condition fails
	residual    float64
	tight       []bool    // the inequalities that are 0 there
	room        []float64 // how far the edge of each inequality is, relative to the size of the coordinates
	away        bool      // the search ran away to infinity
	open        bool      // the function comes near to the value beside x, and does not have it: x lies on a border between cases
	upper       float64   // certified: a point of the set has a value that is no more; +Inf without a proof
}

const (
	feasibleEnough = 1e-11
	farAway        = 1e100 // for coordinates and for values
)

// sample is f and the conditions at a point, with derivatives.
type sample struct {
	ok   bool
	f    float64
	c    []float64   // the conditions
	g    [][]float64 // the gradients, that of f first
	h    []matrix    // the second derivatives in the same order
	hull []interval.Interval
}

func finite(x float64) float64 {
	if x-x != 0 {
		return 0
	}
	return x
}

// middle is a number in an interval that is nearly a point; of the slopes on both sides of an edge it takes the one nearest to 0.
func middle(a interval.Interval) float64 {
	if a.IsEmpty() {
		return 0
	}
	if a.Has(0) && a.Width() > 1e-9*a.Magnitude() {
		return 0
	}
	return finite(a.Mid())
}

func (s *solver) at(x []float64, order int) *sample {
	n := s.Variables
	box := make([]interval.Interval, n)
	for k, v := range x {
		box[k] = interval.Point(v)
	}
	values := s.thin.Evaluate(box, order)
	out := &sample{ok: true}
	for i := range values {
		v := &values[i]
		if !v.Total || !v.Range.Finite() {
			return &sample{f: math.Inf(1)}
		}
		if i == 0 {
			out.f = v.Range.Mid()
		} else {
			out.c = append(out.c, v.Range.Mid())
		}
		if order < 1 {
			continue
		}
		g := make([]float64, n)
		for k := range g {
			g[k] = middle(v.Gradient[k])
		}
		out.g = append(out.g, g)
		if i == 0 {
			out.hull = slices.Clone(v.Gradient)
		}
		if order < 2 {
			continue
		}
		h := newMatrix(n)
		for k := range n {
			for l := range n {
				if d := v.SecondDerivative(k, l); d.Finite() {
					h.set(k, l, d.Mid())
				}
			}
		}
		out.h = append(out.h, h)
	}
	if order >= 1 && s.push != nil {
		s.addPush(out, order)
	}
	return out
}

// violationOf is the largest amount by which a condition fails.
func (s *solver) violationOf(c []float64) float64 {
	most := 0.0
	for i, v := range c {
		if i >= s.Inequalities {
			v = math.Abs(v)
		}
		most = math.Max(most, v)
	}
	return most
}

func (s *solver) clamp(x []float64) {
	for k := range x {
		x[k] = math.Min(s.Inner[k].Hi, math.Max(s.Inner[k].Lo, x[k]))
	}
}

// local looks for a local minimum from a starting point: Newton steps for the augmented Lagrangian (Nocedal and Wright, Numerical
// Optimization, 2nd ed., section 17.4)
//
//	f + sum(m*h + r/2*h^2) + sum((max(0, m + r*g)^2 - m^2)/(2*r))
//
// inside the box, with better multipliers m and larger r from round to round, and then Newton steps for the equations that hold at a
// minimum. It is nil when f has no value at the start.
func (s *solver) local(start []float64) *minimum {
	x := slices.Clone(start)
	s.clamp(x)
	now := s.at(x, 1)
	if !now.ok {
		return nil
	}
	m := make([]float64, s.Inequalities+s.Equations)
	x, away, ok := s.rounds(x, m)
	switch {
	case !ok:
		return nil
	case away:
		return &minimum{x: x, away: true, value: s.at(x, 0).f, upper: math.Inf(1)}
	}
	x, m = s.polish(x, m, nil)
	return s.past(s.shorter(x, m, 0), m)
}

// rounds are those of local, and m is changed. away reports that f goes on to fall without an end, and ok is false when the search
// does not come back to the set.
func (s *solver) rounds(x, m []float64) (at []float64, away, ok bool) {
	now := s.at(x, 1)
	if !now.ok {
		return x, false, false
	}
	conditions := len(m)
	r := 0.0
	if conditions > 0 {
		sum := 0.0
		for i, c := range now.c {
			if i >= s.Inequalities || c > 0 {
				sum += c * c
			}
		}
		r = math.Min(1e6, math.Max(1e-3, 20*math.Max(1, math.Abs(now.f))/math.Max(sum, 1e-6)))
		if s.rounded { // it starts in the set, and m is good already: a stiff penalty would only shorten the steps
			r = math.Min(r, 100*math.Max(1, math.Abs(now.f)))
		}
	}
	rounds, last, lastMoved := 1, math.Inf(1), math.Inf(1)
	if conditions > 0 {
		rounds = 30
	}
	for round := range rounds {
		steps := 60
		if conditions == 0 || s.rounded {
			steps = 200
		}
		x = s.descend(x, m, r, steps)
		if end := s.at(x, 0); !end.ok || end.f < -farAway || slices.ContainsFunc(x, func(v float64) bool { return math.Abs(v) > farAway }) {
			size := 0.0
			for _, v := range x {
				size = math.Max(size, math.Abs(v))
			}
			if !end.ok || s.violationOf(end.c) > 1e-6*size {
				return x, false, false // the penalty lost against f: no way inside the set
			}
			return x, true, true
		}
		if conditions == 0 {
			break
		}
		now = s.at(x, 0)
		violation := s.violationOf(now.c)
		moved := 0.0
		for i, c := range now.c {
			next := m[i] + r*c
			if i < s.Inequalities {
				next = math.Max(0, next)
			}
			moved = math.Max(moved, math.Abs(next-m[i])/(1+math.Abs(m[i])))
			m[i] = next
		}
		if violation < 1e-11 && moved < 1e-9 || round > 4 && violation < 1e-9 && moved < 1e-6 {
			break
		}
		if violation > math.Max(last/4, 1e-13) || moved > lastMoved/4 {
			r = math.Min(r*10, 1e13)
		}
		last, lastMoved = violation, moved
		if s.late() {
			break
		}
	}
	return x, false, true
}

// shorter tries numbers with fewer digits near by, which are often the exact place, and keeps them when nothing gets worse, the residual
// by no more than slack.
func (s *solver) shorter(x, m []float64, slack float64) []float64 {
	quality := func(x []float64) (value, residual float64) {
		v := s.at(x, 1)
		if !v.ok {
			return math.Inf(1), math.Inf(1)
		}
		worst, _ := s.firstOrder(x, m, v)
		return v.f, math.Max(worst, s.violationOf(v.c))
	}
	value, residual := quality(x)
	for _, digits := range []int{8, 12, 14} {
		short := slices.Clone(x)
		for k, v := range x {
			short[k], _ = strconv.ParseFloat(strconv.FormatFloat(v, 'e', digits-1, 64), 64)
			if math.Abs(v) < 1e-14 {
				short[k] = 0
			}
		}
		s.clamp(short)
		if slices.Equal(short, x) {
			return x
		}
		moved := 0.0
		for k := range x {
			moved += math.Abs(short[k] - x[k])
		}
		if after, left := quality(short); after <= value+4e-16*math.Abs(value)+slack*moved && left <= residual+slack {
			return short
		}
	}
	return x
}

// descend takes Newton steps for the augmented Lagrangian inside the box.
func (s *solver) descend(x, m []float64, r float64, steps int) []float64 {
	n := s.Variables
	merit := func(v *sample) float64 {
		if !v.ok {
			return math.Inf(1)
		}
		sum := v.f
		for i, c := range v.c {
			if t := m[i] + r*c; i >= s.Inequalities || t > 0 {
				sum += m[i]*c + r/2*c*c
			} else {
				sum -= m[i] * m[i] / (2 * r)
			}
		}
		return sum
	}
	for range steps {
		now := s.at(x, 2)
		if !now.ok {
			return x
		}
		g := slices.Clone(now.g[0])
		h := matrix{n, slices.Clone(now.h[0].a)}
		for i, c := range now.c {
			t := m[i] + r*c
			if i < s.Inequalities && t <= 0 {
				continue
			}
			gi := now.g[i+1]
			for k := range n {
				g[k] += t * gi[k]
				for l := range n {
					h.add(k, l, t*now.h[i+1].at(k, l)+r*gi[k]*gi[l])
				}
			}
		}
		var free []int
		slope := 0.0
		for k := range n {
			if x[k] <= s.Inner[k].Lo && g[k] > 0 || x[k] >= s.Inner[k].Hi && g[k] < 0 {
				continue
			}
			free = append(free, k)
			slope = math.Max(slope, math.Abs(g[k])*(1+math.Abs(x[k])))
		}
		value := merit(now)
		if len(free) == 0 || slope <= 1e-15*(1e-3+math.Abs(value)) {
			return x
		}
		part, b := newMatrix(len(free)), make([]float64, len(free))
		for i, k := range free {
			b[i] = -finite(g[k])
			for j, l := range free {
				part.set(i, j, finite(h.at(k, l)))
			}
		}
		try := func(d []float64) bool {
			t := 1.0
			if s.Start != nil { // the minimum near by, not one beyond a hill
				longest, size := 0.0, 1.0
				for i, k := range free {
					longest, size = math.Max(longest, math.Abs(d[i])), math.Max(size, math.Abs(x[k]))
				}
				t = math.Min(1, 0.1*size/longest)
			}
			for range 45 {
				next := slices.Clone(x)
				for i, k := range free {
					next[k] += t * d[i]
				}
				s.clamp(next)
				gain := 0.0
				for _, k := range free {
					gain += finite(g[k]) * (x[k] - next[k])
				}
				if after := merit(s.at(next, 0)); after <= value-1e-4*gain && gain > 0 && (after < value || gain > 0 && !slices.Equal(next, x)) {
					done := slices.Equal(next, x)
					copy(x, next)
					return !done
				}
				t /= 2.5
			}
			return false
		}
		shift, size := 0.0, math.Max(part.largest(), 1e-300)
		moved := false
		for range 13 {
			if l, ok := part.cholesky(shift); ok {
				d := l.solveCholesky(b)
				if moved = try(d); !moved && shift == 0 && !slices.ContainsFunc(d, func(v float64) bool { return math.Abs(v) > 1e-7 }) {
					return x // as near as rounding errors allow
				}
				break
			}
			switch shift {
			case 0:
				shift = 1e-11 * size // flat in some direction, as a linear function is along an edge
			case 1e-11 * size:
				shift = 1e-3 * size // curved downward
			default:
				shift *= 5
			}
		}
		if !moved {
			scale := 0.0
			for i, k := range free {
				scale = math.Max(scale, math.Abs(b[i])/(1+math.Abs(x[k])))
			}
			d := make([]float64, len(b))
			for i := range b {
				d[i] = b[i] / scale
			}
			if !try(d) {
				return x
			}
		}
		if value < -farAway || slices.ContainsFunc(x, func(v float64) bool { return math.Abs(v) > farAway }) {
			return x
		}
	}
	return x
}

// firstOrder is the largest amount by which the first-order conditions of a minimum fail in the free variables, with
// the free variables themselves.
func (s *solver) firstOrder(x, m []float64, v *sample) (worst float64, free []int) {
	for k := range x {
		g := v.hull[k]
		for i, mi := range m {
			if mi != 0 {
				g = interval.Add(g, interval.Point(mi*v.g[i+1][k]))
			}
		}
		away := math.Max(0, math.Max(g.Lo, -g.Hi))
		if g.IsEmpty() || away-away != 0 {
			away = 0
		}
		if x[k] <= s.Inner[k].Lo && g.Hi > 0 || x[k] >= s.Inner[k].Hi && g.Lo < 0 {
			continue
		}
		free = append(free, k)
		worst = math.Max(worst, away)
	}
	return worst, free
}

// polish takes Newton steps for grad f + sum of m*grad g = 0 with the tight conditions = 0. The corners in ties are held: the
// slopes of their |z| are further unknowns, with the equations z = 0.
func (s *solver) polish(x, m []float64, ties []int) ([]float64, []float64) {
	// On corners a condition that is tight at first stays so: a step along a curved one can leave it for a moment.
	stays := make([]bool, len(m))
	presses := func(i int, m []float64, v *sample) bool {
		return m[i] > 0 && (stays[i] || math.Abs(v.c[i]) < 1e-4)
	}
	quality := func(x, m []float64) (float64, *sample, []int) {
		v := s.at(x, 2)
		if !v.ok {
			return math.Inf(1), v, nil
		}
		worst, free := s.firstOrder(x, m, v)
		if len(ties) > 0 {
			for i, c := range v.c[:s.Inequalities] {
				if presses(i, m, v) {
					worst = max(worst, math.Abs(c))
				}
			}
		}
		return max(worst, s.violationOf(v.c), s.apartFrom(ties)), v, free
	}
	now, v, free := quality(x, m)
	for range 12 {
		if !v.ok || now == 0 || len(free) == 0 {
			break
		}
		var tight []int
		for i := range v.c {
			if i >= s.Inequalities || presses(i, m, v) {
				tight = append(tight, i)
				stays[i] = len(ties) > 0
			}
		}
		n := len(free)
		size := n + len(tight) + len(ties)
		a, b := newMatrix(size), make([]float64, size)
		for i, k := range free {
			for j, l := range free {
				sum := v.h[0].at(k, l)
				for t, mt := range m {
					sum += mt * v.h[t+1].at(k, l)
				}
				a.set(i, j, finite(sum))
			}
			b[i] = -v.g[0][k]
			for j, t := range tight {
				a.set(i, n+j, v.g[t+1][k])
				a.set(n+j, i, v.g[t+1][k])
			}
		}
		for j, t := range tight {
			b[n+j] = -v.c[t]
		}
		if len(ties) > 0 {
			s.tieRows(x, m, ties, free, tight, a, b)
		}
		d, ok := a.solve(b)
		if !ok {
			break
		}
		x2, m2 := slices.Clone(x), make([]float64, len(m))
		longest, reach := 0.0, 1.0
		for i, k := range free {
			longest, reach = math.Max(longest, math.Abs(d[i])), math.Max(reach, math.Abs(x[k]))
			x2[k] += d[i]
		}
		if s.Start != nil && !(longest <= 0.1*reach) {
			break // as in descend
		}
		for j, t := range tight {
			m2[t] = d[n+j]
			if t < s.Inequalities {
				m2[t] = math.Max(0, m2[t])
			}
		}
		s.clamp(x2)
		var slopes, push []float64
		if len(ties) > 0 {
			slopes, push = slices.Clone(s.bend.Slope), slices.Clone(s.push)
			for j, t := range ties {
				s.turn(t, finite(d[n+len(tight)+j]))
			}
		}
		next, v2, free2 := quality(x2, m2)
		if !(next < now) || v2.f > v.f+1e-6*(1+math.Abs(v.f)) {
			if len(ties) > 0 {
				copy(s.bend.Slope, slopes)
				copy(s.push, push)
			}
			break
		}
		x, m, now, v, free = x2, m2, next, v2, free2
	}
	return x, m
}

// describe finds what is known at the end of a search.
func (s *solver) describe(x, m []float64) *minimum {
	v := s.at(x, 1)
	if !v.ok {
		return nil
	}
	out := &minimum{x: x, multipliers: m, value: v.f, upper: math.Inf(1), tight: make([]bool, s.Inequalities), room: make([]float64, s.Inequalities)}
	out.violation = s.violationOf(v.c)
	worst, _ := s.firstOrder(x, m, v)
	out.residual = math.Max(worst, out.violation)
	for i := range s.Inequalities {
		slope := 0.0
		for k, g := range v.g[i+1] {
			slope = math.Max(slope, math.Abs(g)*(1+math.Abs(x[k])))
		}
		out.room[i] = -v.c[i] / math.Max(slope, 1e-300)
		out.tight[i] = out.room[i] <= edgeWidth
		if !out.tight[i] && m[i] > 0 { // it cannot hold the point there
			out.residual = math.Max(out.residual, m[i]*slope)
		}
	}
	return out
}
