package globalopt

import (
	"math"
	"slices"

	"ferratica/internal/interval"
)

// Corners. A Newton step for a function like x^2 + |y| ends next to y = 0, where the slope of |y| is that of one side: a step
// along the corner with any part across it makes the function larger, and the search stands still far from the minimum. past goes on from
// there.
//
// It rounds the corners off, |z| to sqrt(z^2 + r^2), with a smaller r from round to round, so that Newton steps follow them. Such a
// round ends near a minimum of the function itself, and its slopes z/sqrt(z^2 + r^2) say which corners the minimum lies on: those where
// they are inside (-1, 1). For these, hold solves the exact conditions of the first order,
//
//	grad f + sum(m*grad g) = 0 with the slopes t of the |z| as unknowns, and z = 0,
//
// which make 0 an element of the generalized gradient of Clarke when every t is in [-1, 1]. The borders between the cases of piecewise
// are corners as well, and border.go adds what is different there.

const (
	atCorner    = 1e-6 // z is this small relative to size: the search ended at the corner
	onCorner    = 1e-11
	roundest    = 1e-2 // the first r, relative to size
	sharpest    = 1e-10
	insideSlope = 0.9999
	nearBorder  = 0.5 // borders farther away than this, relative to size, are not rounded off
)

// past is the minimum at x when the search came to its end there, on a corner or not; otherwise the one that it finds from there.
func (s *solver) past(x, m []float64) *minimum {
	if s.bend == nil {
		return s.describe(x, m)
	}
	s.bend.Release()
	s.thin.SetCorners(s.bend)
	defer func() {
		s.bend.Release()
		s.thin.SetCorners(nil)
	}()
	now := s.describe(x, m)
	if now == nil {
		return nil
	}
	for range 20 { // a long way along a corner can take more steps than one search has
		next, done := s.along(now)
		if done || s.late() || !(next.value < now.value-1e-6*(1+math.Abs(now.value))) && now.violation <= feasibleEnough {
			return next
		}
		now = next
	}
	return now
}

// along is one search of past. done says that the end of it is a minimum, as far as the conditions of the first order tell.
func (s *solver) along(old *minimum) (found *minimum, done bool) {
	x, m := old.x, old.multipliers
	s.bend.Release()
	s.at(x, 1)
	size := s.cornerSizes(x)
	ties := s.groups(func(i int) float64 { return s.bend.Z[i].Mid() / size[i] }, atCorner)
	slopes := make([]float64, len(size))
	var held *minimum
	hill := -1
	switch {
	case len(ties) > 0:
		held, hill = s.hold(x, m, ties, slopes, size)
	case old.residual <= 1e-7*s.terms(x, m, nil):
		return old, true
	}
	// The place that hold finds is exact up to rounding errors; the old one can be exact altogether.
	exact := func(held *minimum) *minimum {
		if !held.open && better(old, held, 0) && old.residual <= held.residual {
			return old
		}
		return held
	}
	if held != nil && better(held, old, 1e-9) {
		return exact(held), true
	}
	if low := s.lower(old, ties, size); low != nil {
		return low, false
	}
	at := slices.Clone(x)
	if hill >= 0 {
		at = s.leave(at, hill, size[hill])
	}
	found = old
	m = slices.Clone(m)
	if none := make([]float64, len(m)); s.describe(x, none).residual <= old.residual {
		m = none // those of a search that stood still can be of any size
	}
	again := 0
	for r := roundest; r >= sharpest; {
		s.bend.Release()
		radius, jump := s.radii(at, r, size)
		copy(s.bend.Radius, radius)
		s.rounded = true
		next, away, ok := s.rounds(at, m)
		s.rounded = false
		if !ok {
			break
		}
		if away {
			s.bend.Release()
			return &minimum{x: next, away: true, value: s.at(next, 0).f, upper: math.Inf(1)}, true
		}
		at = next
		s.at(at, 1)
		copy(slopes, s.bend.Slope)
		s.bend.Release()
		if s.arrived(radius, size) && again < 5 { // once more, with that border rounded off
			again++
			continue
		}
		r /= 10
		terms := s.terms(at, m, nil)
		ties = s.groups(func(i int) float64 {
			switch {
			case radius[i] == 0:
				return 1
			case jump[i] == 0:
				return slopes[i]
			}
			slopes[i] = -pressure(jump[i], s.bend.Z[i].Mid(), radius[i])
			most := 0.0
			for _, g := range s.bend.Gradient[i] {
				most = math.Max(most, math.Abs(slopes[i]*middle(g)))
			}
			if most > 1e-6*terms {
				return 0
			}
			return 1
		}, insideSlope)
		near := s.at(at, 0)
		if held, _ := s.hold(at, m, ties, slopes, size); held != nil && near.ok && held.value <= near.f+1e-9*(1+math.Abs(near.f)) && better(held, old, 1e-9) {
			return exact(held), true
		}
		if s.late() {
			break
		}
	}
	// No exact place: the best that there is.
	s.bend.Release()
	at, m = s.polish(at, m, nil)
	if end := s.describe(s.shorter(at, m, 0), m); end != nil && better(end, old, 1e-14) && (end.value < old.value || end.residual <= old.residual) {
		found = end
	}
	return found, false
}

// arrived says that a search came to a border that was too far away to be rounded off, after an evaluation at its end.
func (s *solver) arrived(radius, size []float64) bool {
	for i, z := range s.bend.Z {
		if s.bend.Border[i] && radius[i] == 0 && math.Abs(z.Mid()) <= nearBorder*size[i] {
			return true
		}
	}
	return false
}

// radii are the radii at the corners for the relative size r, and the jumps at the borders. A jump keeps the search away from it as a
// barrier does, so that its radius is chosen to make that distance r*size as well.
func (s *solver) radii(x []float64, r float64, size []float64) (radius []float64, jump map[int]float64) {
	radius, jump = make([]float64, len(size)), map[int]float64{}
	v := s.at(x, 1)
	if !v.ok {
		return radius, jump
	}
	change := 0.0 // of f, when the coordinates change by their own size
	for k, g := range v.g[0] {
		change = math.Max(change, math.Abs(g)*(1+math.Abs(x[k])))
	}
	near := make([]bool, len(size))
	for i, z := range s.bend.Z {
		near[i] = math.Abs(z.Mid()) <= nearBorder*size[i]
	}
	for i := range size {
		switch {
		case !s.bend.Border[i]:
			radius[i] = r * size[i]
			continue
		case !near[i]:
			continue
		}
		low, ok := s.lowSides(x, []int{i})
		if !ok {
			continue
		}
		radius[i] = r * size[i]
		if low[i] != 0 && low[i]-low[i] == 0 {
			jump[i] = low[i]
			radius[i] *= r * min(1, max(1e-6, change/math.Abs(low[i])))
		}
	}
	return radius, jump
}

// better reports that a is a point of the set whose value is not above that of b by more than the tolerance, or that b is no point of
// it. Where b violates a condition by as little as is allowed, its value can be a little below that of the exact place.
func better(a, b *minimum, tolerance float64) bool {
	if b.violation > feasibleEnough {
		return a.violation < b.violation
	}
	return a.violation <= feasibleEnough && a.value <= b.value+tolerance*(1+math.Abs(b.value))
}

// groups are the corners of the groups in which the numbers of make a vector that is no longer than most.
func (s *solver) groups(of func(i int) float64, most float64) []int {
	length := make([]float64, len(s.bend.Group))
	for i, first := range s.bend.Group {
		length[first] = math.Hypot(length[first], of(i))
	}
	var out []int
	for i, first := range s.bend.Group {
		if length[first] <= most {
			out = append(out, i)
		}
	}
	return out
}

// cornerSizes says how much each z changes when the coordinates change by their own size, after an evaluation at x. It is the same
// number in a group.
func (s *solver) cornerSizes(x []float64) []float64 {
	out := make([]float64, len(s.bend.Z))
	for i, z := range s.bend.Z {
		size := math.Abs(finite(z.Mid()))
		for k, g := range s.bend.Gradient[i] {
			size = math.Max(size, math.Abs(middle(g))*(1+math.Abs(x[k])))
		}
		first := s.bend.Group[i]
		out[first] = max(out[first], size, 1e-6)
	}
	for i, first := range s.bend.Group {
		out[i] = out[first]
	}
	return out
}

// apartFrom is the largest |z| of the corners after an evaluation.
func (s *solver) apartFrom(ties []int) float64 {
	most := 0.0
	for _, i := range ties {
		most = math.Max(most, math.Abs(s.bend.Z[i].Mid()))
	}
	return most
}

// lagrangianSlope is the gradient of f + sum(m*g) at x, for the slopes and pushes that the held corners have.
func (s *solver) lagrangianSlope(x, m []float64) []float64 {
	v := s.at(x, 1)
	if !v.ok {
		return make([]float64, len(x))
	}
	g := slices.Clone(v.g[0])
	for i, mi := range m {
		for k := range g {
			g[k] += mi * v.g[i+1][k]
		}
	}
	return g
}

// pull is the derivative of lagrangianSlope by the slope of a held corner, or by the push. The gradient is linear in each of them.
func (s *solver) pull(x, m []float64, corner int) []float64 {
	if s.jumps(corner) {
		out := s.lagrangianSlope(x, m)
		for k, g := range s.bend.Gradient[corner] {
			out[k] = middle(g)
		}
		return out
	}
	was := s.bend.Slope[corner]
	s.bend.Slope[corner] = 1
	out := s.lagrangianSlope(x, m)
	s.bend.Slope[corner] = -1
	for k, g := range s.lagrangianSlope(x, m) {
		out[k] = finite((out[k] - g) / 2)
	}
	s.bend.Slope[corner] = was
	return out
}

// tieRows adds the slopes of the corners and the equations z = 0 to the system of polish.
func (s *solver) tieRows(x, m []float64, ties, free, tight []int, a matrix, b []float64) {
	z := make([]float64, len(ties))
	slopes := make([][]float64, len(ties))
	for j, t := range ties {
		z[j] = s.bend.Z[t].Mid()
		slopes[j] = make([]float64, len(x))
		for k, g := range s.bend.Gradient[t] {
			slopes[j][k] = middle(g)
		}
	}
	first := len(free) + len(tight)
	largest := a.largest()
	for j, t := range ties {
		pull := s.pull(x, m, t)
		for i, k := range free {
			a.set(i, first+j, pull[k])
			a.set(first+j, i, slopes[j][k])
		}
		// More corners than variables can meet at a point, as |x|, |y| and |x+y| do at 0. Then the slopes are not determined, and
		// this keeps their steps small. The error in z is a small part of such a step, and goes with the next one.
		a.set(first+j, first+j, -1e-9*math.Max(1, largest))
		b[first+j] = -z[j]
	}
}

// hold looks for the minimum on the given corners near x, and is nil when the conditions of the first order have no solution there.
// hill is a corner that points upward, so that no minimum lies on it, or -1.
func (s *solver) hold(x, m []float64, ties []int, slopes, size []float64) (found *minimum, hill int) {
	s.bend.Release()
	defer func() {
		s.bend.Release()
		s.push = nil
	}()
	jump, ok := s.lowSides(x, ties)
	if !ok {
		return nil, -1
	}
	s.press(ties, jump, slopes)
	held := make([]int, 0, len(ties))
	for _, i := range ties {
		if slices.ContainsFunc(s.pull(x, m, i), func(v float64) bool { return v != 0 }) {
			held = append(held, i) // the other slopes change nothing here
		}
	}
	for range 3 {
		if len(jump) > 0 {
			m = s.balance(x, m, held)
		}
		x, m = s.polish(x, m, held)
		if len(jump) == 0 || s.describe(x, m) == nil || s.describe(x, m).residual <= 1e-9*s.terms(x, m, held) {
			break
		}
	}
	x = s.nearest(x, m, held)
	x = s.shorter(x, m, 1e-15*s.terms(x, m, held))
	out := s.describe(x, m)
	if out == nil {
		return nil, -1
	}
	for _, i := range held {
		if math.Abs(s.bend.Z[i].Mid()) > onCorner*size[i] {
			return nil, -1
		}
	}
	// Other corners can meet there too. Without one of them the values on its two sides would be mixed.
	all := slices.Clone(ties)
	for _, i := range s.groups(func(i int) float64 { return s.bend.Z[i].Mid() / size[i] }, onCorner) {
		if !slices.Contains(all, i) {
			all = append(all, i)
		}
	}
	if len(all) > len(ties) {
		slopes = slices.Clone(slopes)
		for _, i := range all {
			slopes[i] = 0
			if s.bend.Held[i] {
				slopes[i] = s.bend.Slope[i]
			}
		}
		s.push = nil
		return s.hold(x, m, all, slopes, size)
	}
	if len(s.groups(func(i int) float64 { return s.bend.Slope[i] }, 1+1e-9)) < len(size) {
		return nil, -1
	}
	for _, i := range held {
		if s.jumps(i) {
			continue
		}
		along := 0.0
		for k, p := range s.pull(x, m, i) {
			along += p * middle(s.bend.Gradient[i][k])
		}
		if along < 0 {
			return nil, i
		}
	}
	for i, room := range out.room {
		if m[i] > 0 && room > edgeWidth {
			return nil, -1 // it presses on a condition that is not tight
		}
	}
	if out.violation > feasibleEnough || !(out.residual <= 1e-8*s.terms(x, m, held)) {
		return nil, -1
	}
	if slices.ContainsFunc(s.at(x, 1).hull, func(g interval.Interval) bool { return !g.Finite() }) {
		return nil, -1 // a cusp, as of sqrt(|z|), where the slope says nothing
	}
	if len(jump) > 0 {
		return s.settle(out, jump, size), -1
	}
	return out, -1
}

// nearest is the point on the held corners next to x, when the first-order conditions hold there as well as at x. Where corners and
// tight conditions together are more than the variables, Newton steps can end a little way off.
func (s *solver) nearest(x, m []float64, held []int) []float64 {
	was := s.describe(x, m)
	if was == nil || len(held) == 0 || s.apartFrom(held) == 0 {
		return x
	}
	apart := s.apartFrom(held)
	next := s.onto(x, held)
	now := s.describe(next, m)
	if now == nil || !(s.apartFrom(held) < apart) || now.violation > feasibleEnough || now.residual > was.residual+1e-9*s.terms(x, m, held) {
		return x
	}
	return next
}

// terms is the size of the numbers that cancel in the conditions of the first order: the parts of the gradient at x.
func (s *solver) terms(x, m []float64, held []int) float64 {
	scale := make([]float64, len(x))
	v := s.at(x, 1)
	for k := range scale {
		scale[k] = math.Abs(v.g[0][k])
		for i, mi := range m {
			scale[k] += math.Abs(mi * v.g[i+1][k])
		}
	}
	for _, i := range held {
		for k, p := range s.pull(x, m, i) {
			scale[k] += math.Abs(p)
		}
	}
	return slices.Max(scale)
}

// leave goes a little way off a corner that points upward, to the side where f is smaller.
func (s *solver) leave(x []float64, corner int, size float64) []float64 {
	s.at(x, 1)
	d, square := make([]float64, len(x)), 0.0
	for k, g := range s.bend.Gradient[corner] {
		d[k] = middle(g)
		square += d[k] * d[k]
	}
	if square == 0 {
		return x
	}
	best, value := x, math.Inf(1)
	for _, side := range []float64{1, -1} {
		next := slices.Clone(x)
		for k := range next {
			next[k] += side * roundest * size * d[k] / square
		}
		s.clamp(next)
		if v := s.at(next, 0); v.ok && v.f < value {
			best, value = next, v.f
		}
	}
	return best
}
