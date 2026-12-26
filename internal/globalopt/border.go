package globalopt

import (
	"cmp"
	"math"
	"slices"

	"ferratica/internal/interval"
)

// Borders between the cases of piecewise. Where the function is continuous across a border it has a corner there, and corner.go
// does the rest. Where it jumps, the minimum can lie at the border on the lower side, as if that side ended there:
//
//	grad f - p*side*grad z = 0 with p >= 0, and z = 0,
//
// for the function f on the side where side*z > 0. The unknown -p*side is kept in push. The value can belong to that side alone: with
// x > 1 as its condition nothing has it, and it is only approached.

const (
	sameSides  = 1e-9 // how far the values of the two sides may be apart on a border where the function is continuous
	mostBorder = 6    // more borders than this through one point are too many
)

// jumps says whether the search has a border at i with a jump, while it is held.
func (s *solver) jumps(i int) bool { return s.push != nil && s.bend.Side[i] != 0 }

// sideOf is the sign of z on the lower side of a jump, 0 without a jump.
func sideOf(jump float64) float64 {
	switch {
	case jump > 0:
		return 1
	case jump < 0:
		return -1
	}
	return 0
}

// pressure is how strongly a jump that is rounded off keeps the search away from it, as a slope by z.
func pressure(jump, z, r float64) float64 {
	v := math.Hypot(z, r)
	return finite(jump / 2 * r / (v * (r + v)))
}

// turn changes the slope of a held corner, or the push at a jump, by d. Neither goes beyond its bounds.
func (s *solver) turn(i int, d float64) {
	if !s.jumps(i) {
		s.bend.Slope[i] = min(1, max(-1, s.bend.Slope[i]+d))
		return
	}
	s.push[i] += d
	if s.push[i]*float64(s.bend.Side[i]) > 0 {
		s.push[i] = 0
	}
}

// addPush adds the part of push to the derivatives of f, after an evaluation.
func (s *solver) addPush(out *sample, order int) {
	for i, p := range s.push {
		if p == 0 {
			continue
		}
		for k, g := range s.bend.Gradient[i] {
			out.g[0][k] += p * middle(g)
			out.hull[k] = interval.Add(out.hull[k], interval.Mul(interval.Point(p), g))
			if order < 2 {
				continue
			}
			for l := range s.bend.Gradient[i] {
				if d := s.bend.SecondDerivative(i, k, l); d.Finite() {
					out.h[0].add(k, l, p*d.Mid())
				}
			}
		}
	}
}

// across is the shortest step along which z changes by the numbers in by at the corners, to first order.
func (s *solver) across(x []float64, corners []int, by []float64) []float64 {
	s.at(x, 1)
	g := make([][]float64, len(corners))
	for j, i := range corners {
		g[j] = make([]float64, len(x))
		for k, d := range s.bend.Gradient[i] {
			if x[k] > s.Inner[k].Lo && x[k] < s.Inner[k].Hi {
				g[j][k] = middle(d)
			}
		}
	}
	a := newMatrix(len(g))
	for i := range g {
		for j := range g {
			a.set(i, j, dot(g[i], g[j]))
		}
	}
	d := make([]float64, len(x))
	for shift := 0.0; ; shift = max(1e-14*a.largest(), 10*shift) {
		if l, ok := a.cholesky(shift); ok {
			for j, factor := range l.solveCholesky(by) {
				for k := range d {
					d[k] += factor * g[j][k]
				}
			}
			return d
		}
		if !(shift < a.largest()) {
			return d
		}
	}
}

// onto is the point near x that lies on the corners.
func (s *solver) onto(x []float64, corners []int) []float64 {
	x = slices.Clone(x)
	for range 4 {
		s.at(x, 0)
		by := make([]float64, len(corners))
		for j, i := range corners {
			by[j] = -finite(s.bend.Z[i].Mid())
		}
		for k, d := range s.across(x, corners, by) {
			x[k] += finite(d)
		}
		s.clamp(x)
	}
	return x
}

// lowSides finds on which side of the borders among the corners f is least, at the point nearest to x that lies on them. The number for
// a border is the height of the jump there, with the sign of z on the lower side, and 0 where the function goes on beyond it without
// a jump. Sides that have no points together do not count. ok is false when there is no such point, when it stays open whether the
// lowest sides have points, and when f goes on without a jump only across several borders at once. s.below is the least value that f has
// or can have near the point, and s.hollow has the smaller ones of empty sides.
func (s *solver) lowSides(x []float64, corners []int) (jump map[int]float64, ok bool) {
	var borders []int
	for _, i := range corners {
		if s.bend.Border[i] {
			borders = append(borders, i)
		}
	}
	s.below, s.hollow = math.Inf(1), nil
	if len(borders) == 0 {
		return nil, true
	}
	if len(borders) > mostBorder {
		return nil, false
	}
	defer clear(s.bend.Side)
	s.at(x, 1)
	size := s.cornerSizes(x)
	// The way to these borders can lead over others, as when both conditions of "a and b" end near by. Those keep their sides.
	for i, z := range s.bend.Z {
		if s.bend.Border[i] && !slices.Contains(borders, i) {
			switch {
			case z.Lo > 0:
				s.bend.Side[i] = 1
			case z.Hi < 0:
				s.bend.Side[i] = -1
			}
		}
	}
	x = s.onto(x, borders)
	s.at(x, 0)
	for _, i := range borders {
		if math.Abs(s.bend.Z[i].Mid()) > 1e-9*size[i] {
			return nil, false // the borders do not meet inside the box
		}
	}
	all := make([]*sides, 1<<len(borders))
	for number := range all {
		s.choose(number, borders)
		c := &sides{number: number, at: s.at(x, 0), violation: math.Inf(1)}
		if c.at.ok {
			c.violation = math.Max(s.violationOf(c.at.c), 1e-7)
		}
		all[number] = c
	}
	order := slices.Clone(all)
	slices.SortStableFunc(order, func(a, b *sides) int {
		return cmp.Or(cmp.Compare(a.violation, b.violation), cmp.Compare(a.at.f, b.at.f))
	})
	var best, open *sides
	for _, c := range order {
		if !c.at.ok || best != nil && (c.violation > best.violation || apart(best.at, c.at) > 0) {
			break
		}
		switch found := s.look(x, c, borders, size); {
		case found == reached, found == bordering && best == nil:
			best = c
		case found == unknown && open == nil:
			open = c
		case found == empty:
			s.hollow = append(s.hollow, c.at.f)
		}
		if best != nil && best.found == reached {
			break
		}
	}
	for _, c := range []*sides{open, best} {
		if c != nil && c.violation <= 1e-7 {
			s.below = math.Min(s.below, c.at.f)
		}
	}
	if best == nil || open != nil && (open.violation < best.violation || apart(open.at, best.at) > 0) {
		return nil, false
	}
	jump = map[int]float64{}
	for j, i := range borders {
		beyond := all[best.number^1<<j]
		height := apart(best.at, beyond.at)
		if height > 0 && s.look(x, beyond, borders, size) == empty {
			for _, c := range all {
				if (c.number^best.number)>>j&1 == 1 && apart(best.at, c.at) == 0 && s.look(x, c, borders, size) == reached {
					return nil, false
				}
			}
		}
		jump[i] = height * float64(1-2*(best.number>>j&1))
	}
	return jump, true
}

// apart is how far the values of f and of the conditions differ between two sides, 0 for no more than rounding errors.
func apart(a, b *sample) float64 {
	if !a.ok || !b.ok {
		return math.Inf(1)
	}
	height := 0.0
	compare := func(a, b float64) {
		if d := math.Abs(a - b); d > sameSides*(1+math.Abs(a)) {
			height = math.Max(height, d)
		}
	}
	compare(a.f, b.f)
	for i, c := range a.c {
		compare(c, b.c[i])
	}
	return height
}

// balance chooses the multipliers, slopes and pushes for which the gradient of the Lagrangian at x is as short as it can be within their
// bounds. The slopes of several corners multiply each other in a function with cases, so that this takes a few rounds.
func (s *solver) balance(x, m []float64, held []int) []float64 {
	m = slices.Clone(m)
	for range 3 {
		v := s.at(x, 1)
		if !v.ok {
			return m
		}
		_, free := s.firstOrder(x, m, v)
		pick := func(g []float64) []float64 {
			out := make([]float64, len(free))
			for j, k := range free {
				out[j] = g[k]
			}
			return out
		}
		var columns [][]float64
		var at, low, high []float64
		add := func(column []float64, value, least, most float64) {
			columns = append(columns, pick(column))
			at, low, high = append(at, value), append(low, least), append(high, most)
		}
		var tight []int
		for i, c := range v.c {
			switch {
			case i >= s.Inequalities:
				add(v.g[i+1], m[i], math.Inf(-1), math.Inf(1))
			case math.Abs(c) < 1e-4:
				add(v.g[i+1], m[i], 0, math.Inf(1))
			default:
				continue
			}
			tight = append(tight, i)
		}
		for _, i := range held {
			switch pull := s.pull(x, m, i); {
			case !s.jumps(i):
				add(pull, s.bend.Slope[i], -1, 1)
			case s.bend.Side[i] > 0:
				add(pull, s.push[i], math.Inf(-1), 0)
			default:
				add(pull, s.push[i], 0, math.Inf(1))
			}
		}
		at = leastSquares(columns, pick(s.lagrangianSlope(x, m)), at, low, high)
		for j, i := range tight {
			m[i] = at[j]
		}
		for j, i := range held {
			if value := at[len(tight)+j]; s.jumps(i) {
				s.push[i] = value
			} else {
				s.bend.Slope[i] = value
			}
		}
	}
	return m
}

// leastSquares makes the length of g + sum((y-at)*column) small for y between low and high, starting from y = at: first coordinate by
// coordinate, and then exactly for those that are not at a bound (Nocedal and Wright, section 16.5).
func leastSquares(columns [][]float64, g, at, low, high []float64) []float64 {
	y := slices.Clone(at)
	move := func(j int, d float64) float64 {
		was := y[j]
		y[j] = min(high[j], max(low[j], was+finite(d)))
		for k, c := range columns[j] {
			g[k] += (y[j] - was) * c
		}
		return math.Abs(y[j] - was)
	}
	square := make([]float64, len(columns))
	for j, c := range columns {
		square[j] = dot(c, c)
	}
	for range 200 {
		moved := 0.0
		for j, c := range columns {
			if square[j] > 0 {
				moved = math.Max(moved, move(j, -dot(c, g)/square[j])*math.Sqrt(square[j]))
			}
		}
		if moved <= 1e-15*math.Sqrt(dot(g, g)) {
			break
		}
	}
	for range 3*len(columns) + 3 {
		var inside []int
		for j, c := range columns {
			if slope := dot(c, g); square[j] > 0 && !(y[j] <= low[j] && slope >= 0 || y[j] >= high[j] && slope <= 0) {
				inside = append(inside, j)
			}
		}
		if len(inside) == 0 {
			break
		}
		a, b := newMatrix(len(inside)), make([]float64, len(inside))
		for i, j := range inside {
			b[i] = -dot(columns[j], g)
			for l, k := range inside {
				a.set(i, l, dot(columns[j], columns[k]))
			}
		}
		l, ok := a.cholesky(0)
		for shift := 1e-13 * a.largest(); !ok && shift > 0 && shift <= a.largest(); shift *= 10 {
			l, ok = a.cholesky(shift)
		}
		if !ok {
			break
		}
		d := l.solveCholesky(b)
		share := 1.0
		for i, j := range inside {
			if next := y[j] + d[i]; next > high[j] {
				share = min(share, (high[j]-y[j])/d[i])
			} else if next < low[j] {
				share = min(share, (low[j]-y[j])/d[i])
			}
		}
		for i, j := range inside {
			move(j, share*d[i])
		}
		if share == 1 {
			break
		}
	}
	return y
}

// settle finds out what the function has at a minimum on borders, whose value is that of the lowest side. Rounding errors can put the
// point on another side; then a tiny step takes it back. It is nil when the value is nowhere near by.
func (s *solver) settle(m *minimum, jump map[int]float64, size []float64) *minimum {
	pressed := false // onto a jump: the function is larger inside
	for i := range jump {
		pressed = pressed || s.jumps(i) && s.push[i] != 0
	}
	s.bend.Release()
	s.push = nil
	for i := range jump {
		s.bend.Side[i] = interval.OnBorder
	}
	attained := s.has(m.x, m.value)
	s.bend.Release()
	var x []float64
	switch {
	case attained && s.has(m.x, m.value):
		x = m.x
	case !attained && s.Start != nil:
		// The value can still belong to the points inside, when the function is constant there.
		if !pressed {
			if x = s.stepIn(m.x, jump, size, 1e-6, 1e-3); x != nil && s.at(x, 0).f > m.value {
				x = nil
			}
		}
		if x == nil {
			if !s.nearBy(m, jump, size) {
				return nil
			}
			m.open = true
			return m
		}
	default:
		if x = s.stepIn(m.x, jump, size, 1e-17, 1e-11); x == nil {
			return nil
		}
	}
	v := s.at(x, 0)
	m.x, m.value, m.violation = x, v.f, s.violationOf(v.c)
	return m
}

// nearBy says that the set has points on the lower sides of the jumps, as near to the minimum as you like, where f goes to its value.
func (s *solver) nearBy(m *minimum, jump map[int]float64, size []float64) bool {
	defer s.bend.Release()
	beside := s.stepIn(m.x, jump, size, 1e-14, 1e-6)
	if beside == nil || math.Abs(s.at(beside, 0).f-m.value) > 2*sameSides*(1+math.Abs(m.value)) {
		return false
	}
	var borders []int
	for i, height := range jump {
		if height != 0 {
			borders = append(borders, i)
			s.bend.Side[i] = int(sideOf(height))
		}
	}
	slices.Sort(borders)
	found, _ := s.reaches(m.x, borders, nil, size)
	return found == reached
}

// lower goes on from a search that came to its end on the higher side of a jump, or where rounding errors leave the side open. It is nil
// when the search is on the lower side already.
func (s *solver) lower(old *minimum, ties []int, size []float64) *minimum {
	jump, ok := s.lowSides(old.x, ties)
	if !ok {
		return nil
	}
	x := s.stepIn(old.x, jump, size, 1e-17, 1e-9)
	if x == nil || !(s.at(x, 0).f < old.value-1e-6*(1+math.Abs(old.value))) {
		return nil
	}
	next, away, ok := s.rounds(x, make([]float64, len(old.multipliers)))
	if !ok || away {
		return nil
	}
	next, m := s.polish(next, make([]float64, len(old.multipliers)), nil)
	if out := s.describe(next, m); out != nil && better(out, old, 0) {
		return out
	}
	return nil
}

// stuck says that a search ended beside a border, at a point where the first-order conditions fail: where many borders meet, it can stand
// still a little way from the minimum. It also says so where f has, or can have, smaller values on other sides of these borders.
func (s *solver) stuck(m *minimum) bool {
	const (
		beside = 0.01 // relative to the size of z
		fails  = 1e-4
	)
	if s.bend == nil {
		return false
	}
	s.bend.Release()
	s.thin.SetCorners(s.bend)
	defer func() {
		s.bend.Release()
		s.push = nil
		s.thin.SetCorners(nil)
	}()
	s.at(m.x, 1)
	size := s.cornerSizes(m.x)
	near := false
	for i, border := range s.bend.Border {
		near = near || border && math.Abs(s.bend.Z[i].Mid()) <= beside*size[i]
	}
	if !near {
		return false
	}
	most := fails * (1 + math.Abs(m.value))
	// On a corner the residual takes the best slope for each variable alone. Is there one for all?
	ties := s.groups(func(i int) float64 { return s.bend.Z[i].Mid() / size[i] }, atCorner)
	jump, ok := s.lowSides(m.x, ties)
	if len(ties) > 0 && s.below < m.value-most {
		return true
	}
	for _, f := range s.hollow { // is this the value of an empty side, where the point is only because of rounding errors?
		if s.below > m.value+most && math.Abs(f-m.value) < s.below-m.value {
			return true
		}
	}
	if !ok || len(ties) == 0 {
		return m.residual > most
	}
	x := slices.Clone(m.x)
	for k, v := range x { // the way off a border can lead off the end of the box as well
		for _, end := range []float64{s.Inner[k].Lo, s.Inner[k].Hi} {
			if math.Abs(v-end) <= edgeWidth*(1+math.Abs(v)) {
				x[k] = end
			}
		}
	}
	s.press(ties, jump, make([]float64, len(size)))
	out := s.describe(x, s.balance(x, m.multipliers, ties))
	if out == nil || out.residual > most {
		return true
	}
	// A slope inside its bounds, or a push, belongs to a point on the corner itself.
	for _, i := range ties {
		holds := s.bend.Held[i] && math.Abs(s.bend.Slope[i]) < insideSlope || s.jumps(i) && s.push[i] != 0
		if holds && math.Abs(s.bend.Z[i].Mid()) > onCorner*size[i] {
			return true
		}
	}
	return false
}

// press holds the corners in ties, with the given slopes, and the borders with a jump among them on their lower side.
func (s *solver) press(ties []int, jump map[int]float64, slopes []float64) {
	clear(s.bend.Slope)
	for _, i := range ties {
		s.bend.Side[i] = int(sideOf(jump[i]))
		if jump[i] == 0 {
			s.bend.Held[i], s.bend.Slope[i] = true, slopes[i]
			continue
		}
		if s.push == nil {
			s.push = make([]float64, len(slopes))
		}
		s.turn(i, slopes[i])
	}
}

// has says that the function has the value at x, and that x is a point of the set.
func (s *solver) has(x []float64, value float64) bool {
	v := s.at(x, 0)
	return v.ok && math.Abs(v.f-value) <= sameSides*(1+math.Abs(value)) && s.violationOf(v.c) <= feasibleEnough
}

// stepIn goes from x to the lower sides of the jumps, by a step between the lengths least and most relative to size, until the function
// has the value there that it has on the lower sides at x. It is nil when that does not happen.
func (s *solver) stepIn(x []float64, jump map[int]float64, size []float64, least, most float64) []float64 {
	s.bend.Release()
	s.at(x, 1)
	var normals [][]float64
	var by []float64
	for i, height := range jump {
		if height == 0 {
			continue
		}
		s.bend.Side[i] = int(sideOf(height))
		g := make([]float64, len(x))
		for k, d := range s.bend.Gradient[i] {
			g[k] = sideOf(height) * middle(d)
		}
		if dot(g, g) > 0 {
			normals, by = append(normals, g), append(by, size[i])
		}
	}
	v := s.at(x, 0)
	s.bend.Release()
	if len(normals) == 0 {
		return nil
	}
	d, _ := inward(normals, by, make([]bool, len(normals)), len(x)) // each z grows by its size at least
	if d == nil {
		return nil
	}
	for t := least; t <= most; t *= 4 {
		next := slices.Clone(x)
		for k := range next {
			next[k] += t * d[k]
		}
		s.clamp(next)
		if v.ok && s.has(next, v.f) {
			return next
		}
	}
	return nil
}

// subtractScaled takes factor*b away from a.
func subtractScaled(a, b []float64, factor float64) {
	for k := range a {
		a[k] -= factor * b[k]
	}
}
