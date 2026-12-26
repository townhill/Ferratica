package globalopt

import (
	"cmp"
	"container/heap"
	"math"
	"slices"
	"time"

	"ferratica/internal/interval"
)

// THE CUTS. A part of the box is made smaller, or dropped, by proofs that the least value is not in what goes away (E. Hansen, G. W.
// Walster, Global Optimization Using Interval Analysis, 2nd ed. 2004, chapter 11 for Newton's method, section 12.4 for the use of
// monotonicity and section 12.7 for that of concavity):
//
//   - A condition fails on all of it, f has no value there, or the bound for f is above the upper bound.
//   - The linear form c(x) + grad c(X)*(X - x) of a condition, or of f <= upper bound, leaves a smaller range for a variable.
//   - f grows in a variable on the whole part, and going down in it violates no condition. Then the least value is at the
//     lower end. If this is an end of the box, the variable is fixed there. Otherwise the part is dropped: a point p with
//     the least value would lie at the lower end, and there is a part that holds p and the points just below. If f has slopes there,
//     they include the one at p, which is positive, so f would be less just below p. If f has none there, that part
//     is not dropped for this reason. (The gradients of package interval hold the slopes on all sides also at the ends of a box.)
//   - f is concave in a variable that no condition holds back: then the least value is at the ends of the box.
//   - Where no condition is tight and a variable is not at an end of the box, the derivative by it is 0 at a minimum: the
//     linear form of this equation leaves a smaller range (the interval Newton method).

// cell is a part of the box that may hold the least value.
type cell struct {
	box   []interval.Interval
	lower float64
	// near is a local minimum in it, when every point of the set in it with a value up to the upper bound is proved to be
	// next to that one.
	near *minimum
	// convex: there is no more than one local minimum.
	convex bool
	// sure: the cell is bounded, and f and the conditions are continuous on it.
	sure  bool
	score []float64 // how much each variable matters
	depth int
}

type cells []*cell

func (q cells) Len() int           { return len(q) }
func (q cells) Less(i, j int) bool { return q[i].lower < q[j].lower }
func (q cells) Swap(i, j int)      { q[i], q[j] = q[j], q[i] }
func (q *cells) Push(x any)        { *q = append(*q, x.(*cell)) }
func (q *cells) Pop() any {
	old := *q
	x := old[len(old)-1]
	*q = old[:len(old)-1]
	return x
}

func (s *solver) tolerance() float64 {
	if math.IsInf(s.upper, 1) {
		return 0
	}
	return Tolerance*math.Abs(s.upper) + 1e-2*Tolerance*math.Min(1, s.spread)
}

// samePlace is how near two points are that count as one place, relative to the size of the coordinates.
const samePlace = 1e-4

// tie is how far apart two values may be that count as the same.
func (s *solver) tie() float64 { return s.tolerance() / 50 }

type search struct {
	*solver
	queue     cells
	stuck     []*cell // parts that cannot be cut any more
	undefined bool    // a part was dropped because f has no value on it, and not for its conditions
	tried     int     // local searches from cells
}

func (s *solver) search() Result {
	o := &search{solver: s}
	begin := time.Now()
	var first time.Time
	if !s.Deadline.IsZero() {
		first = begin.Add(time.Until(s.Deadline) / 4)
	}
	s.startingPoints(first)
	for _, m := range s.minima {
		if m.away && m.value < s.upper {
			return Result{Outcome: Failed, Boxes: s.boxes, Reason: "better and better values are found farther and farther out: the numeric search cannot decide whether they have an end"}
		}
	}
	o.add(slices.Clone(s.Outer), minusInfinity, 0)
	timeOut := false
	for len(o.queue) > 0 && o.queue[0].lower < s.upper-s.tolerance() {
		if s.late() {
			timeOut = true
			break
		}
		c := heap.Pop(&o.queue).(*cell)
		o.split(c, func(stuck *cell) { o.stuck = append(o.stuck, stuck) })
	}
	return o.finish(timeOut)
}

// split cuts a cell in two and examines the parts.
func (o *search) split(c *cell, stuck func(*cell)) {
	k, at := o.where(c)
	if k < 0 {
		stuck(c)
		return
	}
	for side := range 2 {
		box := slices.Clone(c.box)
		if side == 0 {
			box[k].Hi = at
		} else {
			box[k].Lo = at
		}
		o.add(box, c.lower, c.depth+1)
	}
}

// where chooses the variable and the place of a cut, -1 when the cell is as small as float64 numbers allow.
func (o *search) where(c *cell) (int, float64) {
	best, most := -1, minusInfinity
	place := 0.0
	for k, x := range c.box {
		if x.Finite() && (!(x.Width() > 0x1p-51*x.Magnitude()) || x.Width() < 1e-300) {
			continue
		}
		at := x.Mid()
		switch large := 100 * math.Max(1, math.Min(math.Abs(x.Lo), math.Abs(x.Hi))); {
		case !x.Finite():
			if math.Abs(at) > farAway {
				continue
			}
		case x.Lo >= 0 && x.Hi > large:
			at = math.Sqrt(math.Max(x.Lo, 1)) * math.Sqrt(x.Hi)
		case x.Hi <= 0 && -x.Lo > large:
			at = -math.Sqrt(math.Max(-x.Hi, 1)) * math.Sqrt(-x.Lo)
		}
		if !(at > x.Lo && at < x.Hi) {
			continue
		}
		weight := c.score[k]
		if c.depth%3 == 2 {
			weight = x.Width() / (1 + math.Abs(at))
			if start := o.Outer[k].Width(); start < math.Inf(1) {
				weight = x.Width() / start
			}
		}
		if !x.Finite() {
			weight = math.Inf(1)
		}
		if weight > most || best < 0 {
			best, most, place = k, weight, at
		}
	}
	return best, place
}

// add examines a box and puts what is left of it on the queue.
func (o *search) add(box []interval.Interval, lower float64, depth int) {
	for _, c := range o.examine(box, lower) {
		c.depth = depth
		heap.Push(&o.queue, c)
	}
}

func isFinite(box []interval.Interval) bool {
	return !slices.ContainsFunc(box, func(x interval.Interval) bool { return !x.Finite() })
}

// examine makes a box smaller and finds a bound for f on it. It gives no cell when the least value is not there.
func (o *search) examine(box []interval.Interval, lower float64) []*cell {
	s := o.solver
	const rounds = 4
	for round := 0; ; round++ {
		order := 1
		if isFinite(box) {
			order = 2
		}
		v := s.wide.Evaluate(box, order)
		s.boxes++
		sure := order == 2 && v[0].Continuous
		free := make([]bool, len(box)) // no condition that may be tight holds the variable back
		for k := range free {
			free[k] = true
		}
		loose := true // no condition may be tight
		for i := range s.Inequalities + s.Equations {
			c := &v[i+1]
			if c.Range.IsEmpty() || c.Range.Lo > 0 || i >= s.Inequalities && c.Range.Hi < 0 {
				return nil
			}
			if i < s.Inequalities && c.Range.Hi < 0 && c.Total {
				continue
			}
			sure = sure && c.Continuous
			loose = false
			for k := range free {
				if !c.Lipschitz || c.Gradient[k] != (interval.Interval{}) {
					free[k] = false
				}
			}
		}
		if v[0].Range.IsEmpty() {
			o.undefined = true
			return nil
		}
		lower = math.Max(lower, v[0].Range.Lo)
		if lower > s.upper {
			return nil
		}
		if round < rounds && v[0].Lipschitz {
			moved := false
			for k := range box {
				if box[k].Lo == box[k].Hi {
					continue
				}
				switch g := v[0].Gradient[k]; {
				case g.Lo > 0 && o.mayMove(v, k, 1) && box[k].Lo > minusInfinity:
					if box[k].Lo > s.Outer[k].Lo {
						return nil
					}
					if edge := math.Max(s.Inner[k].Lo, box[k].Lo); edge < box[k].Hi {
						box[k].Hi, moved = edge, true
					}
				case g.Hi < 0 && o.mayMove(v, k, -1) && box[k].Hi < math.Inf(1):
					if box[k].Hi < s.Outer[k].Hi {
						return nil
					}
					if edge := math.Min(s.Inner[k].Hi, box[k].Hi); edge > box[k].Lo {
						box[k].Lo, moved = edge, true
					}
				case v[0].Smooth && free[k] && v[0].SecondDerivative(k, k).Hi < 0:
					var out []*cell
					if box[k].Lo == s.Outer[k].Lo && s.Inner[k].Lo < box[k].Hi {
						low := slices.Clone(box)
						low[k].Hi = s.Inner[k].Lo
						out = append(out, o.examine(low, lower)...)
					}
					if box[k].Hi == s.Outer[k].Hi && s.Inner[k].Hi > box[k].Lo {
						high := slices.Clone(box)
						high[k].Lo = s.Inner[k].Hi
						out = append(out, o.examine(high, lower)...)
					}
					return out
				}
				if moved {
					break
				}
			}
			if moved {
				continue
			}
		}
		c := &cell{box: box, lower: lower, sure: sure, score: make([]float64, len(box))}
		if order < 2 {
			return []*cell{c}
		}
		x0 := make([]float64, len(box))
		for k := range box {
			x0[k] = box[k].Mid()
			c.score[k] = box[k].Width() * math.Min(1e200, v[0].Gradient[k].Magnitude())
			for i := range s.Inequalities + s.Equations {
				if v[i+1].Lipschitz && (i >= s.Inequalities || v[i+1].Range.Hi >= 0) {
					c.score[k] = math.Max(c.score[k], box[k].Width()*math.Min(1e200, v[i+1].Gradient[k].Magnitude()))
				}
			}
		}
		p := s.exactly(x0)
		if p.ok && round < rounds {
			switch smaller, empty := o.contract(box, v, x0, p, loose); {
			case empty:
				return nil
			case smaller:
				continue
			}
		}
		known := false
		for _, m := range s.minima {
			if m.away || known {
				continue
			}
			at, inside := slices.Clone(m.x), true
			for k := range at {
				at[k] = math.Min(box[k].Hi, math.Max(box[k].Lo, at[k]))
				inside = inside && math.Abs(at[k]-m.x[k]) <= 1e-9*(1+math.Abs(at[k]))
			}
			if !inside {
				continue
			}
			known = true
			bound, reach := s.bounds(box, v, at, s.exactly(at), m.multipliers)
			c.lower = math.Max(c.lower, bound)
			c.convex = !math.IsInf(reach, 1)
			next := true
			for k := range box {
				next = next && reach*box[k].Width() <= samePlace*(1+math.Abs(at[k]))
			}
			if next && c.convex {
				c.near = m
			}
		}
		bound, reach := s.bounds(box, v, x0, p, s.multipliers(box, v, p))
		c.lower = math.Max(c.lower, bound)
		c.convex = c.convex || !math.IsInf(reach, 1)
		if c.lower > s.upper {
			return nil
		}
		if !known && c.lower < s.upper-s.tolerance() {
			o.tryFrom(x0, p, c)
			if c.lower > s.upper {
				return nil
			}
		}
		return []*cell{c}
	}
}

// tryFrom looks for a better point from the middle of a cell.
func (o *search) tryFrom(x []float64, p *exact, c *cell) {
	s := o.solver
	promising := p.ok && p.v[0].Mid() < s.upper || c.convex && c.depth > 0
	if !promising && s.boxes&(s.boxes-1) != 0 || o.tried > 200+s.boxes/50 {
		return
	}
	o.tried++
	s.explore(x)
}

// mayMove reports that lowering a variable (direction 1), or raising it (-1), makes no condition fail that may be tight.
func (o *search) mayMove(v []interval.Value, k, direction int) bool {
	for i := range o.Inequalities + o.Equations {
		c := &v[i+1]
		if i < o.Inequalities && c.Range.Hi < 0 && c.Total {
			continue
		}
		if !c.Lipschitz {
			return false
		}
		g := c.Gradient[k]
		if direction < 0 {
			g = interval.Neg(g)
		}
		if g != (interval.Interval{}) && (i >= o.Inequalities || g.Lo < 0) {
			return false
		}
	}
	return true
}

// contract makes a box smaller by the linear forms. smaller reports that it is worth another look.
func (o *search) contract(box []interval.Interval, v []interval.Value, x0 []float64, p *exact, loose bool) (smaller, empty bool) {
	s := o.solver
	n := len(box)
	before := make([]float64, n)
	d := make([]interval.Interval, n)
	for k := range box {
		before[k] = box[k].Width()
		d[k] = interval.Sub(box[k], interval.Point(x0[k]))
	}
	// at + slope*d lies in target for the points that matter.
	form := func(at interval.Interval, slope func(k int) interval.Interval, target interval.Interval) bool {
		products := make([]interval.Interval, n)
		for k := range products {
			products[k] = interval.Mul(slope(k), d[k])
			if !products[k].Finite() {
				return true
			}
		}
		for k := range box {
			g := slope(k)
			if box[k].IsPoint() || g.Has(0) {
				continue
			}
			rest := at
			for l := range products {
				if l != k {
					rest = interval.Add(rest, products[l])
				}
			}
			next := interval.Meet(d[k], interval.Div(interval.Sub(target, rest), g))
			if next.IsEmpty() {
				return false
			}
			if next != d[k] {
				d[k] = next
				box[k] = interval.Meet(box[k], interval.Add(interval.Point(x0[k]), next))
				if box[k].IsEmpty() {
					return false
				}
				products[k] = interval.Mul(g, d[k])
			}
		}
		total := at
		for k := range products {
			total = interval.Add(total, products[k])
		}
		return !interval.Meet(total, target).IsEmpty()
	}
	for i := range s.Inequalities + s.Equations {
		c := &v[i+1]
		if !c.Lipschitz || i < s.Inequalities && c.Range.Hi < 0 {
			continue
		}
		target := interval.Interval{Lo: minusInfinity}
		if i >= s.Inequalities {
			target.Lo = 0
		}
		if !form(p.v[i+1], func(k int) interval.Interval { return c.Gradient[k] }, target) {
			return false, true
		}
	}
	if v[0].Lipschitz && s.upper < math.Inf(1) {
		if !form(p.v[0], func(k int) interval.Interval { return v[0].Gradient[k] }, interval.Interval{Lo: minusInfinity, Hi: s.upper}) {
			return false, true
		}
	}
	if v[0].Smooth && loose {
		for k := range box {
			if box[k].IsPoint() || box[k].Lo <= s.Outer[k].Lo || box[k].Hi >= s.Outer[k].Hi {
				continue
			}
			if !form(p.g[0][k], func(l int) interval.Interval { return v[0].SecondDerivative(k, l) }, interval.Interval{}) {
				return false, true
			}
		}
	}
	for k := range box {
		smaller = smaller || box[k].Width() < 0.8*before[k]
	}
	return smaller, false
}

// ---- starting points ----

// explore looks for a local minimum from a point and keeps it when it is new.
func (s *solver) explore(x []float64) {
	m := s.local(x)
	if m == nil {
		return
	}
	for _, old := range s.minima {
		same := old.away == m.away
		for k := range m.x {
			same = same && (m.away || math.Abs(old.x[k]-m.x[k]) <= 1e-7*(1+math.Abs(m.x[k])))
		}
		if same {
			if m.away || m.residual >= old.residual {
				return
			}
			s.certify(m)
			if m.upper <= old.upper {
				*old = *m
				if s.best == m {
					s.best = old
				}
			}
			return
		}
	}
	s.certify(m)
	s.minima = append(s.minima, m)
	slices.SortStableFunc(s.minima, func(a, b *minimum) int {
		return cmp.Or(cmp.Compare(a.upper, b.upper), cmp.Compare(a.violation, b.violation), cmp.Compare(a.value, b.value))
	})
	if len(s.minima) > 100 {
		s.minima = s.minima[:100]
	}
}

// startingPoints looks for local minima from points all over the box.
func (s *solver) startingPoints(until time.Time) {
	n := s.Variables
	type start struct {
		x                []float64
		value, violation float64
	}
	var starts []start
	try := func(x []float64) {
		s.clamp(x)
		if v := s.at(x, 0); v.ok {
			starts = append(starts, start{x, v.f, s.violationOf(v.c)})
		}
	}
	try(make([]float64, n))
	ones := make([]float64, n)
	for k := range ones {
		ones[k] = s.Inner[k].Mid()
	}
	try(ones)
	for i := range 60 + 60*n {
		x := make([]float64, n)
		scale := math.Pow(10, float64(i%4)-1)
		for k := range x {
			u := s.uniform()
			switch b := s.Inner[k]; {
			case b.Finite():
				x[k] = b.Lo + u*(b.Hi-b.Lo)
			case b.Lo > minusInfinity:
				x[k] = b.Lo + scale*math.Max(1, math.Abs(b.Lo))*u/(1-u)
			case b.Hi < math.Inf(1):
				x[k] = b.Hi - scale*math.Max(1, math.Abs(b.Hi))*u/(1-u)
			default:
				x[k] = scale * math.Tan(math.Pi*(u-0.5))
			}
		}
		try(x)
	}
	if len(starts) == 0 {
		return
	}
	values := make([]float64, len(starts))
	for i, st := range starts {
		values[i] = st.value
	}
	slices.Sort(values)
	s.spread = values[len(values)*3/4] - values[len(values)/4]
	if s.spread-s.spread != 0 {
		s.spread = 0
	}
	count := min(12+8*n, 64, len(starts))
	order := slices.Clone(starts)
	slices.SortStableFunc(order, func(a, b start) int {
		return cmp.Or(cmp.Compare(math.Max(a.violation, 1e-9), math.Max(b.violation, 1e-9)), cmp.Compare(a.value, b.value))
	})
	for i := range count {
		if i > 2 && !until.IsZero() && time.Now().After(until) {
			break
		}
		if i%2 == 0 {
			s.explore(order[i/2].x)
		} else {
			s.explore(starts[(i*7)%len(starts)].x)
		}
	}
}

// ---- the answer ----

func (o *search) finish(timeOut bool) Result {
	s := o.solver
	var left []*cell
	for _, c := range append(o.stuck, o.queue...) {
		if c.lower <= s.upper {
			left = append(left, c)
		}
	}
	if s.best == nil {
		return o.withoutProof(left, timeOut)
	}
	r := Result{Bound: s.upper, TimeOut: timeOut}
	r.Proved = !timeOut
	tolerance := s.tolerance()
	var open *cell // that holds the least bound
	for _, c := range left {
		if open == nil || c.lower < open.lower {
			open = c
		}
	}
	if open != nil {
		r.Bound = math.Min(r.Bound, open.lower)
	}
	if r.Bound < s.upper-tolerance {
		r.Proved = false
	}
	if !r.Proved {
		if !timeOut && !open.sure && (open.lower == minusInfinity || !isFinite(open.box)) {
			return Result{Outcome: Failed, Boxes: s.boxes,
				Reason: "the values may have no end near a point where the function is not continuous, or at infinity"}
		}
		return s.report([]*minimum{s.best}, r)
	}
	points, all, rest := []*minimum{s.best}, false, left
	if !s.ValueOnly || slices.ContainsFunc(left, func(c *cell) bool { return !c.sure }) {
		points, all, rest = o.places(left)
	}
	r.AllPoints = all
	r.Bound = s.upper
	r.AtCorner = len(rest) > 0
	for _, c := range rest {
		r.Bound = math.Min(r.Bound, c.lower)
		r.AtCorner = r.AtCorner && o.isCorner(c)
	}
	// Is the bound a value? Yes when a point of the set is proved to have it, and when all parts where it may be are bounded and
	// everything is continuous there. Elsewhere it may only be approached: at infinity, or at a step or a hole of the
	// function.
	if s.upper > r.Bound {
		for _, c := range rest {
			if !isFinite(c.box) {
				return Result{Outcome: Failed, Boxes: s.boxes,
					Reason: "the best value seems to be approached at infinity, which the numeric search cannot decide"}
			}
			if !c.sure {
				r.Proved, r.AllPoints = false, false
				points = []*minimum{s.best}
			}
		}
	}
	return s.report(points, r)
}

// isCorner reports that the least value of f on a cell belongs to a corner of the box of the problem. An end that is no float64 lies in
// a cell with a width; there f has to grow from that end on.
func (o *search) isCorner(c *cell) bool {
	s := o.solver
	var v []interval.Value
	for k, x := range c.box {
		low, high := x.Hi <= s.Inner[k].Lo, x.Lo >= s.Inner[k].Hi
		if !low && !high {
			return false
		}
		if x.IsPoint() && (low && s.Outer[k].Lo == x.Lo || high && s.Outer[k].Hi == x.Hi) {
			continue
		}
		if v == nil {
			v = s.wide.Evaluate(c.box, 1)
		}
		if !v[0].Lipschitz {
			return false
		}
		g := v[0].Gradient[k]
		if !(low && g.Lo > 0 && o.mayMove(v, k, 1) || high && g.Hi < 0 && o.mayMove(v, k, -1)) {
			return false
		}
	}
	return true
}

// withoutProof is the answer when no point of the set is proved to exist.
func (o *search) withoutProof(left []*cell, timeOut bool) Result {
	s := o.solver
	if len(left) == 0 && !timeOut {
		if o.undefined {
			return Result{Outcome: Failed, Boxes: s.boxes, Reason: "the function has no real value where the conditions hold"}
		}
		return Result{Outcome: Infeasible, Boxes: s.boxes}
	}
	var best *minimum
	for _, m := range s.minima {
		if !m.away && m.violation <= feasibleEnough && (best == nil || m.value < best.value) {
			best = m
		}
	}
	if best == nil {
		return Result{Outcome: Failed, Boxes: s.boxes, TimeOut: timeOut, Reason: "no point where the conditions hold was found, and none is proved not to exist"}
	}
	return s.report([]*minimum{best}, Result{Bound: minusInfinity, TimeOut: timeOut})
}

// places finds the points with the least value. all is false when there may be others. rest are the parts where they may be.
func (o *search) places(left []*cell) (points []*minimum, all bool, rest []*cell) {
	s := o.solver
	all = true
	addPoint := func(m *minimum) {
		if m.value <= s.upper+s.tie() && m.violation <= feasibleEnough && !slices.Contains(points, m) {
			points = append(points, m)
		}
	}
	limit := s.boxes + 4000
	end := time.Now().Add(2 * time.Second)
	if !s.Deadline.IsZero() && s.Deadline.Before(end) {
		end = s.Deadline
	}
	o.queue = nil
	pending := slices.Clone(left)
	asked := map[*cell]bool{}
	var loose []*minimum // found in a small part, but not proved to be the only one there
	for len(pending) > 0 {
		c := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if c.lower > s.upper {
			continue
		}
		narrow := c.sure
		x := make([]float64, len(c.box))
		for k := range c.box {
			x[k] = c.box[k].Mid()
			narrow = narrow && c.box[k].Width() <= 1e-6*(1+math.Abs(x[k]))
		}
		if c.near == nil && c.convex && !asked[c] {
			// Look for that minimum, and then again whether all is next to it.
			s.explore(x)
			for _, again := range o.examine(slices.Clone(c.box), c.lower) {
				again.depth = c.depth
				asked[again] = true
				pending = append(pending, again)
			}
			continue
		}
		if c.near != nil {
			addPoint(c.near)
			rest = append(rest, c)
			continue
		}
		if narrow {
			rest = append(rest, c)
			m := o.nearest(x)
			if m == nil && all {
				s.explore(x)
				m = o.nearest(x)
			}
			if m == nil || m.value > s.upper+s.tie() {
				all = false
			} else if !slices.Contains(loose, m) {
				loose = append(loose, m)
			}
			continue
		}
		if s.boxes > limit || time.Now().After(end) {
			all = false
			rest = append(rest, c)
			continue
		}
		o.split(c, func(stuck *cell) {
			all = false
			rest = append(rest, stuck)
		})
		pending = append(pending, o.queue...)
		o.queue = nil
	}
	if all {
		for _, m := range loose {
			addPoint(m)
		}
	}
	if len(points) == 0 || !all && !slices.Contains(points, s.best) {
		points = append(points, s.best)
	}
	slices.SortFunc(points, func(a, b *minimum) int { return slices.Compare(a.x, b.x) })
	return points, all, rest
}

func (o *search) nearest(x []float64) *minimum {
	for _, m := range o.minima {
		near := !m.away
		for k := range x {
			near = near && math.Abs(m.x[k]-x[k]) <= 1e-5*(1+math.Abs(x[k]))
		}
		if near {
			return m
		}
	}
	return nil
}
