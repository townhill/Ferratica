package odesolve

import (
	"errors"
	"math"
	"slices"
)

// Boundary values, by shooting (U. M. Ascher, R. M. M. Mattheij, R. D. Russell, Numerical Solution of
// Boundary Value Problems for Ordinary Differential Equations, SIAM 1995, chapter 4). The times of the first and the
// last condition enclose one or more pieces. The unknowns are the values of all components at the ends of the
// pieces. The equations are the conditions, and that the solution of each piece, which starts from the values at
// its first end, arrives at those of its last. Newton's method solves them. The derivatives of a solution by its
// starting values come from the variational equation P' = J P, solved along with it.
//
// One piece is the plain method. It fails where solutions that start close together part by many orders of
// magnitude, and the pieces are then made short enough that they do not.
//
// What Newton's method finds is one solution. It says nothing about others.

const (
	// shootingGrowth is the largest derivative by a starting value for which a piece is not divided.
	shootingGrowth = 1e3
	// shootingMostPieces bounds the number of pieces.
	shootingMostPieces = 256
	shootingIterations = 40
	// shootingTolerance is the largest that boundary values are solved with.
	shootingTolerance = 1e-7
	// searchTolerance is the one for the search, which is only to find the neighbourhood of a solution.
	searchTolerance = 1e-6
	// shootingMostWork ends a search, as run.work counts: about a second. It is no time limit, so that the
	// answer does not depend on the computer.
	shootingMostWork = 24000000
)

// boundary fills in the two runs of a boundary value problem.
func (p *Problem) boundary(out *Solution) error {
	tolerance := math.Min(p.Tolerance, shootingTolerance)
	coarse, fine := p.run(tolerance, 100), p.run(tolerance/10, 137)
	nodes, states, err := p.run(searchTolerance, 50).search()
	if err != nil {
		return err
	}
	settle := func(r *run) (err error) {
		if states, _, err = r.newton(nodes, states); err == errSensitive {
			err = ErrNotFound
		}
		return err
	}
	if err = settle(coarse); err != nil {
		return err
	}
	if out.coarse, err = coarse.connect(nodes, states); err != nil {
		return err
	}
	fine.stiff = out.coarse.stiff()
	if err = settle(fine); err != nil {
		return err
	}
	if out.fine, err = fine.connect(nodes, states); err != nil {
		return err
	}
	if out.Boundary = MethodShooting; len(nodes) > len(p.conditionTimes()) {
		out.Boundary = MethodMultipleShooting
	}
	return nil
}

// conditionTimes are the times of the conditions, in increasing order.
func (p *Problem) conditionTimes() []float64 {
	var times []float64
	for _, c := range p.Conditions {
		times = append(times, c.Time)
	}
	slices.Sort(times)
	return slices.Compact(times)
}

// divide puts evenly spaced nodes between the times of the conditions, at least the number of pieces given.
func (p *Problem) divide(pieces int) []float64 {
	times := p.conditionTimes()
	length := times[len(times)-1] - times[0]
	nodes := times[:1:1]
	for i := 1; i < len(times); i++ {
		parts := max(1, int(math.Ceil(float64(pieces)*(times[i]-times[i-1])/length-1e-9)))
		for k := 1; k < parts; k++ {
			nodes = append(nodes, times[i-1]+(times[i]-times[i-1])*float64(k)/float64(parts))
		}
		nodes = append(nodes, times[i])
	}
	return nodes
}

// profile is a first guess: each component goes straight from one of its values to the next. One without
// any is the slope of the one it is the derivative of, or 0.
func (p *Problem) profile(t float64, out []float64) {
	for i := range out {
		if value, _, ok := p.line(i, t); ok {
			out[i] = value
		} else if of := p.derivativeOf(i); of >= 0 {
			_, out[i], _ = p.line(of, t)
		} else {
			out[i] = 0
		}
	}
}

func (p *Problem) derivativeOf(i int) int {
	if i < len(p.DerivativeOf) {
		return p.DerivativeOf[i]
	}
	return -1
}

// line is the value and the slope at t of the straight lines through the conditions on a component.
func (p *Problem) line(component int, t float64) (value, slope float64, ok bool) {
	var on []Condition
	for _, c := range p.Conditions {
		if c.Component == component {
			on = append(on, c)
		}
	}
	if len(on) == 0 {
		return 0, 0, false
	}
	slices.SortFunc(on, func(a, b Condition) int {
		if a.Time < b.Time {
			return -1
		}
		return 1
	})
	if len(on) == 1 {
		return on[0].Value, 0, true
	}
	k := 1
	for k < len(on)-1 && on[k].Time < t {
		k++
	}
	a, b := on[k-1], on[k]
	slope = (b.Value - a.Value) / (b.Time - a.Time)
	if t <= a.Time {
		return a.Value, slope, true
	}
	if t >= b.Time {
		return b.Value, slope, true
	}
	return a.Value + slope*(t-a.Time), slope, true
}

// errSensitive says that the matrix of newton is singular to its accuracy, for pieces over which the solution is
// too sensitive to its starting values to tell why. It never leaves this file.
var errSensitive = errors.New("the pieces are too long")

// search finds a solution of the boundary value problem: the nodes and the values there.
func (r *run) search() (nodes []float64, states [][]float64, err error) {
	r.limited = true
	defer func() { r.limited = false }()
	times := r.conditionTimes()
	first := times[0]
	given := map[int]bool{}
	for _, c := range r.Conditions {
		if c.Time == first {
			given[c.Component] = true
		}
	}
	at := func(nodes []float64, value func(t float64, y []float64)) [][]float64 {
		states := make([][]float64, len(nodes))
		for i, t := range nodes {
			states[i] = make([]float64, r.system.N)
			value(t, states[i])
		}
		return states
	}
	// attempt starts from the values given. Where the solution that it finds is sensitive to the values at the nodes, the
	// pieces are divided and it goes on from that solution.
	attempt := func(pieces int, value func(t float64, y []float64)) error {
		tried := r.divide(pieces)
		found, growth, err := r.newton(tried, at(tried, value))
		for err == nil && growth > shootingGrowth && pieces < shootingMostPieces {
			whole, err := r.connect(tried, found)
			if err != nil {
				return err
			}
			pieces = min(4*max(pieces, len(tried)-1), shootingMostPieces)
			tried = r.divide(pieces)
			if found, growth, err = r.newton(tried, at(tried, func(t float64, y []float64) {
				whole.eval(math.Min(t, whole.to()), y)
			})); err != nil {
				return err
			}
		}
		if err != nil {
			return err
		}
		if growth > shootingGrowth {
			return errSensitive
		}
		nodes, states = tried, found
		return nil
	}
	guesses := []float64{0, 1, -1, 3, -3, 10, -10}
	if r.Guess != nil {
		guesses = guesses[:1]
	}
	tries, open := 0, 0
	// done counts a try, and reports whether it was the last.
	done := func(err error) bool {
		tries++
		if err == ErrNotDetermined {
			open++
		}
		return err == nil || r.work > shootingMostWork
	}
	for _, move := range guesses {
		// One piece: the guess is that of the values at the first time, and the solution from there.
		start := make([]float64, r.system.N)
		r.profile(first, start)
		for i := range start {
			if v, ok := r.Guess[i]; ok {
				start[i] = v
			} else if !given[i] {
				start[i] += move
			}
		}
		path := r.system.integrate(first, start, times[len(times)-1], r.tolerance, r.longest, r.stiff)
		if path.Stop != nil {
			continue
		}
		err := attempt(1, path.Eval)
		if err == errSensitive {
			break
		}
		if done(err) {
			break
		}
	}
	for _, pieces := range []int{4, 16, 64, shootingMostPieces} {
		if nodes != nil || r.work > shootingMostWork {
			break
		}
		done(attempt(pieces, func(t float64, y []float64) {
			r.profile(t, y)
			if t == first {
				for i, v := range r.Guess {
					y[i] = v
				}
			}
		}))
	}
	switch {
	case nodes != nil:
		return nodes, states, nil
	case open > 0 && 2*open >= tries:
		return nil, nil, ErrNotDetermined
	}
	return nil, nil, ErrNotFound
}

// variational is the system for y and the matrix P of its derivatives by the starting values.
func (r *run) variational() *System {
	base, n := r.system, r.system.N
	J := make([]float64, n*n)
	helper := &integration{System: base}
	return &System{
		N:         n + n*n,
		Breaks:    base.Breaks,
		exhausted: base.exhausted,
		F: func(t float64, y, dy []float64) {
			base.F(t, y[:n], dy[:n])
			if !allFinite(dy[:n]) {
				return
			}
			helper.partialDerivatives(t, segment{}, y[:n], dy[:n], J)
			for i := 0; i < n; i++ {
				for j := 0; j < n; j++ {
					sum := 0.0
					for k := 0; k < n; k++ {
						sum += J[i*n+k] * y[n+k*n+j]
					}
					dy[n+i*n+j] = sum
				}
			}
		},
	}
}

// newton solves for the values at the nodes. growth is the largest derivative by the starting values anywhere on a
// piece, of a component by its own and of two by each other's as a geometric mean, which does not depend on units.
// Where it is large inside and small at the end, as next to a steep front of which nothing says where it is, the
// equations at the ends hide it.
func (r *run) newton(nodes []float64, states [][]float64) (found [][]float64, growth float64, verdict error) {
	defer func(before bool) { r.limited = before }(r.limited)
	r.limited = true
	n, m := r.system.N, len(nodes)
	system := r.variational()
	index := func(t float64) int { return slices.Index(nodes, t) }
	size := n * m
	matrix := make([]float64, size*size)
	equations := make([]float64, size)
	start, end := make([]float64, system.N), make([]float64, system.N)
	stiff := r.stiff
	watch := func(y []float64) {
		for i := 0; i < n; i++ {
			for j := 0; j <= i; j++ {
				growth = math.Max(growth, math.Sqrt(math.Abs(y[n+i*n+j]))*math.Sqrt(math.Abs(y[n+j*n+i])))
			}
		}
	}

	// evaluate fills in the equations, the matrix of their derivatives, and growth. It reports false when a
	// piece has no solution up to its end.
	evaluate := func(states [][]float64) bool {
		clear(matrix)
		growth = 0
		row := 0
		for _, c := range r.Conditions {
			at := index(c.Time)
			equations[row] = states[at][c.Component] - c.Value
			matrix[row*size+at*n+c.Component] = 1
			row++
		}
		for k := 0; k+1 < m; k++ {
			clear(start)
			copy(start, states[k])
			for i := 0; i < n; i++ {
				start[n+i*n+i] = 1
			}
			path := system.path(nodes[k], start, nodes[k+1], r.tolerance, r.longest, stiff, watch)
			if path.Stop != nil {
				return false
			}
			stiff = stiff || path.stiff
			path.Eval(nodes[k+1], end)
			for i := 0; i < n; i++ {
				equations[row] = end[i] - states[k+1][i]
				for j := 0; j < n; j++ {
					v := end[n+i*n+j]
					matrix[row*size+k*n+j] = v
				}
				matrix[row*size+(k+1)*n+i] = -1
				row++
			}
		}
		return allFinite(equations) && allFinite(matrix)
	}

	solver := newLU[float64](size)
	rows, columns := make([]float64, size), make([]float64, size)
	// factor scales the rows and then the columns to the largest entry 1, and reports how far the matrix is
	// from one that is singular: the reciprocal of its condition number.
	factor := func() float64 {
		clear(rows)
		clear(columns)
		for i := range rows {
			for j := range columns {
				rows[i] = math.Max(rows[i], math.Abs(matrix[i*size+j]))
			}
		}
		for i := range rows {
			for j := range columns {
				columns[j] = math.Max(columns[j], math.Abs(matrix[i*size+j]/rows[i]))
			}
		}
		if slices.Contains(rows, 0) || slices.Contains(columns, 0) {
			return 0
		}
		norm, sums := 0.0, make([]float64, size)
		if !solver.factor(func(i, j int) float64 {
			v := matrix[i*size+j] / rows[i] / columns[j]
			sums[j] += math.Abs(v)
			return v
		}) {
			return 0
		}
		for _, v := range sums {
			norm = math.Max(norm, v)
		}
		return 1 / (norm * inverseNorm(solver))
	}
	correction := func() []float64 {
		d := make([]float64, size)
		for i := range d {
			d[i] = equations[i] / rows[i]
		}
		solver.solve(d)
		for i := range d {
			d[i] /= columns[i]
		}
		return d
	}
	// length is the size of a correction, relative to the values.
	length := func(d []float64, states [][]float64) float64 {
		largest := 0.0
		for i := 0; i < n; i++ {
			scale := 1.0
			for k := range states {
				scale = math.Max(scale, math.Abs(states[k][i]))
			}
			for k := range states {
				largest = math.Max(largest, math.Abs(d[k*n+i])/scale)
			}
		}
		return largest
	}

	now := make([][]float64, m)
	for i := range now {
		now[i] = slices.Clone(states[i])
	}
	if !evaluate(now) {
		return nil, growth, ErrNotFound
	}
	// Below this the matrix cannot be told from a singular one: its entries have errors of a few tolerances.
	singular := math.Min(1e-3, 100*r.tolerance)
	before := math.Inf(1)
	for iteration := 0; iteration < shootingIterations && r.work <= shootingMostWork; iteration++ {
		distance := factor()
		if distance < singular {
			if growth > shootingGrowth && m < shootingMostPieces {
				return nil, growth, errSensitive
			}
			return nil, growth, ErrNotDetermined
		}
		d := correction()
		step := length(d, now)
		if step <= 20*r.tolerance || step < 1e-5 && step > before/4 {
			for k := range now {
				for i := range now[k] {
					now[k][i] -= d[k*n+i]
				}
			}
			return now, growth, nil
		}
		before = step
		// The correction is halved until the next one, with the same matrix, is smaller. That test does not
		// depend on the units of the equations.
		accepted := false
		for damping := 1.0; damping > 1e-4; damping /= 2 {
			next := make([][]float64, m)
			for k := range now {
				next[k] = slices.Clone(now[k])
				for i := range next[k] {
					next[k][i] -= damping * d[k*n+i]
				}
			}
			if !evaluate(next) {
				if r.work > shootingMostWork {
					break
				}
				continue
			}
			if length(correction(), now) <= (1-damping/2)*step {
				now, accepted = next, true
				break
			}
		}
		if !accepted {
			return nil, growth, ErrNotFound
		}
	}
	return nil, growth, ErrNotFound
}

// connect solves the pieces between the nodes from their values, and continues the solution to the ends of
// the interval.
func (r *run) connect(nodes []float64, states [][]float64) (*trajectory, error) {
	out := &trajectory{}
	add := func(from int, to float64) *Path {
		p := r.system.integrate(nodes[from], states[from], to, r.tolerance, r.longest, r.stiff)
		out.paths = append(out.paths, p)
		return p
	}
	if nodes[0] > r.A {
		add(0, r.A)
	}
	for k := 0; k+1 < len(nodes); k++ {
		if p := add(k, nodes[k+1]); p.Stop != nil {
			return nil, ErrNotFound
		}
	}
	if last := len(nodes) - 1; nodes[last] < r.B {
		add(last, r.B)
	}
	return out, nil
}
