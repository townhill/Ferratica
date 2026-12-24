package curvefit

import (
	"math"
	"math/bits"
	"slices"
)

// The search for starting values. Parameters that enter linearly together, a and c of a*sin(w*x + p) + c, are
// not searched for: for given w and p their best values are the solution of a linear least-squares problem
// (the variable projection of Golub and Pereyra, "The Differentiation of Pseudo-Inverses and Nonlinear Least
// Squares Problems Whose Variables Separate", 1973). The others take trial values of the sizes that
// scales.go gives. The best trials, from places apart, are then improved by the Levenberg-Marquardt method,
// and those that come out lowest are settled. Everything is deterministic: the same problem has the same result.

const (
	trialsPerCell = 8
	leastTrials   = 3000
	mostTrials    = 40000
	// screenPoints is how many of the points the trials use when there are more.
	screenPoints = 160
	chosenTrials = 24
	refineLimit  = 80
	settledMost  = 6
)

// separable gives the parameters that enter linearly together, and the others. Two of them that a derivative
// ties together, the a and b of a*b*x, cannot both be in the first list.
func (m *model) separable(fixed map[string]float64) (linear, others []int) {
	p := len(m.Parameters)
	tied := make([]uint, p) // as sets of bits
	var candidates uint
	for j := range p {
		for k := range p {
			if m.contains[j][k] || m.contains[k][j] {
				tied[j] |= 1 << k
			}
		}
		if _, given := fixed[m.Parameters[j]]; !given && tied[j]&(1<<j) == 0 && j < bits.UintSize {
			candidates |= 1 << j
		}
	}
	// The largest set without ties: all sets for a few parameters, or else one after the other.
	var best uint
	independent := func(set uint) bool {
		for j := range p {
			if set>>j&1 == 1 && tied[j]&set != 0 {
				return false
			}
		}
		return true
	}
	if p <= 12 {
		for set := uint(0); set < 1<<p; set++ {
			if set&^candidates == 0 && bits.OnesCount(set) > bits.OnesCount(best) && independent(set) {
				best = set
			}
		}
	} else {
		for j := range min(p, bits.UintSize) {
			if with := best | 1<<j; candidates>>j&1 == 1 && independent(with) {
				best = with
			}
		}
	}
	for j := range p {
		if j < bits.UintSize && best>>j&1 == 1 {
			linear = append(linear, j)
		} else {
			others = append(others, j)
		}
	}
	return linear, others
}

// subset is the model with at most n of its points: one from each of n runs of neighbours in the order of
// the first variable, at a place in the run that varies, so that no frequency looks like another one because
// the points left are evenly spaced.
func (m *model) subset(n int) *model {
	if len(m.y) <= n {
		return m
	}
	order := make([]int, len(m.y))
	for i := range order {
		order[i] = i
	}
	if len(m.Vars) > 0 {
		slices.SortStableFunc(order, func(a, b int) int {
			switch d := m.x[a][0] - m.x[b][0]; {
			case d < 0:
				return -1
			case d > 0:
				return 1
			}
			return 0
		})
	}
	part := *m
	part.x, part.y, part.w, part.row, part.kept = nil, nil, nil, nil, nil
	for i := range n {
		from, to := i*len(order)/n, (i+1)*len(order)/n
		at := order[from+int(quasiRandom(i, 0, 1)*float64(to-from))]
		part.x, part.y, part.w = append(part.x, m.x[at]), append(part.y, m.y[at]), append(part.w, m.w[at])
		part.row, part.kept = append(part.row, m.row[at]), append(part.kept, m.kept[at])
	}
	return &part
}

// quasiRandom is coordinate j of point i of a sequence that fills the unit cube of d dimensions evenly: the
// multiples of powers of 1/g modulo 1, with g the root of g^(d+1) = g + 1.
func quasiRandom(i, j, d int) float64 {
	g := 1.5
	for range 60 {
		g = math.Pow(1+g, 1/float64(d+1))
	}
	_, v := math.Modf(0.5 + float64(i+1)*math.Pow(g, -float64(j+1)))
	return v
}

type trial struct {
	place []float64 // in the unit cube
	theta []float64
	sum   float64
}

// search looks for minima from starting values of its own, except for the parameters in fixed, whose values
// are given. The minima are sorted, the best first, with those that are equally good in the order of
// plainer. failure is set when there is none, or when the search went to a smaller sum of squares than that
// of any minimum without coming to an end there: what is best is then not known.
func (m *model) search(fixed map[string]float64, second secondsOf) (found []*minimum, failure *Declined) {
	screen := m.subset(screenPoints)
	trials, radius := screen.trials(fixed)
	if len(trials) == 0 {
		return nil, declined("no trial value of the parameters gives the model a finite real value at every point: give starting values")
	}
	slices.SortStableFunc(trials, func(a, b trial) int {
		switch {
		case a.sum < b.sum:
			return -1
		case a.sum > b.sum:
			return 1
		}
		return 0
	})
	var chosen []trial
	for _, t := range trials {
		near := slices.ContainsFunc(chosen, func(c trial) bool {
			for d := range t.place {
				if math.Abs(c.place[d]-t.place[d]) > radius[d] {
					return false
				}
			}
			return true
		})
		if !near {
			if chosen = append(chosen, t); len(chosen) == chosenTrials {
				break
			}
		}
	}

	improve := func(on *model, from []*minimum, most int) []*minimum {
		var out []*minimum
		for _, c := range from {
			sum, iterations, bad := on.levenberg(c.theta, refineLimit)
			c.sum, c.iterations = sum, c.iterations+iterations
			if bad >= 0 || slices.ContainsFunc(out, func(o *minimum) bool { return samePlace(o.theta, c.theta) }) {
				continue
			}
			out = append(out, c)
		}
		slices.SortStableFunc(out, func(a, b *minimum) int {
			switch {
			case a.sum < b.sum:
				return -1
			case a.sum > b.sum:
				return 1
			}
			return 0
		})
		return out[:min(len(out), most)]
	}
	starts := make([]*minimum, len(chosen))
	for i, t := range chosen {
		starts[i] = &minimum{start: slices.Clone(t.theta), theta: t.theta}
	}
	ends := improve(screen, starts, 2*settledMost)
	if screen != m {
		ends = improve(m, ends, 2*settledMost)
	}
	if len(ends) == 0 {
		return nil, declined("the model or its derivatives have no finite real value at some point for every trial value of the parameters: give starting values")
	}

	lowest := ends[0].sum
	var lost *Declined
	lostSum := math.Inf(1)
	for i, e := range ends {
		// Those that are clearly higher are other minima, which are of interest only when nothing else settles.
		if i >= settledMost || len(found) > 0 && e.sum > lowest*(1+1e-3)+1e-12*m.size2() {
			break
		}
		low, why := m.settle(e.theta, second)
		if why != nil {
			why.Start, why.Iterations = e.start, why.Iterations+e.iterations
			if e.sum < lostSum {
				lost, lostSum = why, e.sum
			}
			continue
		}
		low.start, low.iterations = e.start, low.iterations+e.iterations
		if !slices.ContainsFunc(found, func(o *minimum) bool { return samePlace(o.theta, low.theta) }) {
			found = append(found, low)
		}
	}
	slices.SortStableFunc(found, func(a, b *minimum) int {
		switch {
		case m.better(a.sum, b.sum):
			return -1
		case m.better(b.sum, a.sum):
			return 1
		}
		return plainer(a.theta, b.theta)
	})
	switch {
	case len(found) == 0:
		return nil, lost
	case lost != nil && m.better(lostSum, found[0].sum):
		lost.Reason += ". A minimum with a larger sum of squares, " + shortNumber(found[0].sum*m.unit) + ", is at " + m.describeParameters(found[0].theta)
		return found, lost
	}
	return found, nil
}

// plainer prefers, of two equally good solutions, the one with fewer negative parameters and then the one
// with smaller numbers: 2.5*sin(1.7*x + 0.6) to -2.5*sin(1.7*x + 3.74).
func plainer(a, b []float64) int {
	measure := func(theta []float64) (negative int, size float64) {
		for _, v := range theta {
			if v < 0 {
				negative++
			}
			size += math.Abs(v)
		}
		return negative, size
	}
	na, sa := measure(a)
	nb, sb := measure(b)
	switch {
	case na != nb:
		return na - nb
	case sa < sb*(1-1e-9):
		return -1
	case sb < sa*(1-1e-9):
		return 1
	}
	return slices.Compare(b, a)
}

// trials evaluates the trial values. radius is how near to each other two of them may be in each
// coordinate and still count as one place.
func (m *model) trials(fixed map[string]float64) (out []trial, radius []float64) {
	linear, others := m.separable(fixed)
	lengths := make([]length, len(m.Vars)+1)
	for k := range m.Vars {
		column := make([]float64, len(m.x))
		for i := range m.x {
			column[i] = m.x[i][k]
		}
		lengths[k] = lengthsOf(column)
	}
	lengths[len(m.Vars)] = lengthsOf(m.y)
	roles := rolesOf(m.Model, m.Vars, m.Parameters)

	var free []int
	var samplers []sampler
	theta := make([]float64, len(m.Parameters))
	wanted := leastTrials
	for _, j := range others {
		if v, given := fixed[m.Parameters[j]]; given {
			theta[j] = v
			continue
		}
		s := samplerOf(roles[j], lengths)
		free, samplers = append(free, j), append(samplers, s)
		radius = append(radius, 0.5/float64(s.cells))
		wanted = max(wanted, trialsPerCell*s.cells)
	}
	wanted = min(wanted, mostTrials)
	if m.slow {
		wanted = min(wanted, leastTrials/10)
	}
	if len(free) == 0 {
		wanted = 1
	}

	columns := newColumns(len(m.y), len(linear))
	r := make([]float64, len(m.y))
	step := make([]float64, len(free))
	for d := range step {
		_, step[d] = math.Modf(quasiRandom(1, d, len(free)) - quasiRandom(0, d, len(free)) + 1)
	}
	for i := range wanted {
		place := make([]float64, len(free))
		for d := range place {
			_, place[d] = math.Modf(0.5 + float64(i)*step[d])
			theta[free[d]] = samplers[d].value(place[d])
		}
		if sum, ok := m.project(theta, linear, columns, r); ok {
			out = append(out, trial{place: place, theta: slices.Clone(theta), sum: sum})
		}
	}
	return out, radius
}

// project sets the parameters in linear to their best values for the others, and gives the sum of squares.
// A column that depends on those before it is left out, with 0 for its parameter.
func (m *model) project(theta []float64, linear []int, columns [][]float64, r []float64) (sum float64, ok bool) {
	for _, j := range linear {
		theta[j] = 0
	}
	if m.residuals(theta, r) >= 0 {
		return 0, false
	}
	p := len(linear)
	upper := newColumns(p, p)
	c := make([]float64, p)
	for a, j := range linear {
		v := columns[a]
		size := 0.0
		for i := range m.y {
			v[i] = m.row[i] * m.df[j].Eval(m.at(i, theta))
			size += v[i] * v[i]
		}
		if math.IsNaN(size) || math.IsInf(size, 0) {
			return 0, false
		}
		for b := range a {
			s := 0.0
			for i, q := range columns[b] {
				s += q * v[i]
			}
			upper[b][a] = s
			for i, q := range columns[b] {
				v[i] -= s * q
			}
		}
		rest := norm(v)
		if rest <= 1e-7*math.Sqrt(size) {
			clear(v)
			upper[a][a] = 1
			continue
		}
		upper[a][a] = rest
		for i := range v {
			v[i] /= rest
			c[a] += v[i] * r[i]
		}
		for i := range v {
			r[i] -= c[a] * v[i]
		}
	}
	x, _ := backSubstitute(upper, c)
	for a, j := range linear {
		theta[j] = x[a]
		if math.IsNaN(x[a]) || math.IsInf(x[a], 0) {
			return 0, false
		}
	}
	return dot(r, r), true
}
