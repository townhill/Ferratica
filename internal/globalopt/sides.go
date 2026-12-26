package globalopt

import (
	"math"
	"slices"

	"ferratica/internal/interval"
)

// Sides of borders that meet. A choice of one side for each of them can be empty: no point has x > 0 and -x > 0. The function that the
// cases give there is no part of f, and its value is no limit of values of f.

// reach is what is known about the points of the set near x on given sides of the borders through x.
type reach int

const (
	unknown   reach = iota
	reached         // some are as near to x as you like
	bordering       // there are none, but those on the borders themselves have the value of these sides
	empty           // there are none
)

// inward is the shortest d with dot(rows[j], d) >= by[j] for all j, and with = where equal says so. When there is none, d is nil and the
// weights prove it, up to rounding errors: sum(weights[j]*rows[j]) = 0 and sum(weights[j]*by[j]) = 1, where only those of the equations
// can be negative. This is the least distance problem of Lawson and Hanson, Solving Least Squares Problems, chapter 23.
func inward(rows [][]float64, by []float64, equal []bool, n int) (d, weights []float64) {
	longest, count := 0.0, len(rows)
	length := make([]float64, count)
	for j, row := range rows {
		if length[j] = math.Sqrt(dot(row, row)); length[j] == 0 {
			length[j] = 1
		}
		longest = math.Max(longest, math.Abs(by[j])/length[j])
	}
	if longest == 0 {
		return make([]float64, n), nil
	}
	columns, low, high := make([][]float64, count), make([]float64, count), make([]float64, count)
	for j, row := range rows {
		columns[j] = make([]float64, n+1)
		for k, a := range row {
			columns[j][k] = a / length[j]
		}
		columns[j][n] = by[j] / length[j] / longest
		if high[j] = math.Inf(1); equal[j] {
			low[j] = math.Inf(-1)
		}
	}
	rest := make([]float64, n+1)
	rest[n] = -1
	weights = leastSquares(columns, rest, make([]float64, count), low, high)
	clear(rest)
	rest[n] = -1
	for j, w := range weights {
		subtractScaled(rest, columns[j], -w)
	}
	if room := dot(rest, rest); room > 1e-12 {
		d = rest[:n]
		for k := range d {
			d[k] *= longest / room
		}
		return d, nil
	}
	for j := range weights {
		weights[j] /= length[j] * longest
	}
	return nil, weights
}

// reaches looks for points of the set near x on the sides of the borders that s.bend.Side has, and on the borders in on. x lies on all of
// them. For an empty side, tight are those of borders on which all points lie that are on none of the wrong sides, as x = 0 for x >= 0
// and -x >= 0.
func (s *solver) reaches(x []float64, borders, on []int, size []float64) (found reach, tight []int) {
	v := s.at(x, 1)
	if !v.ok {
		return unknown, nil
	}
	n := len(x)
	// The conditions that count at x, as numbers that are to be positive, or 0 for an equation.
	var rows [][]float64
	var by []float64
	var equal []bool
	add := func(g []float64, sign, least float64, equation bool) {
		row := make([]float64, n)
		subtractScaled(row, g, -sign)
		rows, by, equal = append(rows, row), append(by, least), append(equal, equation)
	}
	slope := func(i int) []float64 {
		g := make([]float64, n)
		for k, d := range s.bend.Gradient[i] {
			g[k] = middle(d)
		}
		return g
	}
	for _, i := range borders {
		add(slope(i), float64(s.bend.Side[i]), size[i], false)
	}
	for _, i := range on {
		add(slope(i), 1, 0, true)
	}
	var conditions []int
	scale := make([]float64, len(v.c))
	for i, c := range v.c {
		scale[i] = 1e-6
		for k, g := range v.g[i+1] {
			scale[i] = math.Max(scale[i], math.Abs(g)*(1+math.Abs(x[k])))
		}
		if math.Abs(c) <= 1e-7*scale[i] {
			conditions = append(conditions, i)
			add(v.g[i+1], -1, 0, i >= s.Inequalities)
		}
	}
	type end struct {
		k    int
		at   float64
		sign float64
	}
	var ends []end
	for k := range x {
		unit := make([]float64, n)
		unit[k] = 1
		if x[k] <= s.Inner[k].Lo {
			ends = append(ends, end{k, s.Inner[k].Lo, 1})
			add(unit, 1, 0, false)
		}
		if x[k] >= s.Inner[k].Hi {
			ends = append(ends, end{k, s.Inner[k].Hi, -1})
			add(unit, -1, 0, false)
		}
	}
	// numbers are those of the rows at another point.
	numbers := func(at []float64) ([]float64, bool) {
		v := s.at(at, 0)
		if !v.ok {
			return nil, false
		}
		var out []float64
		for _, i := range borders {
			out = append(out, float64(s.bend.Side[i])*s.bend.Z[i].Mid())
		}
		for _, i := range on {
			out = append(out, s.bend.Z[i].Mid())
		}
		for _, i := range conditions {
			out = append(out, -v.c[i])
		}
		for _, e := range ends {
			out = append(out, e.sign*(at[e.k]-e.at))
		}
		return out, true
	}
	here, ok := numbers(x)
	if !ok {
		return unknown, nil
	}
	first := len(borders) + len(on) // of the conditions
	along := func(d []float64, exact bool) bool {
		for t := 1e-3; t > 1e-11; t /= 10 {
			at := make([]float64, n)
			for k := range at {
				at[k] = x[k] + t*d[k]
			}
			now, ok := numbers(at)
			for j := range now {
				rounding := 1e-14
				switch {
				case j < len(borders):
					ok = ok && now[j] > 0
					continue
				case j < first:
					rounding *= size[on[j-len(borders)]]
				case j < first+len(conditions):
					rounding *= scale[conditions[j-first]]
				}
				switch {
				case exact:
					ok = ok && now[j] >= -rounding && (!equal[j] || now[j] <= rounding)
				case !equal[j]:
					ok = ok && now[j] >= here[j]
				}
			}
			if ok {
				return true
			}
		}
		return false
	}
	// A direction into the inside of all conditions leads to such points, whatever their curvature is.
	inside := make([]float64, len(by))
	copy(inside, by)
	for j, i := range conditions {
		if i < s.Inequalities {
			inside[first+j] = 0.1 * scale[i]
		}
	}
	if d, _ := inward(rows, inside, equal, n); d != nil && along(d, false) {
		return reached, nil
	}
	d, weights := inward(rows, by, equal, n)
	if d != nil {
		if along(d, true) {
			return reached, nil
		}
		return unknown, nil
	}
	// The numbers of a point on these sides, with the weights, have a sum above 0. To the first order that sum is 0 everywhere. Is it never
	// above 0 for the functions themselves, as when they are linear?
	seen := 0
	for i := range 24 {
		at, radius := make([]float64, n), []float64{1e-1, 1e-2, 1e-4}[i%3]
		for k := range at {
			at[k] = x[k] + radius*(2*s.uniform()-1)*(1+math.Abs(x[k]))
		}
		there, ok := numbers(at)
		if !ok {
			continue
		}
		seen++
		sum, terms := 0.0, 0.0
		for j, w := range weights {
			sum += w * (there[j] - here[j])
			terms += math.Abs(w * there[j])
		}
		if sum > 1e-12*terms {
			return unknown, nil
		}
	}
	if seen < 12 {
		return unknown, nil
	}
	for j, i := range borders {
		if weights[j]*size[i] > 1e-9 {
			tight = append(tight, i)
		}
	}
	return empty, tight
}

// sides is one choice of a side for each border through a point, with the values there. Bit j of the number is set for z < 0 at border j.
type sides struct {
	number    int
	at        *sample
	violation float64
	found     reach
}

// choose sets the sides.
func (s *solver) choose(number int, borders []int) {
	for j, i := range borders {
		s.bend.Side[i] = 1 - 2*(number>>j&1)
	}
}

// look finds out whether the function has the values on these sides near x, or on the borders at x.
func (s *solver) look(x []float64, c *sides, borders []int, size []float64) reach {
	if c.found != unknown || !c.at.ok {
		return c.found
	}
	s.choose(c.number, borders)
	found, tight := s.reaches(x, borders, nil, size)
	var on []int
	rest := slices.Clone(borders)
	for found == empty && len(tight) > 0 {
		// On these borders, are there points on the sides of the others?
		for _, i := range tight {
			s.bend.Side[i] = interval.OnBorder
			rest = slices.DeleteFunc(rest, func(k int) bool { return k == i })
		}
		on = append(on, tight...)
		if len(rest) == 0 {
			break
		}
		found, tight = s.reaches(x, rest, on, size)
	}
	switch {
	case len(on) == 0:
	case found == unknown && len(rest) > 0:
	case (found == reached || len(rest) == 0) && s.has(x, c.at.f):
		found = bordering
	default:
		found = empty
	}
	c.found = found
	return found
}
