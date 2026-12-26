package globalopt

import (
	"math"
	"slices"

	"ferratica/internal/interval"
)

// certify proves that a point of the set lies near the minimum and takes over the value that it does not exceed.
//
// A tight inequality is 0 at the minimum up to rounding, so a point a little inside is tried: one where the tight ones are -t,
// for growing t.
func (s *solver) certify(m *minimum) {
	if m.away || m.violation > feasibleEnough {
		return
	}
	for t := -1.0; t < 1e-6; {
		x := m.x // the point itself first
		if t >= 0 {
			x = s.inside(m, t)
			t = math.Max(1e-16, t*8)
		} else {
			t = 0
		}
		if x == nil {
			return
		}
		if upper, ok := s.witness(x); ok {
			m.upper = upper
			if upper < s.upper {
				s.upper, s.best = upper, m
			}
			return
		}
		if s.Inequalities+s.Equations == 0 {
			return
		}
	}
}

// inside solves tight = -t (relative to the size of its slope) and h = 0 near the minimum, by the least change of the variables.
func (s *solver) inside(m *minimum, t float64) []float64 {
	x := slices.Clone(m.x)
	if s.Inequalities+s.Equations == 0 {
		return x
	}
	var rows []int
	for i, tight := range m.tight {
		if tight {
			rows = append(rows, i)
		}
	}
	for i := range s.Equations {
		rows = append(rows, s.Inequalities+i)
	}
	if len(rows) == 0 {
		return x
	}
	for range 4 {
		v := s.at(x, 1)
		if !v.ok {
			return nil
		}
		var free []int
		for k := range x {
			if x[k] > s.Inner[k].Lo && x[k] < s.Inner[k].Hi {
				free = append(free, k)
			}
		}
		if len(free) < len(rows) {
			free = free[:0]
			for k := range x {
				free = append(free, k)
			}
		}
		// J*J' z = r, d = J' z
		a, r := newMatrix(len(rows)), make([]float64, len(rows))
		for i, p := range rows {
			slope := 0.0
			for _, k := range free {
				slope = math.Max(slope, math.Abs(v.g[p+1][k])*(1+math.Abs(x[k])))
				for j, q := range rows {
					a.add(i, j, v.g[p+1][k]*v.g[q+1][k])
				}
			}
			r[i] = -v.c[p]
			if p < s.Inequalities {
				r[i] -= t * slope
			}
		}
		l, ok := a.cholesky(0)
		for shift := 1e-14 * a.largest(); !ok && shift > 0 && shift < math.Inf(1); shift *= 10 {
			l, ok = a.cholesky(shift)
		}
		if !ok {
			return nil
		}
		z := l.solveCholesky(r)
		for i, p := range rows {
			for _, k := range free {
				x[k] += z[i] * v.g[p+1][k]
			}
		}
		s.clamp(x)
		if slices.ContainsFunc(x, func(v float64) bool { return v-v != 0 }) {
			return nil
		}
	}
	return x
}

// witness proves that the set has a point at x or, for equations, very near, and gives a number that f does not exceed there.
//
// With m equations, all variables but m keep their values in x. For the others the operator of Krawczyk
//
//	K(X) = x - Y*h(x) + (1 - Y*h'(X))*(X - x)
//
// maps the box X into its inside for some matrix Y. Then h has exactly one zero in X (Neumaier, Interval Methods for Systems of
// Equations, Theorem 5.1.8 (iii), p. 177, for the Lipschitz matrix h'(X)).
func (s *solver) witness(x []float64) (float64, bool) {
	n, m := s.Variables, s.Equations
	box := make([]interval.Interval, n)
	for k := range x {
		box[k] = interval.Point(x[k])
	}
	if m > 0 {
		solved := false
		for size := 1e-15; size < 1e-7 && !solved; size *= 16 {
			solved = s.krawczyk(x, box, size)
		}
		if !solved {
			return 0, false
		}
	}
	v := s.thin.Evaluate(box, 0)
	for i := range s.Inequalities {
		g := v[i+1]
		if !g.Total || g.Range.Hi > 0 || len(s.StrictInequality) > 0 && s.StrictInequality[i] && g.Range.Hi == 0 {
			return 0, false
		}
	}
	for k := range box {
		if !box[k].Inside(s.Inner[k]) {
			return 0, false
		}
	}
	if !v[0].Total || !v[0].Range.Finite() {
		return 0, false
	}
	return v[0].Range.Hi, true
}

func (s *solver) krawczyk(x []float64, box []interval.Interval, size float64) bool {
	n, m := s.Variables, s.Equations
	first := 1 + s.Inequalities
	for k := range x {
		box[k] = interval.Point(x[k])
	}
	v := s.thin.Evaluate(box, 1)
	h := make([]interval.Interval, m)
	j := make([][]float64, m)
	for i := range m {
		if !v[first+i].Lipschitz {
			return false
		}
		h[i] = v[first+i].Range
		j[i] = make([]float64, n)
		for k := range n {
			j[i][k] = finite(v[first+i].Gradient[k].Mid())
		}
	}
	// The variables with the largest pivots, those with room on both sides first.
	work := make([][]float64, m)
	for i := range work {
		work[i] = slices.Clone(j[i])
	}
	var chosen []int
	for i := range m {
		best, bestRow, most := -1, -1, 0.0
		for k := range n {
			if slices.Contains(chosen, k) {
				continue
			}
			weight := 1 + math.Abs(x[k])
			if x[k] <= s.Inner[k].Lo || x[k] >= s.Inner[k].Hi {
				weight *= 1e-6
			}
			for row := i; row < m; row++ {
				if p := math.Abs(work[row][k]) * weight; p > most {
					best, bestRow, most = k, row, p
				}
			}
		}
		if best < 0 {
			return false
		}
		work[i], work[bestRow] = work[bestRow], work[i]
		for row := i + 1; row < m; row++ {
			f := work[row][best] / work[i][best]
			for k := range n {
				work[row][k] -= f * work[i][k]
			}
		}
		chosen = append(chosen, best)
	}
	inverse := make([][]float64, m) // Y
	for c := range m {
		a, b := newMatrix(m), make([]float64, m)
		for r := range m {
			for q, k := range chosen {
				a.set(r, q, j[r][k])
			}
		}
		b[c] = 1
		column, ok := a.solve(b)
		if !ok {
			return false
		}
		inverse[c] = column
	}
	step := make([]interval.Interval, m) // -Y*h(x)
	for q := range m {
		for i := range m {
			step[q] = interval.Sub(step[q], interval.Mul(interval.Point(inverse[i][q]), h[i]))
		}
	}
	for q, k := range chosen {
		r := 2*step[q].Magnitude() + size*(1+math.Abs(x[k]))
		box[k] = interval.Interval{Lo: x[k] - r, Hi: x[k] + r}
	}
	v = s.thin.Evaluate(box, 1)
	for i := range m {
		if !v[first+i].Lipschitz {
			return false
		}
	}
	for q, k := range chosen {
		image := interval.Add(interval.Point(x[k]), step[q])
		norm := 0.0
		for p, l := range chosen {
			entry := interval.Interval{}
			if p == q {
				entry = interval.Point(1)
			}
			for i := range m {
				entry = interval.Sub(entry, interval.Mul(interval.Point(inverse[i][q]), v[first+i].Gradient[l]))
			}
			norm += entry.Magnitude()
			image = interval.Add(image, interval.Mul(entry, interval.Sub(box[l], interval.Point(x[l]))))
		}
		if !(norm < 0.99) || !(image.Lo > box[k].Lo && image.Hi < box[k].Hi) {
			return false
		}
	}
	return true
}
