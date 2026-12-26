package globalopt

import (
	"math"

	"ferratica/internal/interval"
)

// THE LOWER BOUNDS for f on the points of the set in a box X, the largest of three:
//
//   - the lower end of the range of f by interval arithmetic;
//   - the mean value form L(x) + grad L(X)*(X - x) (A. Neumaier, Interval Methods for Systems of Equations, 1990, section 2.3), and
//   - the Taylor form L(x) + grad L(x)*d + 1/2 d'*L''(X)*d for d in X - x,
//
// where L is f plus terms that are at most 0 on the set, so that L <= f there:
//
//   - m*h + q*h^2 for an equation h = 0, with any m and any q;
//   - m*g + q*g^2 for an inequality g <= 0, with m >= 0 and 0 <= q <= m/|G|, where G is the lower end of g on X: for G <= g
//     <= 0 it is g*(m + q*g) with m + q*g >= 0.
//
// With the multipliers m of a local minimum x the gradient of L is 0 there, and the squares make L convex across the edges
// that are tight. So near a minimum that satisfies the usual second-order condition the Taylor form is L(x) up to rounding on
// a box that need not be small, and no crowd of tiny boxes gathers around it.
//
// THE QUADRATIC FORM. Where x is at an end of X and the slope b points inward, b*d >= b*d^2/w for the width w, so the linear
// term is traded for a square. With d = w*s, |s| <= 1, the matrix of the form is a middle matrix M and a radius R, and
// all its eigenvalues are at least e = (least of M) - (largest row sum of R). For e > 0 a variable with slope b contributes at least
// -(b*w)^2/(2*e).

// exact is what is proved about f and the conditions at one point.
type exact struct {
	ok bool
	v  []interval.Interval
	g  [][]interval.Interval
}

func (s *solver) exactly(x []float64) *exact {
	box := make([]interval.Interval, len(x))
	for k := range x {
		box[k] = interval.Point(x[k])
	}
	values := s.thin.Evaluate(box, 1)
	out := &exact{ok: true}
	for i := range values {
		if !values[i].Lipschitz || !values[i].Range.Finite() {
			return &exact{}
		}
		out.v = append(out.v, values[i].Range)
		out.g = append(out.g, append([]interval.Interval(nil), values[i].Gradient...))
	}
	return out
}

var minusInfinity = math.Inf(-1)

// bounds gives the mean value form and the Taylor form at x0 with the multipliers m. Where L has positive curvature on the
// whole box, every point of the set in it with f <= upper is within reach of x0, relative to the width of the box in each
// variable; otherwise reach is infinite.
func (s *solver) bounds(box []interval.Interval, v []interval.Value, x0 []float64, p *exact, m []float64) (lower, reach float64) {
	lower = minusInfinity
	if !p.ok || !v[0].Lipschitz {
		return lower, math.Inf(1)
	}
	n := s.Variables
	d := make([]interval.Interval, n)
	width := make([]float64, n)
	for k := range d {
		d[k] = interval.Sub(box[k], interval.Point(x0[k]))
		width[k] = d[k].Magnitude()
	}
	usable := func(i int) bool { return m[i] > 0 || i >= s.Inequalities && m[i] != 0 }

	// The mean value form.
	sum := p.v[0]
	for i := range m {
		if usable(i) && v[i+1].Lipschitz {
			sum = interval.Add(sum, interval.Mul(interval.Point(m[i]), p.v[i+1]))
		}
	}
	for k := range n {
		if width[k] == 0 {
			continue
		}
		g := v[0].Gradient[k]
		for i := range m {
			if usable(i) && v[i+1].Lipschitz {
				g = interval.Add(g, interval.Mul(interval.Point(m[i]), v[i+1].Gradient[k]))
			}
		}
		sum = interval.Add(sum, interval.Mul(g, d[k]))
	}
	if !sum.IsEmpty() {
		lower = sum.Lo
	}
	if !v[0].Smooth {
		return lower, math.Inf(1)
	}

	low, reach := s.taylor(v, d, width, p, m, true)
	lower = math.Max(lower, low)
	if len(m) > 0 && math.IsInf(reach, 1) {
		// Without the squares, L is flat where f and a condition have the same level lines.
		low, reach = s.taylor(v, d, width, p, m, false)
		lower = math.Max(lower, low)
	}
	return lower, reach
}

// taylor is the Taylor form, with the squares of the conditions or without them.
func (s *solver) taylor(v []interval.Value, d []interval.Interval, width []float64, p *exact, m []float64, squares bool) (lower, reach float64) {
	n := s.Variables
	lower, reach = minusInfinity, math.Inf(1)
	// The variables that have a width.
	var free []int
	for k := range n {
		if width[k] > 0 {
			free = append(free, k)
		}
	}
	size := len(free)
	base := p.v[0]
	slope := make([]interval.Interval, size)
	second := make([]interval.Interval, size*size)
	curvature := 0.0
	for i, k := range free {
		slope[i] = p.g[0][k]
		for j, l := range free {
			h := v[0].SecondDerivative(k, l)
			second[i*size+j] = h
			curvature = math.Max(curvature, h.Magnitude()*width[k]*width[l])
		}
	}
	for c, mc := range m {
		g := &v[c+1]
		equation := c >= s.Inequalities
		if !g.Smooth || !equation && mc <= 0 {
			continue
		}
		square := 0.0
		for _, k := range free {
			t := p.g[c+1][k].Mid() * width[k]
			square += t * t
		}
		q := 0.0
		if square > 0 && squares {
			q = 10 * curvature / square
			if mc != 0 {
				q = math.Max(q, 1e-3*math.Abs(mc)/math.Sqrt(square))
			}
		}
		if !equation && g.Range.Lo < 0 {
			q = math.Min(q, mc/-g.Range.Lo*(1-1e-12))
		}
		if q-q != 0 {
			q = 0
		}
		twice := interval.Point(2 * q)
		at := p.v[c+1]
		base = interval.Add(base, interval.Add(interval.Mul(interval.Point(mc), at), interval.Mul(interval.Point(q), interval.Sqr(at))))
		factor := interval.Add(interval.Point(mc), interval.Mul(twice, at))
		over := interval.Add(interval.Point(mc), interval.Mul(twice, g.Range))
		for i, k := range free {
			slope[i] = interval.Add(slope[i], interval.Mul(factor, p.g[c+1][k]))
			for j, l := range free {
				product := interval.Mul(g.Gradient[k], g.Gradient[l])
				if k == l {
					product = interval.Sqr(g.Gradient[k])
				}
				second[i*size+j] = interval.Add(second[i*size+j], interval.Add(interval.Mul(over, g.SecondDerivative(k, l)), interval.Mul(twice, product)))
			}
		}
	}
	for i, k := range free {
		switch {
		case d[k].Lo == 0 && slope[i].Lo > 0:
			second[i*size+i] = interval.Add(second[i*size+i], interval.Point(2*slope[i].Lo/width[k]*(1-1e-14)))
			slope[i] = interval.Interval{}
		case d[k].Hi == 0 && slope[i].Hi < 0:
			second[i*size+i] = interval.Add(second[i*size+i], interval.Point(-2*slope[i].Hi/width[k]*(1-1e-14)))
			slope[i] = interval.Interval{}
		}
	}
	middle, radius := newMatrix(size), 0.0
	for i, k := range free {
		row := 0.0
		for j, l := range free {
			h := second[i*size+j]
			if !h.Finite() {
				return lower, reach
			}
			// The same number on both sides of the diagonal.
			c := (h.Mid() + second[j*size+i].Mid()) / 2 * width[k] * width[l]
			middle.set(i, j, c)
			row += math.Max(h.Hi*width[k]*width[l]-c, c-h.Lo*width[k]*width[l]) + 4e-16*h.Magnitude()*width[k]*width[l]
		}
		radius = math.Max(radius, row*(1+1e-14))
	}
	least := middle.certifiedBelow() - radius
	least -= math.Abs(least) * 1e-15
	if least-least != 0 {
		return lower, reach
	}
	total, dips := base, 0.0
	for i, k := range free {
		term := interval.Mul(slope[i], d[k])
		if least > 0 {
			bw := interval.Mul(interval.Point(slope[i].Magnitude()), interval.Point(width[k]))
			dip := interval.Neg(interval.Div(interval.Sqr(bw), interval.Point(2*least)))
			total = interval.Add(total, interval.Point(math.Max(dip.Lo, term.Lo)))
			dips -= dip.Lo
		} else {
			total = interval.Add(total, interval.Add(interval.Point(term.Lo), interval.Point(least/2)))
		}
	}
	if !total.IsEmpty() {
		lower = math.Max(lower, total.Lo)
	}
	if least > 0 {
		// L >= base - dips + (least/2)*|s - s0|^2 with |s0| <= sqrt(2*dips/least), for the vertex s0.
		reach = math.Sqrt(2*dips/least) + math.Sqrt(2*math.Max(0, s.upper-base.Lo+dips)/least)
	}
	return lower, reach
}

// multipliers are those for which the gradient of L at a point is smallest, by least squares over the variables that are not at an end
// of the box of the problem.
func (s *solver) multipliers(box []interval.Interval, v []interval.Value, p *exact) []float64 {
	m := make([]float64, s.Inequalities+s.Equations)
	if len(m) == 0 || !p.ok {
		return m
	}
	var rows, free []int
	for i := range m {
		if i >= s.Inequalities || v[i+1].Range.Hi >= 0 {
			rows = append(rows, i)
		}
	}
	for k := range box {
		if box[k].Lo > s.Outer[k].Lo && box[k].Hi < s.Outer[k].Hi && !box[k].IsPoint() {
			free = append(free, k)
		}
	}
	for range 3 {
		if len(rows) == 0 || len(free) == 0 {
			return m
		}
		a, b := newMatrix(len(rows)), make([]float64, len(rows))
		for i, r := range rows {
			for _, k := range free {
				b[i] -= finite(p.g[r+1][k].Mid() * p.g[0][k].Mid())
				for j, q := range rows {
					a.add(i, j, finite(p.g[r+1][k].Mid()*p.g[q+1][k].Mid()))
				}
			}
		}
		l, ok := a.cholesky(1e-12 * a.largest())
		if !ok {
			return m
		}
		z := l.solveCholesky(b)
		clear(m)
		var kept []int
		for i, r := range rows {
			if r >= s.Inequalities || z[i] > 0 {
				m[r] = finite(z[i])
				kept = append(kept, r)
			}
		}
		if len(kept) == len(rows) {
			break
		}
		rows = kept
	}
	return m
}
