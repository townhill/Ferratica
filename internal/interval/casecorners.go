package interval

import "math"

// Borders between cases. A condition of piecewise is made of comparisons of two numbers a and b. Each pair is a corner with
// z = a - b, and the sign of z decides the comparison. For one border the function is
//
//	(1+t)/2*above + (1-t)/2*below,
//
// with t = 1 for z > 0 and t = -1 for z < 0, where above and below are its values with that sign. They hold the other borders in the
// same way. Where both agree on the border the function has a corner there, like (above+below)/2 + |z|*(above-below)/(2*z), and the
// slope t of |z| takes any number in [-1, 1].
//
// With a Radius r, t is z/(r + sqrt(z^2+r^2)). Then z*t = sqrt(z^2+r^2) - r, so that a corner is rounded off like that of |z|, without
// a hollow next to it, and a jump becomes a steep slope.

// atom is a comparison: its corner, and sign = -1 when z is b - a.
type atom struct{ corner, sign int }

// OnBorder is the Side for the case that holds on the border itself.
const OnBorder = 2

const (
	undecided = 9  // a sign: both sides count
	mostCases = 64 // more ways through the conditions of a node are too many
)

// borders are the corners of a node with cases. The same border has one corner in the whole program.
func (c *Corners) borders(p *Program, n *node) []int {
	var out []int
	var read func(i int) bool
	read = func(i int) bool {
		k := &p.nodes[i]
		switch k.op {
		case opConst:
			return k.k == Point(0) || k.k == Point(1)
		case opNot:
			return read(k.a)
		case opAnd, opOr:
			return read(k.a) && read(k.b)
		case opLess, opLessEqual, opEqual:
			if k.uses == 0 {
				return false
			}
			out = append(out, i)
			return true
		}
		return false
	}
	for i := 0; i+1 < len(n.kids); i += 2 {
		if !read(n.kids[i]) {
			return nil
		}
	}
	var at []int
	var added [][2]int
	seen := map[int]bool{}
	for _, i := range out {
		a, b := p.nodes[i].a, p.nodes[i].b
		key, sign := [2]int{a, b}, 1
		if _, ok := c.pairs[[2]int{b, a}]; ok {
			key, sign = [2]int{b, a}, -1
		}
		corner, ok := c.pairs[key]
		if !ok {
			corner = len(c.Group)
			c.pairs[key] = corner
			added = append(added, key)
			c.Group = append(c.Group, corner)
			for len(c.ends) <= corner {
				c.ends = append(c.ends, [2]int{})
			}
			c.ends[corner] = key
		}
		c.atoms[i] = atom{corner, sign}
		if !seen[corner] {
			seen[corner] = true
			at = append(at, corner)
		}
	}
	// Is the number of ways small enough?
	was := c.sign
	c.sign = make([]int, len(c.Group))
	for _, i := range at {
		c.sign[i] = undecided
	}
	if c.ways(p, n) > mostCases {
		at = nil
		c.Group, c.ends = c.Group[:len(c.Group)-len(added)], c.ends[:len(c.Group)-len(added)]
		for _, key := range added {
			delete(c.pairs, key)
		}
	}
	c.sign = was
	return at
}

// ways counts the ways through the conditions, up to a few more than mostCases.
func (c *Corners) ways(p *Program, n *node) int {
	_, split := c.choose(p, n)
	if split < 0 {
		return 1
	}
	count := 0
	for _, sign := range []int{1, -1} {
		c.sign[split] = sign
		if count += c.ways(p, n); count > mostCases {
			break
		}
	}
	c.sign[split] = undecided
	return count
}

// truth is a condition for the signs: 1, 0, or -1 when it needs that of the corner split.
func (c *Corners) truth(p *Program, i int) (value, split int) {
	n := &p.nodes[i]
	number := func(holds bool) (int, int) {
		if holds {
			return 1, -1
		}
		return 0, -1
	}
	switch n.op {
	case opConst:
		return number(n.k == Point(1))
	case opNot:
		v, split := c.truth(p, n.a)
		if v >= 0 {
			v = 1 - v
		}
		return v, split
	case opAnd, opOr:
		decides := 0
		if n.op == opOr {
			decides = 1
		}
		a, split := c.truth(p, n.a)
		b, other := c.truth(p, n.b)
		switch {
		case a == decides || b == decides:
			return decides, -1
		case a < 0:
			return -1, split
		}
		return b, other
	}
	at := c.atoms[i]
	sign := c.sign[at.corner]
	if sign == undecided {
		return -1, at.corner
	}
	switch sign *= at.sign; n.op {
	case opLess:
		return number(sign < 0)
	case opLessEqual:
		return number(sign <= 0)
	}
	return number(sign == 0)
}

// choose is the node of the value that the signs lead to, -1 without one, or a corner whose sign it needs.
func (c *Corners) choose(p *Program, n *node) (value, split int) {
	for i := 0; i < len(n.kids); i += 2 {
		if i+1 == len(n.kids) {
			return n.kids[i], -1
		}
		switch holds, split := c.truth(p, n.kids[i]); holds {
		case -1:
			return -1, split
		case 1:
			return n.kids[i+1], -1
		}
	}
	return -1, -1
}

// mixture is a value with derivatives and with what the values in it have in common.
type mixture struct {
	v     Interval
	g, h  []Interval
	marks mark
}

// mix puts the cases of a node together. The derivatives need those of the operands.
func (e *Evaluator) mix(n *node, first, second bool) mixture {
	c := e.corners
	value, split := c.choose(e.p, n)
	if split < 0 {
		if value < 0 || e.marks[value]&total == 0 {
			return mixture{v: Empty}
		}
		out := mixture{v: e.vals[value], marks: e.marks[value]}
		if first {
			out.g = e.gradient(value)
		}
		if second {
			out.h = e.hessian(value)
		}
		return out
	}
	c.sign[split] = 1
	above := e.mix(n, first, second)
	c.sign[split] = -1
	below := e.mix(n, first, second)
	c.sign[split] = undecided
	// A case without a value, as log(x) has for x < 0, has no part.
	if above.marks == 0 {
		return below
	}
	if below.marks == 0 {
		return above
	}
	z, r := c.Z[split], c.Radius[split]
	t, slope, bend := Interval{-1, 1}, Interval{}, Interval{} // t with its derivatives by z
	switch {
	case r > 0:
		v := Sqrt(Add(Sqr(z), Sqr(Point(r))))
		sum := Add(Point(r), v)
		t = Div(z, sum)
		slope = Div(Point(r), Mul(v, sum))
		bend = Neg(Div(Mul(Mul(Point(r), z), Add(sum, v)), Mul(Mul(v, Sqr(v)), Sqr(sum))))
	case c.Held[split]:
		t = Point(c.Slope[split])
	}
	share, rest := Mul(half, Add(one, t)), Mul(half, Sub(one, t))
	step := Mul(half, Sub(above.v, below.v))
	out := mixture{v: Add(Mul(share, above.v), Mul(rest, below.v)), marks: above.marks & below.marks}
	if t.Lo < t.Hi && r == 0 {
		out.v = Hull(above.v, below.v)
	}
	dz := c.Gradient[split]
	if first {
		out.g = make([]Interval, len(above.g))
		for k := range out.g {
			out.g[k] = Add(Add(Mul(share, above.g[k]), Mul(rest, below.g[k])), Mul(Mul(step, slope), dz[k]))
		}
	}
	if !second {
		return out
	}
	out.h = make([]Interval, len(above.h))
	if r == 0 && !c.Held[split] {
		for at := range out.h {
			out.h[at] = Whole
		}
		return out
	}
	e.pairs(func(at, k, l int) {
		sum := Add(Mul(share, above.h[at]), Mul(rest, below.h[at]))
		if r > 0 {
			square := Mul(dz[k], dz[l])
			if k == l {
				square = Sqr(dz[k])
			}
			turn := Mul(half, Add(Mul(Sub(above.g[k], below.g[k]), dz[l]), Mul(Sub(above.g[l], below.g[l]), dz[k])))
			sum = Add(sum, Add(Mul(slope, turn), Mul(step, Add(Mul(bend, square), Mul(slope, c.Bend[split][at])))))
		}
		out.h[at] = sum
	})
	return out
}

// caseValue is the value of a node with cases. Where rounding errors leave a condition open, it holds the values of the two sides, and
// no value of a case that these exclude.
func (e *Evaluator) caseValue(i int) (Interval, mark) {
	e.signs(i)
	out := e.mix(&e.p.nodes[i], false, false)
	if out.v.IsEmpty() {
		out.marks = 0
	}
	return out.v, out.marks
}

// signs finds z and its sign at the borders of a node: undecided where both sides count.
func (e *Evaluator) signs(i int) {
	c := e.corners
	for _, at := range c.cases[i] {
		a, b := e.vals[c.ends[at][0]], e.vals[c.ends[at][1]]
		c.Z[at] = Sub(a, b)
		switch {
		case c.Side[at] == OnBorder:
			c.sign[at] = 0
		case c.Side[at] != 0:
			c.sign[at] = c.Side[at]
		case c.Radius[at] > 0 || c.Held[at]:
			c.sign[at] = undecided
		case a.Hi < b.Lo:
			c.sign[at] = -1
		case a.Lo > b.Hi:
			c.sign[at] = 1
		case a.IsPoint() && a == b:
			c.sign[at] = 0
		default:
			c.sign[at] = undecided
		}
	}
}

// deriveBorders computes the derivatives of z at the borders of a node.
func (e *Evaluator) deriveBorders(i int) {
	e.signs(i)
	c := e.corners
	for _, at := range c.cases[i] {
		a, b := c.ends[at][0], c.ends[at][1]
		for k, d := range e.gradient(a) {
			c.Gradient[at][k] = Sub(d, e.gradient(b)[k])
		}
		if e.order >= 2 {
			for k, d := range e.hessian(a) {
				c.Bend[at][k] = Sub(d, e.hessian(b)[k])
			}
		}
		z := c.Z[at].Mid()
		c.note(at, Point(z/math.Hypot(z, c.Radius[at])))
	}
}

// SecondDerivative of z at a border by the variables k and l, after an evaluation with second derivatives.
func (c *Corners) SecondDerivative(at, k, l int) Interval {
	return c.Bend[at][packed(len(c.Gradient[at]), min(k, l), max(k, l))]
}
