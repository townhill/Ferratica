package interval

// Corners changes how an Evaluator treats the corners of a program: the places where abs(u), max or min goes from one smooth piece to
// another, and the tips of sqrt(u^2+v^2+...). Each corner belongs to a number z that is 0 there: u, or the difference of two operands.
// A maximum of more operands is that of the first ones and the next, step by step. A tip has one corner for each square, and they
// form a group: the length of (z, z', ...) takes the place of |z|. The borders between the cases of piecewise are in casecorners.go.
//
// It is meant for boxes that are a point. The values that it gives with a Radius are not those of the program.
type Corners struct {
	// Group is the first corner of the group that a corner belongs to. Radius and Held are the same in a group.
	Group []int
	// Radius rounds a corner off where it is more than 0: |z| becomes sqrt(z^2 + Radius^2). Slope is then set to the derivative
	// of that by z, when derivatives are computed.
	Radius []float64
	// Held says that the derivatives take Slope for the slope of |z|. At z = 0 each number in [-1, 1] is the slope of a line that
	// touches |z| from below, and so is each vector of a length up to 1 for a group.
	Held  []bool
	Slope []float64
	// Z holds the numbers z, and Gradient their derivatives, at the last evaluation.
	Z        []Interval
	Gradient [][]Interval
	first    []int          // the first corner of a node, -1 without one
	squares  map[int][]part // of a node that is a square root
	// Border says that a corner is a border between cases, where the function can also jump. Side then takes the case on one side of
	// it (1 for z > 0, -1 for z < 0) or the one on the border itself (OnBorder), wherever the point is. Bend holds the second
	// derivatives of z there, as an Evaluator packs them, when an evaluation has them.
	Border []bool
	Side   []int
	Bend   [][]Interval
	cases  map[int][]int // the corners of a node with cases
	atoms  map[int]atom  // of the nodes that are comparisons
	pairs  map[[2]int]int
	ends   [][2]int // z = ends[0] - ends[1] at a border
	sign   []int    // of z, while the cases of a node are chosen
}

// part is a term (weight*u)^2 of a sum of squares.
type part struct {
	u      int
	weight Interval
}

// NewCorners is nil when the program has no corners.
func (p *Program) NewCorners() *Corners {
	c := &Corners{first: make([]int, len(p.nodes)), squares: map[int][]part{}, cases: map[int][]int{}, atoms: map[int]atom{}, pairs: map[[2]int]int{}}
	needed := make([]bool, len(p.nodes))
	for _, r := range p.roots {
		needed[r] = true
	}
	for i := len(p.nodes) - 1; i >= 0; i-- {
		if needed[i] {
			p.eachKid(&p.nodes[i], func(k int) { needed[k] = true })
		}
	}
	corners := func(i, count int, together bool) {
		c.first[i] = len(c.Group)
		for j := range count {
			if together {
				j = 0
			}
			c.Group = append(c.Group, c.first[i]+j)
		}
	}
	for i := range p.nodes {
		n := &p.nodes[i]
		c.first[i] = -1
		if !needed[i] || n.uses == 0 {
			continue
		}
		switch n.op {
		case opAbs:
			corners(i, 1, false)
		case opSqrt:
			if parts, ok := p.sumOfSquares(n.a, one); ok {
				c.squares[i] = parts
				corners(i, len(parts), true)
			}
		case opMax, opMin:
			corners(i, len(n.kids)-1, false)
		case opCases:
			if at := c.borders(p, n); len(at) > 0 {
				c.cases[i], c.first[i] = at, at[0]
			}
		}
	}
	count := len(c.Group)
	if count == 0 {
		return nil
	}
	c.Radius, c.Slope, c.Held = make([]float64, count), make([]float64, count), make([]bool, count)
	c.Z, c.Gradient, c.Bend = make([]Interval, count), make([][]Interval, count), make([][]Interval, count)
	c.Border, c.Side, c.sign = make([]bool, count), make([]int, count), make([]int, count)
	for i := range c.Gradient {
		c.Gradient[i] = make([]Interval, len(p.vars))
	}
	for _, i := range c.pairs {
		c.Border[i] = true
		c.Bend[i] = make([]Interval, len(p.vars)*(len(p.vars)+1)/2)
	}
	return c
}

// sumOfSquares reads a node as a sum of squares, each times weight^2.
func (p *Program) sumOfSquares(i int, weight Interval) ([]part, bool) {
	n := &p.nodes[i]
	scaled := func(k int, factor Interval) ([]part, bool) {
		if !(factor.Lo > 0) || !factor.Finite() {
			return nil, false
		}
		return p.sumOfSquares(k, Mul(weight, Sqrt(factor)))
	}
	switch {
	case n.op == opPowInt && n.num == 2:
		return []part{{n.a, weight}}, true
	case n.op == opAdd:
		a, ok := p.sumOfSquares(n.a, weight)
		if !ok {
			return nil, false
		}
		b, ok := p.sumOfSquares(n.b, weight)
		return append(a, b...), ok
	case n.op == opMul && p.nodes[n.a].op == opConst:
		return scaled(n.b, p.nodes[n.a].k)
	case n.op == opMul && p.nodes[n.b].op == opConst:
		return scaled(n.a, p.nodes[n.b].k)
	case n.op == opDiv && p.nodes[n.b].op == opConst:
		return scaled(n.a, Div(one, p.nodes[n.b].k))
	}
	return nil, false
}

// SetCorners is for the evaluations that follow; nil restores the usual ones.
func (e *Evaluator) SetCorners(c *Corners) { e.corners = c }

// cornerOf is the first corner of a node, -1 when it has none or when they are not asked for.
func (e *Evaluator) cornerOf(i int) int {
	if e.corners == nil {
		return -1
	}
	return e.corners.first[i]
}

// size is |z| at a corner, rounded off or not, with its first two derivatives by z.
func (c *Corners) size(at int, z Interval) (v, first, second Interval) {
	r := c.Radius[at]
	switch {
	case r > 0:
		square := Sqr(Point(r))
		v = Sqrt(Add(Sqr(z), square))
		return v, Div(z, v), Div(square, Mul(v, Sqr(v)))
	case c.Held[at]:
		return Abs(z), Point(c.Slope[at]), Interval{}
	case z.Lo > 0:
		return z, one, Interval{}
	case z.Hi < 0:
		return Neg(z), Point(-1), Interval{}
	}
	return Abs(z), Interval{-1, 1}, Whole
}

var half = Point(0.5)

// larger is the maximum (or minimum) of a and b at a corner: half of a + b + |a - b|.
func (c *Corners) larger(op opcode, at int, a, b Interval) Interval {
	c.Z[at] = Sub(a, b)
	if c.Radius[at] > 0 {
		v, _, _ := c.size(at, c.Z[at])
		if op == opMin {
			v = Neg(v)
		}
		return Mul(half, Add(Add(a, b), v))
	}
	if op == opMin {
		return Interval{min(a.Lo, b.Lo), min(a.Hi, b.Hi)}
	}
	return Interval{max(a.Lo, b.Lo), max(a.Hi, b.Hi)}
}

// cornerValue is the value of the node i, which has corners and the usual value v.
func (e *Evaluator) cornerValue(i, at int, v Interval) Interval {
	c, n := e.corners, &e.p.nodes[i]
	switch n.op {
	case opAbs:
		c.Z[at] = e.vals[n.a]
		v, _, _ := c.size(at, c.Z[at])
		return v
	case opSqrt:
		for j, q := range c.squares[i] {
			c.Z[at+j] = Mul(q.weight, e.vals[q.u])
		}
		if r := c.Radius[at]; r > 0 {
			return Sqrt(Add(e.vals[n.a], Sqr(Point(r))))
		}
		return v
	}
	v = e.vals[n.kids[0]]
	for j, k := range n.kids[1:] {
		v = c.larger(n.op, at+j, v, e.vals[k])
	}
	return v
}

// cornerDerive computes the derivatives of the node i, which has corners.
func (e *Evaluator) cornerDerive(i, at int, g, h []Interval) {
	c, n := e.corners, &e.p.nodes[i]
	switch n.op {
	case opAbs:
		copy(c.Gradient[at], e.gradient(n.a))
		_, first, second := c.size(at, c.Z[at])
		c.note(at, first)
		e.chainRule(n.a, g, h, first, second)
		return
	case opSqrt:
		e.tipDerive(i, at, g, h)
		return
	case opCases:
		e.deriveBorders(i)
		out := e.mix(n, true, h != nil)
		copy(g, out.g)
		copy(h, out.h)
		return
	}
	copy(g, e.gradient(n.kids[0]))
	if h != nil {
		copy(h, e.hessian(n.kids[0]))
	}
	for j, k := range n.kids[1:] {
		at, gb := at+j, e.gradient(k)
		dz := c.Gradient[at]
		for l := range g {
			dz[l] = Sub(g[l], gb[l])
		}
		_, first, second := c.size(at, c.Z[at])
		c.note(at, first)
		if n.op == opMin {
			first, second = Neg(first), Neg(second)
		}
		share, rest := Mul(half, Add(one, first)), Mul(half, Sub(one, first)) // of the operands so far, and of the next
		if h != nil {
			hb := e.hessian(k)
			bend := Mul(half, second)
			e.pairs(func(p, k, l int) {
				square := Mul(dz[k], dz[l])
				if k == l {
					square = Sqr(dz[k])
				}
				h[p] = Add(Add(Mul(share, h[p]), Mul(rest, hb[p])), Mul(bend, square))
			})
		}
		for l := range g {
			g[l] = Add(Mul(share, g[l]), Mul(rest, gb[l]))
		}
	}
}

// note keeps the slope at a corner that is rounded off.
func (c *Corners) note(at int, slope Interval) {
	if c.Radius[at] > 0 {
		c.Slope[at] = slope.Mid()
	}
}

// tipDerive is cornerDerive for a square root of a sum of squares.
func (e *Evaluator) tipDerive(i, at int, g, h []Interval) {
	c, n, v := e.corners, &e.p.nodes[i], e.vals[i]
	parts := c.squares[i]
	for j, q := range parts {
		for k, d := range e.gradient(q.u) {
			c.Gradient[at+j][k] = Mul(q.weight, d)
		}
		c.note(at+j, Div(c.Z[at+j], v))
	}
	if !c.Held[at] || c.Radius[at] > 0 {
		first := Div(half, v)
		e.chainRule(n.a, g, h, first, Neg(Div(first, Mul(Point(2), Sqr(v)))))
		return
	}
	clear(g)
	clear(h)
	for j, q := range parts {
		slope := Mul(Point(c.Slope[at+j]), q.weight)
		for k, d := range e.gradient(q.u) {
			g[k] = Add(g[k], Mul(slope, d))
		}
		if h != nil {
			for k, d := range e.hessian(q.u) {
				h[k] = Add(h[k], Mul(slope, d))
			}
		}
	}
}

// Release takes back every Radius, Held and Side.
func (c *Corners) Release() {
	clear(c.Radius)
	clear(c.Held)
	clear(c.Side)
}
