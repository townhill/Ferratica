package interval

import (
	"math"
	"slices"
)

// mark says what holds for a node at every point of the box.
type mark uint8

const (
	total      mark = 1 << iota // it has a real value
	continuous                  // and is continuous there
	lipschitz                   // and its gradient lies in the computed one, where it has a gradient (almost everywhere)
	smooth                      // and it has continuous second derivatives
	allMarks   = total | continuous | lipschitz | smooth
)

// Value is what is known about one of the expressions over a box. It is only valid until the next evaluation.
type Value struct {
	// Range holds the values at the points of the box where the expression has a real value; it is empty when there
	// is none.
	Range Interval
	// Total: it has a real value everywhere on the box. Continuous: and is continuous. Lipschitz: and Gradient holds its
	// gradient, for functions like abs also the slopes on both sides. Smooth: and Hessian holds its second derivatives.
	Total, Continuous, Lipschitz, Smooth bool
	// Gradient has one interval for each variable. Second derivatives are given by SecondDerivative.
	Gradient []Interval
	hessian  []Interval
	n        int
}

// SecondDerivative is the one by the variables i and j.
func (v *Value) SecondDerivative(i, j int) Interval { return v.hessian[packed(v.n, i, j)] }

func packed(n, i, j int) int {
	if i > j {
		i, j = j, i
	}
	return i*n - i*(i-1)/2 + j - i
}

// Evaluator evaluates a program. It is not safe for use by several goroutines; each takes its own.
type Evaluator struct {
	p       *Program
	order   int
	box     []Interval
	vals    []Interval
	marks   []mark
	grad    []Interval // n for each node
	hess    []Interval // n(n+1)/2 for each node
	out     []Value
	chain   []bool   // the nodes whose derivatives a root needs
	corners *Corners // nil in general
}

func (p *Program) NewEvaluator() *Evaluator {
	e := &Evaluator{p: p, out: make([]Value, len(p.roots))}
	e.grow()
	n := len(p.vars)
	e.grad = make([]Interval, len(p.nodes)*n)
	e.hess = make([]Interval, len(p.nodes)*n*(n+1)/2)
	e.chain = make([]bool, len(p.nodes))
	for _, r := range p.roots {
		e.chain[r] = true
	}
	for i := len(p.nodes) - 1; i >= 0; i-- {
		if e.chain[i] {
			p.eachKid(&p.nodes[i], func(k int) { e.chain[k] = true })
		}
	}
	return e
}

func (e *Evaluator) grow() {
	e.vals = make([]Interval, len(e.p.nodes))
	e.marks = make([]mark, len(e.p.nodes))
}

// Size is the number of operations of the program.
func (p *Program) Size() int { return len(p.nodes) }

// Evaluate computes every expression over the box, with derivatives up to the order (0, 1 or 2).
func (e *Evaluator) Evaluate(box []Interval, order int) []Value {
	p, n := e.p, len(e.p.vars)
	e.box, e.order = box, order
	for i := range p.nodes {
		if int(p.nodes[i].level) <= order {
			e.value(i)
		}
	}
	if order >= 1 {
		for i := range p.nodes {
			if e.chain[i] {
				e.derive(i, order)
			}
		}
	}
	size := n * (n + 1) / 2
	for i, r := range p.roots {
		m := e.marks[r]
		v := Value{Range: e.vals[r], Total: m&total != 0, Continuous: m&continuous != 0, n: n}
		if order >= 1 {
			v.Lipschitz = m&lipschitz != 0
			v.Gradient = e.grad[r*n : r*n+n]
		}
		if order >= 2 {
			v.Smooth = m&smooth != 0
			v.hessian = e.hess[r*size : r*size+size]
		}
		e.out[i] = v
	}
	return e.out
}

// value computes a node from its operands.
func (e *Evaluator) value(i int) {
	n := &e.p.nodes[i]
	var a, b Interval
	m := allMarks
	switch n.op {
	case opConst:
		e.vals[i], e.marks[i] = n.k, allMarks
		return
	case opVar:
		e.vals[i], e.marks[i] = e.box[n.a], allMarks
		return
	case opAdd, opSub, opMul, opDiv, opLess, opLessEqual, opEqual, opAnd, opOr:
		a, b = e.vals[n.a], e.vals[n.b]
		m = e.marks[n.a] & e.marks[n.b]
	case opMax, opMin, opCall, opCases:
	default:
		a = e.vals[n.a]
		m = e.marks[n.a]
	}
	var v Interval
	// allowed says where the function has a real value, and where it is smooth inside.
	allowed := func(everywhere, inside bool) {
		if !everywhere {
			m = 0
		} else if !inside {
			m &^= smooth
		}
	}
	switch n.op {
	case opAdd:
		v = Add(a, b)
	case opSub:
		v = Sub(a, b)
	case opMul:
		v = Mul(a, b)
	case opDiv:
		v = Div(a, b)
		allowed(!b.Has(0), true)
	case opNeg:
		v = Neg(a)
	case opPowInt:
		v = powInt(a, n.num)
		if n.num == 0 && m&total != 0 {
			m = allMarks // it is 1, also where a has a step or a corner
		}
	case opPowRat:
		v = powRat(a, n.num, n.den)
		allowed(a.Lo > 0 || a.Lo == 0 && n.num > 0, a.Lo > 0)
	case opPowConst:
		v = powConst(a, n.k)
		allowed(a.Lo > 0 || a.Lo == 0 && n.k.Lo > 0, a.Lo > 0)
	case opExp:
		v = Exp(a)
	case opLog:
		v = Log(a)
		allowed(a.Lo > 0, true)
	case opSqrt:
		v = Sqrt(a)
		allowed(a.Lo >= 0, a.Lo > 0)
	case opSin:
		v = Sin(a)
	case opCos:
		v = Cos(a)
	case opTan:
		v = Tan(a)
		allowed(v != Whole, true)
	case opAsin:
		v = Asin(a)
		allowed(a.Lo >= -1 && a.Hi <= 1, a.Lo > -1 && a.Hi < 1)
	case opAcos:
		v = Acos(a)
		allowed(a.Lo >= -1 && a.Hi <= 1, a.Lo > -1 && a.Hi < 1)
	case opAtan:
		v = Atan(a)
	case opSinh:
		v = Sinh(a)
	case opCosh:
		v = Cosh(a)
	case opTanh:
		v = Tanh(a)
	case opAsinh:
		v = Asinh(a)
	case opAcosh:
		v = Acosh(a)
		allowed(a.Lo >= 1, a.Lo > 1)
	case opAtanh:
		v = Atanh(a)
		allowed(a.Lo > -1 && a.Hi < 1, true)
	case opErf:
		v = Meet(increasing(math.Erf, a), Interval{-1, 1})
	case opErfc:
		v = Interval{math.Max(0, down(math.Erfc(a.Hi))), math.Min(2, up(math.Erfc(a.Lo)))}
		if a.IsEmpty() {
			v = Empty
		}
	case opAbs:
		v = Abs(a)
		if a.Lo < 0 && a.Hi > 0 || a.Lo == 0 || a.Hi == 0 {
			m &^= smooth
		}
	case opMax, opMin:
		v = e.vals[n.kids[0]]
		for _, k := range n.kids {
			w := e.vals[k]
			m &= e.marks[k]
			switch {
			case v.IsEmpty() || w.IsEmpty():
				v = Empty
			case n.op == opMax:
				v = Interval{math.Max(v.Lo, w.Lo), math.Max(v.Hi, w.Hi)}
			default:
				v = Interval{math.Min(v.Lo, w.Lo), math.Min(v.Hi, w.Hi)}
			}
		}
		if e.leader(n) < 0 {
			m &^= smooth
		}
	case opSign, opHeaviside, opFloor, opCeil, opTrunc, opRound:
		v, m = steps(n.op, a, m)
	case opCall:
		v, m = e.call(n)
	case opCases:
		v, m = e.cases(n)
	case opLess, opLessEqual, opEqual, opNot, opAnd, opOr:
		v, m = truth(n.op, a, b, m)
	}
	if v.IsEmpty() {
		m = 0
	}
	if m&total == 0 {
		m = 0
	} else if at := e.cornerOf(i); at >= 0 {
		if n.op == opCases {
			v, m = e.caseValue(i)
		} else {
			v = e.cornerValue(i, at, v)
		}
	}
	e.vals[i], e.marks[i] = v, m
}

// powConst is a^k for a >= 0 and a real exponent.
func powConst(a, k Interval) Interval {
	a = Meet(a, Interval{0, infinity})
	if a.IsEmpty() || a.Hi == 0 && k.Lo <= 0 {
		return Empty
	}
	at := func(x float64) Interval {
		switch {
		case x == 0 && k.Lo > 0:
			return Point(0)
		case x == 0:
			return Interval{0, infinity}
		}
		return Exp(Mul(k, Log(Point(x))))
	}
	return Hull(at(a.Lo), at(a.Hi))
}

// leader is the operand of a maximum or minimum that is it on the whole box, -1 when that is not one alone.
func (e *Evaluator) leader(n *node) int {
	for _, k := range n.kids {
		ahead := true
		for _, other := range n.kids {
			if other == k {
				continue
			}
			if n.op == opMax && !(e.vals[k].Lo > e.vals[other].Hi) || n.op == opMin && !(e.vals[k].Hi < e.vals[other].Lo) {
				ahead = false
				break
			}
		}
		if ahead {
			return k
		}
	}
	return -1
}

func steps(op opcode, a Interval, m mark) (Interval, mark) {
	if a.IsEmpty() {
		return Empty, 0
	}
	var v Interval
	jump := false // even for a constant value a step may stand at an end
	switch op {
	case opSign, opHeaviside:
		v = Interval{sign(a.Lo), sign(a.Hi)}
		jump = a.Has(0)
		if op == opHeaviside {
			if a.Lo == 0 && a.Hi == 0 {
				return Empty, 0
			}
			v = Interval{math.Floor((v.Lo + 1) / 2), math.Ceil((v.Hi + 1) / 2)}
			if a.Has(0) {
				m = 0
				if a.Lo == 0 {
					v.Lo = 1
				}
				if a.Hi == 0 {
					v.Hi = 0
				}
			}
		}
	case opFloor:
		v = Floor(a)
		jump = v.Lo != v.Hi || v.Lo == a.Lo
	case opCeil:
		v = Ceil(a)
		jump = v.Lo != v.Hi || v.Hi == a.Hi
	case opTrunc:
		v = Trunc(a)
		jump = v.Lo != v.Hi || v.Lo != 0 && (v.Lo == a.Lo || v.Hi == a.Hi)
	case opRound:
		v = monotone(math.RoundToEven, a)
		half := func(x float64) bool { return math.Abs(x-math.Trunc(x)) == 0.5 }
		jump = v.Lo != v.Hi || half(a.Lo) || half(a.Hi)
	}
	if jump {
		m &= total
	}
	return v, m
}

func sign(x float64) float64 {
	switch {
	case x > 0:
		return 1
	case x < 0:
		return -1
	}
	return 0
}

// truth computes with truth values: 1, 0, and [0, 1] for a condition that is not the same on the whole box.
func truth(op opcode, a, b Interval, m mark) (Interval, mark) {
	if a.IsEmpty() || op != opNot && b.IsEmpty() {
		return Empty, 0
	}
	yes, no := false, false
	switch op {
	case opLess:
		yes, no = a.Hi < b.Lo, a.Lo >= b.Hi
	case opLessEqual:
		yes, no = a.Hi <= b.Lo, a.Lo > b.Hi
	case opEqual:
		yes, no = a.IsPoint() && a == b, a.Hi < b.Lo || a.Lo > b.Hi
	case opNot:
		yes, no = a.Hi == 0, a.Lo == 1
	case opAnd:
		yes, no = a.Lo == 1 && b.Lo == 1, a.Hi == 0 || b.Hi == 0
	case opOr:
		yes, no = a.Lo == 1 || b.Lo == 1, a.Hi == 0 && b.Hi == 0
	}
	switch {
	case yes:
		return Point(1), m
	case no:
		return Point(0), m
	}
	return Interval{0, 1}, m
}

// chosen walks through the cases that may hold on the box. sure is false when that is not one alone, or when a condition may
// have no truth value.
func (e *Evaluator) chosen(n *node, take func(at int)) (sure, covered bool) {
	sure = true
	for i := 0; i < len(n.kids); i += 2 {
		if i+1 == len(n.kids) {
			take(n.kids[i])
			return sure, true
		}
		c := n.kids[i]
		t := e.vals[c]
		if e.marks[c]&total == 0 {
			sure = false
			if t.IsEmpty() {
				return false, false
			}
		}
		if t.Hi == 0 {
			continue
		}
		take(n.kids[i+1])
		if t.Lo == 1 {
			return sure, true
		}
		sure = false
	}
	return sure, false
}

func (e *Evaluator) cases(n *node) (Interval, mark) {
	v, m := Empty, allMarks
	sure, covered := e.chosen(n, func(at int) {
		v = Hull(v, e.vals[at])
		m &= e.marks[at]
	})
	if !sure {
		m &= total
	}
	if !covered {
		m = 0
	}
	for i := 0; i+1 < len(n.kids); i += 2 {
		if e.marks[n.kids[i]]&total == 0 {
			m = 0
		}
	}
	return v, m
}

func (e *Evaluator) call(n *node) (Interval, mark) {
	args := make([]Interval, len(n.kids))
	m, wide := allMarks, false
	for i, k := range n.kids {
		args[i] = e.vals[k]
		m &= e.marks[k]
		wide = wide || !args[i].IsPoint()
		if args[i].IsEmpty() {
			return Empty, 0
		}
	}
	v, everywhere, ok := e.p.lib.Values(n.call, args)
	if !ok {
		v, everywhere = Whole, false
	}
	if wide {
		if w, sure := e.meanValue(n, args); sure {
			v, everywhere = Meet(v, w), true
		}
	}
	if !everywhere {
		return v, 0
	}
	known := func(d int) bool { return d >= 0 && e.marks[d]&continuous != 0 && e.vals[d].Finite() }
	if slices.ContainsFunc(n.first, func(d int) bool { return !known(d) }) {
		return v, m &^ (lipschitz | smooth)
	}
	if e.order < 2 || slices.ContainsFunc(n.second, func(d int) bool { return !known(d) }) {
		m &^= smooth
	}
	return v, m
}

// meanValue encloses a call by its value in the middle and its derivatives over the box.
func (e *Evaluator) meanValue(n *node, args []Interval) (Interval, bool) {
	middle := make([]Interval, len(args))
	for i, a := range args {
		if !a.Finite() {
			return Whole, false
		}
		middle[i] = Point(a.Mid())
		if a.IsPoint() {
			middle[i] = a
		}
	}
	for i, a := range args {
		if a.IsPoint() {
			continue
		}
		if d := n.first[i]; d < 0 || e.marks[d]&total == 0 || !e.vals[d].Finite() {
			return Whole, false
		}
	}
	v, everywhere, ok := e.p.lib.Values(n.call, middle)
	if !ok || !everywhere {
		return Whole, false
	}
	for i, a := range args {
		if !a.IsPoint() {
			v = Add(v, Mul(e.vals[n.first[i]], Sub(a, middle[i])))
		}
	}
	return v, true
}

// ---- derivatives ----

func (e *Evaluator) gradient(i int) []Interval {
	n := len(e.p.vars)
	return e.grad[i*n : i*n+n]
}

func (e *Evaluator) hessian(i int) []Interval {
	n := len(e.p.vars)
	size := n * (n + 1) / 2
	return e.hess[i*size : i*size+size]
}

// derive computes the gradient of a node and, for order 2, its second derivatives.
func (e *Evaluator) derive(i, order int) {
	n := &e.p.nodes[i]
	g := e.gradient(i)
	var h []Interval
	if order >= 2 {
		h = e.hessian(i)
	}
	zero := func() {
		clear(g)
		clear(h)
	}
	if n.uses == 0 {
		zero()
		return
	}
	unknown := func() {
		for k := range g {
			g[k] = Interval{}
			if n.uses>>k&1 == 1 {
				g[k] = Whole
			}
		}
		for k := range h {
			h[k] = Whole
		}
	}
	if e.marks[i]&lipschitz == 0 {
		unknown()
		return
	}
	a, v := e.vals[n.a], e.vals[i]
	op := n.op
	if at := e.cornerOf(i); at >= 0 {
		e.cornerDerive(i, at, g, h)
		op = opConst // done
	}
	switch op {
	case opConst:
	case opVar:
		zero()
		g[n.a] = one
	case opAdd, opSub:
		ga, gb := e.gradient(n.a), e.gradient(n.b)
		combine := Add
		if n.op == opSub {
			combine = Sub
		}
		for k := range g {
			g[k] = combine(ga[k], gb[k])
		}
		if h != nil {
			ha, hb := e.hessian(n.a), e.hessian(n.b)
			for k := range h {
				h[k] = combine(ha[k], hb[k])
			}
		}
	case opNeg:
		e.chainRule(n.a, g, h, Point(-1), Interval{})
	case opMul:
		b := e.vals[n.b]
		ga, gb := e.gradient(n.a), e.gradient(n.b)
		for k := range g {
			g[k] = Add(Mul(ga[k], b), Mul(a, gb[k]))
		}
		if h != nil {
			ha, hb := e.hessian(n.a), e.hessian(n.b)
			e.pairs(func(at, k, l int) {
				h[at] = Add(Add(Mul(ha[at], b), Mul(a, hb[at])), Add(Mul(ga[k], gb[l]), Mul(ga[l], gb[k])))
			})
		}
	case opDiv:
		b := e.vals[n.b]
		ga, gb := e.gradient(n.a), e.gradient(n.b)
		for k := range g {
			g[k] = Div(Sub(ga[k], Mul(v, gb[k])), b)
		}
		if h != nil {
			ha, hb := e.hessian(n.a), e.hessian(n.b)
			e.pairs(func(at, k, l int) {
				cross := Add(Mul(g[k], gb[l]), Mul(g[l], gb[k]))
				h[at] = Div(Sub(Sub(ha[at], cross), Mul(v, hb[at])), b)
			})
		}
	case opAbs:
		switch {
		case a.Lo > 0:
			e.chainRule(n.a, g, h, one, Interval{})
		case a.Hi < 0:
			e.chainRule(n.a, g, h, Point(-1), Interval{})
		default:
			e.chainRule(n.a, g, h, Interval{-1, 1}, Whole)
		}
	case opMax, opMin:
		if k := e.leader(n); k >= 0 {
			copy(g, e.gradient(k))
			if h != nil {
				copy(h, e.hessian(k))
			}
			return
		}
		for j := range g {
			g[j] = Empty
			for _, k := range n.kids {
				g[j] = Hull(g[j], e.gradient(k)[j])
			}
		}
		for k := range h {
			h[k] = Whole
		}
	case opSign, opHeaviside, opFloor, opCeil, opTrunc, opRound:
		zero() // there is no step on the box
	case opCases:
		at := -1
		e.chosen(n, func(k int) { at = k })
		copy(g, e.gradient(at))
		if h != nil {
			copy(h, e.hessian(at))
		}
	case opCall:
		e.deriveCall(n, g, h)
	default:
		first, second := slopes(n, a, v)
		e.chainRule(n.a, g, h, first, second)
	}
	// Without a slope, as sqrt(u) has at u = 0, nothing is known, but for the variables that the node does not hold.
	for k := range g {
		if g[k].IsEmpty() {
			g[k] = Interval{}
			if n.uses>>k&1 == 1 {
				g[k] = Whole
			}
		}
	}
	if h != nil {
		e.pairs(func(at, k, l int) {
			if h[at].IsEmpty() {
				h[at] = Interval{}
				if n.uses>>k&1 == 1 && n.uses>>l&1 == 1 {
					h[at] = Whole
				}
			}
		})
	}
}

// pairs runs over the variables k <= l and the place of their second derivative.
func (e *Evaluator) pairs(f func(at, k, l int)) {
	n, at := len(e.p.vars), 0
	for k := range n {
		for l := k; l < n; l++ {
			f(at, k, l)
			at++
		}
	}
}

// chainRule is for f(u), with the first derivative of f at u in first and the second one in second.
func (e *Evaluator) chainRule(u int, g, h []Interval, first, second Interval) {
	gu := e.gradient(u)
	for k := range g {
		g[k] = Mul(first, gu[k])
	}
	if h == nil {
		return
	}
	hu := e.hessian(u)
	e.pairs(func(at, k, l int) {
		square := Mul(gu[k], gu[l])
		if k == l {
			square = Sqr(gu[k])
		}
		h[at] = Add(Mul(first, hu[at]), Mul(second, square))
	})
}

func (e *Evaluator) deriveCall(n *node, g, h []Interval) {
	clear(g)
	clear(h)
	arity := len(n.kids)
	for i, u := range n.kids {
		first, gu := e.vals[n.first[i]], e.gradient(u)
		for k := range g {
			g[k] = Add(g[k], Mul(first, gu[k]))
		}
		if h == nil {
			continue
		}
		hu := e.hessian(u)
		for k := range h {
			h[k] = Add(h[k], Mul(first, hu[k]))
		}
		for j, w := range n.kids {
			second := Whole
			if d := n.second[i*arity+j]; d >= 0 && e.marks[d]&total != 0 {
				second = e.vals[d]
			}
			gw := e.gradient(w)
			e.pairs(func(at, k, l int) {
				square := Mul(gu[k], gw[l])
				if u == w && k == l {
					square = Sqr(gu[k])
				}
				h[at] = Add(h[at], Mul(second, square))
			})
		}
	}
}

var twoOverRootPi = Div(Point(2), Sqrt(piInterval))

// slopes are the first two derivatives of a function of one argument over a, where its values are v.
func slopes(n *node, a, v Interval) (first, second Interval) {
	reciprocal := func(x Interval) Interval { return Div(one, x) }
	switch n.op {
	case opPowInt:
		if n.num == 0 {
			return Interval{}, Interval{}
		}
		k := float64(n.num)
		first = Mul(Point(k), powInt(a, n.num-1))
		second = Mul(Point(k*(k-1)), powInt(a, n.num-2))
	case opPowRat:
		k := Div(Point(float64(n.num)), Point(float64(n.den)))
		k1 := Div(Point(float64(n.num-n.den)), Point(float64(n.den)))
		first = Mul(k, powRat(a, n.num-n.den, n.den))
		second = Mul(Mul(k, k1), powRat(a, n.num-2*n.den, n.den))
	case opPowConst:
		k1 := Sub(n.k, one)
		first = Mul(n.k, powConst(a, k1))
		second = Mul(Mul(n.k, k1), powConst(a, Sub(k1, one)))
	case opExp:
		return v, v
	case opLog:
		first = reciprocal(a)
		second = Neg(Sqr(first))
	case opSqrt:
		first = Div(Point(0.5), v)
		second = Neg(Div(first, Mul(Point(2), a)))
	case opSin:
		return Cos(a), Neg(v)
	case opCos:
		return Neg(Sin(a)), Neg(v)
	case opTan:
		first = Add(one, Sqr(v))
		second = Mul(Point(2), Mul(v, first))
	case opAsin, opAcos:
		w := Mul(Sub(one, a), Add(one, a))
		first = reciprocal(Sqrt(w))
		second = Mul(a, Mul(first, reciprocal(w)))
		if n.op == opAcos {
			first, second = Neg(first), Neg(second)
		}
	case opAtan:
		first = reciprocal(Add(one, Sqr(a)))
		second = Mul(Mul(Point(-2), a), Sqr(first))
	case opSinh:
		return Cosh(a), v
	case opCosh:
		return Sinh(a), v
	case opTanh:
		first = Meet(Mul(Sub(one, v), Add(one, v)), Interval{0, 1})
		second = Mul(Mul(Point(-2), v), first)
	case opAsinh:
		w := Add(one, Sqr(a))
		first = reciprocal(Sqrt(w))
		second = Neg(Mul(a, Mul(first, reciprocal(w))))
	case opAcosh:
		w := Mul(Sub(a, one), Add(a, one))
		first = reciprocal(Sqrt(w))
		second = Neg(Mul(a, Mul(first, reciprocal(w))))
	case opAtanh:
		first = reciprocal(Mul(Sub(one, a), Add(one, a)))
		second = Mul(Mul(Point(2), a), Sqr(first))
	case opErf, opErfc:
		first = Mul(twoOverRootPi, Exp(Neg(Sqr(a))))
		second = Mul(Mul(Point(-2), a), first)
		if n.op == opErfc {
			first, second = Neg(first), Neg(second)
		}
	default:
		return Whole, Whole
	}
	return first, second
}
