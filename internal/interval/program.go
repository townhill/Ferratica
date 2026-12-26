package interval

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Library knows the functions that this package does not compute itself: the special functions.
type Library interface {
	// Knows reports that Values has an answer for the call at some arguments.
	Knows(call *ast.CallExpr) bool
	// Values encloses the call, whose arguments are constants and the symbols ArgumentName(0), ArgumentName(1), ..., where these
	// run over the intervals. everywhere is false when the function may have no real value at some of the points. ok is false when nothing
	// is known.
	Values(call *ast.CallExpr, args []Interval) (v Interval, everywhere, ok bool)
	// Derivative is the partial derivative of such a call by its argument i, SecondDerivative that by i and j. Both are
	// expressions in the same symbols.
	Derivative(call *ast.CallExpr, i int) (ast.Expr, bool)
	SecondDerivative(call *ast.CallExpr, i, j int) (ast.Expr, bool)
	// Constant is a named constant.
	Constant(name string) (Interval, bool)
}

// ArgumentName is the symbol for the argument i of a call that goes to the Library.
func ArgumentName(i int) string { return fmt.Sprintf("t%d", i+1) }

type opcode uint8

const (
	opConst opcode = iota
	opVar
	opAdd
	opSub
	opMul
	opDiv
	opNeg
	opPowInt   // a^num, num >= 0
	opPowRat   // a^(num/den) for a >= 0
	opPowConst // a^k for a >= 0
	opExp
	opLog
	opSqrt
	opSin
	opCos
	opTan
	opAsin
	opAcos
	opAtan
	opSinh
	opCosh
	opTanh
	opAsinh
	opAcosh
	opAtanh
	opErf
	opErfc
	opAbs
	opMax // of kids
	opMin
	opSign
	opHeaviside
	opFloor
	opCeil
	opTrunc
	opRound
	opCall  // by the Library
	opCases // kids: condition, value, condition, value, ..., and perhaps a last value
	opLess  // a < b as a truth value: 0, 1 or [0, 1]
	opLessEqual
	opEqual
	opNot
	opAnd
	opOr
)

type node struct {
	op       opcode
	a, b     int
	num, den int
	k        Interval
	kids     []int
	call     *ast.CallExpr
	first    []int // the partial derivatives of an opCall, -1 where unknown
	second   []int // its second ones, row by row
	level    uint8 // the order of derivatives from which on the node is needed
	uses     uint64
}

// Program computes several expressions of the same variables.
type Program struct {
	vars  []string
	nodes []node
	roots []int
	keys  map[string]int
	lib   Library
	bound map[string]int // the arguments of a call while its derivatives are compiled
	depth int            // of derivatives of calls
}

// UnsupportedError says what keeps an expression from being compiled.
type UnsupportedError struct{ Reason string }

func (e *UnsupportedError) Error() string { return e.Reason }

func unsupported(format string, args ...any) error {
	return &UnsupportedError{fmt.Sprintf(format, args...)}
}

// MaxVariables bounds the number of variables of a program.
const MaxVariables = 24

// Compile compiles the expressions, whose symbols other than constants must be among vars.
func Compile(exprs []ast.Expr, vars []string, lib Library) (*Program, error) {
	if len(vars) > MaxVariables {
		return nil, unsupported("more than %d variables", MaxVariables)
	}
	p := &Program{vars: vars, keys: map[string]int{}, lib: lib}
	for i := range vars {
		p.add(node{op: opVar, a: i, uses: 1 << i})
	}
	for _, e := range exprs {
		at, err := p.compile(e)
		if err != nil {
			return nil, err
		}
		p.roots = append(p.roots, at)
	}
	p.setLevels()
	return p, nil
}

// setLevels finds from which order of derivatives on a node is needed.
func (p *Program) setLevels() {
	const never = 9
	for i := range p.nodes {
		p.nodes[i].level = never
	}
	var need func(i int, level uint8)
	need = func(i int, level uint8) {
		n := &p.nodes[i]
		if i < 0 || n.level <= level {
			return
		}
		n.level = level
		p.eachKid(n, func(k int) { need(k, level) })
		for _, d := range n.first {
			if d >= 0 {
				need(d, level) // a wide call is enclosed with the help of its derivative
			}
		}
		for _, d := range n.second {
			if d >= 0 && level < 2 {
				need(d, 2)
			}
		}
	}
	for _, r := range p.roots {
		need(r, 0)
	}
}

func (p *Program) eachKid(n *node, f func(int)) {
	switch n.op {
	case opConst, opVar:
	case opMax, opMin, opCall, opCases:
		for _, k := range n.kids {
			f(k)
		}
	case opAdd, opSub, opMul, opDiv, opLess, opLessEqual, opEqual, opAnd, opOr:
		f(n.a)
		f(n.b)
	default:
		f(n.a)
	}
}

// add returns the node, which is the one that is there when an equal one is.
func (p *Program) add(n node) int {
	key := fmt.Sprintf("%d|%d|%d|%d|%d|%x|%x|%v", n.op, n.a, n.b, n.num, n.den, math.Float64bits(n.k.Lo), math.Float64bits(n.k.Hi), n.kids)
	if n.call != nil {
		key += fmt.Sprint(ast.Format(n.call), n.first, n.second)
	}
	if at, ok := p.keys[key]; ok {
		return at
	}
	constant := n.op != opVar && n.op != opConst
	p.eachKid(&n, func(k int) {
		n.uses |= p.nodes[k].uses
		constant = constant && p.nodes[k].op == opConst
	})
	p.nodes = append(p.nodes, n)
	at := len(p.nodes) - 1
	if constant {
		if v := p.fold(at); v.Lo <= v.Hi {
			p.nodes = p.nodes[:at]
			at = p.constant(v)
		}
	}
	p.keys[key] = at
	return at
}

// fold is the value of a node with constant operands, empty when it has none everywhere.
func (p *Program) fold(at int) Interval {
	e := &Evaluator{p: p}
	e.grow()
	p.eachKid(&p.nodes[at], func(k int) { e.vals[k], e.marks[k] = p.nodes[k].k, allMarks })
	e.value(at)
	if e.marks[at]&total == 0 || !e.vals[at].Finite() {
		return Empty
	}
	return e.vals[at]
}

func (p *Program) constant(k Interval) int { return p.add(node{op: opConst, k: k}) }
func (p *Program) number(x float64) int    { return p.constant(Point(x)) }

func (p *Program) two(op opcode, a, b int) int { return p.add(node{op: op, a: a, b: b}) }
func (p *Program) of(op opcode, a int) int     { return p.add(node{op: op, a: a}) }

var piInterval = Interval{math.Pi, math.Nextafter(math.Pi, 4)}

func (p *Program) compile(e ast.Expr) (int, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			break
		}
		f, exact := n.Value.Float64()
		return p.constant(Rational(f, exact)), nil
	case *ast.Symbol:
		return p.symbol(n.Name)
	case *ast.UnaryExpr:
		a, err := p.compile(n.Expr)
		if err != nil || n.Op == ast.UnaryPlus {
			return a, err
		}
		return p.of(opNeg, a), nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return p.power(n)
		}
		a, err := p.compile(n.Left)
		if err != nil {
			return 0, err
		}
		b, err := p.compile(n.Right)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return p.two(opAdd, a, b), nil
		case ast.BinarySub:
			if a == b && p.nodes[a].op == opVar {
				return p.number(0), nil
			}
			return p.two(opSub, a, b), nil
		case ast.BinaryMul:
			return p.product(a, b), nil
		case ast.BinaryDiv:
			return p.two(opDiv, a, b), nil
		}
	case *ast.CallExpr:
		if ast.IsPiecewiseCall(n) {
			return p.cases(n)
		}
		if n.Callee != nil {
			return p.callOf(n)
		}
	}
	return 0, unsupported("the numeric search cannot read %s", ast.Format(e))
}

func (p *Program) product(a, b int) int {
	if a == b {
		return p.add(node{op: opPowInt, a: a, num: 2})
	}
	return p.two(opMul, a, b)
}

func (p *Program) symbol(name string) (int, error) {
	if at, ok := p.bound[name]; ok {
		return at, nil
	}
	for i, v := range p.vars {
		if v == name {
			return p.add(node{op: opVar, a: i, uses: 1 << i}), nil
		}
	}
	switch name {
	case "pi", "Pi", "PI", "π":
		return p.constant(piInterval), nil
	case "e", "E":
		return p.of(opExp, p.number(1)), nil
	}
	if p.lib != nil {
		if k, ok := p.lib.Constant(name); ok {
			return p.constant(k), nil
		}
	}
	return 0, unsupported("the symbol %s has no value", name)
}

func isE(e ast.Expr) bool {
	s, ok := e.(*ast.Symbol)
	return ok && (s.Name == "e" || s.Name == "E")
}

// smallRational reads an exponent.
func smallRational(e ast.Expr) (num, den int, ok bool) {
	q, ok := rationalOf(e)
	if !ok || !q.Num().IsInt64() || !q.Denom().IsInt64() {
		return 0, 0, false
	}
	n, d := q.Num().Int64(), q.Denom().Int64()
	if n > 1<<20 || n < -1<<20 || d > 1<<20 {
		return 0, 0, false
	}
	return int(n), int(d), true
}

func rationalOf(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n.Value, n.Value != nil
	case *ast.UnaryExpr:
		q, ok := rationalOf(n.Expr)
		if ok && n.Op == ast.UnaryMinus {
			q = new(big.Rat).Neg(q)
		}
		return q, ok
	case *ast.BinaryExpr:
		a, ok := rationalOf(n.Left)
		if !ok {
			return nil, false
		}
		b, ok := rationalOf(n.Right)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(a, b), true
		case ast.BinarySub:
			return new(big.Rat).Sub(a, b), true
		case ast.BinaryMul:
			return new(big.Rat).Mul(a, b), true
		case ast.BinaryDiv:
			if b.Sign() != 0 {
				return new(big.Rat).Quo(a, b), true
			}
		}
	}
	return nil, false
}

func (p *Program) power(n *ast.BinaryExpr) (int, error) {
	if isE(n.Left) {
		a, err := p.compile(n.Right)
		return p.of(opExp, a), err
	}
	a, err := p.compile(n.Left)
	if err != nil {
		return 0, err
	}
	if num, den, ok := smallRational(n.Right); ok {
		switch {
		case den == 1 && num >= 0:
			return p.powerInt(a, num), nil
		case den == 1:
			return p.two(opDiv, p.number(1), p.powerInt(a, -num)), nil
		case num == 1 && den == 2:
			return p.of(opSqrt, a), nil
		}
		return p.add(node{op: opPowRat, a: a, num: num, den: den}), nil
	}
	b, err := p.compile(n.Right)
	if err != nil {
		return 0, err
	}
	if p.nodes[b].op == opConst {
		return p.add(node{op: opPowConst, a: a, k: p.nodes[b].k}), nil
	}
	return p.of(opExp, p.product(b, p.of(opLog, a))), nil
}

// powerInt is a^n. The power 0 stays a node: it is 1 where a has a value, and has none elsewhere.
func (p *Program) powerInt(a, n int) int {
	if n == 1 {
		return a
	}
	if m := p.nodes[a]; m.op == opPowInt && m.num <= 1<<10 && n <= 1<<10 {
		return p.add(node{op: opPowInt, a: m.a, num: m.num * n})
	}
	return p.add(node{op: opPowInt, a: a, num: n})
}

// unary are the functions of one argument that have an opcode.
var unary = map[string]opcode{
	"exp": opExp, "log": opLog, "ln": opLog, "sqrt": opSqrt, "sin": opSin, "cos": opCos, "tan": opTan,
	"asin": opAsin, "arcsin": opAsin, "acos": opAcos, "arccos": opAcos, "atan": opAtan, "arctan": opAtan,
	"sinh": opSinh, "cosh": opCosh, "tanh": opTanh, "asinh": opAsinh, "arcsinh": opAsinh,
	"acosh": opAcosh, "arccosh": opAcosh, "atanh": opAtanh, "arctanh": opAtanh, "erf": opErf, "erfc": opErfc,
	"abs": opAbs, "modulus": opAbs, "sign": opSign, "sgn": opSign, "heaviside": opHeaviside, "floor": opFloor,
	"ceil": opCeil, "ceiling": opCeil, "trunc": opTrunc, "round": opRound,
}

// reciprocals are f(1/u), and inverses 1/f(u), of a function above.
var (
	reciprocals = map[string]opcode{
		"acot": opAtan, "arccot": opAtan, "asec": opAcos, "arcsec": opAcos, "acsc": opAsin, "arccsc": opAsin,
		"acoth": opAtanh, "arccoth": opAtanh, "asech": opAcosh, "arcsech": opAcosh, "acsch": opAsinh, "arccsch": opAsinh,
	}
	inverses = map[string]opcode{"sec": opCos, "csc": opSin, "sech": opCosh, "csch": opSinh, "coth": opTanh}
)

func (p *Program) callOf(n *ast.CallExpr) (int, error) {
	name := strings.ToLower(n.Callee.Name)
	if head, _, ok := ast.ConnectiveParts(n); ok {
		return 0, unsupported("a condition (%s) is not a number", head)
	}
	var args []ast.Expr // with the elements of lists in their places
	for _, a := range n.Args {
		if l, ok := a.(*ast.CallExpr); ok && ast.IsListCall(l) {
			args = append(args, l.Args...)
			continue
		}
		args = append(args, a)
	}
	kids := make([]int, len(args))
	for i, a := range args {
		at, err := p.compile(a)
		if err != nil {
			return 0, err
		}
		kids[i] = at
	}
	if len(kids) == 1 {
		u := kids[0]
		if op, ok := unary[name]; ok {
			return p.of(op, u), nil
		}
		if op, ok := reciprocals[name]; ok {
			return p.of(op, p.two(opDiv, p.number(1), u)), nil
		}
		if op, ok := inverses[name]; ok {
			return p.two(opDiv, p.number(1), p.of(op, u)), nil
		}
		switch name {
		case "cot": // tan(pi/2 - u), whose poles are those of cot(u)
			return p.of(opTan, p.two(opSub, p.constant(Interval{piInterval.Lo / 2, piInterval.Hi / 2}), u)), nil
		case "cbrt":
			return p.add(node{op: opPowRat, a: u, num: 1, den: 3}), nil
		case "frac":
			return p.two(opSub, u, p.of(opTrunc, u)), nil
		}
	}
	switch {
	case name == "mod" && len(kids) == 2:
		return p.two(opSub, kids[0], p.product(kids[1], p.of(opFloor, p.two(opDiv, kids[0], kids[1])))), nil
	case (name == "max" || name == "min") && len(kids) == 1:
		return kids[0], nil
	case name == "max" && len(kids) > 0:
		return p.add(node{op: opMax, kids: kids}), nil
	case name == "min" && len(kids) > 0:
		return p.add(node{op: opMin, kids: kids}), nil
	}
	// The Library sees the constant arguments as they are written, and symbols for the others.
	whole := &ast.CallExpr{Callee: n.Callee}
	var moving []int
	at := 0
	argument := func(a ast.Expr) ast.Expr {
		k := kids[at]
		at++
		if p.nodes[k].uses == 0 {
			return a
		}
		moving = append(moving, k)
		return &ast.Symbol{Name: ArgumentName(len(moving) - 1)}
	}
	for _, a := range n.Args {
		if l, ok := a.(*ast.CallExpr); ok && ast.IsListCall(l) {
			list := &ast.CallExpr{Callee: l.Callee}
			for _, x := range l.Args {
				list.Args = append(list.Args, argument(x))
			}
			whole.Args = append(whole.Args, list)
			continue
		}
		whole.Args = append(whole.Args, argument(a))
	}
	if p.lib == nil || !p.lib.Knows(whole) {
		return 0, unsupported("the numeric search does not know the function %s", n.Callee.Name)
	}
	return p.library(whole, moving), nil
}

// maxCallDepth bounds the derivatives of derivatives of a call of the Library.
const maxCallDepth = 2

// library adds a call of the Library with its derivatives.
func (p *Program) library(whole *ast.CallExpr, kids []int) int {
	n := node{op: opCall, kids: kids, call: whole}
	arity := len(kids)
	n.first, n.second = make([]int, arity), make([]int, arity*arity)
	for i := range n.first {
		n.first[i] = -1
	}
	for i := range n.second {
		n.second[i] = -1
	}
	if p.depth < maxCallDepth {
		p.depth++
		before := p.bound
		p.bound = map[string]int{}
		for i, k := range kids {
			p.bound[ArgumentName(i)] = k
		}
		for i := range kids {
			d, ok := p.lib.Derivative(whole, i)
			if !ok {
				continue
			}
			at, err := p.compile(d)
			if err != nil {
				continue
			}
			n.first[i] = at
			if p.depth > 1 {
				continue
			}
			for j := i; j < arity; j++ {
				if dd, ok := p.lib.SecondDerivative(whole, i, j); ok {
					if at, err := p.compile(dd); err == nil {
						n.second[i*arity+j], n.second[j*arity+i] = at, at
					}
				}
			}
		}
		p.bound = before
		p.depth--
	}
	return p.add(n)
}

func (p *Program) cases(n *ast.CallExpr) (int, error) {
	var kids []int
	for _, c := range ast.PiecewiseCases(n) {
		if c.Condition != nil {
			at, err := p.condition(c.Condition)
			if err != nil {
				return 0, err
			}
			kids = append(kids, at)
		}
		at, err := p.compile(c.Value)
		if err != nil {
			return 0, err
		}
		kids = append(kids, at)
		if c.Condition == nil {
			break
		}
	}
	return p.add(node{op: opCases, kids: kids}), nil
}

func (p *Program) condition(e ast.Expr) (int, error) {
	if sign, left, right, ok := ast.ComparisonParts(e); ok {
		a, err := p.compile(left)
		if err != nil {
			return 0, err
		}
		b, err := p.compile(right)
		if err != nil {
			return 0, err
		}
		switch sign {
		case ast.LessHead:
			return p.two(opLess, a, b), nil
		case ast.LessEqualHead:
			return p.two(opLessEqual, a, b), nil
		case ast.GreaterHead:
			return p.two(opLess, b, a), nil
		case ast.GreaterEqualHead:
			return p.two(opLessEqual, b, a), nil
		case ast.EqualHead:
			return p.two(opEqual, a, b), nil
		}
		return p.of(opNot, p.two(opEqual, a, b)), nil
	}
	head, parts, ok := ast.ConnectiveParts(e)
	if !ok || len(parts) == 0 {
		return 0, unsupported("the numeric search cannot read the condition %s", ast.Format(e))
	}
	op := opAnd
	if head == ast.OrHead {
		op = opOr
	}
	at := -1
	for _, part := range parts {
		c, err := p.condition(part)
		if err != nil {
			return 0, err
		}
		if at < 0 {
			at = c
		} else {
			at = p.two(op, at, c)
		}
	}
	return at, nil
}
