package polynomial

import (
	"maps"
	"math"
	"strconv"
	"strings"

	"ferratica/ast"
)

// The values of several expressions at the same point, each common part evaluated once.
//
// The equations of a system and their derivatives repeat the same parts: a sum of squares over m data points has exp(-k*x_i) in
// every entry of its gradient and its Hessian. Here equal subexpressions become one node, and the 256-bit evaluator
// (rootsum_highprec_eval.go) keeps the value of a node that occurs more than once, until the point changes. A value is the one that it computes
// for the expression alone, to the last bit: the value of a node depends on nothing but the point.

// sharedValues is not safe for use by several goroutines at once.
type sharedValues struct {
	nodes map[string]ast.Expr
	ids   map[ast.Expr]int
	// kept tells which nodes have their value kept: those with more than one use, and all numbers.
	kept map[ast.Expr]bool
	// constant holds the nodes without a symbol, whose values stay when the point changes.
	constant map[ast.Expr]bool

	point     map[string]complex128
	values    map[ast.Expr]rsBigDual
	constants map[ast.Expr]rsBigDual
}

func newSharedValues() *sharedValues {
	return &sharedValues{nodes: map[string]ast.Expr{}, ids: map[ast.Expr]int{}, kept: map[ast.Expr]bool{}, constant: map[ast.Expr]bool{},
		values: map[ast.Expr]rsBigDual{}, constants: map[ast.Expr]rsBigDual{}}
}

// share is the same expression, with its nodes shared with those of the expressions before.
func (s *sharedValues) share(e ast.Expr) ast.Expr {
	var key strings.Builder
	constant := true
	part := func(e ast.Expr) ast.Expr {
		out := s.share(e)
		key.WriteByte(' ')
		key.WriteString(strconv.Itoa(s.ids[out]))
		constant = constant && s.constant[out]
		return out
	}
	node, number := e, false
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return s.alone(e)
		}
		key.WriteString("n" + n.Value.RatString())
		number = true
	case *ast.Symbol:
		key.WriteString("s" + n.Name)
		constant = false
	case *ast.UnaryExpr:
		key.WriteString("u" + strconv.Itoa(int(n.Op)))
		node = &ast.UnaryExpr{Op: n.Op, Expr: part(n.Expr)}
	case *ast.BinaryExpr:
		key.WriteString("b" + strconv.Itoa(int(n.Op)))
		node = &ast.BinaryExpr{Op: n.Op, Left: part(n.Left), Right: part(n.Right)}
	case *ast.CallExpr:
		if n.Callee == nil {
			return s.alone(e)
		}
		key.WriteString("c" + n.Callee.Name)
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = part(a)
		}
		node = &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return s.alone(e)
	}
	if old, seen := s.nodes[key.String()]; seen {
		s.kept[old] = true
		return old
	}
	s.nodes[key.String()], s.ids[node], s.constant[node] = node, len(s.ids), constant
	if number {
		s.kept[node] = true
	}
	return node
}

// alone gives a node that is not looked into an id of its own.
func (s *sharedValues) alone(e ast.Expr) ast.Expr {
	if _, seen := s.ids[e]; !seen {
		s.ids[e] = len(s.ids)
	}
	return e
}

// at makes the kept values those of a point.
func (s *sharedValues) at(point map[string]complex128) {
	same := func(a, b complex128) bool { return a == b && math.Signbit(real(a)) == math.Signbit(real(b)) } // the points are real
	if s.point == nil || !maps.EqualFunc(s.point, point, same) {
		s.point = maps.Clone(point)
		clear(s.values)
	}
}

func (s *sharedValues) value(e ast.Expr) (v rsBigDual, ok bool) {
	if !s.kept[e] {
		return rsBigDual{}, false
	}
	if s.constant[e] {
		v, ok = s.constants[e]
	} else {
		v, ok = s.values[e]
	}
	return v, ok
}

func (s *sharedValues) keep(e ast.Expr, v rsBigDual) {
	switch {
	case !s.kept[e]:
	case s.constant[e]:
		s.constants[e] = v
	default:
		s.values[e] = v
	}
}
