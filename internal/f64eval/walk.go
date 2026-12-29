package f64eval

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// The walk over the syntax tree, common to the real programs (f64eval.go) and the complex ones
// (complex.go): it decides what an expression means, with the names of the functions and their numbers of
// arguments, and its target emits the code.

// target receives the nodes of an expression in postfix order.
type target interface {
	// constant pushes a number. exact is false for one that float64 rounds.
	constant(re, im float64, exact bool) error
	// none pushes the value of a function by cases where no case applies.
	none()
	variable(i int32)
	negate()
	// binary applies op to the two values on top, and selection opSelect to the three on top.
	binary(op opcode)
	selection()
	// knows reports a function of one argument by its lower-case name, and call applies it.
	knows(name string) bool
	call(name string)
	// callN applies a function to its n arguments; see elsewhereCall for layout.
	callN(name, layout string, kernel multiKernel, n int)
	// constants are the last n values where all of them are numbers, and replace puts one real number in
	// the place of the last n.
	constants(n int) ([]float64, bool)
	replace(n int, v float64)
	// hasElsewhere reports an evaluator for the calls without a kernel.
	hasElsewhere() bool
	// settle is called when the code of e is complete.
	settle(e ast.Expr)
}

type compiler struct {
	target target
	vars   map[string]int32
}

// walk emits the code of e, with vars as the arguments, to t.
func walk(e ast.Expr, vars []string, t target) error {
	c := &compiler{target: t, vars: make(map[string]int32, len(vars))}
	for i, v := range vars {
		if _, dup := c.vars[v]; dup {
			return fmt.Errorf("the variable %s is listed twice", v)
		}
		c.vars[v] = int32(i)
	}
	return c.compile(e)
}

// compile emits the code of e. The target may then settle a constant.
// RootNumber is the value of an algebraic number RootOf(P, k). Package polynomial sets it: the order of the roots takes a
// factorization over the rational numbers.
var RootNumber func(e ast.Expr) (re, im float64, err error)

func (c *compiler) compile(e ast.Expr) error {
	if err := c.node(e); err != nil {
		return err
	}
	c.target.settle(e)
	return nil
}

func (c *compiler) node(e ast.Expr) error {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return &SyntaxError{"a number without a value"}
		}
		v, exact := n.Value.Float64()
		return c.target.constant(v, 0, exact)
	case *ast.ComplexLiteral:
		re, im, exact := 0.0, 0.0, true
		if n.Real != nil {
			v, rounded := n.Real.Float64()
			re, exact = v, rounded == big.Exact
		}
		if n.Imag != nil && n.Imag.Sign() != 0 {
			v, rounded := n.Imag.Float64()
			im, exact = v, exact && rounded == big.Exact
			if im == 0 {
				im = math.SmallestNonzeroFloat64 // not real, although float64 has no smaller number
			}
		}
		return c.target.constant(re, im, exact)
	case *ast.Symbol:
		// A variable first, then the constants, as evalf binds them.
		if i, ok := c.vars[n.Name]; ok {
			c.target.variable(i)
			return nil
		}
		switch strings.ToLower(n.Name) {
		case "pi":
			return c.target.constant(math.Pi, 0, false)
		case "e":
			return c.target.constant(math.E, 0, false)
		case "eulergamma":
			return c.target.constant(eulerGamma, 0, false)
		case "catalan":
			return c.target.constant(catalan, 0, false)
		default:
			return &UnboundError{Name: n.Name}
		}
	case *ast.UnaryExpr:
		if err := c.compile(n.Expr); err != nil {
			return err
		}
		switch n.Op {
		case ast.UnaryPlus:
		case ast.UnaryMinus:
			c.target.negate()
		default:
			return &UnsupportedError{fmt.Sprintf("the operator %v has no float64 evaluation", n.Op)}
		}
	case *ast.BinaryExpr:
		var op opcode
		switch n.Op {
		case ast.BinaryAdd:
			op = opAdd
		case ast.BinarySub:
			op = opSub
		case ast.BinaryMul:
			op = opMul
		case ast.BinaryDiv:
			op = opDiv
		case ast.BinaryPow:
			op = opPow
		default:
			return &UnsupportedError{fmt.Sprintf("the operator %v has no float64 evaluation", n.Op)}
		}
		if err := c.compile(n.Left); err != nil {
			return err
		}
		if err := c.compile(n.Right); err != nil {
			return err
		}
		c.target.binary(op)
	case *ast.CallExpr:
		if n.Callee == nil {
			return &UnsupportedError{"a call without a function name"}
		}
		if ast.IsRootNumber(n) && RootNumber != nil {
			re, im, err := RootNumber(n)
			if err != nil {
				return &UnsupportedError{err.Error()}
			}
			return c.target.constant(re, im, false)
		}
		if ast.IsListCall(n) {
			return &UnsupportedError{"a list has no float64 value"}
		}
		if ast.IsPiecewiseCall(n) {
			return c.cases(ast.PiecewiseCases(n))
		}
		name := strings.ToLower(n.Callee.Name)
		if name == "max" || name == "min" {
			op := opMax
			if name == "min" {
				op = opMin
			}
			return c.chain(op, n.Args)
		}
		ok := c.target.knows(name)
		if !ok || len(n.Args) != 1 {
			if known, err := c.multiCall(n); known {
				return err
			}
		}
		if !ok {
			return &UnsupportedError{fmt.Sprintf("the function %s has no float64 evaluation", n.Callee.Name)}
		}
		if len(n.Args) != 1 {
			return &UnsupportedError{fmt.Sprintf("%s takes one argument here, got %d", n.Callee.Name, len(n.Args))}
		}
		if err := c.compile(n.Args[0]); err != nil {
			return err
		}
		c.target.call(name)
	default:
		return &UnsupportedError{fmt.Sprintf("%T has no float64 evaluation", e)}
	}
	return nil
}

// chain emits the operands with op between them, from the left.
func (c *compiler) chain(op opcode, operands []ast.Expr) error {
	if len(operands) == 0 {
		return &UnsupportedError{"max and min need an argument"}
	}
	for i, a := range operands {
		if err := c.operand(a); err != nil {
			return err
		}
		if i > 0 {
			c.target.binary(op)
		}
	}
	return nil
}

// operand compiles a value or a condition.
func (c *compiler) operand(e ast.Expr) error {
	if sign, left, right, ok := ast.ComparisonParts(e); ok {
		how := comparisonOps[sign]
		if how.swap {
			left, right = right, left
		}
		if err := c.compile(left); err != nil {
			return err
		}
		if err := c.compile(right); err != nil {
			return err
		}
		c.target.binary(how.op)
		return nil
	}
	if head, parts, ok := ast.ConnectiveParts(e); ok {
		op := opAnd
		if head == ast.OrHead {
			op = opOr
		}
		return c.chain(op, parts)
	}
	return c.compile(e)
}

func (c *compiler) cases(cases []ast.Case) error {
	selections := 0
	for _, one := range cases {
		if err := c.compile(one.Value); err != nil {
			return err
		}
		if one.Condition == nil {
			break
		}
		if err := c.operand(one.Condition); err != nil {
			return err
		}
		selections++
	}
	if selections == len(cases) {
		c.target.none()
	}
	for range selections {
		c.target.selection()
	}
	return nil
}
