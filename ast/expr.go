package ast

import "math/big"

var ratOne = big.NewRat(1, 1)

// Expr is the root interface for every Ferailth expression node.
type Expr interface {
	exprNode()
	IsZero() bool
	IsOne() bool
}

// UnaryOp identifies supported unary operators.
type UnaryOp int

const (
	UnaryPlus UnaryOp = iota
	UnaryMinus
)

// String returns a debug name for the unary operator.
func (op UnaryOp) String() string {
	switch op {
	case UnaryPlus:
		return "+"
	case UnaryMinus:
		return "-"
	default:
		return "?"
	}
}

// BinaryOp identifies supported infix operators.
type BinaryOp int

const (
	BinaryAdd BinaryOp = iota
	BinarySub
	BinaryMul
	BinaryDiv
	BinaryPow
)

// String returns a debug name for the binary operator.
func (op BinaryOp) String() string {
	switch op {
	case BinaryAdd:
		return "+"
	case BinarySub:
		return "-"
	case BinaryMul:
		return "*"
	case BinaryDiv:
		return "/"
	case BinaryPow:
		return "^"
	default:
		return "?"
	}
}

// NumberLiteral holds an immutable rational value.
type NumberLiteral struct {
	Value *big.Rat
}

// NewNumberLiteral clones value to ensure immutability.
func NewNumberLiteral(value *big.Rat) *NumberLiteral {
	clone := new(big.Rat)
	if value != nil {
		clone.Set(value)
	}
	return &NumberLiteral{Value: clone}
}

func (n *NumberLiteral) exprNode() {}

// IsZero reports whether the literal equals 0.
func (n *NumberLiteral) IsZero() bool {
	return n != nil && n.Value != nil && n.Value.Sign() == 0
}

// IsOne reports whether the literal equals 1.
func (n *NumberLiteral) IsOne() bool {
	return n != nil && n.Value != nil && n.Value.Cmp(ratOne) == 0
}

// Symbol represents variables or named constants.
type Symbol struct {
	Name string
}

func (s *Symbol) exprNode() {}

func (s *Symbol) IsZero() bool { return false }

func (s *Symbol) IsOne() bool { return false }

// UnaryExpr applies a unary operator to a single operand.
type UnaryExpr struct {
	Op   UnaryOp
	Expr Expr
}

func (u *UnaryExpr) exprNode() {}

func (u *UnaryExpr) IsZero() bool {
	if u == nil || u.Expr == nil {
		return false
	}
	return u.Expr.IsZero()
}

func (u *UnaryExpr) IsOne() bool {
	if u == nil || u.Expr == nil {
		return false
	}
	if u.Op == UnaryPlus {
		return u.Expr.IsOne()
	}
	return false
}

// BinaryExpr applies an infix operator to two operands.
type BinaryExpr struct {
	Op    BinaryOp
	Left  Expr
	Right Expr
}

func (b *BinaryExpr) exprNode() {}

// IsZero is a leaf-only predicate for AST nodes. Binary expressions are not
// evaluated here, so this always returns false.
func (b *BinaryExpr) IsZero() bool { return false }

// IsOne is a leaf-only predicate for AST nodes. Binary expressions are not
// evaluated here, so this always returns false.
func (b *BinaryExpr) IsOne() bool { return false }

// CallExpr represents function application.
type CallExpr struct {
	Callee *Symbol
	Args   []Expr
}

func (c *CallExpr) exprNode() {}

// IsZero is a leaf-only predicate for AST nodes. Call expressions are not
// evaluated here, so this always returns false.
func (c *CallExpr) IsZero() bool { return false }

// IsOne is a leaf-only predicate for AST nodes. Call expressions are not
// evaluated here, so this always returns false.
func (c *CallExpr) IsOne() bool { return false }

// --- Helper Constructors ----------------------------------------------------

// NewVariable creates a Symbol representing a variable or named constant.
func NewVariable(name string) *Symbol {
	return &Symbol{Name: name}
}

// NewVar is an alias of NewVariable for compatibility with legacy helpers.
func NewVar(name string) *Symbol {
	return NewVariable(name)
}

// NewInteger constructs an integer literal from a big.Int value.
func NewInteger(value *big.Int) *NumberLiteral {
	if value == nil {
		return NewNumberLiteral(new(big.Rat))
	}
	r := new(big.Rat).SetInt(value)
	return NewNumberLiteral(r)
}

// NewAdd builds a binary addition expression.
func NewAdd(left, right Expr) *BinaryExpr {
	return &BinaryExpr{
		Op:    BinaryAdd,
		Left:  left,
		Right: right,
	}
}

// NewSub builds a binary subtraction expression.
func NewSub(left, right Expr) *BinaryExpr {
	return &BinaryExpr{
		Op:    BinarySub,
		Left:  left,
		Right: right,
	}
}

// NewMul builds a binary multiplication expression.
func NewMul(left, right Expr) *BinaryExpr {
	return &BinaryExpr{
		Op:    BinaryMul,
		Left:  left,
		Right: right,
	}
}

// NewDiv builds a binary division expression.
func NewDiv(left, right Expr) *BinaryExpr {
	return &BinaryExpr{
		Op:    BinaryDiv,
		Left:  left,
		Right: right,
	}
}

// NewPower builds an exponentiation expression.
func NewPower(base, exponent Expr) *BinaryExpr {
	return &BinaryExpr{
		Op:    BinaryPow,
		Left:  base,
		Right: exponent,
	}
}

// NewCall constructs a CallExpr with the provided callee name and arguments.
func NewCall(name string, args ...Expr) *CallExpr {
	callee := &Symbol{Name: name}
	callArgs := make([]Expr, len(args))
	copy(callArgs, args)
	return &CallExpr{
		Callee: callee,
		Args:   callArgs,
	}
}

// NewLog builds a logarithm call expression log(arg).
func NewLog(arg Expr) *CallExpr {
	return NewCall("log", arg)
}
