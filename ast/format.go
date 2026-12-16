package ast

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	precLowest = iota
	precAdd
	precMul
	precPow
	precUnary
	precCall
	precAtom
)

// Format returns an infix expression string that round-trips through parser.Parse.
func Format(e Expr) string {
	return formatInfix(e, precLowest, false)
}

func formatFloatForParser(f *big.Float) string {
	if f == nil {
		return "0"
	}
	// Parser accepts decimal numbers without exponent notation.
	s := f.Text('f', -1)
	if strings.Contains(s, ".") {
		s = strings.TrimRight(s, "0")
		s = strings.TrimRight(s, ".")
	}
	if s == "" || s == "-0" {
		return "0"
	}
	return s
}

func formatInfix(e Expr, parentPrec int, isRightChild bool) string {
	if e == nil {
		return "0"
	}

	switch n := e.(type) {
	case *NumberLiteral:
		if n.Value == nil {
			return "0"
		}
		if n.Value.IsInt() {
			return n.Value.Num().String()
		}
		return n.Value.RatString()
	case *Symbol:
		if n.Name == "" {
			return "<?>"
		}
		return n.Name
	case *ComplexLiteral:
		real := formatFloatForParser(n.Real)
		imag := formatFloatForParser(n.Imag)
		imagAbs := imag
		sign := "+"
		if strings.HasPrefix(imag, "-") {
			sign = "-"
			imagAbs = strings.TrimPrefix(imag, "-")
		}
		return fmt.Sprintf("(%s%s%si)", real, sign, imagAbs)
	case *CallExpr:
		if n.Callee == nil {
			return "<?>"
		}
		if IsDerivativeCall(n) {
			return fmt.Sprintf("Derivative(%s)(%s)(%s)", formatInfix(n.Args[0], precLowest, false),
				formatInfix(n.Args[1], precLowest, false), formatInfix(n.Args[2], precLowest, false))
		}
		args := make([]string, len(n.Args))
		for i, arg := range n.Args {
			argStr := formatInfix(arg, precLowest, false)
			if strings.EqualFold(n.Callee.Name, "arctan") && len(n.Args) == 1 {
				if bin, ok := arg.(*BinaryExpr); ok && bin != nil && bin.Op == BinaryDiv {
					left := formatInfix(bin.Left, precLowest, false)
					right := formatInfix(bin.Right, precLowest, true)
					argStr = "(" + left + ")/(" + right + ")"
				}
			}
			args[i] = argStr
		}
		if IsListCall(n) {
			return "[" + strings.Join(args, ", ") + "]"
		}
		return fmt.Sprintf("%s(%s)", n.Callee.Name, strings.Join(args, ", "))
	case *UnaryExpr:
		inner := formatInfix(n.Expr, precUnary, true)
		var out string
		switch n.Op {
		case UnaryPlus:
			out = inner
		case UnaryMinus:
			if needsParenUnaryInner(n.Expr) {
				inner = "(" + inner + ")"
			}
			out = "-" + inner
		default:
			out = "?" + inner
		}
		if precedenceOf(n) < parentPrec {
			return "(" + out + ")"
		}
		return out
	case *BinaryExpr:
		opPrec := precedenceOf(n)
		left := formatInfix(n.Left, opPrec, false)
		right := formatInfix(n.Right, opPrec, true)

		if needsParenBinaryLeft(n, n.Left) {
			left = "(" + left + ")"
		}
		if needsParenBinaryRight(n, n.Right, isRightChild) {
			right = "(" + right + ")"
		}

		out := left + n.Op.String() + right
		if opPrec < parentPrec {
			return "(" + out + ")"
		}
		return out
	default:
		return "<?>"
	}
}

func precedenceOf(e Expr) int {
	switch n := e.(type) {
	case *BinaryExpr:
		switch n.Op {
		case BinaryAdd, BinarySub:
			return precAdd
		case BinaryMul, BinaryDiv:
			return precMul
		case BinaryPow:
			return precPow
		default:
			return precLowest
		}
	case *UnaryExpr:
		return precUnary
	case *CallExpr:
		return precCall
	case *NumberLiteral, *Symbol, *ComplexLiteral:
		return precAtom
	default:
		return precLowest
	}
}

func needsParenUnaryInner(inner Expr) bool {
	if inner == nil {
		return false
	}
	switch inner.(type) {
	case *BinaryExpr:
		return true
	default:
		return false
	}
}

func needsParenBinaryLeft(parent *BinaryExpr, left Expr) bool {
	if parent == nil || left == nil {
		return false
	}
	// (-x)^2 must keep parentheses around the base.
	if parent.Op == BinaryPow {
		if _, ok := left.(*UnaryExpr); ok {
			return true
		}
		if bin, ok := left.(*BinaryExpr); ok && bin.Op == BinaryPow {
			return true
		}
		// A negative or fractional literal base prints as "-p" or "p/q", which
		// binds LOOSER than ^: the text -1^n reads as -(1^n) and 1/2^n as
		// 1/(2^n). Both are different functions from (-1)^n and (1/2)^n.
		if lit, ok := left.(*NumberLiteral); ok && numberLiteralPrintsCompound(lit) {
			return true
		}
	}
	return false
}

// numberLiteralPrintsCompound reports whether a literal prints as a compound
// expression, either a negative number ("-3", "-1/2") or a ratio ("1/2").
func numberLiteralPrintsCompound(n *NumberLiteral) bool {
	if n == nil || n.Value == nil {
		return false
	}
	return n.Value.Sign() < 0 || !n.Value.IsInt()
}

// numberLiteralPrintsRatio reports whether a literal prints as p/q.
func numberLiteralPrintsRatio(n *NumberLiteral) bool {
	return n != nil && n.Value != nil && !n.Value.IsInt()
}

func needsParenBinaryRight(parent *BinaryExpr, right Expr, isRightChild bool) bool {
	if parent == nil || right == nil {
		return false
	}
	rightPrec := precedenceOf(right)
	parentPrec := precedenceOf(parent)

	switch parent.Op {
	case BinarySub:
		return rightPrec == parentPrec
	case BinaryDiv:
		// x/(1/2) must not print as x/1/2, which reads (x/1)/2.
		if lit, ok := right.(*NumberLiteral); ok && numberLiteralPrintsRatio(lit) {
			return true
		}
		return rightPrec == parentPrec
	case BinaryPow:
		// a^(b*c), a^(b+c), a^(-x), etc.
		if bin, ok := right.(*BinaryExpr); ok {
			return bin.Op != BinaryPow
		}
		if _, ok := right.(*UnaryExpr); ok {
			return true
		}
		// x^(1/2) must not print as x^1/2, which reads (x^1)/2.
		if lit, ok := right.(*NumberLiteral); ok && numberLiteralPrintsRatio(lit) {
			return true
		}
		return false
	case BinaryAdd, BinaryMul:
		// Preserve associativity for right-nested subtraction/division.
		if isRightChild && rightPrec == parentPrec {
			if bin, ok := right.(*BinaryExpr); ok && (bin.Op == BinarySub || bin.Op == BinaryDiv) {
				return true
			}
		}
	}
	return false
}

// FormatS returns a simple S-expression representation of the AST.
// Examples:
//   - (+ (* 3 (^ x 3)) (+ (^ x 2) (+ x 5)))
//   - (sin x) for calls
func FormatS(e Expr) string {
	switch n := e.(type) {
	case *NumberLiteral:
		if n == nil || n.Value == nil {
			return "0"
		}
		return n.Value.RatString()
	case *Symbol:
		if n == nil {
			return "<?>"
		}
		return n.Name
	case *UnaryExpr:
		op := n.Op.String()
		return fmt.Sprintf("(%s %s)", op, FormatS(n.Expr))
	case *BinaryExpr:
		op := n.Op.String()
		return fmt.Sprintf("(%s %s %s)", op, FormatS(n.Left), FormatS(n.Right))
	case *CallExpr:
		if n == nil || n.Callee == nil {
			return "<?>"
		}
		var b strings.Builder
		b.WriteString("(")
		b.WriteString(n.Callee.Name)
		for _, a := range n.Args {
			b.WriteByte(' ')
			b.WriteString(FormatS(a))
		}
		b.WriteByte(')')
		return b.String()
	case *ComplexLiteral:
		real := formatFloatForParser(n.Real)
		imag := formatFloatForParser(n.Imag)
		return fmt.Sprintf("(complex %s %s)", real, imag)
	default:
		return "<?>"
	}
}

// IsDerivativeHead reports the Derivative(n) that starts Mathematica's Derivative(n)(f)(u).
func IsDerivativeHead(c *CallExpr) bool {
	return c != nil && c.Callee != nil && c.Callee.Name == "Derivative" && len(c.Args) == 1
}

// IsDerivativeCall reports the three-argument call the parser makes of Derivative(n)(f)(u).
func IsDerivativeCall(c *CallExpr) bool {
	return c != nil && c.Callee != nil && c.Callee.Name == "Derivative" && len(c.Args) == 3
}

// ListHead is the callee of the call the parser makes of a list literal [a, b, ...].
const ListHead = "List"

// IsListCall reports the call of a list literal.
func IsListCall(c *CallExpr) bool {
	return c != nil && c.Callee != nil && c.Callee.Name == ListHead
}
