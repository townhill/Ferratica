package ast

import (
	"fmt"
	"math/big"
	"strings"
)

// FormatLaTeX renders an AST expression as inline LaTeX (without surrounding $...$).
func FormatLaTeX(e Expr) string {
	return formatLaTeX(e, precLowest, false)
}

func formatRatLaTeX(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())
	sign := ""
	if num.Sign() < 0 {
		sign = "-"
		num.Abs(num)
	}
	return fmt.Sprintf("%s\\frac{%s}{%s}", sign, num.String(), den.String())
}

func latexFuncName(name string) string {
	switch strings.ToLower(name) {
	case "sin", "cos", "tan", "sec", "csc", "cot":
		return "\\" + strings.ToLower(name)
	case "sinh", "cosh", "tanh", "sech", "csch", "coth":
		return "\\" + strings.ToLower(name)
	case "arcsin":
		return "\\arcsin"
	case "arccos":
		return "\\arccos"
	case "arctan":
		return "\\arctan"
	case "arccot":
		return "\\operatorname{arccot}"
	case "arcsec":
		return "\\operatorname{arcsec}"
	case "arccsc":
		return "\\operatorname{arccsc}"
	case "log":
		return "\\log"
	case "exp":
		return "\\exp"
	case "sqrt":
		return "\\sqrt"
	case "erf", "erfc", "si", "ci", "ei", "li":
		return "\\" + strings.ToLower(name)
	case "digamma":
		return "\\psi"
	case "polygamma", "trigamma":
		return "\\operatorname{PolyGamma}"
	case "omega":
		return "\\omega"
	default:
		return "\\operatorname{" + name + "}"
	}
}

func formatLaTeX(e Expr, parentPrec int, isRightChild bool) string {
	if e == nil {
		return "0"
	}

	switch n := e.(type) {
	case *NumberLiteral:
		if n == nil || n.Value == nil {
			return "0"
		}
		return formatRatLaTeX(n.Value)
	case *Symbol:
		if n == nil || n.Name == "" {
			return "<?>"
		}
		return n.Name
	case *ComplexLiteral:
		real := formatFloatForParser(n.Real)
		imag := formatFloatForParser(n.Imag)
		if strings.HasPrefix(imag, "-") {
			return fmt.Sprintf("(%s - %si)", real, strings.TrimPrefix(imag, "-"))
		}
		return fmt.Sprintf("(%s + %si)", real, imag)
	case *UnaryExpr:
		inner := formatLaTeX(n.Expr, precUnary, true)
		switch n.Op {
		case UnaryPlus:
			if precedenceOf(n) < parentPrec {
				return "(" + inner + ")"
			}
			return inner
		case UnaryMinus:
			if needsParenUnaryInner(n.Expr) {
				inner = "(" + inner + ")"
			}
			out := "-" + inner
			if precedenceOf(n) < parentPrec {
				return "(" + out + ")"
			}
			return out
		default:
			return "?" + inner
		}
	case *BinaryExpr:
		opPrec := precedenceOf(n)

		switch n.Op {
		case BinaryAdd, BinarySub:
			left := formatLaTeX(n.Left, opPrec, false)
			right := formatLaTeX(n.Right, opPrec, true)
			if needsParenBinaryLeft(n, n.Left) {
				left = "(" + left + ")"
			}
			if needsParenBinaryRight(n, n.Right, isRightChild) {
				right = "(" + right + ")"
			}
			op := " + "
			if n.Op == BinarySub {
				op = " - "
			}
			out := left + op + right
			if opPrec < parentPrec {
				return "(" + out + ")"
			}
			return out
		case BinaryMul:
			left := formatLaTeX(n.Left, opPrec, false)
			right := formatLaTeX(n.Right, opPrec, true)
			if needsParenBinaryLeft(n, n.Left) {
				left = "(" + left + ")"
			}
			if needsParenBinaryRight(n, n.Right, isRightChild) {
				right = "(" + right + ")"
			}
			out := left + " \\cdot " + right
			if opPrec < parentPrec {
				return "(" + out + ")"
			}
			return out
		case BinaryDiv:
			num := formatLaTeX(n.Left, precLowest, false)
			den := formatLaTeX(n.Right, precLowest, true)
			out := "\\frac{" + num + "}{" + den + "}"
			if opPrec < parentPrec {
				return "(" + out + ")"
			}
			return out
		case BinaryPow:
			base := formatLaTeX(n.Left, opPrec, false)
			exp := formatLaTeX(n.Right, precLowest, true)
			if needsParenBinaryLeft(n, n.Left) {
				base = "(" + base + ")"
			}
			out := base + "^{" + exp + "}"
			if opPrec < parentPrec {
				return "(" + out + ")"
			}
			return out
		default:
			return "<?>"
		}
	case *CallExpr:
		if n == nil || n.Callee == nil {
			return "<?>"
		}
		name := strings.ToLower(n.Callee.Name)
		latexName := latexFuncName(n.Callee.Name)
		if name == "sqrt" && len(n.Args) == 1 {
			arg := formatLaTeX(n.Args[0], precLowest, false)
			return "\\sqrt{" + arg + "}"
		}
		if name == "exp" && len(n.Args) == 1 {
			arg := formatLaTeX(n.Args[0], precLowest, false)
			return "e^{" + arg + "}"
		}

		args := make([]string, 0, len(n.Args))
		for _, a := range n.Args {
			args = append(args, formatLaTeX(a, precLowest, false))
		}
		return latexName + "\\left(" + strings.Join(args, ", ") + "\\right)"
	default:
		return "<?>"
	}
}
