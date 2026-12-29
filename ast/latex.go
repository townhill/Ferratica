package ast

import (
	"fmt"
	"math/big"
	"strings"
)

// FormatLaTeX renders an AST expression as inline LaTeX (without surrounding $...$).
func FormatLaTeX(e Expr) string {
	return latexPrinter{}.format(e, precLowest, false)
}

// FormatLaTeXNotation renders an expression as FormatLaTeX does, by the same printer, with the
// usual notation where FormatLaTeX prints a name as written: see latex_notation.go. Its output
// uses only commands KaTeX defines, and different symbols never print alike.
func FormatLaTeXNotation(e Expr) string {
	return latexPrinter{notation: true}.format(e, precLowest, false)
}

// latexPrinter is the one LaTeX printer. notation selects the forms of latex_notation.go.
type latexPrinter struct{ notation bool }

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

// latexConstantSymbols maps each named constant of the engine that LaTeX writes with a command of
// its own to that command. The integrator's constants are pi (also written π), Euler's number e and
// the imaginary unit i (also I) (polynomial.IsBuiltinConstantName); e and i are letters in LaTeX as
// well, so only pi needs one. Other names, Greek or multi-letter, are ordinary symbols and print as
// written.
var latexConstantSymbols = map[string]string{
	"pi":        `\pi`,
	"π":         `\pi`,
	CatalanName: `\mathrm{Catalan}`,
}

// LaTeXSymbolName returns the LaTeX for a symbol name: the command of a named constant (pi and π
// give \pi), or the name itself. A command such as \pi ends at the first non-letter, so it must not
// be followed directly by a letter: FormatLaTeX never writes a letter right after a symbol (a
// product is written with \cdot, a power with ^{...}), and callers that splice its output must
// keep a separator too.
func LaTeXSymbolName(name string) string {
	if command, ok := latexConstantSymbols[name]; ok {
		return command
	}
	return name
}

func latexFuncName(name string) string {
	if f, ok := LookupFunction(name, AnyArgs); ok && f.LaTeX != "" {
		return f.LaTeX
	}
	switch strings.ToLower(name) {
	case "sin", "cos", "tan", "sec", "csc", "cot":
		return "\\" + strings.ToLower(name)
	case "sinh", "cosh", "tanh", "coth":
		return "\\" + strings.ToLower(name)
	case "sech", "csch":
		// Neither LaTeX nor KaTeX defines \sech or \csch (amsmath has \sinh, \cosh, \tanh and
		// \coth only), so these are operator names, like erf below.
		return "\\operatorname{" + strings.ToLower(name) + "}"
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
	case "erf", "erfc", "li":
		// LaTeX and KaTeX define no \erf, \erfc, \li, \Si, \Ci or \Ei: an undefined command does not
		// compile, so these are operator names, in their usual spelling (DLMF 7.2.1-7.2.2, 6.2.5, 6.2.8-6.2.11).
		return "\\operatorname{" + strings.ToLower(name) + "}"
	case "si":
		return "\\operatorname{Si}"
	case "ci":
		return "\\operatorname{Ci}"
	case "ei":
		return "\\operatorname{Ei}"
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

func (p latexPrinter) format(e Expr, parentPrec int, isRightChild bool) string {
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
		if p.notation {
			return notationSymbolName(n.Name)
		}
		return LaTeXSymbolName(n.Name)
	case *ComplexLiteral:
		if p.notation {
			if out, ok := notationComplex(n, parentPrec); ok {
				return out
			}
		}
		real := formatFloatForParser(n.Real)
		imag := formatFloatForParser(n.Imag)
		if strings.HasPrefix(imag, "-") {
			return fmt.Sprintf("(%s - %si)", real, strings.TrimPrefix(imag, "-"))
		}
		return fmt.Sprintf("(%s + %si)", real, imag)
	case *UnaryExpr:
		inner := p.format(n.Expr, precUnary, true)
		switch n.Op {
		case UnaryPlus:
			if precedenceOf(n) < parentPrec {
				return "(" + inner + ")"
			}
			return inner
		case UnaryMinus:
			// An operand that binds looser than the sign has put itself in parentheses already;
			// the notation forms do not add a second pair, -((x^{2})).
			if needsParenUnaryInner(n.Expr) && !(p.notation && precedenceOf(n.Expr) < precUnary) {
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
			left := p.format(n.Left, opPrec, false)
			right := p.format(n.Right, opPrec, true)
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
			left := p.format(n.Left, opPrec, false)
			right := p.format(n.Right, opPrec, true)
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
			num := p.format(n.Left, precLowest, false)
			den := p.format(n.Right, precLowest, true)
			out := "\\frac{" + num + "}{" + den + "}"
			if opPrec < parentPrec {
				return "(" + out + ")"
			}
			return out
		case BinaryPow:
			base := p.format(n.Left, opPrec, false)
			exp := p.format(n.Right, precLowest, true)
			if needsParenBinaryLeft(n, n.Left) || latexBaseHasScript(n.Left, p.notation) {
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
		if IsPiecewiseCall(n) {
			return p.piecewise(n, parentPrec)
		}
		if IsCondition(n) {
			return p.condition(n)
		}
		if IsRootNumber(n) {
			n = RootNumberCall(n)
		}
		name := strings.ToLower(n.Callee.Name)
		if p.notation {
			if out, ok := p.notationCall(n); ok {
				return out
			}
		}
		latexName := latexFuncName(n.Callee.Name)
		if p.notation {
			latexName = notationFuncName(n.Callee.Name, len(n.Args))
		}
		if name == "sqrt" && len(n.Args) == 1 {
			arg := p.format(n.Args[0], precLowest, false)
			return "\\sqrt{" + arg + "}"
		}
		if name == "exp" && len(n.Args) == 1 {
			arg := p.format(n.Args[0], precLowest, false)
			return "e^{" + arg + "}"
		}

		args := make([]string, 0, len(n.Args))
		for _, a := range n.Args {
			args = append(args, p.format(a, precLowest, false))
		}
		return latexName + "\\left(" + strings.Join(args, ", ") + "\\right)"
	default:
		return "<?>"
	}
}

// latexBaseHasScript reports whether the base of a power prints with a superscript or a postfix
// mark of its own, so that it needs parentheses: exp(x)^2 is (e^{x})^{2}, since e^{x}^{2} is a
// double superscript, which neither LaTeX nor KaTeX accepts, and factorial(n)^2 is (n!)^{2}. The
// derivative of a function without a definition, f'(x), has its mark above it (notationDerivative).
func latexBaseHasScript(base Expr, notation bool) bool {
	call, ok := base.(*CallExpr)
	if ok && notation && IsDerivativeCall(call) {
		return true
	}
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	switch strings.ToLower(call.Callee.Name) {
	case "exp":
		return true
	case "factorial":
		return notation
	}
	return false
}
