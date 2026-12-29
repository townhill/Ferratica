package ast

import (
	"math/big"
	"strings"
)

// The notation forms of the LaTeX printer (FormatLaTeXNotation). FormatLaTeX prints every name as
// written, which the answers of integrate have always had; a result shown to a reader wants C_{1}
// for the constant C1, \lambda for lambda and |x| for abs(x). Everything here is a choice of
// notation for one node: the tree, the grouping and the parentheses are those of latex.go.
//
// Every command written is one KaTeX defines. Different symbols never print alike: a name is
// either printed as written, or changed in a way no other name is (see notationSymbolName).

// latexGreekNames are the symbol names that are spelled-out Greek letters with a command of the
// same name. omicron has no command, and Pi is left out so that it is not read as the constant.
var latexGreekNames = func() map[string]bool {
	names := map[string]bool{}
	for _, n := range strings.Fields(`alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi rho sigma tau
		upsilon phi chi psi omega Gamma Delta Theta Lambda Xi Sigma Upsilon Phi Psi Omega`) {
		names[n] = true
	}
	return names
}()

// notationSymbolName is LaTeXSymbolName with:
//   - letters followed by digits as a subscript: C1 is C_{1}, x12 is x_{12};
//   - a spelled-out Greek letter as its command: lambda is \lambda, alpha2 is \alpha_{2};
//   - the characters _ and $, which an identifier may hold and math mode reads as a subscript and
//     as the end of the formula, escaped: x_1 is x\_1, so it stays different from x1.
//
// A command is never followed directly by a letter: see LaTeXSymbolName.
func notationSymbolName(name string) string {
	if command, ok := latexConstantSymbols[name]; ok {
		return command
	}
	head, digits := name, ""
	if i := strings.IndexAny(name, "0123456789"); i > 0 && isASCIILetters(name[:i]) && isASCIIDigits(name[i:]) {
		head, digits = name[:i], name[i:]
	}
	switch {
	case latexGreekNames[head]:
		head = `\` + head
	default:
		head = strings.NewReplacer("_", `\_`, "$", `\$`).Replace(head)
	}
	if digits != "" {
		return head + "_{" + digits + "}"
	}
	return head
}

func isASCIILetters(s string) bool {
	for i := 0; i < len(s); i++ {
		if c := s[i] | 0x20; c < 'a' || c > 'z' {
			return false
		}
	}
	return s != ""
}

func isASCIIDigits(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return s != ""
}

// notationFuncName is latexFuncName with the gamma functions in their usual letters and a function
// named by one letter, f(x) or the unit step u(t), as that letter. A product is always written
// with \cdot, so a letter directly before a parenthesis is a function applied to its argument. A
// name that is not letters and digits has its _ escaped, so that \operatorname{...} stays one name.
//
// The gamma functions follow the engine's spelling (polynomial.isUpperGammaSpelling): with one
// argument every spelling is the gamma function, \Gamma(x); with two, GAMMA(s, z) and Gamma(s, z)
// are the upper incomplete function \Gamma(s, z) and only gamma(s, z) is the lower one,
// \gamma(s, z) (the letters of DLMF 8.2.1 and 8.2.2). The two never print alike.
func notationFuncName(name string, args int) string {
	switch {
	case args == 1 && strings.EqualFold(name, "gamma"):
		return `\Gamma`
	case args == 2 && (name == "GAMMA" || name == "Gamma"):
		return `\Gamma`
	case args == 2 && name == "gamma":
		return `\gamma`
	case strings.EqualFold(name, "gamma"):
		return `\operatorname{` + name + "}"
	case len(name) == 1 && isASCIILetters(name):
		return name
	}
	out := latexFuncName(name)
	if f, ok := LookupFunction(name, args); ok && f.LaTeX != "" {
		return out
	}
	if strings.HasPrefix(out, `\operatorname{`) {
		return `\operatorname{` + strings.NewReplacer("_", `\_`, "$", `\$`).Replace(name) + "}"
	}
	return out
}

// notationCall prints the calls that have a notation of their own: abs(x) as |x|, cbrt(x) as a
// cube root, binomial(n, k) as a binomial coefficient and factorial(n) as n!. Each is one
// delimited group, except n!, whose argument is parenthesized unless it is a symbol or a
// nonnegative integer, and which is parenthesized as the base of a power (latexBaseHasScript).
//
// The derivative of a function without a definition, Derivative(n)(f)(u), is written with primes up
// to the third order, f'(u), and with the order in parentheses above it, f^{(4)}(u); with several
// arguments it has one order for each, f^{(1,0)}(u, v). It is parenthesized as the base of a power
// too, since f^{(4)}(u)^{2} reads the exponent on the argument.
func (p latexPrinter) notationCall(n *CallExpr) (string, bool) {
	if IsDerivativeCall(n) {
		return p.notationDerivative(n), true
	}
	args := make([]string, len(n.Args))
	for i, a := range n.Args {
		args[i] = p.format(a, precLowest, false)
	}
	if IsItemCall(n) {
		return "{" + p.format(n.Args[0], precCall, true) + "}_{" + args[1] + "}", true
	}
	if n.Callee.Name == ListHead {
		// The list [a, b, c] of the input syntax, as the text results print it.
		if len(args) == 0 {
			return `\left[\,\right]`, true
		}
		return `\left[` + strings.Join(args, ", ") + `\right]`, true
	}
	switch name := strings.ToLower(n.Callee.Name); {
	case name == "abs" && len(args) == 1:
		return `\left|` + args[0] + `\right|`, true
	case name == "cbrt" && len(args) == 1:
		return `\sqrt[3]{` + args[0] + "}", true
	case name == "binomial" && len(args) == 2:
		return `\binom{` + args[0] + "}{" + args[1] + "}", true
	case name == "factorial" && len(args) == 1:
		switch a := n.Args[0].(type) {
		case *Symbol:
			return args[0] + "!", true
		case *NumberLiteral:
			if a != nil && a.Value != nil && a.Value.IsInt() && a.Value.Sign() >= 0 {
				return args[0] + "!", true
			}
		}
		return `\left(` + args[0] + `\right)!`, true
	}
	return "", false
}

func (p latexPrinter) notationDerivative(n *CallExpr) string {
	orders, f, at := DerivativeParts(n)
	list := func(items []Expr, sep string) string {
		out := make([]string, len(items))
		for i, item := range items {
			out[i] = p.format(item, precLowest, false)
		}
		return strings.Join(out, sep)
	}
	var name string
	if sym, ok := f.(*Symbol); ok && sym != nil && sym.Name != "" {
		name = notationFuncName(sym.Name, len(at))
	} else {
		name = `\left(` + p.format(f, precLowest, false) + `\right)`
	}
	mark := "^{(" + list(orders, ",") + ")}"
	if k, ok := orders[0].(*NumberLiteral); ok && len(orders) == 1 && k != nil && k.Value != nil && k.Value.IsInt() {
		if k.Value.Sign() > 0 && k.Value.Cmp(big.NewRat(3, 1)) <= 0 {
			mark = strings.Repeat("'", int(k.Value.Num().Int64()))
		}
	}
	return name + mark + `\left(` + list(at, ", ") + `\right)`
}

// notationComplex prints a complex literal whose parts are integers, which is what the parser
// makes of the imaginary unit: i for the unit, and (a + b \cdot i) for any other, with a zero
// part left out. ok is false for parts that are not integers; those are floating-point values,
// and the printer writes them as FormatLaTeX does.
func notationComplex(n *ComplexLiteral, parentPrec int) (string, bool) {
	if n == nil || n.Real == nil || n.Imag == nil || !n.Real.IsInt() || !n.Imag.IsInt() {
		return "", false
	}
	re, _ := n.Real.Int(nil)
	im, _ := n.Imag.Int(nil)
	if re.Sign() == 0 && im.IsInt64() && im.Int64() == 1 {
		return "i", true
	}
	var out string
	switch {
	case im.Sign() == 0:
		out = re.String()
	case re.Sign() == 0:
		out = im.String() + ` \cdot i`
	case im.Sign() < 0:
		out = re.String() + " - " + new(big.Int).Neg(im).String() + ` \cdot i`
	default:
		out = re.String() + " + " + im.String() + ` \cdot i`
	}
	if parentPrec > precLowest {
		return "(" + out + ")", true
	}
	return out, true
}
