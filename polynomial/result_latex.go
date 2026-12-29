package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/lexer"
	"ferratica/parser"
)

// LaTeX for the results of the algebra operations (the *_latex fields of --output json).
//
// The operations return their results as text in the input syntax, the text every command reads
// back. ResultLaTeX reads that text with the engine's own parser and prints the tree with the one
// LaTeX printer (ast.FormatLaTeXNotation), so the LaTeX and the text are two printings of one
// tree: the tree the engine itself takes the result to be whenever the result is used again.
//
// Unlike FormatExpressionInlineLaTeX, nothing here falls back on rewriting text. Whatever is not
// read completely and exactly, or holds something with no agreed notation, is declined (ok false),
// and the caller then leaves the LaTeX out. A declined result is never typeset in part.

// resultWordsNotSymbols are words a result may hold that are not symbols: a status, a truth value,
// or the CLI's spelling of an infinity. An infinity is typeset only as a whole result
// (ResultLaTeX); inside an expression it has no meaning the printer could rely on.
var resultWordsNotSymbols = map[string]bool{
	"undefined": true, "oo": true, "inf": true, "infinity": true, "nan": true,
	"true": true, "false": true, "none": true, "null": true, "unsupported": true, "error": true,
}

// MaxResultLaTeXLength is the longest result text, in bytes, that is typeset; a longer one is
// declined. The printers build a sum of n terms in time proportional to n^2, so a result of
// thousands of terms (expand "(x+y+z+w)^32" has 6545, in 200 kB) would take a second to typeset where
// the operation took a twentieth of one, and no reader is shown a formula of that length. This is
// a limit on presentation only: the result itself is complete whatever its length.
const MaxResultLaTeXLength = 20000

// ResultLaTeX typesets one result: an expression in the input syntax, a signed infinity (oo, -oo)
// or a sum over the roots of a polynomial (Σ_{r: p(r) = 0} term). The LaTeX has no delimiters
// around it. ok is false for "undefined", for everything that is not one of these, and for a
// text longer than MaxResultLaTeXLength.
func ResultLaTeX(text string) (latex string, ok bool) {
	text = strings.TrimSpace(text)
	if len(text) > MaxResultLaTeXLength {
		return "", false
	}
	switch text {
	case "":
		return "", false
	case "oo", "+oo":
		return `\infty`, true
	case "-oo":
		return `-\infty`, true
	}
	if strings.Contains(text, rootSumOpen) {
		return rootSumResultLaTeX(text)
	}
	return expressionLaTeX(text)
}

// expressionLaTeX typesets one expression, or declines it. It is read by the parser with no
// error and with every product written out; a decimal number is declined, since the tree holds it
// as a fraction and the LaTeX would show another number form than the text; and every name must
// be one the printer writes safely.
func expressionLaTeX(text string) (string, bool) {
	tree, ok := parseResultExpression(text)
	if !ok {
		return "", false
	}
	return finishedLaTeX(ast.FormatLaTeXNotation(tree))
}

// finishedLaTeX declines output in which the printer marked a node it could not print.
func finishedLaTeX(latex string) (string, bool) {
	if latex == "" || strings.Contains(latex, "?") {
		return "", false
	}
	return latex, true
}

// parseResultExpression reads text as one expression and checks that it can be typeset faithfully.
func parseResultExpression(text string) (ast.Expr, bool) {
	text = strings.TrimSpace(text)
	if text == "" {
		return nil, false
	}
	scanner := lexer.NewScanner(text)
	previous := lexer.EOF
	// groups has an entry for each open parenthesis: how many more parenthesised groups may follow
	// it. Derivative(1)(f)(x) is one call, so two follow its first group; none follows any other.
	var groups []int
	follow, name := 0, ""
	// connectives: the words and and or join two conditions of a function by cases. They stand
	// between operands as an operator does, and are then no symbols of the tree.
	connectives := false
	for tok := scanner.Next(); tok.Type != lexer.EOF; tok = scanner.Next() {
		if tok.Type == lexer.Number && strings.ContainsAny(tok.Lexeme, ".eE") {
			return nil, false
		}
		// The parser reads two operands side by side as a product, so that 2x is 2*x; it then
		// also reads the words "no solution" as no*solution. A result writes every product
		// with *, so operands side by side mean the text is not a result expression.
		endsOperand := previous == lexer.Ident || previous == lexer.Number || previous == lexer.Imag ||
			previous == lexer.RParen || previous == lexer.RBracket
		if tok.Type == lexer.Ident && endsOperand && (tok.Lexeme == "and" || tok.Lexeme == "or") {
			connectives, previous, name = true, lexer.Comma, ""
			continue
		}
		switch tok.Type {
		case lexer.Ident, lexer.Number, lexer.Imag:
			if endsOperand {
				return nil, false
			}
		case lexer.LParen, lexer.LBracket:
			// name( is a call; anything else before a parenthesis is a product.
			inDerivative := previous == lexer.RParen && tok.Type == lexer.LParen && follow > 0
			if endsOperand && !(previous == lexer.Ident && tok.Type == lexer.LParen) && !inDerivative {
				return nil, false
			}
			switch {
			case tok.Type != lexer.LParen:
			case inDerivative:
				groups = append(groups, follow-1)
			case previous == lexer.Ident && name == ast.DerivativeHead:
				groups = append(groups, 2)
			default:
				groups = append(groups, 0)
			}
		case lexer.RParen:
			follow = 0
			if n := len(groups); n > 0 {
				follow, groups = groups[n-1], groups[:n-1]
			}
		}
		previous, name = tok.Type, tok.Lexeme
	}
	tree, errs := parser.Parse(text)
	if len(errs) > 0 || tree == nil || !typesettable(tree) {
		return nil, false
	}
	if connectives && (exprMentionsSymbol(tree, "and") || exprMentionsSymbol(tree, "or")) {
		return nil, false
	}
	// The text printer and the parser must agree on this tree: printed and read again it is the
	// same tree. The LaTeX printer places its parentheses by the rules of the text printer, so
	// this is a check of those rules on the very tree that is typeset.
	printed := ast.Format(tree)
	again, errs := parser.Parse(printed)
	if len(errs) > 0 || again == nil || ast.Format(again) != printed {
		return nil, false
	}
	return tree, true
}

// typesettable reports whether every node of the tree is one the LaTeX printer writes exactly.
func typesettable(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil
	case *ast.Symbol:
		return n != nil && safeLaTeXName(n.Name) && !resultWordsNotSymbols[strings.ToLower(n.Name)]
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && typesettable(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv, ast.BinaryPow:
			return typesettable(n.Left) && typesettable(n.Right)
		}
		return false
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || !safeLaTeXName(n.Callee.Name) && !ast.IsCondition(n) && !ast.IsRootNumber(n) {
			return false
		}
		for _, a := range n.Args {
			if !typesettable(a) {
				return false
			}
		}
		return true
	case *ast.ComplexLiteral:
		// The imaginary unit and its integer multiples; a floating-point value is declined.
		return n != nil && n.Real != nil && n.Imag != nil && n.Real.IsInt() && n.Imag.IsInt()
	}
	// A node this function does not know.
	return false
}

// safeLaTeXName reports whether a symbol or function name is ASCII letters, digits, _ and $,
// starting with a letter or _, or is π. Those the printer writes with characters KaTeX reads in
// strict mode; any other letter of Unicode is declined rather than guessed at.
func safeLaTeXName(name string) bool {
	if name == "π" {
		return true
	}
	if name == "" {
		return false
	}
	for i := 0; i < len(name); i++ {
		c := name[i]
		letter := c|0x20 >= 'a' && c|0x20 <= 'z'
		switch {
		case letter || c == '_':
		case i > 0 && (c >= '0' && c <= '9' || c == '$'):
		default:
			return false
		}
	}
	return true
}

// ConditionLaTeX typesets a relation between two expressions, as "conditions" holds them:
// "n != 0", "abs(r) < 1", "t > 0". It has exactly one relation sign, outside every parenthesis. Several
// relations may be joined by "and" or "or". "sqrt(a) integer" and "a real" say that a value is one.
func ConditionLaTeX(text string) (string, bool) {
	if at, ok := strings.CutPrefix(text, "conditions just before "); ok { // dsolve, with an impulse there
		out, ok := relationLaTeX(at)
		return `\text{conditions just before } ` + out, ok
	}
	for _, joint := range []string{" or ", " and "} { // "and" binds more tightly
		if left, right, ok := cutOutsideParentheses(text, joint); ok {
			l, okLeft := ConditionLaTeX(left)
			r, okRight := ConditionLaTeX(right)
			return l + ` \text{` + joint + `} ` + r, okLeft && okRight
		}
	}
	for word, set := range map[string]string{" integer": `\mathbb{Z}`, " real": `\mathbb{R}`} {
		if e, ok := strings.CutSuffix(text, word); ok {
			out, ok := ResultLaTeX(e)
			return out + ` \in ` + set, ok
		}
	}
	return relationLaTeX(text)
}

// cutOutsideParentheses is strings.Cut at the first sep that no parenthesis encloses.
func cutOutsideParentheses(text, sep string) (before, after string, found bool) {
	depth := 0
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		}
		if depth == 0 && strings.HasPrefix(text[i:], sep) {
			return text[:i], text[i+len(sep):], true
		}
	}
	return text, "", false
}

func relationLaTeX(text string) (string, bool) {
	signs := []struct{ text, latex string }{
		{"!=", `\neq`}, {"<=", `\le`}, {">=", `\ge`}, {"<", "<"}, {">", ">"}, {"=", "="},
	}
	at, found, depth := -1, signs[0], 0
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '(', '[', '{':
			depth++
			continue
		case ')', ']', '}':
			depth--
			continue
		}
		if depth != 0 {
			continue
		}
		for _, s := range signs {
			if strings.HasPrefix(text[i:], s.text) {
				if at >= 0 {
					return "", false // a second relation sign
				}
				at, found = i, s
				i += len(s.text) - 1
				break
			}
		}
	}
	if at < 0 || depth != 0 {
		return "", false
	}
	left, ok := ResultLaTeX(text[:at])
	if !ok {
		return "", false
	}
	right, ok := ResultLaTeX(text[at+len(found.text):])
	if !ok {
		return "", false
	}
	return left + " " + found.latex + " " + right, true
}

// AnswerLaTeX typesets an antiderivative for the answer_latex field of integrate's JSON. It is
// ResultLaTeX wherever that gives a result, so an antiderivative and the result of an algebra
// subcommand are written in one notation (C_{1}, \left|x\right|, \sqrt[3]{x}, a sum over roots
// as \sum_{z \,:\, p = 0}). Where ResultLaTeX declines (a decimal number, a name it does not
// vouch for, a text over MaxResultLaTeXLength) the answer is typeset as it was before the notation
// existed, by FormatExpressionInlineLaTeX: an answer that had LaTeX then has LaTeX now.
func AnswerLaTeX(text string) string {
	if latex, ok := ResultLaTeX(text); ok {
		return latex
	}
	return FormatExpressionInlineLaTeX(text)
}

// LaTeXList writes items, already LaTeX, as the list [a, b, c] that the text results print.
func LaTeXList(items []string) string {
	if len(items) == 0 {
		return `\left[\,\right]`
	}
	return `\left[` + strings.Join(items, ", ") + `\right]`
}

// LaTeXMatrix writes rows of entries, already LaTeX, as a bracketed matrix. ok is false for no
// rows, an empty row or rows of different lengths.
func LaTeXMatrix(rows [][]string) (string, bool) {
	if len(rows) == 0 || len(rows[0]) == 0 {
		return "", false
	}
	lines := make([]string, len(rows))
	for i, row := range rows {
		if len(row) != len(rows[0]) {
			return "", false
		}
		lines[i] = strings.Join(row, " & ")
	}
	return `\begin{bmatrix}` + strings.Join(lines, ` \\ `) + `\end{bmatrix}`, true
}

const rootSumOpen = "Σ_{"

// rootSumResultLaTeX typesets a result with sums over the roots of polynomials, the form the
// inverse Z-transform prints for the poles of an irreducible factor:
//
//	Σ_{r: r^3-r-1 = 0} (-6/23*r^2+9/23*r+4/23)*r^n
//
// The result is a sum of terms separated by " + " outside every parenthesis. A term is an
// expression, or Σ_{v: p = 0} followed by one summand, which is a product: the sum over the roots
// ends where the term ends. The condition is typeset, not quoted: \sum_{r \,:\, p = 0}. Anything
// else, such as a summand that is itself a sum, where the reach of Σ would be a guess, is declined.
func rootSumResultLaTeX(text string) (string, bool) {
	terms, ok := splitTopLevelPlus(text)
	if !ok {
		return "", false
	}
	parts := make([]string, len(terms))
	for i, term := range terms {
		term = strings.TrimSpace(term)
		if !strings.HasPrefix(term, rootSumOpen) {
			if strings.Contains(term, rootSumOpen) {
				return "", false
			}
			part, ok := expressionLaTeX(term)
			if !ok {
				return "", false
			}
			parts[i] = part
			continue
		}
		rest := term[len(rootSumOpen):]
		end := strings.Index(rest, "}")
		if end < 0 {
			return "", false
		}
		subscript, summand := rest[:end], strings.TrimSpace(rest[end+1:])
		variable, condition, found := strings.Cut(subscript, ":")
		variable = strings.TrimSpace(variable)
		if !found || !IsIdentifierString(variable) || !safeLaTeXName(variable) || strings.Contains(summand, rootSumOpen) {
			return "", false
		}
		polynomialText, zero, found := strings.Cut(condition, "=")
		if !found || strings.TrimSpace(zero) != "0" {
			return "", false
		}
		variableLaTeX, ok := expressionLaTeX(variable)
		if !ok {
			return "", false
		}
		conditionLaTeX, ok := expressionLaTeX(polynomialText)
		if !ok {
			return "", false
		}
		tree, ok := parseResultExpression(summand)
		if !ok {
			return "", false
		}
		// The summand must be a product, a quotient, a power or one operand: after a sum or a
		// leading sign the text itself does not say how far Σ reaches.
		switch n := tree.(type) {
		case *ast.UnaryExpr:
			return "", false
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
				return "", false
			}
		}
		summandLaTeX, ok := finishedLaTeX(ast.FormatLaTeXNotation(tree))
		if !ok {
			return "", false
		}
		parts[i] = `\sum_{` + variableLaTeX + ` \,:\, ` + conditionLaTeX + ` = 0} ` + summandLaTeX
	}
	return strings.Join(parts, " + "), true
}

// splitTopLevelPlus splits text at each " + " outside parentheses, brackets and braces. ok is
// false when they do not balance.
func splitTopLevelPlus(text string) ([]string, bool) {
	var terms []string
	depth, start := 0, 0
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
			if depth < 0 {
				return nil, false
			}
		case ' ':
			if depth == 0 && strings.HasPrefix(text[i:], " + ") {
				terms = append(terms, text[start:i])
				start = i + 3
				i += 2
			}
		}
	}
	if depth != 0 {
		return nil, false
	}
	return append(terms, text[start:]), true
}
