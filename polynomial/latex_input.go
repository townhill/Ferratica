package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"strings"
	"unicode"
)

// LaTeXString renders a CAS expression as inline LaTeX without math delimiters.
func LaTeXString(expr string) (string, error) {
	if strings.TrimSpace(expr) == "" {
		return "", fmt.Errorf("latex requires a non-empty expression")
	}
	return FormatExpressionInlineLaTeX(expr), nil
}

// ParseLaTeXString converts a conservative subset of standard inline LaTeX
// notation into this CAS's textual expression syntax and validates the result.
func ParseLaTeXString(input string) (string, error) {
	raw := stripLatexInputQuotes(strings.TrimSpace(input))
	if raw == "" {
		return "", fmt.Errorf("from_latex requires a non-empty expression")
	}
	raw = stripLatexMathDelimiters(raw)
	converted, err := convertLaTeXFragment(raw)
	if err != nil {
		return "", err
	}
	converted = insertLaTeXImplicitMultiplication(converted)
	parsed, errs := parser.Parse(converted)
	if len(errs) > 0 || parsed == nil {
		return "", fmt.Errorf("converted LaTeX is not parseable as CAS input: %s", converted)
	}
	return ast.Format(parsed), nil
}

func stripLatexInputQuotes(s string) string {
	if len(s) >= 2 {
		first, last := s[0], s[len(s)-1]
		if (first == '"' && last == '"') || (first == '\'' && last == '\'') || (first == '`' && last == '`') {
			return strings.TrimSpace(s[1 : len(s)-1])
		}
	}
	return s
}

func stripLatexMathDelimiters(s string) string {
	s = strings.TrimSpace(s)
	for {
		switch {
		case strings.HasPrefix(s, "$") && strings.HasSuffix(s, "$") && len(s) >= 2:
			s = strings.TrimSpace(s[1 : len(s)-1])
		case strings.HasPrefix(s, `\(`) && strings.HasSuffix(s, `\)`) && len(s) >= 4:
			s = strings.TrimSpace(s[2 : len(s)-2])
		case strings.HasPrefix(s, `\[`) && strings.HasSuffix(s, `\]`) && len(s) >= 4:
			s = strings.TrimSpace(s[2 : len(s)-2])
		default:
			return s
		}
	}
}

func convertLaTeXFragment(s string) (string, error) {
	var out strings.Builder
	for i := 0; i < len(s); {
		switch {
		case strings.HasPrefix(s[i:], `\left`):
			i += len(`\left`)
			continue
		case strings.HasPrefix(s[i:], `\right`):
			i += len(`\right`)
			continue
		}

		ch := s[i]
		switch ch {
		case '\\':
			command, next := readLatexCommand(s, i+1)
			if command == "" {
				out.WriteByte(ch)
				i++
				continue
			}
			repl, newNext, err := convertLaTeXCommand(command, s, next)
			if err != nil {
				return "", err
			}
			out.WriteString(repl)
			i = newNext
		case '^':
			repl, next, err := convertLatexScript(s, i+1, "^")
			if err != nil {
				return "", err
			}
			out.WriteString(repl)
			i = next
		case '_':
			repl, next, err := convertLatexSubscript(s, i+1)
			if err != nil {
				return "", err
			}
			out.WriteString(repl)
			i = next
		case '{':
			content, next, err := readLatexBalancedGroup(s, i, '{', '}')
			if err != nil {
				return "", err
			}
			inner, err := convertLaTeXFragment(content)
			if err != nil {
				return "", err
			}
			out.WriteString("(")
			out.WriteString(inner)
			out.WriteString(")")
			i = next
		case '}':
			return "", fmt.Errorf("unbalanced LaTeX group")
		default:
			out.WriteByte(ch)
			i++
		}
	}
	return out.String(), nil
}

func readLatexCommand(s string, start int) (string, int) {
	i := start
	for i < len(s) {
		r := rune(s[i])
		if !unicode.IsLetter(r) {
			break
		}
		i++
	}
	if i == start && i < len(s) {
		return s[i : i+1], i + 1
	}
	return s[start:i], i
}

func convertLaTeXCommand(command, s string, next int) (string, int, error) {
	lower := strings.ToLower(command)
	switch lower {
	case "frac", "dfrac", "tfrac":
		num, afterNum, err := readLatexRequiredGroup(s, next)
		if err != nil {
			return "", next, fmt.Errorf("\\%s numerator: %w", command, err)
		}
		den, afterDen, err := readLatexRequiredGroup(s, afterNum)
		if err != nil {
			return "", next, fmt.Errorf("\\%s denominator: %w", command, err)
		}
		numCAS, err := convertLaTeXFragment(num)
		if err != nil {
			return "", next, err
		}
		denCAS, err := convertLaTeXFragment(den)
		if err != nil {
			return "", next, err
		}
		return "((" + numCAS + ")/(" + denCAS + "))", afterDen, nil
	case "sqrt":
		groupStart := skipLatexSpaces(s, next)
		if groupStart < len(s) && s[groupStart] == '[' {
			_, optEnd, err := readLatexBalancedGroup(s, groupStart, '[', ']')
			if err != nil {
				return "", next, err
			}
			groupStart = optEnd
		}
		arg, afterArg, err := readLatexRequiredGroup(s, groupStart)
		if err != nil {
			return "", next, fmt.Errorf("\\sqrt argument: %w", err)
		}
		argCAS, err := convertLaTeXFragment(arg)
		if err != nil {
			return "", next, err
		}
		return "sqrt(" + argCAS + ")", afterArg, nil
	case "operatorname":
		name, afterName, err := readLatexRequiredGroup(s, next)
		if err != nil {
			return "", next, err
		}
		return convertLatexFunctionLike(strings.TrimSpace(name), s, afterName)
	case "cdot", "times", "*":
		return "*", next, nil
	case ",", ";", ":", "!", "quad", "qquad":
		return " ", next, nil
	}

	if name, ok := latexGreekToCAS(lower); ok {
		return name, next, nil
	}
	if name, ok := latexFunctionToCAS(command); ok {
		return convertLatexFunctionLike(name, s, next)
	}
	return command, next, nil
}

func convertLatexFunctionLike(name, s string, next int) (string, int, error) {
	j := skipLatexSpaces(s, next)
	if j < len(s) && s[j] == '{' {
		arg, afterArg, err := readLatexBalancedGroup(s, j, '{', '}')
		if err != nil {
			return "", next, err
		}
		argCAS, err := convertLaTeXFragment(arg)
		if err != nil {
			return "", next, err
		}
		return name + "(" + argCAS + ")", afterArg, nil
	}
	return name, next, nil
}

func convertLatexScript(s string, start int, marker string) (string, int, error) {
	start = skipLatexSpaces(s, start)
	if start >= len(s) {
		return marker, start, nil
	}
	if s[start] == '{' {
		content, next, err := readLatexBalancedGroup(s, start, '{', '}')
		if err != nil {
			return "", start, err
		}
		inner, err := convertLaTeXFragment(content)
		if err != nil {
			return "", start, err
		}
		return marker + "(" + inner + ")", next, nil
	}
	return marker + string(s[start]), start + 1, nil
}

func convertLatexSubscript(s string, start int) (string, int, error) {
	start = skipLatexSpaces(s, start)
	if start >= len(s) {
		return "", start, nil
	}
	if s[start] == '{' {
		content, next, err := readLatexBalancedGroup(s, start, '{', '}')
		if err != nil {
			return "", start, err
		}
		inner, err := convertLaTeXFragment(content)
		if err != nil {
			return "", start, err
		}
		return strings.ReplaceAll(inner, " ", ""), next, nil
	}
	return string(s[start]), start + 1, nil
}

func readLatexRequiredGroup(s string, start int) (string, int, error) {
	start = skipLatexSpaces(s, start)
	if start >= len(s) || s[start] != '{' {
		return "", start, fmt.Errorf("expected {...}")
	}
	return readLatexBalancedGroup(s, start, '{', '}')
}

func readLatexBalancedGroup(s string, start int, open, close byte) (string, int, error) {
	if start >= len(s) || s[start] != open {
		return "", start, fmt.Errorf("expected %c", open)
	}
	depth := 1
	for i := start + 1; i < len(s); i++ {
		switch s[i] {
		case '\\':
			if i+1 < len(s) {
				i++
			}
		case open:
			depth++
		case close:
			depth--
			if depth == 0 {
				return s[start+1 : i], i + 1, nil
			}
		}
	}
	return "", start, fmt.Errorf("unbalanced %c...%c group", open, close)
}

func skipLatexSpaces(s string, i int) int {
	for i < len(s) && unicode.IsSpace(rune(s[i])) {
		i++
	}
	return i
}

func latexGreekToCAS(name string) (string, bool) {
	switch name {
	case "alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta", "theta", "vartheta", "iota", "kappa", "lambda", "mu", "nu", "xi", "rho", "varrho", "sigma", "tau", "upsilon", "phi", "varphi", "chi", "psi", "omega":
		return strings.TrimPrefix(name, "var"), true
	case "pi":
		return "pi", true
	default:
		return "", false
	}
}

func latexFunctionToCAS(name string) (string, bool) {
	switch strings.ToLower(name) {
	case "sin", "cos", "tan", "sec", "csc", "cot",
		"sinh", "cosh", "tanh", "sech", "csch", "coth",
		"arcsin", "arccos", "arctan", "arcsec", "arccsc", "arccot",
		"log", "ln", "exp", "sqrt", "erf", "erfc", "si", "ci", "ei", "li":
		return strings.ToLower(name), true
	case "gamma":
		if name == "Gamma" {
			return "Gamma", true
		}
		return "gamma", true
	case "digamma", "psi":
		return "Digamma", true
	case "polygamma":
		return "PolyGamma", true
	default:
		return "", false
	}
}

func insertLaTeXImplicitMultiplication(s string) string {
	var out strings.Builder
	var prev byte
	for i := 0; i < len(s); {
		if unicode.IsSpace(rune(s[i])) {
			j := i
			for j < len(s) && unicode.IsSpace(rune(s[j])) {
				j++
			}
			if j < len(s) && shouldInsertLatexImplicitMul(prev, s[j], out.String(), true) {
				out.WriteByte('*')
				prev = '*'
			}
			i = j
			continue
		}
		if shouldInsertLatexImplicitMul(prev, s[i], out.String(), false) {
			out.WriteByte('*')
		}
		out.WriteByte(s[i])
		prev = s[i]
		i++
	}
	return out.String()
}

func shouldInsertLatexImplicitMul(prev, curr byte, out string, acrossSpace bool) bool {
	if prev == 0 || curr == 0 {
		return false
	}
	prevEnd := isLatexCASAlnum(prev) || prev == ')'
	currStart := isLatexCASAlnum(curr) || curr == '('
	if !prevEnd || !currStart {
		return false
	}
	if curr == '(' && previousLatexWordIsFunction(out) {
		return false
	}
	if isLatexCASLetter(prev) && isLatexCASLetter(curr) && !acrossSpace {
		return false
	}
	if isLatexCASLetter(prev) && isLatexCASDigit(curr) {
		return false
	}
	return true
}

func previousLatexWordIsFunction(out string) bool {
	i := len(out) - 1
	for i >= 0 && (isLatexCASAlnum(out[i]) || out[i] == '_') {
		i--
	}
	word := out[i+1:]
	_, ok := latexFunctionToCAS(word)
	return ok
}

func isLatexCASAlnum(b byte) bool {
	return isLatexCASLetter(b) || isLatexCASDigit(b)
}

func isLatexCASLetter(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isLatexCASDigit(b byte) bool {
	return b >= '0' && b <= '9'
}
