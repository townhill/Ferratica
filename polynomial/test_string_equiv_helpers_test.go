package polynomial

import "strings"

func containsPiHalfTerm(s string) bool {
	compact := strings.ReplaceAll(s, " ", "")
	hasHalfPiProduct := (strings.Contains(compact, "(1/2)*") || strings.Contains(compact, "(-1/2)*")) &&
		(strings.Contains(compact, "*π") || strings.Contains(compact, "*pi") || strings.Contains(compact, "π*") || strings.Contains(compact, "pi*"))
	return hasHalfPiProduct ||
		strings.Contains(compact, "π/2") ||
		strings.Contains(compact, "π)/2") ||
		strings.Contains(compact, "/2*π") ||
		strings.Contains(compact, "π*1/2") ||
		strings.Contains(compact, "(1/2)*π") ||
		strings.Contains(compact, "(-1/2)*π") ||
		strings.Contains(compact, "pi/2") ||
		strings.Contains(compact, "pi)/2") ||
		strings.Contains(compact, "/2*pi") ||
		strings.Contains(compact, "pi*1/2") ||
		strings.Contains(compact, "(1/2)*pi") ||
		strings.Contains(compact, "(-1/2)*pi")
}

func containsSqrtWithEitherOrder(s, a, b string) bool {
	compact := strings.ReplaceAll(s, " ", "")
	left := strings.ReplaceAll(a, " ", "")
	right := strings.ReplaceAll(b, " ", "")
	return strings.Contains(compact, "sqrt("+left+"+"+right+")") ||
		strings.Contains(compact, "sqrt("+right+"+"+left+")") ||
		strings.Contains(compact, "("+left+"+"+right+")^(1/2)") ||
		strings.Contains(compact, "("+right+"+"+left+")^(1/2)")
}

func containsEquivalentSqrtSum(s, sqrtExpr string) bool {
	compact := strings.ReplaceAll(s, " ", "")
	expr := strings.ReplaceAll(sqrtExpr, " ", "")
	if strings.Contains(compact, expr) {
		return true
	}
	if !strings.HasPrefix(expr, "sqrt(") || !strings.HasSuffix(expr, ")") {
		return false
	}

	inner := expr[len("sqrt(") : len(expr)-1]
	if strings.Contains(compact, "("+inner+")^(1/2)") || strings.Contains(compact, "(("+inner+"))^(1/2)") {
		return true
	}
	parts := splitTopLevelOnPlus(inner)
	if len(parts) != 2 {
		return false
	}
	swapped := "sqrt(" + parts[1] + "+" + parts[0] + ")"
	if strings.Contains(compact, swapped) {
		return true
	}
	swappedInner := parts[1] + "+" + parts[0]
	return strings.Contains(compact, "("+swappedInner+")^(1/2)") || strings.Contains(compact, "(("+swappedInner+"))^(1/2)")
}

func splitTopLevelOnPlus(s string) []string {
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			if depth > 0 {
				depth--
			}
		case '+':
			if depth == 0 {
				return []string{s[:i], s[i+1:]}
			}
		}
	}
	return []string{s}
}
