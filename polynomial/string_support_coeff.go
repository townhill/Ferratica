package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
	"strings"
)

func extractSimpleRationalLiteral(e ast.Expr) (*big.Rat, bool) {
	// Accept:
	// - NumberLiteral (including "0.5" etc)
	// - UnaryMinus/UnaryPlus wrapping a literal
	// - BinaryDiv of integer literals: 1/3, -2/5, etc.
	if e == nil {
		return nil, false
	}
	switch v := e.(type) {
	case *ast.NumberLiteral:
		if v.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(v.Value), true
	case *ast.UnaryExpr:
		r, ok := extractSimpleRationalLiteral(v.Expr)
		if !ok || r == nil {
			return nil, false
		}
		if v.Op == ast.UnaryMinus {
			return r.Neg(r), true
		}
		return r, true
	case *ast.BinaryExpr:
		if v.Op != ast.BinaryDiv {
			return nil, false
		}
		// Each side may itself be a signed literal (e.g. (-1)/2 parses with a
		// UnaryMinus left operand), so recurse rather than demanding bare literals.
		lr, okL := extractSimpleRationalLiteral(v.Left)
		rr, okR := extractSimpleRationalLiteral(v.Right)
		if !okL || !okR || lr == nil || rr == nil {
			return nil, false
		}
		if !lr.IsInt() || !rr.IsInt() {
			return nil, false
		}
		if rr.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).SetFrac(new(big.Int).Set(lr.Num()), new(big.Int).Set(rr.Num())), true
	default:
		return nil, false
	}
}

// extractConstantFactor recursively extracts all constant factors from an expression.
// Traverses multiplications and divisions, collecting constant numerators and denominators.
// Returns (constantStr, remainingExpr, true) if any constant factors were found.
// Examples:
//   - sqrt(2)*sin(x)/cos(x) → ("sqrt(2)", sin(x)/cos(x), true)
//   - sqrt(2)*sin(x)/cos(x)/sqrt(3) → ("(sqrt(2))/(sqrt(3))", sin(x)/cos(x), true)
//   - 3*x^2 → ("3", x^2, true)
//   - x/2 → ("(1)/(2)", x, true)
//   - x*sin(x) → ("", nil, false) - no constant factors
func extractConstantFactor(expr ast.Expr, variable string, params map[string]bool) (string, ast.Expr, bool) {
	if expr == nil {
		return "", nil, false
	}

	if params == nil {
		params = make(map[string]bool)
	}

	// Collect constant numerators and denominators, and non-constant parts
	constNums := []ast.Expr{} // constant factors in numerator
	constDens := []ast.Expr{} // constant factors in denominator
	varNums := []ast.Expr{}   // variable-dependent factors in numerator
	varDens := []ast.Expr{}   // variable-dependent factors in denominator

	// Recursively collect factors through the full AST.
	collectFactors(expr, variable, params, &constNums, &constDens, &varNums, &varDens, true)

	// If no constant factors found, return false
	if len(constNums) == 0 && len(constDens) == 0 {
		return "", nil, false
	}

	// Build the constant factor string
	constStr := buildConstantString(constNums, constDens)

	// Build the remaining expression from non-constant parts
	remainingExpr := buildRemainingExpr(varNums, varDens)

	// If the remaining expression is nil (everything was constant), return just the constant
	if remainingExpr == nil {
		// The entire expression was constant - this shouldn't happen for integrands
		// but handle it gracefully
		return "", nil, false
	}

	return constStr, remainingExpr, true
}

// collectFactors recursively traverses the expression and collects constant factors.
// isNumerator indicates whether we're in the numerator (true) or denominator (false).
func collectFactors(expr ast.Expr, variable string, params map[string]bool,
	constNums, constDens, varNums, varDens *[]ast.Expr, isNumerator bool) {

	if expr == nil {
		return
	}

	if unary, ok := expr.(*ast.UnaryExpr); ok {
		switch unary.Op {
		case ast.UnaryMinus:
			negOne := ast.NewNumberLiteral(big.NewRat(-1, 1))
			if isNumerator {
				*constNums = append(*constNums, negOne)
			} else {
				*constDens = append(*constDens, negOne)
			}
			collectFactors(unary.Expr, variable, params, constNums, constDens, varNums, varDens, isNumerator)
			return
		case ast.UnaryPlus:
			collectFactors(unary.Expr, variable, params, constNums, constDens, varNums, varDens, isNumerator)
			return
		}
	}

	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok {
		// Leaf expression - extract constants, keep non-constants.
		if isConstantExpr(expr, variable, params) {
			if isNumerator {
				*constNums = append(*constNums, expr)
			} else {
				*constDens = append(*constDens, expr)
			}
		} else {
			if isNumerator {
				*varNums = append(*varNums, expr)
			} else {
				*varDens = append(*varDens, expr)
			}
		}
		return
	}

	switch binExpr.Op {
	case ast.BinaryMul:
		// Multiplication: recurse into both operands
		collectFactors(binExpr.Left, variable, params, constNums, constDens, varNums, varDens, isNumerator)
		collectFactors(binExpr.Right, variable, params, constNums, constDens, varNums, varDens, isNumerator)

	case ast.BinaryDiv:
		// Division: left stays, right flips - but only recurse at shallow depth
		collectFactors(binExpr.Left, variable, params, constNums, constDens, varNums, varDens, isNumerator)
		collectFactors(binExpr.Right, variable, params, constNums, constDens, varNums, varDens, !isNumerator)

	default:
		// Other operators (add, sub, pow, etc.) - treat as atomic
		if isConstantExpr(expr, variable, params) {
			if isNumerator {
				*constNums = append(*constNums, expr)
			} else {
				*constDens = append(*constDens, expr)
			}
		} else {
			if isNumerator {
				*varNums = append(*varNums, expr)
			} else {
				*varDens = append(*varDens, expr)
			}
		}
	}
}

// buildConstantString builds a string representation of the constant factor.
func buildConstantString(nums, dens []ast.Expr) string {
	nums, dens = simplifyConstantFactors(nums, dens)
	if len(nums) == 0 && len(dens) == 0 {
		return "1"
	}

	numStr := "1"
	if len(nums) > 0 {
		numParts := make([]string, len(nums))
		for i, n := range nums {
			numParts[i] = constantFactorText(n, len(nums) > 1)
		}
		if len(numParts) == 1 {
			numStr = numParts[0]
		} else {
			numStr = "(" + strings.Join(numParts, "*") + ")"
		}
	}

	if len(dens) == 0 {
		return numStr
	}

	denStr := "1"
	denParts := make([]string, len(dens))
	for i, d := range dens {
		denParts[i] = constantFactorText(d, len(dens) > 1)
	}
	if len(denParts) == 1 {
		denStr = denParts[0]
	} else {
		denStr = "(" + strings.Join(denParts, "*") + ")"
	}

	return "(" + numStr + ")/(" + denStr + ")"
}

// constantFactorText is the text of one factor of a product joined with "*". A sum, a difference or
// a negation must keep its parentheses there: the factors a and c + 1 of x/(a*(c+1)) were joined as
// "a*c + 1", which reads as (a*c) + 1, and the string cascade answered 1/(a*c + 1) * x^2/2 (the veto
// withheld it, so every substitution image carrying such a constant went unanswered: RUBI batch 25).
func constantFactorText(e ast.Expr, joined bool) string {
	text := formatExpr(e)
	if !joined {
		return text
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			return "(" + text + ")"
		}
	case *ast.UnaryExpr:
		return "(" + text + ")"
	}
	return text
}

func simplifyConstantFactors(nums, dens []ast.Expr) ([]ast.Expr, []ast.Expr) {
	if len(nums) == 0 && len(dens) == 0 {
		return nil, nil
	}

	numRat := big.NewRat(1, 1)
	denRat := big.NewRat(1, 1)
	numNonNumeric := make([]ast.Expr, 0, len(nums))
	denNonNumeric := make([]ast.Expr, 0, len(dens))

	for _, n := range nums {
		if rat, ok := extractNumericConstant(n); ok {
			numRat.Mul(numRat, rat)
			continue
		}
		numNonNumeric = append(numNonNumeric, n)
	}
	for _, d := range dens {
		if rat, ok := extractNumericConstant(d); ok {
			denRat.Mul(denRat, rat)
			continue
		}
		denNonNumeric = append(denNonNumeric, d)
	}

	if denRat.Sign() == 0 {
		return nums, dens
	}

	ratio := new(big.Rat).Set(numRat)
	ratio.Quo(ratio, denRat)
	if ratio.Sign() == 0 {
		return []ast.Expr{ast.NewNumberLiteral(big.NewRat(0, 1))}, nil
	}

	denCounts := make(map[string]int, len(denNonNumeric))
	for _, d := range denNonNumeric {
		denCounts[formatExpr(d)]++
	}

	keptNums := make([]ast.Expr, 0, len(numNonNumeric)+1)
	for _, n := range numNonNumeric {
		key := formatExpr(n)
		if count := denCounts[key]; count > 0 {
			denCounts[key] = count - 1
			continue
		}
		keptNums = append(keptNums, n)
	}

	keptDens := make([]ast.Expr, 0, len(denNonNumeric)+1)
	for _, d := range denNonNumeric {
		key := formatExpr(d)
		if count := denCounts[key]; count > 0 {
			denCounts[key] = count - 1
			keptDens = append(keptDens, d)
		}
	}

	if ratio.Cmp(big.NewRat(1, 1)) != 0 {
		keptNums = append([]ast.Expr{ast.NewNumberLiteral(ratio)}, keptNums...)
	}

	return keptNums, keptDens
}

func combineLeadingNumericConstants(constStr, result string) (string, bool) {
	constRat, ok := numericConstantFromString(constStr)
	if !ok {
		return "", false
	}
	leadRat, rest, ok := splitLeadingNumericFactor(result)
	if !ok {
		return "", false
	}
	combined := new(big.Rat).Mul(constRat, leadRat)
	return formatCombinedConstant(combined, rest), true
}

func formatCombinedConstant(r *big.Rat, rest string) string {
	if r == nil {
		return ""
	}
	combinedStr := formatExpr(ast.NewNumberLiteral(r))
	rest = strings.TrimSpace(rest)
	if rest == "" {
		return combinedStr
	}
	if combinedStr == "1" {
		return rest
	}
	if combinedStr == "-1" {
		if strings.HasPrefix(rest, "(") {
			return "-" + rest
		}
		return "-" + rest
	}
	coeffStr := formatCoeff(combinedStr)
	if needsParens(rest) && !strings.HasPrefix(rest, "(") {
		rest = "(" + rest + ")"
	}
	return coeffStr + "*" + rest
}

func splitLeadingNumericFactor(s string) (*big.Rat, string, bool) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, "", false
	}

	// Safety: only split for expressions whose top-level operator is multiplication.
	// If there's any top-level + or binary - (outside parentheses), then the expression
	// is a sum/difference and does NOT have a single "leading numeric factor".
	//
	// This prevents incorrect rewrites like:
	//   (1/2)*x^2 + log(x)  ↦  (1/2) * (x^2 + log(x))   (WRONG)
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
				return nil, "", false
			}
		case '-':
			// Allow a leading unary minus only.
			if depth == 0 && i > 0 {
				return nil, "", false
			}
		}
	}

	if s[0] == '(' {
		if end := matchingParenIndex(s, 0); end > 0 {
			candidate := strings.TrimSpace(s[1:end])
			tail := strings.TrimSpace(s[end+1:])
			if tail == "" {
				if rat, ok := numericConstantFromString(candidate); ok {
					return rat, "", true
				}
				if candidate != s {
					if rat, rest, ok := splitLeadingNumericFactor(candidate); ok {
						return rat, rest, true
					}
				}
			}
			if strings.HasPrefix(tail, "*") {
				rest := strings.TrimSpace(tail[1:])
				if rat, ok := numericConstantFromString(candidate); ok {
					return rat, rest, true
				}
			}
		}
	}

	if rat, ok := numericConstantFromString(s); ok {
		return rat, "", true
	}

	depth = 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			if depth > 0 {
				depth--
			}
		case '*':
			if depth == 0 {
				candidate := strings.TrimSpace(s[:i])
				rest := strings.TrimSpace(s[i+1:])
				if candidate == "" {
					return nil, "", false
				}
				if rat, ok := numericConstantFromString(candidate); ok {
					return rat, rest, true
				}
				return nil, "", false
			}
		}
	}

	return nil, "", false
}

func numericConstantFromString(expr string) (*big.Rat, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) != 0 || parsed == nil {
		return nil, false
	}
	return extractNumericConstant(parsed)
}

func extractNumericConstant(expr ast.Expr) (*big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(e.Value), true
	case *ast.UnaryExpr:
		switch e.Op {
		case ast.UnaryPlus:
			return extractNumericConstant(e.Expr)
		case ast.UnaryMinus:
			r, ok := extractNumericConstant(e.Expr)
			if !ok {
				return nil, false
			}
			return r.Neg(r), true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		left, okLeft := extractNumericConstant(e.Left)
		if !okLeft {
			return nil, false
		}
		right, okRight := extractNumericConstant(e.Right)
		if !okRight {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(left, right), true
		case ast.BinarySub:
			return new(big.Rat).Sub(left, right), true
		case ast.BinaryMul:
			return new(big.Rat).Mul(left, right), true
		case ast.BinaryDiv:
			if right.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(left, right), true
		case ast.BinaryPow:
			if !right.IsInt() {
				return nil, false
			}
			exp := right.Num()
			if exp == nil {
				return nil, false
			}
			return powRat(left, exp), true
		default:
			return nil, false
		}
	case *ast.CallExpr:
		if e.Callee == nil || e.Callee.Name != "sqrt" || len(e.Args) != 1 {
			return nil, false
		}
		argRat, ok := extractNumericConstant(e.Args[0])
		if !ok || argRat.Sign() < 0 {
			return nil, false
		}
		num := new(big.Int).Set(argRat.Num())
		den := new(big.Int).Set(argRat.Denom())

		sqrtNum := new(big.Int).Sqrt(num)
		if new(big.Int).Mul(sqrtNum, sqrtNum).Cmp(num) != 0 {
			return nil, false
		}
		sqrtDen := new(big.Int).Sqrt(den)
		if new(big.Int).Mul(sqrtDen, sqrtDen).Cmp(den) != 0 {
			return nil, false
		}
		return new(big.Rat).SetFrac(sqrtNum, sqrtDen), true
	default:
		return nil, false
	}
}

// buildRemainingExpr builds the non-constant part of the expression.
func buildRemainingExpr(nums, dens []ast.Expr) ast.Expr {
	if len(nums) == 0 && len(dens) == 0 {
		return nil
	}

	// Build numerator product
	var numExpr ast.Expr
	if len(nums) == 0 {
		numExpr = ast.NewNumberLiteral(big.NewRat(1, 1))
	} else if len(nums) == 1 {
		numExpr = nums[0]
	} else {
		numExpr = nums[0]
		for i := 1; i < len(nums); i++ {
			numExpr = &ast.BinaryExpr{Op: ast.BinaryMul, Left: numExpr, Right: nums[i]}
		}
	}

	// Build denominator product
	if len(dens) == 0 {
		return numExpr
	}

	var denExpr ast.Expr
	if len(dens) == 1 {
		denExpr = dens[0]
	} else {
		denExpr = dens[0]
		for i := 1; i < len(dens); i++ {
			denExpr = &ast.BinaryExpr{Op: ast.BinaryMul, Left: denExpr, Right: dens[i]}
		}
	}

	return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: numExpr, Right: denExpr}
}

func splitNumericCoeffFactors(expr ast.Expr) (*big.Rat, []ast.Expr) {
	coeff := big.NewRat(1, 1)
	var factors []ast.Expr

	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch node := e.(type) {
		case *ast.NumberLiteral:
			if node.Value != nil {
				coeff.Mul(coeff, node.Value)
				return
			}
		case *ast.UnaryExpr:
			switch node.Op {
			case ast.UnaryMinus:
				coeff.Neg(coeff)
				walk(node.Expr)
				return
			case ast.UnaryPlus:
				walk(node.Expr)
				return
			}
		case *ast.BinaryExpr:
			if node.Op == ast.BinaryMul {
				walk(node.Left)
				walk(node.Right)
				return
			}
		}

		if num, ok := extractNumericConstant(e); ok {
			coeff.Mul(coeff, num)
			return
		}
		factors = append(factors, e)
	}

	walk(expr)
	return coeff, factors
}

// splitNumericCoeffExpr returns (coeff, base) for expr = coeff*base.
// If expr is purely numeric, base is nil.
func splitNumericCoeffExpr(expr ast.Expr) (*big.Rat, ast.Expr, bool) {
	if expr == nil {
		return nil, nil, false
	}

	if coeff, ok := extractNumericConstant(expr); ok {
		return coeff, nil, true
	}

	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			coeff, base, ok := splitNumericCoeffExpr(e.Expr)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Neg(coeff), base, true
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryMul {
			if coeff, ok := extractNumericConstant(e.Left); ok {
				return coeff, e.Right, true
			}
			if coeff, ok := extractNumericConstant(e.Right); ok {
				return coeff, e.Left, true
			}
		}
	}

	return big.NewRat(1, 1), expr, true
}

// extractTermCoeffPow extracts coefficient and power from a term like 3*x^2 or -x
func extractTermCoeffPow(term ast.Expr, variable string) (*big.Rat, int) {
	switch e := term.(type) {
	case *ast.NumberLiteral:
		return e.Value, 0
	case *ast.Symbol:
		if e.Name == variable {
			return big.NewRat(1, 1), 1
		}
		return nil, 0 // Other variable - fail
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			coeff, pow := extractTermCoeffPow(e.Expr, variable)
			if coeff != nil {
				return new(big.Rat).Neg(coeff), pow
			}
		}
		return nil, 0
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryPow:
			// x^2 or x^n
			if sym, ok := e.Left.(*ast.Symbol); ok && sym.Name == variable {
				if expLit, ok := e.Right.(*ast.NumberLiteral); ok && expLit.Value.IsInt() {
					expInt, err := bigIntToIntChecked(expLit.Value.Num(), "term exponent")
					if err != nil {
						return nil, 0
					}
					return big.NewRat(1, 1), expInt
				}
			}
		case ast.BinaryMul:
			// coeff * x^pow or coeff * x
			if coeff, ok := extractNumericConstant(e.Left); ok {
				innerCoeff, pow := extractTermCoeffPow(e.Right, variable)
				if innerCoeff != nil {
					return new(big.Rat).Mul(coeff, innerCoeff), pow
				}
			}
			if coeff, ok := extractNumericConstant(e.Right); ok {
				innerCoeff, pow := extractTermCoeffPow(e.Left, variable)
				if innerCoeff != nil {
					return new(big.Rat).Mul(coeff, innerCoeff), pow
				}
			}
		}
	}
	return nil, 0
}

func matchLeadingNumericRatio(exprStr, derivStr string) string {
	exprStr = strings.TrimSpace(exprStr)
	derivStr = strings.TrimSpace(derivStr)
	if exprStr == "" || derivStr == "" {
		return ""
	}

	exprCoeff, exprRest := splitLeadingNumericFactorOrOne(exprStr)
	derivCoeff, derivRest := splitLeadingNumericFactorOrOne(derivStr)
	if exprCoeff == nil || derivCoeff == nil || derivCoeff.Sign() == 0 {
		return ""
	}

	exprRest = stripOuterParens(strings.TrimSpace(exprRest))
	derivRest = stripOuterParens(strings.TrimSpace(derivRest))
	if exprRest == "" || derivRest == "" {
		return ""
	}
	if exprRest != derivRest {
		return ""
	}

	ratio := new(big.Rat).Quo(exprCoeff, derivCoeff)
	return formatRational(ratio)
}

func splitLeadingNumericFactorOrOne(s string) (*big.Rat, string) {
	if rat, rest, ok := splitLeadingNumericFactor(s); ok {
		return rat, rest
	}
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "-") {
		rest := strings.TrimSpace(s[1:])
		if rest != "" {
			return big.NewRat(-1, 1), rest
		}
	}
	return big.NewRat(1, 1), s
}

// stripLeadingConstant removes a top-level additive numeric constant from the result.
// E.g., "1/2 + (-1/2)*cos(x)^2" → "(-1/2)*cos(x)^2"
// Uses paren-depth aware scanning to only strip true top-level constants.
func stripLeadingConstant(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return s
	}

	// Find the first top-level '+' (at paren depth 0)
	depth := 0
	plusPos := -1
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '+':
			if depth == 0 && i > 0 {
				plusPos = i
			}
		}
		if plusPos >= 0 {
			break
		}
	}

	if plusPos < 0 {
		return s // No top-level '+' found
	}

	lhs := strings.TrimSpace(s[:plusPos])
	rhs := strings.TrimSpace(s[plusPos+1:])

	// Check if lhs is a pure numeric constant
	if isNumericConstant(lhs) && rhs != "" {
		return rhs
	}

	// Check if rhs is a pure numeric constant (constant on the right)
	if isNumericConstant(rhs) && lhs != "" {
		return lhs
	}

	return s
}

// isNumericConstant checks if s is a pure numeric rational constant.
// Accepts: "1", "-1", "1/2", "-1/2", "(1/2)", "(-1/2)", with optional whitespace.
// Rejects anything containing letters, *, ^, or function names.
func isNumericConstant(s string) bool {
	s = strings.TrimSpace(s)
	if s == "" {
		return false
	}

	// Strip optional outer parentheses
	if len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		inner := s[1 : len(s)-1]
		// Check the parens are balanced (not something like "(a) + (b)")
		depth := 0
		for _, c := range inner {
			if c == '(' {
				depth++
			} else if c == ')' {
				depth--
			}
			if depth < 0 {
				break
			}
		}
		if depth == 0 {
			s = inner
		}
	}

	// Reject if contains letters, *, ^, or function calls
	for _, c := range s {
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') {
			return false
		}
		if c == '*' || c == '^' {
			return false
		}
	}

	// Must match pattern: optional minus, digits, optional /digits
	// Remove spaces
	s = strings.ReplaceAll(s, " ", "")

	// Check format: -?\d+(/\d+)?
	if s == "" {
		return false
	}

	i := 0
	// Optional leading minus
	if s[i] == '-' || s[i] == '+' {
		i++
	}
	if i >= len(s) {
		return false
	}

	// Must have at least one digit
	if s[i] < '0' || s[i] > '9' {
		return false
	}
	for i < len(s) && s[i] >= '0' && s[i] <= '9' {
		i++
	}

	// Optional /digits
	if i < len(s) && s[i] == '/' {
		i++
		if i >= len(s) || s[i] < '0' || s[i] > '9' {
			return false
		}
		for i < len(s) && s[i] >= '0' && s[i] <= '9' {
			i++
		}
	}

	return i == len(s)
}
