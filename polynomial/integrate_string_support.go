package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math/big"
	"strings"
	"time"
)

func chooseFreshAuxVar(expr ast.Expr, preferred string) string {
	if preferred == "" {
		preferred = "u"
	}
	used := make(map[string]bool)
	collectSymbolNames(expr, used)
	if !used[preferred] {
		return preferred
	}
	for i := 1; ; i++ {
		candidate := fmt.Sprintf("%s%d", preferred, i)
		if !used[candidate] {
			return candidate
		}
	}
}

func collectSymbolNames(expr ast.Expr, out map[string]bool) {
	if expr == nil || out == nil {
		return
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name != "" {
			out[e.Name] = true
		}
	case *ast.CallExpr:
		for _, a := range e.Args {
			collectSymbolNames(a, out)
		}
	case *ast.BinaryExpr:
		collectSymbolNames(e.Left, out)
		collectSymbolNames(e.Right, out)
	case *ast.UnaryExpr:
		collectSymbolNames(e.Expr, out)
	}
}

func substituteSymbolAST(expr ast.Expr, from string, to ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == from {
			return to
		}
		return expr
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = substituteSymbolAST(a, from, to)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  substituteSymbolAST(e.Left, from, to),
			Right: substituteSymbolAST(e.Right, from, to),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: substituteSymbolAST(e.Expr, from, to)}
	default:
		return expr
	}
}

func isNonNegativeIntLiteral(expr ast.Expr) bool {
	lit, ok := expr.(*ast.NumberLiteral)
	if !ok || lit.Value == nil {
		return false
	}
	return lit.Value.IsInt() && lit.Value.Sign() >= 0
}

func isSymbolNamed(expr ast.Expr, name string) bool {
	s, ok := expr.(*ast.Symbol)
	return ok && s != nil && s.Name == name
}

func isUnaryMinusSymbol(expr ast.Expr, name string) bool {
	u, ok := expr.(*ast.UnaryExpr)
	if !ok || u == nil || u.Op != ast.UnaryMinus {
		return false
	}
	return isSymbolNamed(u.Expr, name)
}

func isOneLiteral(expr ast.Expr) bool {
	n, ok := expr.(*ast.NumberLiteral)
	return ok && n != nil && n.IsOne()
}

// isOneMinusVar reports whether expr is syntactically 1-x (or equivalent 1+(-x), (-x)+1).
func isOneMinusVar(expr ast.Expr, variable string) bool {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return false
	}
	switch b.Op {
	case ast.BinarySub:
		return isOneLiteral(b.Left) && isSymbolNamed(b.Right, variable)
	case ast.BinaryAdd:
		return (isOneLiteral(b.Left) && isUnaryMinusSymbol(b.Right, variable)) ||
			(isOneLiteral(b.Right) && isUnaryMinusSymbol(b.Left, variable))
	default:
		return false
	}
}

func matchingParenIndex(s string, start int) int {
	if start < 0 || start >= len(s) || s[start] != '(' {
		return -1
	}
	depth := 0
	for i := start; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

func powRat(base *big.Rat, exp *big.Int) *big.Rat {
	if base == nil || exp == nil {
		return nil
	}
	if exp.Sign() == 0 {
		return big.NewRat(1, 1)
	}

	negative := exp.Sign() < 0
	e := new(big.Int).Abs(exp)
	result := big.NewRat(1, 1)
	factor := new(big.Rat).Set(base)

	for e.Sign() > 0 {
		if e.Bit(0) == 1 {
			result.Mul(result, factor)
		}
		factor.Mul(factor, factor)
		e.Rsh(e, 1)
	}

	if negative {
		return new(big.Rat).Inv(result)
	}
	return result
}

// tanPolyInfo tracks information during tan polynomial analysis.
type tanPolyInfo struct {
	variable string
	trigArg  string // Common trig argument detected (e.g., "x")
	hasTan   bool   // Has at least one tan term
	hasSec   bool   // Has at least one sec term with even power
}

// analyze recursively checks if expr is a tan polynomial.
func (info *tanPolyInfo) analyze(expr ast.Expr) bool {
	if expr == nil {
		return true
	}

	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		// Variable or constant - ok
		return true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return info.analyze(e.Left) && info.analyze(e.Right)
		case ast.BinaryPow:
			// Check if this is tan(f)^n or sec(f)^(2k)
			if callExpr, ok := e.Left.(*ast.CallExpr); ok && callExpr.Callee != nil {
				name := strings.ToLower(callExpr.Callee.Name)
				if name == "tan" || name == "cot" {
					// tan(f)^n is fine for any integer n
					if !info.checkTrigArg(callExpr) {
						return false
					}
					info.hasTan = true
					// Check that exponent is a number
					if _, ok := e.Right.(*ast.NumberLiteral); ok {
						return true
					}
					return info.analyze(e.Right)
				} else if name == "sec" || name == "csc" {
					// sec(f)^n requires n to be even (so we can express as (1+tan²)^(n/2))
					if !info.checkTrigArg(callExpr) {
						return false
					}
					if numLit, ok := e.Right.(*ast.NumberLiteral); ok && numLit.Value != nil {
						if numLit.Value.IsInt() {
							expInt, err := bigIntToIntChecked(numLit.Value.Num(), "sec/csc exponent")
							if err == nil && expInt > 0 && expInt%2 == 0 {
								info.hasSec = true
								return true
							}
						}
					}
					// Odd power of sec - not a tan polynomial
					return false
				}
			}
			return info.analyze(e.Left) && info.analyze(e.Right)
		}
		return false
	case *ast.UnaryExpr:
		return info.analyze(e.Expr)
	case *ast.CallExpr:
		if e.Callee == nil {
			return false
		}
		name := strings.ToLower(e.Callee.Name)
		if name == "tan" || name == "cot" {
			if !info.checkTrigArg(e) {
				return false
			}
			info.hasTan = true
			return true
		}
		// sin, cos, sec^1, csc^1 are NOT tan polynomials
		if name == "sin" || name == "cos" || name == "sec" || name == "csc" {
			return false
		}
		// Other functions (exp, log, sqrt) - not a tan polynomial
		return false
	default:
		return false
	}
}

// checkTrigArg verifies and records the trig argument.
func (info *tanPolyInfo) checkTrigArg(callExpr *ast.CallExpr) bool {
	if len(callExpr.Args) != 1 {
		return false
	}
	argStr := exprToString(callExpr.Args[0])
	if info.trigArg == "" {
		info.trigArg = argStr
	} else if info.trigArg != argStr {
		// Different trig arguments - not a simple tan polynomial
		return false
	}
	return true
}

// exprToString converts an AST expression to a comparable string.
func exprToString(expr ast.Expr) string {
	if expr == nil {
		return ""
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		return e.Name
	case *ast.NumberLiteral:
		if e.Value != nil {
			return e.Value.String()
		}
		return "?"
	case *ast.BinaryExpr:
		return exprToString(e.Left) + e.Op.String() + exprToString(e.Right)
	case *ast.CallExpr:
		if e.Callee != nil && len(e.Args) > 0 {
			return e.Callee.Name + "(" + exprToString(e.Args[0]) + ")"
		}
		return "?"
	default:
		return "?"
	}
}

func removeFactorsByKey(factors []ast.Expr, remove []ast.Expr) ([]ast.Expr, bool) {
	if len(remove) == 0 {
		return append([]ast.Expr{}, factors...), true
	}

	used := make([]bool, len(factors))
	for _, target := range remove {
		key := formatExprKey(target)
		found := false
		for i, factor := range factors {
			if used[i] {
				continue
			}
			if formatExprKey(factor) == key {
				used[i] = true
				found = true
				break
			}
		}
		if !found {
			return nil, false
		}
	}

	remaining := make([]ast.Expr, 0, len(factors)-len(remove))
	for i, factor := range factors {
		if !used[i] {
			remaining = append(remaining, factor)
		}
	}
	return remaining, true
}

func equalMulFactors(a, b ast.Expr) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	var fa []ast.Expr
	var fb []ast.Expr
	collectMulFactorsSimple(a, &fa)
	collectMulFactorsSimple(b, &fb)
	if len(fa) != len(fb) {
		return false
	}

	counts := make(map[string]int, len(fa))
	for _, factor := range fa {
		counts[formatExprKey(factor)]++
	}
	for _, factor := range fb {
		key := formatExprKey(factor)
		counts[key]--
		if counts[key] < 0 {
			return false
		}
	}
	for _, count := range counts {
		if count != 0 {
			return false
		}
	}
	return true
}

func sameExprKey(a, b ast.Expr) bool {
	if a == nil || b == nil {
		return false
	}
	return formatExprKey(a) == formatExprKey(b)
}

// matchAffineInExpr matches a + b*g(x) with numeric a,b and returns (a,b,g).
func matchAffineInExpr(expr ast.Expr) (*big.Rat, *big.Rat, ast.Expr, bool) {
	if expr == nil {
		return nil, nil, nil, false
	}

	// Handle a +/- term
	if bin, ok := expr.(*ast.BinaryExpr); ok && (bin.Op == ast.BinaryAdd || bin.Op == ast.BinarySub) {
		if a, ok := extractNumericConstant(bin.Left); ok {
			b, g, okTerm := splitNumericCoeffExpr(bin.Right)
			if okTerm && g != nil {
				if bin.Op == ast.BinarySub {
					b = new(big.Rat).Neg(b)
				}
				return a, b, g, true
			}
		}
		if a, ok := extractNumericConstant(bin.Right); ok {
			b, g, okTerm := splitNumericCoeffExpr(bin.Left)
			if okTerm && g != nil {
				if bin.Op == ast.BinarySub {
					a = new(big.Rat).Neg(a)
				}
				return a, b, g, true
			}
		}
	}

	// Handle b*g(x) with a = 0
	b, g, ok := splitNumericCoeffExpr(expr)
	if ok && g != nil {
		return big.NewRat(0, 1), b, g, true
	}

	return nil, nil, nil, false
}

func tryIntegrateSumFallback(parsed ast.Expr, variable string, params []string, deadline time.Time, work *integrationRouteWork) (string, bool, error) {
	if parsed == nil {
		return "", false, nil
	}

	terms := collectAddTerms(parsed)
	if len(terms) < 2 {
		return "", false, nil
	}

	results := make([]string, 0, len(terms))
	for _, term := range terms {
		termStr := strings.TrimSpace(formatExpr(term))
		if termStr == "" {
			continue
		}

		result, err := integrateStringInternalWithWork(termStr, variable, params, false, AlgebraicLogDisplayExplicit, deadline, work)
		if err != nil {
			return "", false, err
		}
		result = strings.TrimSpace(result)
		if result == "" || result == "0" {
			continue
		}
		if isNonElementaryOutputString(result) || containsExposedInternalVar(result, variable) {
			return "", false, nil
		}
		results = append(results, result)
	}

	if len(results) == 0 {
		return "0", true, nil
	}

	combined := results[0]
	for i := 1; i < len(results); i++ {
		combined = combineSignedTerms(combined, results[i], true)
	}

	combined = stripLeadingConstant(combined)
	combined = simplifyRedundantMultDiv(combined, variable)
	combined = sanitizeCancellingOutput(combined)
	if containsExposedInternalVar(combined, variable) {
		return "", false, nil
	}

	return combined, true, nil
}

// collectAddTerms collects all terms in a sum (handling + and -)
func collectAddTerms(expr ast.Expr) []ast.Expr {
	var terms []ast.Expr
	collectAddTermsRec(expr, &terms, false)
	return terms
}

// tidySymbolicCoefficient decides whether an x-free coefficient vanishes and writes it in lowest terms.
// astPolyCoeffsInVar leaves arithmetic in its coefficients, such as 0 + 0*(-a^2) + 1*(1 - a^2*0). Counted as a
// term, the zero one makes a one-monomial numerator look additive; and kept as written, the other one is an additive
// factor that the post-failure additive split expands again, one level per copy, growing without end: on
// x*(1-a^2*x^2)/atanh(a*x) it ran past 150 s with 160 levels and a RUBI-unintegrable row to show for it.
func tidySymbolicCoefficient(c ast.Expr, variable string) (ast.Expr, bool) {
	if c == nil || isZeroExprAST(c) {
		return c, true
	}
	if _, isNumber := c.(*ast.NumberLiteral); isNumber {
		return c, false
	}
	if _, isSymbol := c.(*ast.Symbol); isSymbol {
		return c, false
	}
	tidy, ok := itsTidy(c, variable, nil)
	if !ok {
		return c, false
	}
	parsed, err := parseStandaloneExpr(tidy)
	if err != nil || parsed == nil {
		return c, false
	}
	return parsed, isZeroExprAST(parsed)
}

// expandTopLevelQuotientOverAdd expands N/D with an additive numerator into a sum of
// quotients to enable term-wise fallback: quotients like (1−2u²)/(2−5u²)^(3/2), whose
// monomial pieces each integrate cleanly, otherwise never reach the additive
// decomposition (Ferratica-ts9y). When N is a POLYNOMIAL in the variable it is
// expanded fully to monomials (the term-wise fallback integrates each piece with further
// splitting disabled, so one-level Add splitting is not enough for numerators like
// −1+2(1−u²)); otherwise a one-level Add/Sub split is used.
func expandTopLevelQuotientOverAdd(expr ast.Expr, variable string) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, false
	}
	if coeffs, isPoly := polyExprToCoeffs(bin.Left, variable); isPoly {
		nTerms := 0
		var out ast.Expr
		for e, c := range coeffs {
			if c == nil || c.Sign() == 0 {
				continue
			}
			nTerms++
			var mono ast.Expr = ast.NewNumberLiteral(c)
			if e >= 1 {
				varPow := ast.Expr(&ast.Symbol{Name: variable})
				if e > 1 {
					varPow = &ast.BinaryExpr{Op: ast.BinaryPow, Left: varPow, Right: ast.NewNumberLiteral(big.NewRat(int64(e), 1))}
				}
				mono = &ast.BinaryExpr{Op: ast.BinaryMul, Left: mono, Right: varPow}
			}
			piece := ast.Expr(&ast.BinaryExpr{Op: ast.BinaryDiv, Left: mono, Right: cloneExprAST(bin.Right)})
			if out == nil {
				out = piece
			} else {
				out = ast.NewAdd(out, piece)
			}
		}
		if out != nil && nTerms > 1 {
			return out, true
		}
	}
	// Symbolic-coefficient numerators: N is a polynomial in `variable` whose coefficients
	// are constant w.r.t. `variable` but not rational numbers (e.g. the parameter numerator
	// B + A*x). polyExprToCoeffs above only represents rational coefficients, so such a
	// numerator never reaches the additive fallback and the whole quotient declines even
	// when each x-monomial piece integrates cleanly. Split it here by its x-monomials. Each
	// piece coeff_i*x^i/D is a genuine x-monomial of the SAME algebraic family (astPolyCoeffsInVar
	// only succeeds on polynomials in `variable`, so no transcendental sub-integral is
	// introduced by the split — same soundness class as the numeric branch above), and the
	// x-free coefficient is pulled out by the term-wise integrator. (Ferratica-m0bs
	// case 5: (B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2)).)
	if coeffs, isPoly := astPolyCoeffsInVar(bin.Left, variable); isPoly {
		nTerms := 0
		var out ast.Expr
		for e, raw := range coeffs {
			c, isZero := tidySymbolicCoefficient(raw, variable)
			if c == nil || isZero {
				continue
			}
			nTerms++
			mono := cloneExprAST(c)
			if e >= 1 {
				varPow := ast.Expr(&ast.Symbol{Name: variable})
				if e > 1 {
					varPow = &ast.BinaryExpr{Op: ast.BinaryPow, Left: varPow, Right: ast.NewNumberLiteral(big.NewRat(int64(e), 1))}
				}
				mono = &ast.BinaryExpr{Op: ast.BinaryMul, Left: mono, Right: varPow}
			}
			piece := ast.Expr(&ast.BinaryExpr{Op: ast.BinaryDiv, Left: mono, Right: cloneExprAST(bin.Right)})
			if out == nil {
				out = piece
			} else {
				out = ast.NewAdd(out, piece)
			}
		}
		if out != nil && nTerms > 1 {
			return out, true
		}
	}
	// Non-polynomial numerators are deliberately NOT split: a general one-level Add/Sub
	// split re-routed transcendental sub-integrals through different handlers and left
	// cosmetic cancellation pairs (li(x) − li(x)) in otherwise-clean results.
	return nil, false
}

// expandTopLevelProductOverAdd expands one-level products of the form
// a*(b+c) or (a+b)*c into an additive expression to enable term-wise fallback.
func expandTopLevelProductOverAdd(expr ast.Expr) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return nil, false
	}

	expandWithFactor := func(factor ast.Expr, addExpr ast.Expr) (ast.Expr, bool) {
		addBin, ok := addExpr.(*ast.BinaryExpr)
		if !ok || addBin == nil {
			return nil, false
		}
		switch addBin.Op {
		case ast.BinaryAdd:
			return ast.NewAdd(ast.NewMul(factor, addBin.Left), ast.NewMul(factor, addBin.Right)), true
		case ast.BinarySub:
			return ast.NewSub(ast.NewMul(factor, addBin.Left), ast.NewMul(factor, addBin.Right)), true
		default:
			return nil, false
		}
	}

	if expanded, ok := expandWithFactor(bin.Left, bin.Right); ok {
		return expanded, true
	}
	if expanded, ok := expandWithFactor(bin.Right, bin.Left); ok {
		return expanded, true
	}
	return nil, false
}

func collectAddTermsRec(expr ast.Expr, terms *[]ast.Expr, negate bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok {
		if negate {
			*terms = append(*terms, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: expr})
		} else {
			*terms = append(*terms, expr)
		}
		return
	}

	switch binExpr.Op {
	case ast.BinaryAdd:
		collectAddTermsRec(binExpr.Left, terms, negate)
		collectAddTermsRec(binExpr.Right, terms, negate)
	case ast.BinarySub:
		collectAddTermsRec(binExpr.Left, terms, negate)
		collectAddTermsRec(binExpr.Right, terms, !negate)
	default:
		if negate {
			*terms = append(*terms, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: expr})
		} else {
			*terms = append(*terms, expr)
		}
	}
}

func collectMulFactorsSimple(expr ast.Expr, out *[]ast.Expr) {
	if expr == nil {
		return
	}
	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryMul {
		collectMulFactorsSimple(binExpr.Left, out)
		collectMulFactorsSimple(binExpr.Right, out)
		return
	}
	*out = append(*out, expr)
}

// astToString converts an AST expression to faithful, parser-round-trippable text: operator
// precedence and associativity decide the parentheses, so the text always parses back to the same
// tree, and a call of any arity prints all its arguments.
//
// Ferratica-cavur: this used to concatenate operand text with the bare operator, which
// ignored precedence ((a+b)*c printed as "a + b*c", -(a+b) as "-a + b", x^(n+1) as "x^n + 1")
// and returned "" for a call of more than one argument. Its callers compare the text with the
// text of a derivative (matchDerivativeWithCoeff) or splice it into an answer, so a printed
// tree that meant something else could be accepted as a match for a different expression.
//
// The result is the text of the whole tree, suitable as a call argument or inside an explicit pair
// of parentheses. To place it as a factor, base, denominator or negated operand without
// parentheses of one's own, use derivOperandText instead. The empty string still means "cannot
// print": a nil tree, a call without a callee, or a node of an unknown type.
func astToString(expr ast.Expr) string {
	if !derivPrintable(expr) {
		return ""
	}
	return derivArgText(expr)
}

func stripOuterParens(s string) string {
	for {
		s = strings.TrimSpace(s)
		if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
			return s
		}
		if matchingParenIndex(s, 0) != len(s)-1 {
			return s
		}
		s = s[1 : len(s)-1]
	}
}

// describeExtension returns a human-readable description of a field extension.
func describeExtension(ext *Extension) string {
	switch ext.Type {
	case ExtensionExp:
		// The real argument and derivative, not "exp(...)" (steps-mode spec F5, Ferratica-ducgu).
		return fmt.Sprintf("Exponential: %s = exp(%s) with D(%s) = %s", ext.Var, formatOperandForDisplay(ext.Operand), ext.Var, formatDerivForDisplay(ext.Deriv))
	case ExtensionLog:
		return fmt.Sprintf("Logarithmic: %s = log(%s) with D(%s) = %s", ext.Var, formatOperandForDisplay(ext.Operand), ext.Var, formatDerivForDisplay(ext.Deriv))
	case ExtensionTan:
		// Show the actual tangent argument and induced derivative
		if ext.Operand != nil {
			argStr := formatOperandForDisplay(ext.Operand)
			return fmt.Sprintf("Tangent: %s = tan(%s), D(%s) = (1+%s²)·D(%s)",
				ext.Var, argStr, ext.Var, ext.Var, argStr)
		}
		return fmt.Sprintf("Tangent: %s = tan(...), D(%s) = (1+%s²)·α", ext.Var, ext.Var, ext.Var)
	case ExtensionArctan:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Arctangent: %s = arctan(%s), D(%s) = D(%s)/(1+%s²)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionArccot:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Arccotangent: %s = arccot(%s), D(%s) = -D(%s)/(1+%s²)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionArcsin:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Arcsine: %s = arcsin(%s), D(%s) = D(%s)/√(1-%s²)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionArccos:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Arccosine: %s = arccos(%s), D(%s) = -D(%s)/√(1-%s²)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionArcsec:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Arcsecant: %s = arcsec(%s), D(%s) = D(%s)/(%s·√(%s²-1))",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionArccsc:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Arccosecant: %s = arccsc(%s), D(%s) = -D(%s)/(%s·√(%s²-1))",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionErf:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Error function: %s = erf(%s), D(%s) = (2/sqrt(pi))*exp(-(%s)^2)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionEi:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Exponential integral: %s = Ei(%s), D(%s) = exp(%s)/(%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionLi:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Logarithmic integral: %s = li(%s), D(%s) = D(%s)/log(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionSi:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Sine integral: %s = Si(%s), D(%s) = sin(%s)/(%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionCi:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Cosine integral: %s = Ci(%s), D(%s) = cos(%s)/(%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionLi2:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Dilogarithm: %s = Li_2(%s), D(%s) = -log(1-%s)/(%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionTi2:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Inverse tangent integral: %s = Ti_2(%s), D(%s) = arctan(%s)/(%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionClausen2:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Clausen integral: %s = Cl_2(%s), D(%s) = -log(2*sin(%s/2))·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionEllipticF:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Elliptic integral (first kind): %s = EllipticF(%s,m), D(%s) = D(%s)/sqrt(1-m*sin(%s)^2)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionEllipticE:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Elliptic integral (second kind): %s = EllipticE(%s,m), D(%s) = sqrt(1-m*sin(%s)^2)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionFresnelS:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Fresnel sine integral: %s = FresnelS(%s), D(%s) = sin((pi/2)*(%s)^2)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionFresnelC:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Fresnel cosine integral: %s = FresnelC(%s), D(%s) = cos((pi/2)*(%s)^2)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionGammaInc:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Upper incomplete gamma: %s = GammaInc(a,%s), D(%s) = -(%s)^(a-1)·exp(-%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionDigamma:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Digamma: %s = Digamma(%s), D(%s) = PolyGamma(1,%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionPolyGamma:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Polygamma: %s = PolyGamma(n,%s), D(%s) = PolyGamma(n+1,%s)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr)
	case ExtensionIncompleteBeta:
		argStr := formatOperandForDisplay(ext.Operand)
		return fmt.Sprintf("Incomplete beta: %s = IncompleteBeta(a,b,%s), D(%s) = (%s)^(a-1)*(1-%s)^(b-1)·D(%s)",
			ext.Var, argStr, ext.Var, argStr, argStr, argStr)
	case ExtensionAlgebraic:
		// Show minimal polynomial and derived derivative
		if ext.MinimalPoly != nil {
			if _, binomial := simpleRadicalInfo(ext); !binomial {
				// A general minimal polynomial (a RootOf generator, Ferratica-mjcof) is no
				// radical y^n - r: print it whole.
				return fmt.Sprintf("Algebraic: %s = 0", ext.MinimalPoly.String())
			}
			deg := ext.MinimalPoly.Degree()
			powerStr := formatExponentSuperscript(deg)
			return fmt.Sprintf("Algebraic: %s%s - %s = 0", ext.Var, powerStr, getRadicandFromMinPolyForTrace(ext.MinimalPoly))
		}
		return fmt.Sprintf("Algebraic: %s satisfies minimal polynomial over K", ext.Var)
	default:
		return fmt.Sprintf("Extension: %s", ext.Var)
	}
}

// formatOperandForDisplay formats a RationalFunc operand for human-readable display.
// formatDerivForDisplay prints a generator's derivative; "?" when it was not recorded.
func formatDerivForDisplay(d *RationalFunc) string {
	if d == nil {
		return "?"
	}
	return formatOperandForDisplay(d)
}

func formatOperandForDisplay(op *RationalFunc) string {
	if op == nil {
		return "?"
	}
	// Simple case: polynomial numerator, constant denominator
	if op.Den.IsOne() {
		return op.Num.String()
	}
	return op.String()
}

// formatExponentSuperscript converts an integer exponent to a superscript string.
// Examples: 2 → "²", 3 → "³", 10 → "^10"
func formatExponentSuperscript(n int) string {
	superscripts := map[int]string{
		0: "⁰", 1: "¹", 2: "²", 3: "³", 4: "⁴",
		5: "⁵", 6: "⁶", 7: "⁷", 8: "⁸", 9: "⁹",
	}
	if n >= 0 && n <= 9 {
		return superscripts[n]
	}
	// For larger exponents, use ^n notation
	return fmt.Sprintf("^%d", n)
}

// integrateWithoutDecomp performs integration without trying decomposition (to avoid recursion)
func integrateWithoutDecomp(expr string, variable string, tracer Tracer) (string, error) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		return "", fmt.Errorf("parse error")
	}

	builder := NewFieldBuilder(variable)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		return "", err
	}

	gcd, err := PolyGCD(fNum, fDen)
	if err == nil && shouldCancelGCDInIntegrateString(gcd) {
		quotNum, remNum, errNum := PolyDivide(fNum, gcd)
		quotDen, remDen, errDen := PolyDivide(fDen, gcd)
		if errNum == nil && errDen == nil && remNum.IsZero() && remDen.IsZero() {
			fNum = quotNum
			fDen = quotDen
		}
	}

	result, err := Integrate(fNum, fDen, builder.Field, tracer)
	if err != nil {
		return "", err
	}

	trigRational, _ := applyWeierstrassPostProcess(result, variable, builder)

	formatted := FormatIntegrationResult(result, variable)
	if shouldUseASTResultConversion() {
		if astFormatted, ok := formatIntegrationResultViaAST(result, variable); ok {
			formatted = astFormatted
		}
	}
	formatted = FinalizeOutput(formatted, OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		VarSubstitutions:              result.VarSubstitutions,
		TrigArg:                       result.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	})
	if trigArg, ok := pureCircularTrigSameArgumentExpr(parsed, variable); ok {
		formatted = addWeierstrassArctanBranchCorrection(formatted, variable, trigArg)
	}

	return formatted, nil
}

// splitFraction splits an expression string into numerator and denominator.
// Handles parenthesized expressions like (a+b)/(c+d).
func splitFraction(expr string) (string, string, bool) {
	expr = strings.TrimSpace(expr)

	// Find the main division operator (not inside parentheses)
	depth := 0
	divPos := -1
	for i, c := range expr {
		switch c {
		case '(':
			depth++
		case ')':
			depth--
		case '/':
			if depth == 0 {
				divPos = i
			}
		}
		if divPos >= 0 {
			break
		}
	}

	if divPos < 0 {
		return "", "", false
	}

	numExpr := strings.TrimSpace(expr[:divPos])
	denExpr := strings.TrimSpace(expr[divPos+1:])

	// Remove outer parentheses if present
	numExpr = stripParens(numExpr)
	denExpr = stripParens(denExpr)

	if numExpr == "" || denExpr == "" {
		return "", "", false
	}

	return numExpr, denExpr, true
}

// stripParens removes outer parentheses from an expression if balanced
func stripParens(s string) string {
	s = strings.TrimSpace(s)
	if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
		return s
	}

	// Check if the parentheses are balanced
	depth := 0
	for i, c := range s {
		switch c {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 && i < len(s)-1 {
				// Found a closing paren before the end
				return s
			}
		}
	}

	return s[1 : len(s)-1]
}

// simplifyExpPowers rewrites exp(x)^n into exp(n*x) when n is a small integer,
// using the FieldBuilder's substitution map to identify the base exp variable.
func simplifyExpPowers(s string, fb *FieldBuilder) string {
	// Simple textual cleanup; avoids heavy parsing.
	for varName, info := range fb.VarToExpr {
		if info.FuncName == "exp" {
			repl := "exp(2*" + info.ArgStr + ")"
			display := fmt.Sprintf("%s(%s)", info.FuncName, info.ArgStr)
			patterns := []string{
				varName + "^2",
				display + "^2",
				"(" + display + ")^2",
			}
			for _, pattern := range patterns {
				if strings.Contains(s, pattern) {
					s = strings.ReplaceAll(s, pattern, repl)
				}
			}
		}
	}
	return s
}

func simplifyFuncPowerParens(s string) string {
	// This function removes redundant parentheses around function calls followed by ^
	// For example: (sin(x))^2 → sin(x)^2
	// But it should NOT touch nested function calls like (tan(sqrt(x)))^2
	// which should become tan(sqrt(x))^2, NOT tansqrt(x)^2

	// Only apply to simple function calls: (funcname(arg))^
	// Pattern: ( followed by function name, then balanced parens, then )^
	for i := 0; i < len(s); i++ {
		if s[i] != '(' {
			continue
		}

		// Scan function name
		j := i + 1
		for j < len(s) && isAlpha(s[j]) {
			j++
		}
		if j == i+1 || j >= len(s) || s[j] != '(' {
			continue
		}

		// j is at the opening ( of the function arguments
		// Find the matching ) for the function call
		depth := 0
		k := j
		for k < len(s) {
			if s[k] == '(' {
				depth++
			} else if s[k] == ')' {
				depth--
				if depth == 0 {
					break
				}
			}
			k++
		}
		if k >= len(s) {
			continue
		}

		// k is now at the ) that closes the function call
		// Check if the next character is ) followed by ^
		if k+2 < len(s) && s[k+1] == ')' && s[k+2] == '^' {
			// Only remove the outer parens if this is the OUTERMOST level
			// and the function is a simple function (not a nested expression)
			// Safety check: make sure we're removing the right parens
			// s[i] is '(' and s[k+1] is ')' and they should be balanced

			// Build the replacement: remove s[i] and s[k+1]
			newS := s[:i] + s[i+1:k+1] + s[k+2:]
			s = newS

			// DON'T restart from beginning - only process once per outer paren pair
			// This prevents nested (sqrt(x)) from being processed
			break
		}
	}
	return s
}

// isAlphaNumeric returns true if c is a letter, digit, or underscore.
func isAlphaNumeric(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'
}

func isAlpha(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

type tanHalfSignedTerm struct {
	neg  bool
	expr ast.Expr
}

// simplifyRedundantMultDiv simplifies patterns like "*(v) / v" or "*(v)/v" to empty string.
// For example: "-4*sqrt(x)*(x) / x" → "-4*sqrt(x)"
// This handles the redundant multiplication and division by the base variable.
func simplifyRedundantMultDiv(s string, baseVar string) string {
	return simplifyRedundantMultDivMode(s, baseVar, false)
}

func simplifyRedundantMultDivMode(s string, baseVar string, branchSafe bool) string {
	if baseVar == "" {
		return s
	}
	parsed, errs := parser.Parse(strings.TrimSpace(s))
	if len(errs) > 0 || parsed == nil {
		return s
	}
	rewritten, changed := simplifyRedundantMultDivExpr(parsed, baseVar)
	if !changed || rewritten == nil {
		return s
	}
	return formatExpr(simplifyOutputASTMode(rewritten, baseVar, branchSafe))
}

func substituteSymbolInExpr(expr ast.Expr, target string, replacement ast.Expr) (ast.Expr, bool) {
	if expr == nil || replacement == nil || target == "" {
		return expr, false
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == target {
			return cloneExprAST(replacement), true
		}
		return expr, false
	case *ast.UnaryExpr:
		inner, changed := substituteSymbolInExpr(e.Expr, target, replacement)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, lChanged := substituteSymbolInExpr(e.Left, target, replacement)
		right, rChanged := substituteSymbolInExpr(e.Right, target, replacement)
		if !lChanged && !rChanged {
			return expr, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	case *ast.CallExpr:
		if len(e.Args) == 0 {
			return expr, false
		}
		args := make([]ast.Expr, len(e.Args))
		changed := false
		for i, a := range e.Args {
			na, ok := substituteSymbolInExpr(a, target, replacement)
			args[i] = na
			changed = changed || ok
		}
		if !changed {
			return expr, false
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	default:
		return expr, false
	}
}

func cloneExprAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		return &ast.Symbol{Name: e.Name}
	case *ast.NumberLiteral:
		if e.Value == nil {
			return &ast.NumberLiteral{}
		}
		return &ast.NumberLiteral{Value: new(big.Rat).Set(e.Value)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: cloneExprAST(e.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: e.Op, Left: cloneExprAST(e.Left), Right: cloneExprAST(e.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = cloneExprAST(a)
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}
	default:
		return expr
	}
}

func simplifyRedundantMultDivExpr(expr ast.Expr, baseVar string) (ast.Expr, bool) {
	if expr == nil || baseVar == "" {
		return expr, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		inner, changed := simplifyRedundantMultDivExpr(e.Expr, baseVar)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, lChanged := simplifyRedundantMultDivExpr(e.Left, baseVar)
		right, rChanged := simplifyRedundantMultDivExpr(e.Right, baseVar)
		cur := &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		changed := lChanged || rChanged

		if cur.Op == ast.BinaryDiv {
			if sym, ok := cur.Right.(*ast.Symbol); ok && sym.Name == baseVar {
				if reducedNum, ok := removeOneSymbolFactor(cur.Left, baseVar); ok {
					return reducedNum, true
				}
			}
		}
		if changed {
			return cur, true
		}
		return expr, false
	case *ast.CallExpr:
		// Do not rewrite inside function arguments; this is only a top-level
		// algebraic cancellation pass.
		return expr, false
	default:
		return expr, false
	}
}

func removeOneSymbolFactor(expr ast.Expr, baseVar string) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	if sym, ok := expr.(*ast.Symbol); ok && sym.Name == baseVar {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		inner, removed := removeOneSymbolFactor(u.Expr, baseVar)
		if !removed {
			return nil, false
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: inner}, true
	}
	mul, ok := expr.(*ast.BinaryExpr)
	if !ok || mul.Op != ast.BinaryMul {
		return nil, false
	}
	if leftReduced, removed := removeOneSymbolFactor(mul.Left, baseVar); removed {
		if one, ok := asRat(leftReduced); ok && one.Cmp(big.NewRat(1, 1)) == 0 {
			return mul.Right, true
		}
		return &ast.BinaryExpr{Op: ast.BinaryMul, Left: leftReduced, Right: mul.Right}, true
	}
	if rightReduced, removed := removeOneSymbolFactor(mul.Right, baseVar); removed {
		if one, ok := asRat(rightReduced); ok && one.Cmp(big.NewRat(1, 1)) == 0 {
			return mul.Left, true
		}
		return &ast.BinaryExpr{Op: ast.BinaryMul, Left: mul.Left, Right: rightReduced}, true
	}
	return nil, false
}
