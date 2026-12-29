package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// PowerRuleMatch checks for power rule patterns and returns the integral.
// Handles:
//   - x^n → x^(n+1)/(n+1)
//   - c*x^n → c*x^(n+1)/(n+1)
//   - x^n*c → c*x^(n+1)/(n+1)
//
// The 'params' slice contains symbolic constants where D(param) = 0.
// Returns the result string and true if a pattern was matched.
func PowerRuleMatch(expr ast.Expr, variable string, params []string) (string, bool) {
	paramSet := make(map[string]bool)
	for _, p := range params {
		paramSet[p] = true
	}

	// Try: x^n
	if base, exp, ok := extractPower(expr); ok {
		if isVariable(base, variable) && isConstantExpr(exp, variable, paramSet) {
			// ∫ x^n dx = x^(n+1)/(n+1)
			expStr := formatExpr(exp)
			return fmt.Sprintf("(%s^(%s + 1))/(%s + 1)", variable, expStr, expStr), true
		}
	}

	// Try: c*x^n or x^n*c (coefficient times power)
	if left, right, ok := extractMul(expr); ok {
		// Case: c * x^n
		if isConstantExpr(left, variable, paramSet) {
			if base, exp, ok := extractPower(right); ok {
				if isVariable(base, variable) && isConstantExpr(exp, variable, paramSet) {
					coeffStr := formatExpr(left)
					expStr := formatExpr(exp)
					return fmt.Sprintf("(%s)*(%s^(%s + 1))/(%s + 1)", coeffStr, variable, expStr, expStr), true
				}
			}
		}
		// Case: x^n * c
		if isConstantExpr(right, variable, paramSet) {
			if base, exp, ok := extractPower(left); ok {
				if isVariable(base, variable) && isConstantExpr(exp, variable, paramSet) {
					coeffStr := formatExpr(right)
					expStr := formatExpr(exp)
					return fmt.Sprintf("(%s)*(%s^(%s + 1))/(%s + 1)", coeffStr, variable, expStr, expStr), true
				}
			}
		}
	}

	// Try: (a*x + b)^n where n is symbolic
	if base, exp, ok := extractPower(expr); ok {
		if isConstantExpr(exp, variable, paramSet) && !isIntegerExpr(exp) {
			if a, b, ok := extractLinear(base, variable, paramSet); ok {
				// ∫ (a*x + b)^n dx = (a*x + b)^(n+1) / (a*(n+1))
				expStr := formatExpr(exp)
				baseStr := formatLinear(a, b, variable)
				aStr := formatExpr(a)
				return fmt.Sprintf("(%s)^(%s + 1)/((%s)*(%s + 1))", baseStr, expStr, aStr, expStr), true
			}
		}
	}

	return "", false
}

// extractPower extracts base and exponent from a power expression.
func extractPower(expr ast.Expr) (base, exponent ast.Expr, ok bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryPow {
		return nil, nil, false
	}
	return binExpr.Left, binExpr.Right, true
}

// extractMul extracts left and right from a multiplication expression.
func extractMul(expr ast.Expr) (left, right ast.Expr, ok bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryMul {
		return nil, nil, false
	}
	return binExpr.Left, binExpr.Right, true
}

// isVariable checks if expr is exactly the given variable.
func isVariable(expr ast.Expr, variable string) bool {
	sym, ok := expr.(*ast.Symbol)
	return ok && sym.Name == variable
}

// isConstantExpr checks if expr is constant with respect to variable.
// An expression is constant if it contains no occurrences of variable,
// and only contains numbers, the base variable's absence, and declared parameters.
func isConstantExpr(expr ast.Expr, variable string, params map[string]bool) bool {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		if e.Name == variable {
			return false
		}
		// Allow parameters and other symbols that aren't the integration variable
		return true
	case *ast.UnaryExpr:
		return isConstantExpr(e.Expr, variable, params)
	case *ast.BinaryExpr:
		return isConstantExpr(e.Left, variable, params) && isConstantExpr(e.Right, variable, params)
	case *ast.CallExpr:
		for _, arg := range e.Args {
			if !isConstantExpr(arg, variable, params) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// isIntegerExpr checks if expr is an integer literal.
func isIntegerExpr(expr ast.Expr) bool {
	num, ok := expr.(*ast.NumberLiteral)
	if !ok || num.Value == nil {
		return false
	}
	return num.Value.IsInt()
}

// extractLinear checks if expr is a*x + b or x*a + b (linear in variable).
// Returns the coefficient 'a' and constant 'b' as expressions.
func extractLinear(expr ast.Expr, variable string, params map[string]bool) (a, b ast.Expr, ok bool) {
	addExpr, isAdd := expr.(*ast.BinaryExpr)
	if !isAdd || addExpr.Op != ast.BinaryAdd {
		// Try just a*x or x (no constant term)
		if coeff, ok := extractLinearTerm(expr, variable, params); ok {
			return coeff, ast.NewNumberLiteral(big.NewRat(0, 1)), true
		}
		return nil, nil, false
	}

	// Check: left is a*x, right is constant b
	if coeff, ok := extractLinearTerm(addExpr.Left, variable, params); ok {
		if isConstantExpr(addExpr.Right, variable, params) {
			return coeff, addExpr.Right, true
		}
	}

	// Check: right is a*x, left is constant b
	if coeff, ok := extractLinearTerm(addExpr.Right, variable, params); ok {
		if isConstantExpr(addExpr.Left, variable, params) {
			return coeff, addExpr.Left, true
		}
	}

	return nil, nil, false
}

// extractLinearTerm checks if expr is a*x or x*a or just x.
// Returns the coefficient 'a' as an expression.
func extractLinearTerm(expr ast.Expr, variable string, params map[string]bool) (coeff ast.Expr, ok bool) {
	// Just x (coefficient is 1)
	if isVariable(expr, variable) {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}

	// a*x or x*a
	mulExpr, isMul := expr.(*ast.BinaryExpr)
	if !isMul || mulExpr.Op != ast.BinaryMul {
		return nil, false
	}

	if isVariable(mulExpr.Left, variable) && isConstantExpr(mulExpr.Right, variable, params) {
		return mulExpr.Right, true
	}
	if isVariable(mulExpr.Right, variable) && isConstantExpr(mulExpr.Left, variable, params) {
		return mulExpr.Left, true
	}

	return nil, false
}

// formatExpr formats an AST expression to a string.
// Precedence levels for formatExpr (lower = binds less tightly).
const (
	fmtPrecLowest = 0 // top-level / function-arg context
	fmtPrecAdd    = 1 // +, -
	fmtPrecMul    = 2 // *, /
	fmtPrecPow    = 3 // ^
	fmtPrecUnary  = 4 // unary -
	fmtPrecAtom   = 5 // numbers, symbols, calls
)

func formatExpr(expr ast.Expr) string {
	return formatExprP(expr, fmtPrecLowest)
}

func formatFloatForDisplay(f *big.Float) string {
	if f == nil {
		return "0"
	}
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

// formatExprP formats expr, wrapping in parentheses only when the operator
// precedence is lower than the surrounding context (minPrec).
func formatExprP(expr ast.Expr, minPrec int) string {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return "0"
		}
		if e.Value.IsInt() {
			s := e.Value.Num().String()
			if minPrec >= fmtPrecMul && e.Value.Sign() < 0 {
				s = "(" + s + ")"
			}
			return s
		}
		s := e.Value.RatString()
		// Non-integer rationals like "1/2" look like division; wrap in parens
		// when in a mul/div/pow context to avoid ambiguity (e.g. "(1/2)*x").
		if minPrec >= fmtPrecMul {
			s = "(" + s + ")"
		}
		return s
	case *ast.ComplexLiteral:
		return formatComplexLiteralP(e, minPrec)
	case *ast.Symbol:
		return e.Name
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			inner := formatExprP(e.Expr, fmtPrecUnary)
			if _, ok := e.Expr.(*ast.BinaryExpr); ok {
				inner = "(" + inner + ")"
			}
			s := "-" + inner
			if minPrec > fmtPrecAdd {
				s = "(" + s + ")"
			}
			return s
		}
		return formatExprP(e.Expr, minPrec)
	case *ast.BinaryExpr:
		return formatBinaryExprP(e, minPrec)
	case *ast.CallExpr:
		if ast.IsRootNumber(e) {
			e = ast.RootNumberCall(e)
		}
		args := make([]string, len(e.Args))
		for i, arg := range e.Args {
			// Function-call parens provide the grouping, so format args at lowest prec.
			args[i] = formatExprP(arg, fmtPrecLowest)
		}
		if ast.IsDerivativeCall(e) {
			orders, f, at := ast.DerivativeParts(e)
			group := func(items []ast.Expr) string {
				out := make([]string, len(items))
				for i, item := range items {
					out[i] = formatExprP(item, fmtPrecLowest)
				}
				return strings.Join(out, ", ")
			}
			return fmt.Sprintf("Derivative(%s)(%s)(%s)", group(orders), formatExprP(f, fmtPrecLowest), group(at))
		}
		if ast.IsListCall(e) {
			return "[" + strings.Join(args, ", ") + "]"
		}
		return fmt.Sprintf("%s(%s)", e.Callee.Name, strings.Join(args, ", "))
	default:
		return "?"
	}
}

// formatComplexLiteralP prints a complex literal as the expression it stands for, parenthesised by
// the same precedence rules as the equivalent tree (Ferratica-4mlmc). The literal is not an
// atom: -1 + i is a sum, 2*i a product, -i and -3 a negation, and each binds looser than the
// operator it can sit under. Printing every one of them bare made limit(-1/x, x, -1+i) read
// (-1)/-1 + i, which parses as ((-1)/(-1)) + i = 1 + i for the true value (1+i)/2.
func formatComplexLiteralP(e *ast.ComplexLiteral, minPrec int) string {
	if e == nil {
		return "0"
	}
	re := formatFloatForDisplay(e.Real)
	im := formatFloatForDisplay(e.Imag)
	// wrap parenthesises s when the context binds tighter than the operator at the top of s.
	wrap := func(s string, ownPrec int) string {
		if minPrec > ownPrec {
			return "(" + s + ")"
		}
		return s
	}
	switch {
	case im == "0":
		// A real number prints as a rational literal does: a negative one is a negation.
		if strings.HasPrefix(re, "-") {
			return wrap(re, fmtPrecAdd)
		}
		return re
	case re == "0":
		switch im {
		case "1":
			return "i"
		case "-1":
			return wrap("-i", fmtPrecAdd)
		}
		if strings.HasPrefix(im, "-") {
			return wrap(im+"*i", fmtPrecAdd)
		}
		return wrap(im+"*i", fmtPrecMul)
	}
	switch {
	case im == "1":
		return wrap(re+" + i", fmtPrecAdd)
	case im == "-1":
		return wrap(re+" - i", fmtPrecAdd)
	case strings.HasPrefix(im, "-"):
		return wrap(re+" - "+strings.TrimPrefix(im, "-")+"*i", fmtPrecAdd)
	}
	return wrap(re+" + "+im+"*i", fmtPrecAdd)
}

func formatBinaryExprP(e *ast.BinaryExpr, minPrec int) string {
	switch e.Op {
	case ast.BinaryAdd:
		left := formatExprP(e.Left, fmtPrecAdd)
		right := formatExprP(e.Right, fmtPrecAdd)
		s := left + " + " + right
		if minPrec > fmtPrecAdd {
			s = "(" + s + ")"
		}
		return s
	case ast.BinarySub:
		left := formatExprP(e.Left, fmtPrecAdd)
		// Right child of sub: a-(b+c) needs parens around b+c.
		right := formatExprP(e.Right, fmtPrecAdd+1)
		s := left + " - " + right
		if minPrec > fmtPrecAdd {
			s = "(" + s + ")"
		}
		return s
	case ast.BinaryMul:
		left := formatExprP(e.Left, fmtPrecMul)
		right := formatExprP(e.Right, fmtPrecMul)
		s := left + "*" + right
		if minPrec > fmtPrecMul {
			s = "(" + s + ")"
		}
		return s
	case ast.BinaryDiv:
		// Division: wrap each side when they contain same-or-lower precedence ops.
		left := formatExprP(e.Left, fmtPrecMul+1)
		right := formatExprP(e.Right, fmtPrecMul+1)
		s := left + "/" + right
		if minPrec > fmtPrecMul {
			s = "(" + s + ")"
		}
		return s
	case ast.BinaryPow:
		// Base: wrap if it's any binary or unary expression.
		base := formatExprP(e.Left, fmtPrecAtom)
		switch e.Left.(type) {
		case *ast.BinaryExpr, *ast.UnaryExpr:
			base = "(" + formatExprP(e.Left, fmtPrecLowest) + ")"
		}
		// Exponent: wrap non-integer rationals and negative exponents for clarity.
		exp := formatExprP(e.Right, fmtPrecPow)
		switch v := e.Right.(type) {
		case *ast.NumberLiteral:
			if v.Value != nil && (!v.Value.IsInt() || v.Value.Sign() < 0) {
				exp = "(" + formatExprP(e.Right, fmtPrecLowest) + ")"
			}
		case *ast.Symbol, *ast.CallExpr:
			// ok
		default:
			exp = "(" + formatExprP(e.Right, fmtPrecLowest) + ")"
		}
		return base + "^" + exp
	default:
		left := formatExprP(e.Left, fmtPrecLowest)
		right := formatExprP(e.Right, fmtPrecLowest)
		return fmt.Sprintf("(%s ? %s)", left, right)
	}
}

// formatLinear formats a*x + b as a string.
func formatLinear(a, b ast.Expr, variable string) string {
	aStr := formatExpr(a)
	bStr := formatExpr(b)

	// Check if b is zero
	if bNum, ok := b.(*ast.NumberLiteral); ok && bNum.Value != nil && bNum.Value.Sign() == 0 {
		if aStr == "1" {
			return variable
		}
		return fmt.Sprintf("%s*%s", aStr, variable)
	}

	if aStr == "1" {
		return fmt.Sprintf("(%s + %s)", variable, bStr)
	}
	return fmt.Sprintf("(%s*%s + %s)", aStr, variable, bStr)
}

// extractSymbolicParams walks an AST expression and extracts all symbol names
// that are not the integration variable or known function names.
// These are treated as symbolic parameters where D(param) = 0.
func extractSymbolicParams(expr ast.Expr, variable string) []string {
	params := make(map[string]bool)
	extractSymbolsRecursive(expr, variable, params)

	result := make([]string, 0, len(params))
	for p := range params {
		result = append(result, p)
	}
	return result
}

// Known functions that should not be treated as symbolic parameters
var knownFunctions = map[string]bool{
	"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true,
	"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true,
	"arcsin": true, "arccos": true, "arctan": true, "arccot": true,
	"arcsec": true, "arccsc": true, "asin": true, "acos": true, "atan": true,
	"exp": true, "log": true, "ln": true, "sqrt": true, "abs": true,
}

func extractSymbolsRecursive(expr ast.Expr, variable string, params map[string]bool) {
	if expr == nil {
		return
	}

	switch e := expr.(type) {
	case *ast.Symbol:
		// Don't include the integration variable or known functions
		if e.Name != variable && !knownFunctions[e.Name] {
			params[e.Name] = true
		}
	case *ast.NumberLiteral:
		// No symbols
	case *ast.UnaryExpr:
		extractSymbolsRecursive(e.Expr, variable, params)
	case *ast.BinaryExpr:
		extractSymbolsRecursive(e.Left, variable, params)
		extractSymbolsRecursive(e.Right, variable, params)
	case *ast.CallExpr:
		if bound, ok := rootOfBoundSymbol(e); ok {
			// The bound symbol of RootOf(P, y, ...) is not a parameter (rootof_generator.go,
			// Ferratica-mjcof); the other symbols of P are, and the selector holds numbers.
			inner := make(map[string]bool)
			extractSymbolsRecursive(e.Args[0], variable, inner)
			delete(inner, bound)
			for name := range inner {
				params[name] = true
			}
			return
		}
		// Don't treat function names as parameters, but process arguments
		for _, arg := range e.Args {
			extractSymbolsRecursive(arg, variable, params)
		}
	}
}
