package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
)

// simplifyPythagoreanIdentityAST simplifies Pythagorean identity expressions in the AST:
//   - sqrt(1 - sin(x)^2) → cos(x)
//   - sqrt(1 - cos(x)^2) → sin(x)
//
// This preprocessing avoids complex mixed trig-algebraic integration paths.
func simplifyPythagoreanIdentityAST(expr ast.Expr, variable string) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		// Check for sqrt(1 - sin(x)^2) or sqrt(1 - cos(x)^2)
		if e.Callee != nil && e.Callee.Name == "sqrt" && len(e.Args) == 1 {
			if result := trySimplifyPythagorean(e.Args[0], variable); result != nil {
				return result
			}
		}
		// Recursively simplify arguments
		newArgs := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			newArgs[i] = simplifyPythagoreanIdentityAST(arg, variable)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: newArgs}

	case *ast.BinaryExpr:
		left := simplifyPythagoreanIdentityAST(e.Left, variable)
		right := simplifyPythagoreanIdentityAST(e.Right, variable)
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}

	case *ast.UnaryExpr:
		operand := simplifyPythagoreanIdentityAST(e.Expr, variable)
		return &ast.UnaryExpr{Op: e.Op, Expr: operand}

	default:
		return expr
	}
}

// trySimplifyPythagorean checks if expr is of the form 1 - sin(x)^2 or 1 - cos(x)^2
// and returns the simplified form (cos(x) or sin(x) respectively).
func trySimplifyPythagorean(expr ast.Expr, variable string) ast.Expr {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || (binExpr.Op != ast.BinarySub && binExpr.Op != ast.BinaryAdd) {
		return nil
	}

	// Check for 1 on the left
	if !isOne(binExpr.Left) {
		return nil
	}

	// Check for sin(x)^2 or cos(x)^2 on the right
	trigFunc, trigArg := extractTrigSquared(binExpr.Right)
	if trigFunc == "" {
		// Check for sqrt(1 ± sin(x)) and sqrt(1 ± cos(x)) via half-angle identities.
		if call, ok := binExpr.Right.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 {
			if call.Callee.Name == "sin" || call.Callee.Name == "cos" {
				if !containsVariable(call.Args[0], variable) {
					return nil
				}

				half := ast.NewNumberLiteral(big.NewRat(1, 2))
				halfArg := ast.NewMul(half, call.Args[0])

				switch call.Callee.Name {
				case "sin":
					if binExpr.Op == ast.BinaryAdd {
						// 1 + sin(x) = (sin(x/2) + cos(x/2))^2
						return ast.NewAdd(ast.NewCall("sin", halfArg), ast.NewCall("cos", halfArg))
					}
					// 1 - sin(x) = (cos(x/2) - sin(x/2))^2
					return ast.NewSub(ast.NewCall("cos", halfArg), ast.NewCall("sin", halfArg))
				case "cos":
					sqrtTwo := ast.NewCall("sqrt", ast.NewNumberLiteral(big.NewRat(2, 1)))
					if binExpr.Op == ast.BinaryAdd {
						// 1 + cos(x) = 2*cos(x/2)^2
						return ast.NewMul(sqrtTwo, ast.NewCall("cos", halfArg))
					}
					// 1 - cos(x) = 2*sin(x/2)^2
					return ast.NewMul(sqrtTwo, ast.NewCall("sin", halfArg))
				}
			}
		}
		return nil
	}

	// Verify the argument contains the variable
	if !containsVariable(trigArg, variable) {
		return nil
	}

	// Only the SUBTRACTION identities are perfect squares:
	//   1 - sin(x)^2 = cos(x)^2,  1 - cos(x)^2 = sin(x)^2.
	// The addition forms 1 + sin(x)^2 and 1 + cos(x)^2 have no elementary square
	// root, so they must NOT be simplified. (binExpr.Op may be BinaryAdd here only
	// because the half-angle 1±sin/1±cos branch above shares this matcher.) Guarding
	// this fixes a soundness bug where sqrt(1 + sin(x)^2) was rewritten to cos(x).
	if binExpr.Op != ast.BinarySub {
		return nil
	}

	// Return the complementary function
	switch trigFunc {
	case "sin":
		return ast.NewCall("cos", trigArg)
	case "cos":
		return ast.NewCall("sin", trigArg)
	default:
		return nil
	}
}

// isOne checks if expr is the constant 1.
func isOne(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	return expr.IsOne()
}

// extractTrigSquared extracts the trig function name and argument from sin(x)^2 or cos(x)^2.
// Returns ("sin"/"cos", argument) or ("", nil) if not a trig squared pattern.
func extractTrigSquared(expr ast.Expr) (string, ast.Expr) {
	// Check for explicit power: sin(x)^2
	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryPow {
		if isTwo(binExpr.Right) {
			if call, ok := binExpr.Left.(*ast.CallExpr); ok {
				if call.Callee != nil && (call.Callee.Name == "sin" || call.Callee.Name == "cos") {
					if len(call.Args) == 1 {
						return call.Callee.Name, call.Args[0]
					}
				}
			}
		}
	}

	// Check for product: sin(x)*sin(x) or cos(x)*cos(x)
	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryMul {
		leftCall, leftOk := binExpr.Left.(*ast.CallExpr)
		rightCall, rightOk := binExpr.Right.(*ast.CallExpr)
		if leftOk && rightOk {
			if leftCall.Callee != nil && rightCall.Callee != nil &&
				leftCall.Callee.Name == rightCall.Callee.Name &&
				(leftCall.Callee.Name == "sin" || leftCall.Callee.Name == "cos") {
				if len(leftCall.Args) == 1 && len(rightCall.Args) == 1 {
					if sameExpr(leftCall.Args[0], rightCall.Args[0]) {
						return leftCall.Callee.Name, leftCall.Args[0]
					}
				}
			}
		}
	}

	return "", nil
}

// isTwo checks if expr is the constant 2.
func isTwo(expr ast.Expr) bool {
	num, ok := expr.(*ast.NumberLiteral)
	if !ok || num.Value == nil {
		return false
	}
	return num.Value.Cmp(big.NewRat(2, 1)) == 0
}

// containsVariable checks if expr contains the given variable.
func containsVariable(expr ast.Expr, variable string) bool {
	switch e := expr.(type) {
	case *ast.Symbol:
		return e.Name == variable
	case *ast.CallExpr:
		for _, arg := range e.Args {
			if containsVariable(arg, variable) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		return containsVariable(e.Left, variable) || containsVariable(e.Right, variable)
	case *ast.UnaryExpr:
		return containsVariable(e.Expr, variable)
	default:
		return false
	}
}

// SimplifyPythagoreanIdentity is the string-level entry point that parses,
// simplifies Pythagorean identities, and returns the simplified expression string.
func SimplifyPythagoreanIdentity(expr string, variable string) string {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		return expr // Return original on parse error
	}

	simplified := simplifyPythagoreanIdentityAST(parsed, variable)
	return formatExpr(simplified)
}

func sameExpr(left, right ast.Expr) bool {
	if left == nil || right == nil {
		return left == right
	}
	return ast.FormatS(left) == ast.FormatS(right)
}
