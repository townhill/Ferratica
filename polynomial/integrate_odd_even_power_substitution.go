package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateOddEvenPowerSubstitution applies the classic odd/even reduction
//
//	∫ x·F(x²) dx = (1/2) ∫ F(w) dw,   w = x²,
//
// for ANY integrand whose x-dependence, after dividing by one factor of x, lives
// entirely in even powers (radicals of polynomials in x², fractional powers, nested
// composita — anything the recursive pipeline can integrate in w). This is the fully
// general form of the tw9y even-sqrt-quadratic reduction: the trig carrier routes
// produce exactly these images (e.g. u·F(u²) with F carrying (5u²−1)^(1/4) towers from
// ∫(5cos²x−√(5sin²x−1))·tan(x)/... dx), and the generic algebraic core declines them
// even though the w-integral is elementary (Ferratica).
//
// The substitution is exact and orientation-free (no branch issues: w=x² and the 1/2
// Jacobian are polynomial), but the delegated primitive is still gated by the
// branch-safe numeric derivative check before adoption, with a wall-bounded symbolic
// fallback for integrands the real sampler cannot reach.
func tryIntegrateOddEvenPowerSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	exprStr := strings.TrimSpace(formatExpr(expr))
	if exprStr == "" {
		return "", false
	}
	// g = expr/x must be EVEN: every occurrence of the variable in even powers.
	gStr, gerr := SimplifyString("("+exprStr+")/("+variable+")", variable)
	if gerr != nil || strings.TrimSpace(gStr) == "" {
		return "", false
	}
	gAST, gerrs := parser.Parse(gStr)
	if len(gerrs) > 0 || gAST == nil {
		return "", false
	}
	uVar := freshVariableName("wOddEven", expr)
	gU, ok := rewriteEvenPowersToU(gAST, variable, uVar)
	if !ok || gU == nil || containsVariable(gU, variable) {
		return "", false
	}
	gUStr := strings.TrimSpace(formatExpr(gU))
	if gUStr == "" || !containsVariable(gU, uVar) {
		return "", false
	}
	// Skip trivial polynomial/rational images without radical or transcendental
	// structure: the standard pipeline already integrates x·(rational in x²) directly,
	// and re-entering here would only duplicate work.
	if !strings.Contains(gUStr, "sqrt(") && !exprContainsFractionalPower(gU) {
		return "", false
	}

	params := collectFreeParams(expr, variable)
	wAnti, aerr := integrateStringWithParamsSentinel("(1/2)*("+gUStr+")", uVar, params)
	if aerr != nil || strings.TrimSpace(wAnti) == "" || strings.Contains(wAnti, "Non-elementary") {
		return "", false
	}
	wAST, werrs := parser.Parse(wAnti)
	if len(werrs) > 0 || wAST == nil {
		return "", false
	}
	xSquared := &ast.BinaryExpr{Op: ast.BinaryPow, Left: ast.NewVariable(variable), Right: ast.NewNumberLiteral(big.NewRat(2, 1))}
	out := strings.TrimSpace(formatExpr(substituteSymbolAST(wAST, uVar, xSquared)))
	if out == "" || strings.Contains(out, uVar) {
		return "", false
	}
	if verifyAntiderivativeNumeric(exprStr, out, variable, params) {
		return out, true
	}
	return "", false
}
