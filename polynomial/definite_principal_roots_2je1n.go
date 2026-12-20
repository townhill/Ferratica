package polynomial

import (
	"regexp"

	"ferratica/ast"
)

// Endpoint evaluation on principal branches (Ferratica-2je1n).
//
// The FTC fallback of the definite integrator evaluated F(b) - F(a) with the plain standalone
// simplifier, which folds an odd root of a negative rational to the REAL root: (-8)^(1/3) -> -2,
// (-8)^(4/3) -> 16. The antiderivative F is an identity on principal branches, where
// cbrt(-8) = 1 + sqrt(3)*i, so int(x^(1/3), x, -8, 8) came out as 12 - 12 = 0 instead of
// 12 + 6*cbrt(-8) = 18 + 6*sqrt(3)*i. The endpoints are now substituted and subtracted with the
// branch-safe simplifier mode (simplifyStringInternalMode), which keeps a radical whose algebraic
// simplification is not its principal value.

// definiteEndpointValueBranchSafe substitutes variable = value into primitive and simplifies the
// result on principal branches.
func definiteEndpointValueBranchSafe(primitive, variable string, value ast.Expr) (string, error) {
	parsed, err := parseStandaloneExpr(primitive)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExprMode(parsed, variable, true)
	replacement := "(" + ast.Format(value) + ")"
	tokenPattern := regexp.MustCompile(`\b` + regexp.QuoteMeta(variable) + `\b`)
	substituted, err := parseStandaloneExpr(tokenPattern.ReplaceAllString(ast.Format(parsed), replacement))
	if err != nil {
		return "", err
	}
	return simplifyStandaloneFormattedExprMode(substituted, variable, true), nil
}

// definiteSubtractBranchSafe returns left - right, simplified on principal branches.
func definiteSubtractBranchSafe(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	return simplifyStandaloneFormattedExprMode(ast.NewSub(leftExpr, rightExpr), variable, true), nil
}
