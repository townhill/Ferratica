package polynomial

// ExpandStringBranchSafe is ExpandString for a caller that reads the result as an identity on the
// real line with principal roots (the REPL's expand). ExpandString normalizes with the
// field-level radical rewrites, which are exact for the integrator's abstract radicals but not
// for values: sqrt(1 - cos(x)^2) -> sin(x), (x^3)^(1/3) -> x, sqrt(x^2)*(x + 1) -> x^2 + x and
// sqrt(x)*sqrt(x + 1) -> sqrt(x^2 + x) are each wrong on part of the real line (Corless-Jeffrey,
// The Unwinding Number, p.32, Aslaksen tests 1 and 2). Here every such rewrite runs in its
// branch-safe mode or not at all (Ferratica-82v4w).
func ExpandStringBranchSafe(expr, variable string) (string, error) {
	const branchSafe = true
	variable = normalizeStandaloneVariable(variable, "x")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExprMode(parsed, variable, branchSafe)
	expanded, err := expandStandaloneExprAST(parsed)
	if err != nil {
		return "", err
	}
	expanded = normalizeStandaloneExprMode(rewriteNeutralElements(expanded), variable, branchSafe)
	return simplifyStandaloneFormattedExprMode(expanded, variable, branchSafe), nil
}
