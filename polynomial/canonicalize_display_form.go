package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// CanonicalizeDisplayForm returns a canonicalized display form of a formatted
// integration result, pruning the pure-display power artifacts called out in
// Ferratica-cm98:
//
//	f^1       -> f
//	(a^m)^n   -> a^(m*n)     (rational m,n; e.g. ((1+x)^(1/2))^3 -> (1+x)^(3/2))
//	sqrt(f)^n -> f^(n/2)
//
// These are exponent identities on the principal real branch, so the rewrite is
// branch-safe for display. It deliberately does NOT touch trig forms, additive signs,
// or branch-correction terms.
//
// IMPORTANT: this is a display/comparison utility intended for tooling and test
// equivalence checks. It must NOT be applied to intermediate results inside the
// integration pipeline: the engine's string-based substitution reconstruction is
// sensitive to the exact form of sub-results (e.g. the presence of x^1), so rewriting
// intermediates can change branch choices of the final answer. Apply it only to terminal,
// user-facing output that is never fed back into further integration.
//
// On any parse failure or when no artifact is present, the input is returned unchanged.
func CanonicalizeDisplayForm(s string) string {
	trimmed := strings.TrimSpace(s)
	if trimmed == "" || !strings.Contains(trimmed, "^") {
		return s
	}
	if isNonElementaryOutputString(trimmed) || strings.Contains(trimmed, "|") {
		return s
	}
	parsed, errs := parser.Parse(trimmed)
	if len(errs) > 0 || parsed == nil {
		return s
	}
	rewritten := rewriteDisplayPowerArtifacts(parsed)
	if rewritten == nil || ast.FormatS(rewritten) == ast.FormatS(parsed) {
		return s
	}
	formatted := strings.TrimSpace(formatExpr(rewritten))
	if formatted == "" {
		return s
	}
	return formatted
}

func rewriteDisplayPowerArtifacts(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteDisplayPowerArtifacts(e.Expr)}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteDisplayPowerArtifacts(a)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteDisplayPowerArtifacts(e.Left)
		right := rewriteDisplayPowerArtifacts(e.Right)
		if e.Op == ast.BinaryPow {
			// f^1 -> f. (Exponents such as 1/2 parse as a division node, so evaluate
			// constant rational exponents rather than only matching numeric literals.)
			if r, ok := evalNumericRationalConstant(right); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
				return left
			}
			// (a^m)^n -> a^(m*n)
			if inner, ok := left.(*ast.BinaryExpr); ok && inner.Op == ast.BinaryPow {
				if m, ok := evalNumericRationalConstant(inner.Right); ok {
					if n, ok := evalNumericRationalConstant(right); ok {
						return buildPowerWithExponent(inner.Left, new(big.Rat).Mul(m, n))
					}
				}
			}
			// sqrt(f)^n -> f^(n/2)
			if call, ok := left.(*ast.CallExpr); ok && call.Callee != nil &&
				call.Callee.Name == "sqrt" && len(call.Args) == 1 {
				if n, ok := evalNumericRationalConstant(right); ok {
					return buildPowerWithExponent(call.Args[0], new(big.Rat).Mul(n, big.NewRat(1, 2)))
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return expr
	}
}
