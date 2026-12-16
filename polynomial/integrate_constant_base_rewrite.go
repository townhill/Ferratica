package polynomial

// Constant bases as exponentials (RUBI 2.2): F^g = exp(g*log(F)) for F free of x, a parameter or a positive
// rational (4^x is exp(2*x*log(2)), through the prime factorization, so that 4^x and 2^x share one exponential).
//
// This is the DEFINITION of the principal power, F^g = exp(g*Log F), so the rewrite is an identity for every
// complex F and g; for a rational F > 0 the logarithm of a product is the sum of the logarithms. The core's field
// builder does the same conversion internally (the constant it names clog1) but the exponentials of
// f^(a+3*b*x)/(c+d*f^(e+2*b*x)) then fail its dependency normalization, and the structural routes never see
// the exponential. This is a POST-FAILURE fallback: an integrand the pipeline already answers keeps its answer.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// rewriteConstantBasePowers replaces base^g by exp(g*log(base)); changed reports whether anything was replaced.
func rewriteConstantBasePowers(e ast.Expr, variable string) (ast.Expr, bool) {
	changed := false
	var rec func(x ast.Expr) ast.Expr
	rec = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rec(n.Expr)}
		case *ast.BinaryExpr:
			l, r := rec(n.Left), rec(n.Right)
			if n.Op == ast.BinaryPow && !containsVariable(l, variable) && containsVariable(r, variable) {
				changed = true
				if s, ok := l.(*ast.Symbol); ok && s.Name == "e" {
					return egCall("exp", r)
				}
				return egCall("exp", egMul(r, egLogOfBase(l)))
			}
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rec(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return x
	}
	out := rec(e)
	return out, changed
}

// constantBaseFallbackOutcome integrates the exponential form through the pipeline and keeps the answer unless
// the complex-AD check against the ORIGINAL integrand refutes it.
func constantBaseFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	rewritten, changed := rewriteConstantBasePowers(parsed, variable)
	if !changed {
		return nil, false
	}
	text := strings.TrimSpace(formatExpr(rewritten))
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "constant-base fallback: %q -> %q\n", expr, text)
	}
	var tracers []Tracer
	if user != nil {
		tracers = append(tracers, user)
	}
	out, err := integrateExprPipeline(text, variable, opts, tracers...)
	if err != nil || out == nil || outcomeHasNoAntiderivative(out) || out.Formatted == "" {
		return nil, false
	}
	if v := verifyHypergeometricAnswerByComplexAD(expr, out.Formatted, variable); v != nil && !v.Certifies() && !v.IsSkipped() {
		return nil, false
	}
	out.Expr = expr
	return out, true
}
