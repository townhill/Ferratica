package polynomial

// A product cosh(u)*sinh(u) inside an integrand is sinh(2u)/2 (RUBI 6.7 x^n/(a+b*cosh(x)*sinh(x)), batch 25). Post-failure route,
// outermost request only: the integrand rewritten by the identity cosh(u) sinh(u) = sinh(2 u)/2 (NIST Handbook 4.35.26) is integrated
// by the full pipeline (the exponential polylogarithm engine reads a + (b/2) sinh(2 x) with its square root of 4 a^2 + b^2), and the
// answer is checked against the ORIGINAL integrand. A decline is "not handled", never a verdict.

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hdaRewrite replaces every pair cosh(u), sinh(u) of one product by sinh(2u)/2; false when no pair was found.
func hdaRewrite(e ast.Expr, variable string) (ast.Expr, bool) {
	changed := false
	var walk func(n ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryMul {
				var fs []ast.Expr
				var flat func(x ast.Expr)
				flat = func(x ast.Expr) {
					if b, ok := x.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
						flat(b.Left)
						flat(b.Right)
						return
					}
					fs = append(fs, x)
				}
				flat(v)
				call := func(f ast.Expr, name string) *ast.CallExpr {
					if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, name) && len(c.Args) == 1 && containsVariable(c.Args[0], variable) {
						return c
					}
					return nil
				}
				for i, fi := range fs {
					ci := call(fi, "cosh")
					if ci == nil {
						continue
					}
					for j, fj := range fs {
						sj := call(fj, "sinh")
						if sj == nil || sfbpKey(sj.Args[0]) != sfbpKey(ci.Args[0]) {
							continue
						}
						pair := ast.NewDiv(ast.NewCall("sinh", ast.NewMul(itsNum(2), cloneExprAST(ci.Args[0]))), itsNum(2))
						var out []ast.Expr
						for k, f := range fs {
							if k == i || k == j {
								continue
							}
							out = append(out, walk(f))
						}
						changed = true
						var res ast.Expr = pair
						for _, f := range out {
							res = ast.NewMul(res, f)
						}
						return res
					}
				}
				return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		}
		return cloneExprAST(n)
	}
	out := walk(e)
	return out, changed
}

func hyperbolicDoubleAngleFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !strings.Contains(expr, "sinh") || !strings.Contains(expr, "cosh") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	rewritten, ok := hdaRewrite(parsed, variable)
	if !ok {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	inner, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(rewritten)), variable, params)
	if err != nil || inner == nil {
		return nil, false
	}
	answer := strings.TrimSpace(inner.Formatted)
	if answer == "" || isNonElementaryOutputString(answer) || strings.Contains(strings.ToLower(answer), "non-elementary") || mustParseOrNil(answer) == nil {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	reason := "cosh(u) sinh(u) = sinh(2u)/2 (NIST Handbook 4.35.26), the rewritten integrand integrated by the full pipeline; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-double-angle", "Hyperbolic Double Angle", reason), true
}
