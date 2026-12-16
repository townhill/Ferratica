package polynomial

// Remainder terms with an inverse circular or hyperbolic call in the by-parts tail (RUBI batch 22 round 4, family K2):
// (d+e*x^2)*arcsin(a*x)^2*log(c*x^n), arccos, asinh, acosh.
//
// By parts onto L = log(c*x^n) leaves  V*(n/x)  with V = int (d+e*x^2)*arcsin(a*x)^2 elementary,
//
//	V = A(x)*arcsin(a*x)^2 + B(x)*arcsin(a*x)*sqrt(1-a^2*x^2) + C(x),
//
// and the terms A(x)*arcsin(a*x)^2/x (the constant part of A over x) and B(x)*arcsin(a*x)*sqrt(1-a^2*x^2)/x are not
// elementary: under x = sin(t)/a they are t^2*cot(t) and t*cos^2(t)/sin(t), the exponential polylogarithm ladder
// (integrate_exp_polylog.go: NIST Handbook 25.12.2 with polylog(2), polylog(3) of exp(2*i*t) = exp(2*i*arcsin(a*x))). Those
// terms are integrated by the pipeline's own inverse-function routes (integrate_inverse_trig_substitution.go and its
// hyperbolic counterparts), which decline for a NESTED request, so the term is requested here as an ordinary
// (unnested) request. That cannot recurse: the by-parts tail declines whenever a pipeline frame is already on the stack
// (routeFramesOnStack), and every term is a strictly smaller integrand (no logarithm of x). The assembled answer is
// accepted only after the complex-AD certificate and the real-axis check against the ORIGINAL integrand.

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

var lbptInverseCallNames = map[string]bool{
	"arcsin": true, "arccos": true, "arctan": true, "arccot": true, "arcsec": true, "arccsc": true,
	"asin": true, "acos": true, "atan": true, "acot": true, "asec": true, "acsc": true,
	"asinh": true, "acosh": true, "atanh": true, "acoth": true, "asech": true, "acsch": true,
	"arcsinh": true, "arccosh": true, "arctanh": true, "arccoth": true,
}

func lbptHasInverseCall(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && lbptInverseCallNames[strings.ToLower(n.Callee.Name)] && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if lbptHasInverseCall(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return lbptHasInverseCall(n.Left, variable) || lbptHasInverseCall(n.Right, variable)
	case *ast.UnaryExpr:
		return lbptHasInverseCall(n.Expr, variable)
	}
	return false
}

// lbptInverseCallTerm integrates one remainder term that holds an inverse function call as an unnested request.
func lbptInverseCallTerm(term ast.Expr, variable string, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	term = lbptLogToInverse(term, variable, s)
	if !lbptHasInverseCall(term, variable) || lpMentionsLog(term, variable) {
		return nil, false
	}
	inner := &IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          false,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	}
	if opts != nil {
		inner.TimeLimit = opts.TimeLimit
		if adjust := inheritRequestLimits(opts); adjust != nil {
			adjust(inner)
		}
	}
	out, err := IntegrateExpr(strings.TrimSpace(formatExpr(term)), variable, inner)
	if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
		return nil, false
	}
	v := normalizeRedundantSymbolParens(normalizeKeptPatternResult(out.Formatted))
	if strings.TrimSpace(v) == "" || isNonElementaryOutputString(v) || strings.Contains(v, UndecidedIntegralText) || answerHasRootSum(v) {
		return nil, false
	}
	parsed, errs := parser.Parse(v)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return parsed, true
}

// lbptLogToInverse rewrites the logarithmic forms the pipeline prints for the inverse hyperbolic functions back to the
// functions themselves (NIST Handbook 4.37.20 and 4.37.21):
//
//	log(u + sqrt(u^2 + 1)) = asinh(u),        log(u + sqrt(u - 1)*sqrt(u + 1)) = acosh(u).
//
// Both sides have the derivative of the same function, so any slip is a derivative error that the certificate against
// the original integrand refutes; the rewrite is only an input to the term requests.
func lbptLogToInverse(e ast.Expr, variable string, s *sfbpEngine) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: lbptLogToInverse(n.Left, variable, s), Right: lbptLogToInverse(n.Right, variable, s)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lbptLogToInverse(n.Expr, variable, s)}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && len(n.Args) == 1 {
			if inv, ok := lbptInverseOfLog(n.Args[0], variable, s); ok {
				return inv
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lbptLogToInverse(a, variable, s)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

func lbptInverseOfLog(arg ast.Expr, variable string, s *sfbpEngine) (ast.Expr, bool) {
	sum, ok := arg.(*ast.BinaryExpr)
	if !ok || sum.Op != ast.BinaryAdd {
		return nil, false
	}
	for _, pair := range [][2]ast.Expr{{sum.Left, sum.Right}, {sum.Right, sum.Left}} {
		u, rad := pair[0], pair[1]
		if !containsVariable(u, variable) {
			continue
		}
		if c, ok := lqrIsSqrtCall(rad); ok {
			rest := ast.NewSub(ast.NewSub(cloneExprAST(c.Args[0]), ast.NewPower(cloneExprAST(u), lpInt(2))), lpInt(1))
			if sfbpIsZero(s.tidy(rest)) {
				return ast.NewCall("asinh", cloneExprAST(u)), true
			}
		}
		if m, ok := rad.(*ast.BinaryExpr); ok && m.Op == ast.BinaryMul {
			c1, ok1 := lqrIsSqrtCall(m.Left)
			c2, ok2 := lqrIsSqrtCall(m.Right)
			if ok1 && ok2 {
				prod := ast.NewMul(cloneExprAST(c1.Args[0]), cloneExprAST(c2.Args[0]))
				rest := ast.NewSub(prod, ast.NewSub(ast.NewPower(cloneExprAST(u), lpInt(2)), lpInt(1)))
				if sfbpIsZero(s.tidy(rest)) {
					return ast.NewCall("acosh", cloneExprAST(u)), true
				}
			}
		}
	}
	return nil, false
}
