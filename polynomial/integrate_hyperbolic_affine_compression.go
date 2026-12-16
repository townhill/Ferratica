package polynomial

// A high-degree quotient of hyperbolic functions of one affine argument (RUBI 6.7.1):
//
//	(cosh(a+b*x)^4-sinh(a+b*x)^4)/(cosh(a+b*x)^4+sinh(a+b*x)^4).
//
// With a and b in the field, the heuristic parallel route solves its linear system over Q(a,b)(exp(a+b*x)) for
// minutes; the same integrand in u = a + b*x is answered in 0.1 s.
//
// THEOREM (chain rule; Bronstein, Symbolic Integration I, Lemma 3.2.2). If f(x) = h(a + b*x) with a, b constants and
// b != 0, and H' = h, then int f dx = H(a + b*x)/b. The image h has no parameters when a and b are all the integrand
// has, and its answer is verified by the pipeline over Q.
//
// Scope: the shape that grinds, a denominator of degree at least 4 in the hyperbolic calls. The chain rule holds for
// every f, but the other rows of this form are answered today, and their answers keep their route. A decline is "not
// handled", never a verdict.

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hyperbolicCompressionMinDegree is the least denominator degree the route claims.
const hyperbolicCompressionMinDegree = 4

// hyperbolicDegree is the degree of e in its hyperbolic calls: the most a term carries.
func hyperbolicDegree(e ast.Expr) int64 {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && isHyperbolicName(n.Callee.Name) {
			return 1
		}
	case *ast.UnaryExpr:
		return hyperbolicDegree(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, r := hyperbolicDegree(n.Left), hyperbolicDegree(n.Right)
			if l > r {
				return l
			}
			return r
		case ast.BinaryMul:
			return hyperbolicDegree(n.Left) + hyperbolicDegree(n.Right)
		case ast.BinaryPow:
			if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() && lit.Sign() > 0 {
				return lit.Num().Int64() * hyperbolicDegree(n.Left)
			}
		}
	}
	return 0
}

// hyperbolicAffineCompressionImage writes parsed as h(u) for the affine argument u of its hyperbolic calls and returns
// h in wVar, u, and the slope; ok=false when x occurs anywhere else, when there are two arguments, or when the
// image still has a parameter.
func hyperbolicAffineCompressionImage(parsed ast.Expr, variable, wVar string) (ast.Expr, ast.Expr, ast.Expr, bool) {
	var u ast.Expr
	consistent := true
	var image func(x ast.Expr) ast.Expr
	image = func(x ast.Expr) ast.Expr {
		if !containsVariable(x, variable) {
			return cloneExprAST(x)
		}
		switch n := x.(type) {
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 || !isHyperbolicName(n.Callee.Name) {
				consistent = false
				return x
			}
			if u != nil && strings.TrimSpace(formatExpr(u)) != strings.TrimSpace(formatExpr(n.Args[0])) {
				consistent = false
				return x
			}
			u = n.Args[0]
			return ast.NewCall(n.Callee.Name, ast.NewVar(wVar))
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: image(n.Left), Right: image(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: image(n.Expr)}
		}
		consistent = false
		return x
	}
	h := image(parsed)
	if !consistent || u == nil {
		return nil, nil, nil, false
	}
	if len(extractSymbolicParams(h, wVar)) != 0 || len(extractSymbolicParams(u, variable)) == 0 {
		return nil, nil, nil, false
	}
	slope, _, affine := invTrigAffine(u, variable)
	if !affine {
		return nil, nil, nil, false
	}
	return h, u, slope, true
}

// hyperbolicAffineCompressionPreCoreOutcome runs before the exact core. ok=false is "not handled".
func hyperbolicAffineCompressionPreCoreOutcome(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	div, isDiv := parsed.(*ast.BinaryExpr)
	if !isDiv || div.Op != ast.BinaryDiv || hyperbolicDegree(div.Right) < hyperbolicCompressionMinDegree {
		return nil, false
	}
	wVar := freshVariableName("u", parsed)
	h, u, slope, ok := hyperbolicAffineCompressionImage(parsed, variable, wVar)
	if !ok {
		return nil, false
	}
	inner := *opts
	inner.Params = nil
	outcome, err := integrateExprPipeline(strings.TrimSpace(formatExpr(h)), wVar, &inner, tracers...)
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess || strings.TrimSpace(outcome.Formatted) == "" {
		return nil, false
	}
	answerAST, perrs := parser.Parse(outcome.Formatted)
	if len(perrs) > 0 || answerAST == nil {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(ast.NewDiv(substituteSymbolAST(answerAST, wVar, cloneExprAST(u)), cloneExprAST(slope))))
	// The inner certificate is about the image: the answer is checked against the original integrand. A rendered
	// decline is no evidence, so it is the certificate or a Match.
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
			return nil, false
		}
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	outcome.Expr = expr
	outcome.Variable = variable
	outcome.Formatted = answer
	if outcome.Certificate != nil {
		outcome.Certificate.Verified = ver.Certifies()
		outcome.Certificate.Verification = ver
		outcome.Certificate.Reason += "; written back through u = " + strings.TrimSpace(formatExpr(u)) + " by the chain rule and checked against the original integrand"
	}
	return outcome, true
}
