package polynomial

import (
	"strings"

	"ferratica/ast"
)

// A product derivative can be visible before building a field and invisible
// afterwards. For example, atan(sinh(x+1))*sinh(3*x) mixes a primitive over
// exp(x) with a hyperbolic placeholder. A radical such as sqrt(x^2+sinh(2*x))
// can hide a placeholder from the rewrite entirely (Ferratica-ouwe9).
//
// For a sum of two products, take an undifferentiated factor from each.
// Check D(uv) against the whole input, including the coefficients and signs,
// in the rational function ring with each distinct call as an indeterminate
// and each root B^(1/Q) reduced by its own power (exact_root_identity.go).
// This needs no independence assumption and never replaces a root by
// another branch. Failure to establish the identity leaves all routes open.
func hyperbolicProductDerivativeOutcome(expr, variable string, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	if opts.isNestedIntegrationRequest() || !strings.ContainsAny(expr, "hH") {
		return nil, false
	}
	sum, ok := mustParseOrNil(expr).(*ast.BinaryExpr)
	if !ok || (sum.Op != ast.BinaryAdd && sum.Op != ast.BinarySub) || !exprHasVariableHyperbolicCall(sum, variable) {
		return nil, false
	}
	left := hyperbolicProductFactors(sum.Left, variable, opts)
	if len(left) == 0 {
		return nil, false
	}
	right := hyperbolicProductFactors(sum.Right, variable, opts)
	mixed := astHasCall(sum, "exp")
	reader := exactRationalReader{atoms: true}
	for _, u := range left {
		for _, v := range right {
			if opts.integrationDeadlineExpired() {
				return nil, false
			}
			derivative := ast.NewAdd(ast.NewMul(u.derivative, v.value), ast.NewMul(u.value, v.derivative))
			diff := hyperbolicProductIdentities(ast.NewSub(derivative, sum))
			if !reader.isZeroOverRoots(diff) && (!mixed || !reader.isZeroOverRoots(hyperbolicProductExpForm(diff))) {
				continue
			}
			ver := newVerified("Exact product rule with identical function calls kept as indeterminates")
			outcome := &IntegrationOutcome{
				Expr: expr, Variable: variable, Formatted: u.text + "*" + v.text,
				Status:         IntegrationStatusSuccess,
				Certificate:    &IntegrationCertificate{Engine: "differentiation", Method: "product rule", Verified: ver.Certifies(), Verification: ver},
				UsedHeuristics: true,
			}
			outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
			return outcome, true
		}
	}
	return nil, false
}

type hyperbolicProductFactor struct {
	text              string
	value, derivative ast.Expr
}

// Include grouped products as well as their individual factors. Differentiate
// the printed factors, keeping divisions such as a*(1/3)*x grouped so that
// calls in the input and in the derivative retain identical arguments.
func hyperbolicProductFactors(term ast.Expr, variable string, opts *IntegrateOptions) []hyperbolicProductFactor {
	var factors []hyperbolicProductFactor
	var visit func(ast.Expr, bool)
	visit = func(e ast.Expr, root bool) {
		if !containsVariable(e, variable) || opts.integrationDeadlineExpired() {
			return
		}
		if b, ok := e.(*ast.BinaryExpr); ok {
			switch b.Op {
			case ast.BinaryMul:
				visit(b.Left, false)
				visit(b.Right, false)
			case ast.BinaryDiv:
				visit(b.Left, false)
			}
		}
		if root {
			return
		}
		text := derivOperandText(mapExprAST(e, func(n ast.Expr) ast.Expr {
			if q, ok := extractSimpleRationalLiteral(n); ok {
				return ast.NewNumberLiteral(q)
			}
			return n
		}))
		value := mustParseOrNil(text)
		if value == nil {
			return
		}
		if d, ok := hyperbolicFactorDerivative(value, variable); ok {
			factors = append(factors, hyperbolicProductFactor{text, value, simplifyDerivativePowersAST(d)})
		}
	}
	visit(term, true)
	return factors
}

func hyperbolicFactorDerivative(e ast.Expr, x string) (ast.Expr, bool) {
	// The holomorphic differentiator supports the inner functions but has
	// no inverse tangent. D atan(u) = Du/(1+u^2) on every regular branch.
	if c, ok := e.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 && (strings.EqualFold(c.Callee.Name, "atan") || strings.EqualFold(c.Callee.Name, "arctan")) {
		u := c.Args[0]
		du, err := complexDerivativeAST(u, x)
		if err != nil {
			return nil, false
		}
		return ast.NewDiv(du, ast.NewAdd(oneExprAST(), ast.NewMul(u, u))), true
	}
	d, err := complexDerivativeAST(e, x)
	return d, err == nil && d != nil
}

// Use the same identities on both sides of the product rule, including
// when the input spells D tanh(u) as (1-tanh(u)^2)*Du.
func hyperbolicProductIdentities(e ast.Expr) ast.Expr {
	return mapExprAST(rewriteAllSecCscToTanCot(e), func(n ast.Expr) ast.Expr {
		b, ok := n.(*ast.BinaryExpr)
		if !ok || b.Op != ast.BinaryPow || !isRationalLiteralValue(b.Right, 2) {
			return n
		}
		c, ok := b.Left.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 {
			return n
		}
		switch strings.ToLower(c.Callee.Name) {
		case "sech":
			return ast.NewSub(oneExprAST(), ast.NewPower(ast.NewCall("tanh", c.Args[0]), b.Right))
		case "csch":
			return ast.NewSub(ast.NewPower(ast.NewCall("coth", c.Args[0]), b.Right), oneExprAST())
		}
		return n
	})
}

// Inside another call, cosh(u) and (exp(u)+exp((-1)*u))/2 must have
// the same spelling to denote the same indeterminate. Normalize the
// multiplicative minus sign on both sides after expanding the definitions.
func hyperbolicProductExpForm(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		// Expand only the innermost calls. Nested definitions duplicate
		// their argument at each level.
		if c, ok := n.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 && isHyperbolicName(c.Callee.Name) && !astHasCall(c.Args[0], "exp") {
			def, _ := hyperbolicDefinitionAST(strings.ToLower(c.Callee.Name), c.Args[0])
			return def
		}
		if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul && assumptionIsMinusOne(b.Left) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: b.Right}
		}
		return n
	})
}
