package polynomial

// Integration by parts on the derivative of a radicand (RUBI 1.2.1.2 batch 21, lines 1648-1649):
//
//	(b+2*c*x)*(d+e*x)^(7/2)/(a+b*x+c*x^2)^(5/2).
//
// THE MATH. Let the integrand be C * P'(x) * P^p * L^k with P a polynomial, p a non-integer constant (p != -1),
// L = l0 + l1*x linear and k a constant. Since d/dx P^(p+1) = (p+1)*P'*P^p (one logarithm: D log P^(p+1) =
// (p+1) P'/P on every branch), integration by parts gives exactly
//
//	int C P' P^p L^k dx = C*P^(p+1)*L^k/(p+1) - C*k*l1/(p+1) * int P^(p+1) L^(k-1) dx.
//
// The remainder has the same radicals with lower exponents; it is integrated by the linear-radical elliptic route
// (integrate_linrad_elliptic.go), called directly in this outermost frame, and the sum is certified against the
// ORIGINAL integrand. A decline anywhere is "not handled".

import (
	"ferratica/ast"
)

// baseDerivativeByPartsFallbackOutcome is the end-of-chain route.
func baseDerivativeByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !linearRadicalEllipticOutermost(opts) {
		return nil, false
	}
	parsed := mustParseOrNil(expr)
	if parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	candidate, ok := baseDerivativeByPartsCandidate(parsed, variable, params, opts, user)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
	if !ver.Certifies() || b21RealAxisRefutes("base-derivative-by-parts", expr, candidate, variable, params) {
		return nil, false
	}
	if opts != nil && !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := "Integration by parts on the derivative of a radicand, int C*P'*P^p*L^k = C*P^(p+1)*L^k/(p+1) - C*k*l1/(p+1)*int P^(p+1)*L^(k-1) " +
		"(exact), the remainder reduced to Legendre F, E, Pi by the linear-radical elliptic route (NIST Handbook 19.2.4-19.2.7). " +
		"The answer was checked against the original integrand. NOT a proof that no elementary antiderivative exists."
	return sfbpOutcome(expr, variable, opts, user, candidate, ver, "base-derivative-by-parts", "Integration by Parts on a Radicand's Derivative", reason), true
}

func baseDerivativeByPartsCandidate(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions, user Tracer) (out string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			out, ok = "", false
		}
	}()
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	pi, li, di := -1, -1, -1
	var constants []ast.Expr
	for i, f := range factors {
		if !containsVariable(f.base, variable) {
			constants = append(constants, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exponent())))
			continue
		}
		_, deg, okC := sharedFactorCoefficients(f.base, variable, eng)
		if !okC {
			return "", false
		}
		switch {
		case deg >= 2 && !spIsIntegerExponent(f.exp) && pi < 0:
			pi = i
		case deg == 1 && f.exp == nil && di < 0:
			di = i // a candidate P' factor; checked against P below
		case deg == 1 && li < 0:
			li = i
		default:
			return "", false
		}
	}
	if pi < 0 || li < 0 || di < 0 {
		return "", false
	}
	P := factors[pi]
	// The factor at di must be a constant multiple of P'.
	ratio := eng.tidy(ast.NewDiv(cloneExprAST(factors[di].base), mustParseOrNil(computeDerivative(P.base, variable))))
	if containsVariable(ratio, variable) || sfbpIsZero(ratio) {
		return "", false
	}
	pp1 := eng.tidy(ast.NewAdd(cloneExprAST(P.exponent()), sfbpOne()))
	if sfbpIsZero(pp1) {
		return "", false
	}
	_, l1, okL := spLinearParts(factors[li].base, variable, eng)
	if !okL {
		return "", false
	}
	k := factors[li].exponent()
	C := buildMulFromFactors(append(constants, ratio))
	// Boundary term and remainder integrand.
	boundary := ast.NewDiv(ast.NewMul(cloneExprAST(C), ast.NewMul(ast.NewPower(cloneExprAST(P.base), cloneExprAST(pp1)),
		ast.NewPower(cloneExprAST(factors[li].base), cloneExprAST(k)))), cloneExprAST(pp1))
	km1 := eng.tidy(ast.NewSub(cloneExprAST(k), sfbpOne()))
	remainder := ast.NewMul(ast.NewPower(cloneExprAST(P.base), cloneExprAST(pp1)), ast.NewPower(cloneExprAST(factors[li].base), km1))
	rem, okR := linearRadicalEllipticFallbackOutcome(sfbpKey(remainder), variable, nil, opts, user)
	if !okR || rem == nil || rem.Status != IntegrationStatusSuccess {
		return "", false
	}
	G, okG := sfbpParse(rem.Formatted)
	if !okG {
		return "", false
	}
	scale := ast.NewDiv(ast.NewMul(cloneExprAST(C), ast.NewMul(cloneExprAST(k), cloneExprAST(l1))), cloneExprAST(pp1))
	answer := ast.NewSub(boundary, ast.NewMul(scale, G))
	return formatExpr(answer), true
}
