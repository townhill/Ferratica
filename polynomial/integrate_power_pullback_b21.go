package polynomial

// The pullback w = x^n0 for a SYMBOLIC or fractional atom exponent n0 (RUBI 1.2.3 batch 21):
//
//	1/(a+b*x^n+c*x^(2*n)),  (d*x)^m/(a+b*x^n+c*x^(2*n))^2,  (d+e*x^n)^3*(a+c*x^(2*n))^p,
//	(a^2+2*a*b*x^(1/3)+b^2*x^(2/3))^p/x.
//
// THE MATH. Let the integrand be Mono(x) * R(x^n0): Mono = prod (c_i*x)^(m_i) (bare monomial powers, exponents
// free of x, total M = sum m_i), and R a product of powers of bases that are polynomials in the ATOM x^n0, i.e.
// every power x^E inside them has E = k*n0 with k a nonnegative integer. Put w = x^n0 and s = (M+1)/n0. Then
//
//	rho = Mono(x) * x / (x^n0)^s
//
// has D log rho = M/x + 1/x - s*n0/x = 0, so rho is LOCALLY CONSTANT (Corless-Jeffrey, The Unwinding Number,
// Thm 1 p.30), and Mono(x) dx = rho * (x^n0)^s * dx/x = rho * w^s * dw/(n0*w), because dw = n0*x^(n0-1) dx gives
// dx/x = dw/(n0*w). Each base B(x) = P(x^n0) has the same value as P(w), so its power is unchanged. Hence
//
//	int Mono(x) R(x^n0) dx = rho * G(x^n0),   G'(w) = w^(s-1) R(w) / n0,
//
// and d/dx[rho*G(x^n0)] = rho * G'(w) * n0*x^(n0-1) = rho * w^(s-1) R(w) * x^(n0-1) = Mono(x) R(x^n0). The atom
// rewrite x^(k*n0) -> w^k is exact for an integer k ((x^n0)^k = x^(k*n0) on every branch, an integer power of
// one exp(n0 log x)). The image is integrated by the direct cases of integrate_quadratic_power_b21.go and the
// answer, rho*G(x^n0) with rho kept as written, is certified against the ORIGINAL integrand by the caller.
// Only a non-integer s is taken (a symbolic power of w for the Gauss and binomial engines); an integer s
// leaves a rational image, the elementary routes' business.

import (
	"math/big"

	"ferratica/ast"
)

// symbolicPowerPullbackCandidates returns rho*G(x^n0) for each candidate G of the image (uncertified).
func symbolicPowerPullbackCandidates(parsed ast.Expr, variable string, params []string) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	var mono, rest []spFactor
	for _, f := range factors {
		if !containsVariable(f.base, variable) {
			rest = append(rest, f)
			continue
		}
		if containsVariable(f.exponent(), variable) {
			return nil
		}
		if _, _, isMono := sfbpMonomialScale(f.base, variable, eng); isMono {
			mono = append(mono, f)
			continue
		}
		rest = append(rest, f)
	}
	n0 := pullbackAtomExponent(rest, variable, eng)
	if n0 == nil {
		return nil
	}
	if k, isInt := sfbpSmallInteger(n0); isInt && k >= 0 {
		return nil // an integer atom: powerPullbackCandidates (or no atom at all)
	}
	// M+1 and s = (M+1)/n0.
	mPlusOne := ast.Expr(sfbpOne())
	for _, f := range mono {
		mPlusOne = ast.NewAdd(mPlusOne, cloneExprAST(f.exponent()))
	}
	mPlusOne = eng.tidy(mPlusOne)
	s := eng.tidy(ast.NewDiv(cloneExprAST(mPlusOne), cloneExprAST(n0)))
	if _, isInt := sfbpSmallInteger(s); isInt {
		// An integer s leaves w^(s-1) rational: the image still needs a non-integer power among its bases.
		symbolic := false
		for _, f := range rest {
			if containsVariable(f.base, variable) && !spIsIntegerExponent(f.exp) {
				symbolic = true
			}
		}
		if !symbolic {
			return nil
		}
	}
	w := freshVariableName("w", ast.NewMul(cloneExprAST(normal), ast.NewVar(variable)))
	parts := []ast.Expr{ast.NewDiv(sfbpOne(), cloneExprAST(n0)), ast.NewPower(ast.NewVar(w), eng.tidy(ast.NewSub(cloneExprAST(s), sfbpOne())))}
	for _, f := range rest {
		base := cloneExprAST(f.base)
		if containsVariable(base, variable) {
			base = spAtomRewrite(base, variable, w, n0, eng)
			if containsVariable(base, variable) {
				return nil
			}
		}
		if f.exp != nil {
			parts = append(parts, ast.NewPower(base, cloneExprAST(f.exp)))
		} else {
			parts = append(parts, base)
		}
	}
	image := buildMulFromFactors(parts)
	// rho = Mono(x) * x / (x^n0)^s, kept as written.
	var monoProduct ast.Expr = ast.NewVar(variable)
	for _, f := range mono {
		monoProduct = ast.NewMul(monoProduct, ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exponent())))
	}
	xAtom := ast.NewPower(ast.NewVar(variable), cloneExprAST(n0))
	rho := ast.NewDiv(monoProduct, ast.NewPower(cloneExprAST(xAtom), cloneExprAST(s)))
	var out []string
	for _, text := range quadraticPowerDirectCandidates(image, w, params) {
		G, ok := sfbpParse(text)
		if !ok {
			continue
		}
		out = append(out, formatExpr(ast.NewMul(cloneExprAST(rho), substituteSymbolAST(G, w, cloneExprAST(xAtom)))))
	}
	return out
}

// sfbpMonomialScale reads c*x (c free of x, possibly 1): the scale and true, or false.
func sfbpMonomialScale(base ast.Expr, variable string, eng *sfbpEngine) (ast.Expr, ast.Expr, bool) {
	if sfbpKey(base) == variable {
		return sfbpOne(), nil, true
	}
	ratio := eng.tidy(ast.NewDiv(cloneExprAST(base), ast.NewVar(variable)))
	if containsVariable(ratio, variable) || sfbpIsZero(ratio) {
		return nil, nil, false
	}
	return ratio, nil, true
}

// pullbackAtomExponent returns the exponent n0 of the atom x^n0 such that every power x^E inside the bases
// has E = k*n0, k a positive integer, and at least one E is not an integer; nil otherwise.
func pullbackAtomExponent(rest []spFactor, variable string, eng *sfbpEngine) ast.Expr {
	var exps []ast.Expr
	for _, f := range rest {
		collectVariablePowerExponents(f.base, variable, &exps)
	}
	nonInteger := false
	for _, e := range exps {
		if _, isInt := sfbpSmallInteger(e); !isInt {
			nonInteger = true
		}
	}
	if !nonInteger {
		return nil
	}
	for _, cand := range exps {
		ok := true
		for _, e := range exps {
			k, isInt := sfbpSmallInteger(eng.tidy(ast.NewDiv(cloneExprAST(e), cloneExprAST(cand))))
			if !isInt || k < 1 {
				ok = false
				break
			}
		}
		if ok {
			return cand
		}
	}
	return nil
}

// collectVariablePowerExponents lists E for every x^E in e (and 1 for a bare x, 2 for sqrt(x) read as x^(1/2)).
func collectVariablePowerExponents(e ast.Expr, variable string, out *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			*out = append(*out, sfbpOne())
		}
	case *ast.UnaryExpr:
		collectVariablePowerExponents(n.Expr, variable, out)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == variable {
				*out = append(*out, cloneExprAST(n.Right))
				return
			}
		}
		collectVariablePowerExponents(n.Left, variable, out)
		collectVariablePowerExponents(n.Right, variable, out)
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			if sym, ok := n.Args[0].(*ast.Symbol); ok && sym.Name == variable {
				*out = append(*out, ast.NewNumberLiteral(big.NewRat(1, 2)))
				return
			}
		}
		for _, a := range n.Args {
			collectVariablePowerExponents(a, variable, out)
		}
	}
}
