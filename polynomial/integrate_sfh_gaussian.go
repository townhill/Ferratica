package polynomial

// The blocks of each function, the Gaussian products and the by-parts reductions of the termwise route
// (integrate_sfh_termwise.go has the file comment and the series identities).
//
// GAUSSIAN PRODUCTS. A Gaussian block g(u) = u*1F1(1/2; 3/2; eta*u^2) has D g = exp(eta*u^2)*D u and, by
// Kummer's transformation (NIST 13.2.39), exp(-eta*u^2)*g(u) = u*1F1(1; 3/2; -eta*u^2). So for u = b*x:
//
//	P*exp(alpha - eta*u^2)*g(u)   is the series block exp(alpha)*P*u*1F1(1; 3/2; -eta*u^2)   (termwise rule),
//	exp(alpha + eta*u^2)*g(u)     is exp(alpha)*g*D(g)/b, integrating to exp(alpha)*g^2/(2*b),
//	x^m*exp(alpha + eta*u^2)*g(u) with an integer m >= 1, by parts against D exp(eta*u^2) = 2*eta*b^2*x*exp(eta*u^2):
//	  int x^m*W*g = x^(m-1)*W*g/(2*eta*b^2) - 1/(2*eta*b^2) * int W*((m-1)*x^(m-2)*g + b*x^(m-1)*exp(eta*u^2)),
//
// with W = exp(alpha + eta*u^2); the last integrand has no special function. Sines, cosines and their
// hyperbolic forms of the variable are written in exponentials first (NIST 4.14.1, 4.14.2, 4.28.1, 4.28.2).
//
// SQUARES. int P*A^2 = P*x*A^2/(mu+1) - 2/(mu+1) * int P*x*A*D(A), for A an error function or a Fresnel
// integral, whose D(A) is a Gaussian (NIST 7.2.1, 7.2.7, 7.2.8 differentiated).

import (
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// sfhGaussBlock is coef*g_eta(u).
func sfhGaussBlock(coef, eta string, native func(u ast.Expr) ast.Expr) sfhBlock {
	return sfhBlock{
		coef: sfhMustParse(coef), pow: sfhLinInt(1), series: true,
		a: []ast.Expr{sfbpRat(big.NewRat(1, 2))}, b: []ast.Expr{sfbpRat(big.NewRat(3, 2))},
		lambda: sfhMustParse(eta), rho: 2, gauss: sfhMustParse(eta), native: native,
	}
}

// sfhLogIntegralBlock is coef*G(omega*u), G(z) = z*2F2(1,1; 2,2; z).
func sfhLogIntegralBlock(coef, omega string) sfhBlock {
	one, two := sfhInt(1), sfhInt(2)
	return sfhBlock{
		coef: ast.NewMul(sfhMustParse(coef), sfhMustParse(omega)), pow: sfhLinInt(1), series: true,
		a: []ast.Expr{one, one}, b: []ast.Expr{two, two}, lambda: sfhMustParse(omega), rho: 1,
	}
}

func sfhConstBlock(coef ast.Expr) sfhBlock { return sfhBlock{coef: coef, pow: sfhLinInt(0)} }

func sfhLogBlock(coef string) sfhBlock {
	return sfhBlock{coef: sfhMustParse(coef), pow: sfhLinInt(0), log: true}
}

func sfhNativeErf(u ast.Expr) ast.Expr {
	return ast.NewMul(sfhMustParse("sqrt(pi)/2"), ast.NewCall("erf", u))
}

func sfhNativeErfi(u ast.Expr) ast.Expr {
	return ast.NewMul(sfhMustParse("sqrt(pi)/2"), ast.NewCall("erfi", u))
}

func sfhNativeFresnelPlus(u ast.Expr) ast.Expr {
	return ast.NewAdd(ast.NewCall("FresnelC", u), ast.NewMul(sfhImag(), ast.NewCall("FresnelS", cloneExprAST(u))))
}

func sfhNativeFresnelMinus(u ast.Expr) ast.Expr {
	return ast.NewSub(ast.NewCall("FresnelC", u), ast.NewMul(sfhImag(), ast.NewCall("FresnelS", cloneExprAST(u))))
}

// sfhIncompleteGammaBlocks is Gamma(s, u)*u^shift = Gamma(s)*u^shift - u^(s+shift)/s * 1F1(s; s+1; -u), which
// with shift = -s = nu-1 is E_nu(u). ok=false at an integer s (the normal form has removed the small ones).
func sfhIncompleteGammaBlocks(s, shift sfhLin) ([]sfhBlock, bool) {
	if s.numeric() && s.rat.IsInt() {
		return nil, false
	}
	sAST := s.expr()
	return []sfhBlock{
		{coef: ast.NewCall("GAMMA", cloneExprAST(sAST)), pow: shift},
		{
			coef: ast.NewDiv(sfhInt(-1), cloneExprAST(sAST)), pow: shift.add(s), series: true,
			a: []ast.Expr{cloneExprAST(sAST)}, b: []ast.Expr{s.add(sfhLinInt(1)).expr()}, lambda: sfhInt(-1), rho: 1,
		},
	}, true
}

// sfhBlocks is the decomposition of an atom (the identities of integrate_sfh_termwise.go).
func sfhBlocks(a sfbpAtom) ([]sfhBlock, bool) {
	gammaConst := sfhConstBlock(ast.NewVar("EulerGamma"))
	switch a.kind {
	case "erf":
		return []sfhBlock{sfhGaussBlock("2/sqrt(pi)", "-1", sfhNativeErf)}, true
	case "erfc":
		return []sfhBlock{sfhConstBlock(sfbpOne()), sfhGaussBlock("-2/sqrt(pi)", "-1", sfhNativeErf)}, true
	case "erfi":
		return []sfhBlock{sfhGaussBlock("2/sqrt(pi)", "1", sfhNativeErfi)}, true
	case "fresnelc":
		return []sfhBlock{sfhGaussBlock("1/2", "i*pi/2", sfhNativeFresnelPlus), sfhGaussBlock("1/2", "-i*pi/2", sfhNativeFresnelMinus)}, true
	case "fresnels":
		return []sfhBlock{sfhGaussBlock("1/(2*i)", "i*pi/2", sfhNativeFresnelPlus), sfhGaussBlock("-1/(2*i)", "-i*pi/2", sfhNativeFresnelMinus)}, true
	case "shi":
		return []sfhBlock{sfhLogIntegralBlock("1/2", "1"), sfhLogIntegralBlock("-1/2", "-1")}, true
	case "chi":
		return []sfhBlock{gammaConst, sfhLogBlock("1"), sfhLogIntegralBlock("1/2", "1"), sfhLogIntegralBlock("1/2", "-1")}, true
	case "si":
		return []sfhBlock{sfhLogIntegralBlock("1/(2*i)", "i"), sfhLogIntegralBlock("-1/(2*i)", "-i")}, true
	case "ci":
		return []sfhBlock{gammaConst, sfhLogBlock("1"), sfhLogIntegralBlock("1/2", "i"), sfhLogIntegralBlock("1/2", "-i")}, true
	case "ei":
		return []sfhBlock{gammaConst, sfhLogBlock("1"), sfhLogIntegralBlock("1", "1")}, true
	case "e1":
		if n, ok := sfbpSmallInteger(a.order); ok {
			if n != 1 {
				return nil, false
			}
			return []sfhBlock{sfhConstBlock(sfhMustParse("-EulerGamma")), sfhLogBlock("-1"), sfhLogIntegralBlock("-1", "-1")}, true
		}
		nu := sfhLinOf(a.order)
		oneMinusNu := nu.scale(big.NewRat(-1, 1)).add(sfhLinInt(1))
		return sfhIncompleteGammaBlocks(oneMinusNu, nu.add(sfhLinInt(-1)))
	case "gammaupper":
		return sfhIncompleteGammaBlocks(sfhLinOf(a.order), sfhLinInt(0))
	}
	return nil, false
}

// sfhBlockExpr is the block as an expression of u (the tests check the sum against the atom).
func sfhBlockExpr(b sfhBlock, u ast.Expr) ast.Expr {
	out := cloneExprAST(b.coef)
	if !(b.pow.numeric() && b.pow.rat.Sign() == 0) {
		out = ast.NewMul(out, ast.NewPower(cloneExprAST(u), b.pow.expr()))
	}
	if b.log {
		out = ast.NewMul(out, ast.NewCall("log", cloneExprAST(u)))
	}
	if b.series {
		out = ast.NewMul(out, sfhPFQ(b.a, b.b, ast.NewMul(cloneExprAST(b.lambda), ast.NewPower(cloneExprAST(u), sfhInt(b.rho)))))
	}
	return out
}

// sfhTrigToExp writes sin, cos, sinh, cosh of the variable in exponentials.
func sfhTrigToExp(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: sfhTrigToExp(n.Left, variable), Right: sfhTrigToExp(n.Right, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfhTrigToExp(n.Expr, variable)}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || !containsVariable(n.Args[0], variable) {
			return e
		}
		if _, isAtom := sfbpAtomOf(n, variable); isAtom {
			return e
		}
		arg := n.Args[0]
		exp := func(factor ast.Expr) ast.Expr {
			if factor == nil {
				return ast.NewCall("exp", cloneExprAST(arg))
			}
			return ast.NewCall("exp", ast.NewMul(factor, cloneExprAST(arg)))
		}
		minus := sfhInt(-1)
		switch strings.ToLower(n.Callee.Name) {
		case "sin":
			return ast.NewDiv(ast.NewSub(exp(sfhImag()), exp(sfhMustParse("-i"))), sfhMustParse("2*i"))
		case "cos":
			return ast.NewDiv(ast.NewAdd(exp(sfhImag()), exp(sfhMustParse("-i"))), sfhInt(2))
		case "sinh":
			return ast.NewDiv(ast.NewSub(exp(nil), exp(minus)), sfhInt(2))
		case "cosh":
			return ast.NewDiv(ast.NewAdd(exp(nil), exp(minus)), sfhInt(2))
		}
	}
	return e
}

// sfhExpandPowers writes a small positive integer power of a sum in the variable as a product, so that
// distribution reaches its terms.
func sfhExpandPowers(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfhExpandPowers(n.Expr, variable)}
	case *ast.BinaryExpr:
		left, right := sfhExpandPowers(n.Left, variable), sfhExpandPowers(n.Right, variable)
		if n.Op == ast.BinaryPow && containsVariable(left, variable) && len(sfbpDistribute(left)) >= 2 {
			if k, ok := sfbpSmallInteger(right); ok && k >= 2 && k <= 6 {
				out := cloneExprAST(left)
				for j := int64(1); j < k; j++ {
					out = ast.NewMul(out, cloneExprAST(left))
				}
				return out
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	}
	return e
}

// sum integrates an expression term by term.
func (s *sfhEngine) sum(e ast.Expr, depth int) (ast.Expr, bool) {
	if depth > sfhMaxDepth {
		return nil, false
	}
	terms := sfbpDistribute(sfhExpandPowers(sfhTrigToExp(e, s.variable), s.variable))
	if len(terms) > sfhMaxTerms {
		return nil, false
	}
	var answer ast.Expr
	for _, raw := range terms {
		term, ok := s.read(raw)
		if !ok {
			return nil, false
		}
		piece, ok := s.term(term, depth)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
	}
	return sfbpAnswerOrZero(answer), true
}

func (s *sfhEngine) term(t sfhTerm, depth int) (ast.Expr, bool) {
	s.work--
	if s.work < 0 {
		return nil, false
	}
	switch {
	case t.atom == nil:
		return s.atomFree(t)
	case t.count == 1:
		return s.single(t, depth)
	case t.count == 2:
		return s.square(t, depth)
	}
	return nil, false
}

// expoShape classifies the exponent: rho = 0 with the constant factor exp(expo) folded into the
// coefficient, or rho in {1, 2} with the values of the coefficient of x^rho.
func (s *sfhEngine) expoShape(t sfhTerm) (rho int64, beta []complex128, coef ast.Expr, ok bool) {
	if t.expo == nil {
		return 0, nil, t.coef, true
	}
	rho, beta, ok = s.shape(t.expo)
	if !ok {
		return 0, nil, nil, false
	}
	if rho == 0 {
		alpha := sfhFold(substituteSymbolAST(cloneExprAST(t.expo), s.variable, sfbpZero()))
		return 0, nil, ast.NewMul(t.coef, ast.NewCall("exp", alpha)), true
	}
	return rho, beta, t.coef, true
}

// atomFree integrates coef*P*exp(expo): the power rule, the pipeline as a nested request, or the
// termwise rule on exp(alpha)*0F0(;; expo - alpha).
func (s *sfhEngine) atomFree(t sfhTerm) (ast.Expr, bool) {
	rho, _, coef, ok := s.expoShape(t)
	if !ok {
		return nil, false
	}
	if rho == 0 {
		return s.powerRule(coef, t.power, t.mu), true
	}
	if answer, okE := s.sf.elementary(sfhMulAll(cloneExprAST(t.coef), cloneExprAST(t.power), ast.NewCall("exp", cloneExprAST(t.expo)))); okE {
		return answer, true
	}
	alpha := sfhFold(substituteSymbolAST(cloneExprAST(t.expo), s.variable, sfbpZero()))
	z := ast.NewSub(cloneExprAST(t.expo), cloneExprAST(alpha))
	return s.seriesRule(ast.NewMul(t.coef, ast.NewCall("exp", alpha)), t.power, t.mu, nil, nil, z, rho)
}

// monomialArgument reads the atom's argument as b*x and returns b.
func (s *sfhEngine) monomialArgument(u ast.Expr) (ast.Expr, []complex128, bool) {
	rho, values, ok := s.shape(u)
	if !ok || rho != 1 {
		return nil, nil, false
	}
	for k := range s.samples {
		if v0, ok0 := s.at(u, 0, k); !ok0 || cmplx.Abs(v0) > 1e-12 || cmplx.Abs(values[k]) < 1e-12 {
			return nil, nil, false
		}
	}
	return sfhFold(substituteSymbolAST(cloneExprAST(u), s.variable, sfbpOne())), values, true
}

// single integrates coef*P*exp(expo)*A block by block.
func (s *sfhEngine) single(t sfhTerm, depth int) (ast.Expr, bool) {
	blocks, ok := sfhBlocks(*t.atom)
	if !ok {
		return nil, false
	}
	u := t.atom.arg
	b, bValues, ok := s.monomialArgument(u)
	if !ok {
		return nil, false
	}
	rho, beta, coef, ok := s.expoShape(t)
	if !ok || rho == 1 {
		return nil, false
	}
	var answer ast.Expr
	for _, block := range blocks {
		piece, okP := s.blockTerm(t, block, u, b, bValues, rho, beta, coef, depth)
		if !okP {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
	}
	return answer, true
}

// withPower is P*u^pow and its degree.
func sfhWithPower(power ast.Expr, mu sfhLin, u ast.Expr, pow sfhLin) (ast.Expr, sfhLin) {
	if pow.numeric() && pow.rat.Sign() == 0 {
		return power, mu
	}
	factor := ast.Expr(cloneExprAST(u))
	if !(pow.numeric() && pow.rat.Cmp(big.NewRat(1, 1)) == 0) {
		factor = ast.NewPower(factor, pow.expr())
	}
	return sfhMulAll(power, factor), mu.add(pow)
}

func (s *sfhEngine) blockTerm(t sfhTerm, block sfhBlock, u, b ast.Expr, bValues []complex128, rho int64, beta []complex128, coef ast.Expr, depth int) (ast.Expr, bool) {
	blockCoef := ast.NewMul(cloneExprAST(coef), cloneExprAST(block.coef))
	power, mu := sfhWithPower(t.power, t.mu, u, block.pow)
	if rho == 0 {
		switch {
		case block.log:
			return s.logRule(blockCoef, power, mu, u), true
		case !block.series:
			return s.powerRule(blockCoef, power, mu), true
		}
		z := ast.NewMul(cloneExprAST(block.lambda), ast.NewPower(cloneExprAST(u), sfhInt(block.rho)))
		return s.seriesRule(blockCoef, power, mu, block.a, block.b, z, block.rho)
	}
	// A Gaussian exponent.
	if !block.series && !block.log {
		return s.atomFree(sfhTerm{coef: blockCoef, power: power, mu: mu, expo: t.expo})
	}
	if block.gauss == nil {
		return nil, false
	}
	eta, ok := s.constantValues(block.gauss)
	if !ok {
		return nil, false
	}
	sign := 0
	for k := range s.samples {
		ratio := beta[k] / (bValues[k] * bValues[k])
		here := 0
		switch {
		case cmplx.Abs(ratio+eta[k]) < 1e-9:
			here = -1
		case cmplx.Abs(ratio-eta[k]) < 1e-9:
			here = 1
		}
		if here == 0 || (sign != 0 && sign != here) {
			return nil, false
		}
		sign = here
	}
	alpha := sfhFold(substituteSymbolAST(cloneExprAST(t.expo), s.variable, sfbpZero()))
	if sign < 0 {
		// Kummer: exp(-eta*u^2)*g(u) = u*1F1(1; 3/2; -eta*u^2).
		z := ast.NewMul(sfbpNegate(cloneExprAST(block.gauss)), ast.NewPower(cloneExprAST(u), sfhInt(2)))
		return s.seriesRule(ast.NewMul(blockCoef, ast.NewCall("exp", alpha)), power, mu,
			[]ast.Expr{sfhInt(1)}, []ast.Expr{sfbpRat(big.NewRat(3, 2))}, z, 2)
	}
	return s.sameSign(blockCoef, t.power, t.mu, t.expo, alpha, block, u, b, depth)
}

// sameSign is int coef*P*exp(expo)*g(u) dx for expo = alpha + eta*u^2 and P of an integer degree m >= 0.
func (s *sfhEngine) sameSign(coef, power ast.Expr, mu sfhLin, expo, alpha ast.Expr, block sfhBlock, u, b ast.Expr, depth int) (ast.Expr, bool) {
	if !mu.numeric() || !mu.rat.IsInt() || mu.rat.Sign() < 0 || mu.rat.Cmp(big.NewRat(sfhMaxPower, 1)) > 0 {
		return nil, false
	}
	m := mu.rat.Num().Int64()
	g := block.native(cloneExprAST(u))
	if m == 0 {
		return ast.NewDiv(sfhMulAll(coef, power, ast.NewCall("exp", alpha), ast.NewPower(g, sfhInt(2))), ast.NewMul(sfhInt(2), cloneExprAST(b))), true
	}
	x := ast.NewVar(s.variable)
	// k = 1/(2*eta*b^2).
	k := ast.NewDiv(sfbpOne(), sfhMulAll(sfhInt(2), cloneExprAST(block.gauss), ast.NewPower(cloneExprAST(b), sfhInt(2))))
	lower := ast.NewDiv(sfhMulAll(cloneExprAST(power)), x)
	answer := ast.Expr(sfhMulAll(cloneExprAST(coef), cloneExprAST(k), cloneExprAST(lower), ast.NewCall("exp", cloneExprAST(expo)), g))
	minusK := sfbpNegate(ast.NewMul(cloneExprAST(coef), cloneExprAST(k)))
	if m >= 2 {
		rest, ok := s.sameSign(ast.NewMul(cloneExprAST(minusK), sfhInt(m-1)), ast.NewDiv(cloneExprAST(lower), x), mu.add(sfhLinInt(-2)), expo, alpha, block, u, b, depth+1)
		if !ok {
			return nil, false
		}
		answer = ast.NewAdd(answer, rest)
	}
	doubled := ast.NewAdd(cloneExprAST(expo), ast.NewMul(cloneExprAST(block.gauss), ast.NewPower(cloneExprAST(u), sfhInt(2))))
	free, ok := s.atomFree(sfhTerm{coef: ast.NewMul(minusK, cloneExprAST(b)), power: lower, mu: mu.add(sfhLinInt(-1)), expo: doubled})
	if !ok {
		return nil, false
	}
	return ast.NewAdd(answer, free), true
}

// square is int coef*P*A^2 dx by parts, for an error function or a Fresnel integral A.
func (s *sfhEngine) square(t sfhTerm, depth int) (ast.Expr, bool) {
	switch t.atom.kind {
	case "erf", "erfc", "erfi", "fresnels", "fresnelc":
	default:
		return nil, false
	}
	rho, _, coef, ok := s.expoShape(t)
	next := t.mu.add(sfhLinInt(1))
	if !ok || rho != 0 || !next.numeric() || next.rat.Sign() == 0 {
		return nil, false
	}
	dA, ok := sfbpAtomDerivative(*t.atom, s.variable)
	if !ok {
		return nil, false
	}
	x := ast.NewVar(s.variable)
	lead := ast.NewDiv(sfhMulAll(coef, t.power, x), sfbpRat(next.rat))
	rest, ok := s.sum(sfhMulAll(sfhInt(-2), cloneExprAST(lead), cloneExprAST(t.atom.expr), dA), depth+1)
	if !ok {
		return nil, false
	}
	return ast.NewAdd(ast.NewMul(lead, ast.NewPower(cloneExprAST(t.atom.expr), sfhInt(2))), rest), true
}
