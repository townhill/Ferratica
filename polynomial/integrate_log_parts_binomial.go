package polynomial

// The binomial half of integrate_log_parts_general.go: arg = c*(d + e*W^k)^q with W = u0 + u1*x a linear
// form (usually x) and k symbolic or rational, and the roots of a+b*x^k and a+b/x^j for an integer k. See
// that file's comment for the identities (NIST Handbook 15.2.1, 15.4.6).

import (
	"math/big"

	"ferratica/ast"
)

// lpgBinomial is d + e*W^k with W = u0 + u1*x (u0 nil for W = u1*x), raised to resid.
type lpgBinomial struct {
	d, e   ast.Expr
	k      expForm
	W      ast.Expr
	u0, u1 ast.Expr
	isX    bool
	resid  ast.Expr
}

// lpgPowerOfLinear reads f as L^k for a linear form L (or x).
func lpgPowerOfLinear(f ast.Expr, variable string) (L ast.Expr, k expForm, ok bool) {
	base, rat, sym, okPeel := peelRadicalFactor(f, variable)
	if !okPeel {
		return nil, expForm{}, false
	}
	k, ok = peeledExpForm(rat, sym)
	if !ok || k.isZero() {
		return nil, expForm{}, false
	}
	if isSymbolNamed(base, variable) {
		return base, k, true
	}
	poly, okP := parseXPolynomial(base, variable)
	if !okP || poly.deg != 1 {
		return nil, expForm{}, false
	}
	return base, k, true
}

// lpgParseBinomial reads g as d + e*W^k.
func lpgParseBinomial(g, exp ast.Expr, variable string) (*lpgBinomial, bool) {
	var terms, constant, coefficient []binomialSignedTerm
	binomialSignedTerms(g, false, &terms)
	var W ast.Expr
	var k expForm
	for _, t := range terms {
		if !exprDependsOnVariable(t.e, variable) {
			constant = append(constant, t)
			continue
		}
		var coefFactors []ast.Expr
		found := false
		for _, f := range flattenMulFactors(t.e) {
			if !exprDependsOnVariable(f, variable) {
				coefFactors = append(coefFactors, f)
				continue
			}
			L, kk, ok := lpgPowerOfLinear(f, variable)
			if !ok || found {
				return nil, false
			}
			if W != nil && (formatExpr(W) != formatExpr(L) || k.expr() == nil || formatExpr(k.expr()) != formatExpr(kk.expr())) {
				return nil, false
			}
			W, k, found = L, kk, true
		}
		if !found {
			return nil, false
		}
		coef := ast.Expr(lpgLit(1))
		if len(coefFactors) > 0 {
			coef = buildMulFromFactors(coefFactors)
		}
		coefficient = append(coefficient, binomialSignedTerm{coef, t.negative})
	}
	if len(constant) == 0 || len(coefficient) == 0 {
		return nil, false
	}
	b := &lpgBinomial{d: binomialSignedSum(constant), e: binomialSignedSum(coefficient), k: k, W: W, resid: cloneExprAST(exp)}
	if isSymbolNamed(W, variable) {
		b.isX, b.u1 = true, lpgLit(1)
		return b, true
	}
	poly, _ := parseXPolynomial(W, variable)
	b.u1 = poly.coef[1]
	if poly.coef[0] != nil {
		b.u0 = poly.coef[0]
	}
	return b, true
}

// integerPoles returns the poles of d + e*x^k for an integer k with 1 <= |k| <= lpgMaxRootCount (W = x only):
// x^k = -d/e has the roots rho*exp(2*pi*I*j/k); d + e/x^n = (d*x^n + e)/x^n has the roots of x^n = -e/d and
// the pole 0 of residue -n.
func (b *lpgBinomial) integerPoles(exp ast.Expr) ([]lpgPole, bool) {
	kc, isConst := b.k.constant()
	if !b.isX || !isConst || !kc.IsInt() || !kc.Num().IsInt64() {
		return nil, false
	}
	k := kc.Num().Int64()
	n := k
	if n < 0 {
		n = -n
	}
	if n < 1 || n > lpgMaxRootCount {
		return nil, false
	}
	var ratio ast.Expr // -d/e for k > 0, -e/d for k < 0
	if k > 0 {
		ratio = negateExprAST(ast.NewDiv(cloneExprAST(b.d), cloneExprAST(b.e)))
	} else {
		ratio = negateExprAST(ast.NewDiv(cloneExprAST(b.e), cloneExprAST(b.d)))
	}
	rho := ast.NewPower(ratio, ast.NewNumberLiteral(big.NewRat(1, n)))
	var out []lpgPole
	for j := int64(0); j < n; j++ {
		root := ast.Expr(cloneExprAST(rho))
		if j > 0 {
			phase := ast.NewCall("exp", ast.NewDiv(ast.NewMul(lpgLit(2*j), ast.NewMul(ast.NewVar("pi"), ast.NewVar("I"))), lpgLit(n)))
			root = ast.NewMul(root, phase)
		}
		out = append(out, lpgPole{root, cloneExprAST(exp)})
	}
	if k < 0 {
		out = append(out, lpgPole{nil, ast.NewMul(lpgLit(-n), cloneExprAST(exp))})
	}
	return out, true
}

// lpgSigma is (t+k)/k as an exponent form, or false when it is not representable.
func lpgSigma(tk, k expForm) (expForm, bool) {
	if c, ok := k.constant(); ok && c.Sign() != 0 {
		return tk.scaled(new(big.Rat).Inv(c)), true
	}
	if formatExpr(tk.expr()) == formatExpr(k.expr()) {
		return newExpForm(big.NewRat(1, 1)), true // t = 0
	}
	return parseExpForm(ast.NewDiv(tk.expr(), k.expr()))
}

// lpgBinomialIntegral is int W^(t+k-1)/(d + e*W^k) dW as a 2F1 term, t an exponent form.
func lpgBinomialIntegral(b *lpgBinomial, Wexpr ast.Expr, t expForm) (ast.Expr, bool) {
	tk := t.plus(b.k)
	if tk.isZero() {
		return nil, false
	}
	sigma, ok := lpgSigma(tk, b.k)
	if !ok || sigma.isNonpositiveInteger() {
		return nil, false
	}
	arg := negateExprAST(ast.NewMul(ast.NewDiv(cloneExprAST(b.e), cloneExprAST(b.d)), ast.NewPower(cloneExprAST(Wexpr), b.k.expr())))
	f2 := ast.NewCall("Hypergeometric2F1", sigma.expr(), lpgLit(1), sigma.plusConst(big.NewRat(1, 1)).expr(), arg)
	num := ast.NewMul(ast.NewPower(cloneExprAST(Wexpr), tk.expr()), f2)
	return ast.NewDiv(num, ast.NewMul(cloneExprAST(b.d), tk.expr())), true
}

// lpgBinomialAnswer is the whole antiderivative for a binomial argument.
func lpgBinomialAnswer(in *lpgIntegrand, b *lpgBinomial, s expForm, variable string) (string, bool) {
	w := in.weight
	if s.isZero() {
		return "", false
	}
	var rem ast.Expr
	var ok bool
	if w.alpha == nil && b.isX {
		rem, ok = lpgBinomialMonomialRemainder(w, b, s, variable)
	} else {
		rem, ok = lpgBinomialPolynomialRemainder(w, b, s)
	}
	if !ok {
		return "", false
	}
	return formatExpr(rewriteNeutralElements(lpgAssemble(in, s, rem))), true
}

// lpgBinomialMonomialRemainder: P = (beta x)^s/(beta s) against D arg/arg = resid*e*k*x^(k-1)/(d+e*x^k); with
// unit = (beta x)^s/x^s (locally constant) the remainder is resid*k*e/(beta*s) * unit * I(s) in x.
func lpgBinomialMonomialRemainder(w lpgWeight, b *lpgBinomial, s expForm, variable string) (ast.Expr, bool) {
	integral, ok := lpgBinomialIntegral(b, ast.NewVar(variable), s)
	if !ok {
		return nil, false
	}
	x := ast.NewVar(variable)
	var unit ast.Expr = lpgLit(1)
	if !isSymbolNamed(w.lin, variable) {
		unit = ast.NewDiv(ast.NewPower(cloneExprAST(w.lin), s.expr()), ast.NewPower(x, s.expr()))
	}
	coef := ast.NewDiv(ast.NewMul(cloneExprAST(b.resid), ast.NewMul(b.k.expr(), cloneExprAST(b.e))),
		ast.NewMul(cloneExprAST(w.beta), s.expr()))
	return ast.NewMul(coef, ast.NewMul(unit, integral)), true
}

// lpgBinomialPolynomialRemainder: lin^(m+1)/(beta*(m+1)), an integer m >= 0 (or the absent weight, m = 0),
// is a polynomial in x, hence in W = u0 + u1*x, and every monomial W^t is one lpgBinomialIntegral.
func lpgBinomialPolynomialRemainder(w lpgWeight, b *lpgBinomial, s expForm) (ast.Expr, bool) {
	sc, ok := s.constant()
	if !ok || !sc.IsInt() || sc.Sign() <= 0 || sc.Cmp(big.NewRat(int64(lpgMaxPolyDegree), 1)) > 0 {
		return nil, false
	}
	n := int(sc.Num().Int64())
	// lin^n = (alpha + beta*x)^n as a polynomial in x, then substituted x = (W - u0)/u1.
	linX := lpgPoly{orLiteralZero(w.alpha), cloneExprAST(w.beta)}
	px := lpgPoly{lpgLit(1)}
	for i := 0; i < n; i++ {
		px = px.mul(linX)
	}
	xOfW := lpgPoly{lpgNegDiv(b.u0, b.u1), ast.NewDiv(lpgLit(1), cloneExprAST(b.u1))}
	pw := lpgPoly{lpgLit(0)}
	for i := len(px) - 1; i >= 0; i-- {
		pw = pw.mul(xOfW).add(lpgPoly{px[i]})
	}
	var sum ast.Expr
	for t, c := range pw {
		integral, okI := lpgBinomialIntegral(b, b.W, newExpForm(big.NewRat(int64(t), 1)))
		if !okI {
			return nil, false
		}
		term := ast.NewMul(c, integral)
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	coef := ast.NewDiv(ast.NewMul(cloneExprAST(b.resid), ast.NewMul(b.k.expr(), cloneExprAST(b.e))),
		ast.NewMul(cloneExprAST(w.beta), s.expr()))
	return ast.NewMul(coef, sum), true
}

// lpgNegDiv is -u0/u1 for an optional u0.
func lpgNegDiv(u0, u1 ast.Expr) ast.Expr {
	if u0 == nil {
		return lpgLit(0)
	}
	return ast.NewDiv(negateExprAST(cloneExprAST(u0)), cloneExprAST(u1))
}

// lpgMaxPolyDegree bounds the weight polynomial (a cost guard).
const lpgMaxPolyDegree = 8

// lpgPoly is a polynomial with AST coefficients, index = degree.
type lpgPoly []ast.Expr

func (p lpgPoly) add(q lpgPoly) lpgPoly {
	n := len(p)
	if len(q) > n {
		n = len(q)
	}
	out := make(lpgPoly, n)
	for i := range out {
		switch {
		case i < len(p) && i < len(q):
			out[i] = ast.NewAdd(cloneExprAST(p[i]), cloneExprAST(q[i]))
		case i < len(p):
			out[i] = cloneExprAST(p[i])
		default:
			out[i] = cloneExprAST(q[i])
		}
	}
	return out
}

func (p lpgPoly) mul(q lpgPoly) lpgPoly {
	out := make(lpgPoly, len(p)+len(q)-1)
	for i := range p {
		for j := range q {
			term := ast.NewMul(cloneExprAST(p[i]), cloneExprAST(q[j]))
			if out[i+j] == nil {
				out[i+j] = term
			} else {
				out[i+j] = ast.NewAdd(out[i+j], term)
			}
		}
	}
	return out
}
