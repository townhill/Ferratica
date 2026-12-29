package polynomial

// tanh or coth of a + b*log(x) to a non-integer power (RUBI 6.3.2 and 6.4.2, batch 16):
//
//	tanh(a+b*log(x))^p,   coth(a+2*log(x))^p,   x^m * tanh(a+b*log(x))^p.
//
// THEOREM. Let theta = c0 + b*log(x) with c0 and b free of x (b nonzero), and put
// W = exp(2*theta) = exp(2*c0) * x^(2*b). The exponential of a sum splits exactly, and
// exp(2*b*Log x) is by definition the principal power x^(2*b), so this is an identity of values
// (NIST Handbook of Mathematical Functions, DLMF 4.2.2 and 4.2.19), not a branch statement.
// Then, exactly,
//
//	tanh(theta) = (W - 1)/(W + 1),    coth(theta) = (-1 - W)/(1 - W)        (DLMF 4.28.2-4.28.3 in exp form).
//
// UNIT. The principal powers of the quotient and of its factors differ by
//
//	U = tanh(theta)^p / ((W-1)^p (W+1)^(-p)) = exp(2 pi i p K(ln(W-1) - ln(W+1)))
//
// (Corless & Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1, p.30), which has
// zero logarithmic derivative (both powers have p*W'*(1/(W-1) - 1/(W+1))), hence is locally
// constant. Here it is in fact IDENTICALLY 1: W-1 and W+1 have the same imaginary part y. For
// y > 0 both principal arguments lie in (0, pi), for y < 0 in (-pi, 0), so d = Arg(W-1) - Arg(W+1)
// is in (-pi, pi) and K = floor((pi - d)/(2 pi)) = 0; for y = 0 the arguments are 0 or pi, and
// d = -pi (the only value with K = 1) would need W-1 > 0 > W+1, impossible. So K = 0 (the clearcut
// region of Corless-Jeffrey Sec. 3 is the whole domain). For coth the same holds of -1-W and 1-W,
// where d = -pi would need -1-W > 0 > 1-W, impossible. It does NOT hold of W+1 and W-1: for
// -1 < W < 1, which is every x with theta < 0, their d is -pi, K = 1, and (W+1)^p (W-1)^(-p) is
// exp(-2 pi i p) coth(theta)^p (Ferratica-uvrv3). So, for every exponent p, symbolic or
// rational,
//
//	tanh(theta)^p = (W-1)^p (W+1)^(-p),    coth(theta)^p = (1-W)^(-p) (-1-W)^p.
//
// No quotientUnit is therefore recorded; the unit that remains in the answer is Lemma B's
// prefactor (W-1)^p/(1-W)^p (coth: (-1-W)^p/(1+W)^p), which is NOT 1 (it is exp(+-i pi p) on the
// two half planes) and is kept as written. The certificate is nevertheless taken against the original integrand
// tanh(theta)^p, so a wrong K would be refuted or skipped, never shipped.
//
// The product (W-1)^p (W+1)^(-p) is the two-binomial product of Lemma A with
//
//	A1 = -1, B1 = exp(2*c0);  A2 = 1, B2 = exp(2*c0);  n = 2*b;  m = 0;  p1 = p, p2 = -p
//
// (coth: A1 = 1, B1 = -exp(2*c0), p1 = -p; A2 = -1, B2 = -exp(2*c0), p2 = p), so
//
//	int (W-1)^p (W+1)^(-p) dx = x * F1(s; -p, p; s+1; exp(2 c0) x^n, -exp(2 c0) x^n) * (W-1)^p/(1-W)^p,
//	s = 1/n = 1/(2*b)
//
// (Lemma B for the prefactor). Lemma A is termwise differentiation of the double series 16.13.1
// (NIST Handbook 2010, p.413) and d/dx x^(m+1+nN) = (m+1+nN) x^(m+nN) holds for EVERY constant n,
// so it is formal in n: the exponent n = 2*b need not be an integer, and it may be a parameter
// (binomialProductIntegrand.nSym). The only hypothesis is s = (m+1)/n not in {0,-1,-2,...}; for a
// symbolic b that is a generic-parameter assumption, the same one RUBI makes (binomialSymbolicNS).
//
// A POST-FAILURE fallback (appellF1FallbackOutcome); an integer p is elementary and belongs to the
// other routes, so it is declined here. Anything that is not C * x^m * T(c0 + b*log(x))^p is "not
// handled", never a verdict.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// hyperbolicLogPower is the matched tanh/coth(theta)^p factor.
type hyperbolicLogPower struct {
	isCoth bool
	c0     ast.Expr // sum of the x-free terms of theta; nil when there are none
	slope  expForm  // b, the coefficient of log(x) in theta
	p      *big.Rat // rational exponent; nil when symbolic
	pSym   ast.Expr // symbolic exponent; nil when rational
}

// splitLogLinearArgument writes theta = c0 + b*log(x) with c0 and b free of x: c0 is the sum of the
// x-free terms (nil when there are none) and b the exact affine form of the log(x) coefficients. It
// declines (ok=false) any other dependence on x, including log(x) inside a product with another
// x-dependent factor, a log of anything but x, and a total coefficient of log(x) that is zero.
func splitLogLinearArgument(theta ast.Expr, variable string) (c0 ast.Expr, slope expForm, ok bool) {
	var terms []ast.Expr
	flattenAddTerms(theta, &terms)
	slope = newExpForm(nil)
	for _, t := range terms {
		if !exprDependsOnVariable(t, variable) {
			if c0 == nil {
				c0 = cloneExprAST(t)
			} else if inner, neg := stripLeadingUnaryMinus(t); neg {
				c0 = ast.NewSub(c0, cloneExprAST(inner))
			} else {
				c0 = ast.NewAdd(c0, cloneExprAST(t))
			}
			continue
		}
		var coef []ast.Expr
		logs := 0
		for _, f := range flattenMulFactors(t) {
			switch {
			case isLogOfVariable(f, variable):
				logs++
			case exprDependsOnVariable(f, variable):
				return nil, expForm{}, false
			default:
				coef = append(coef, f)
			}
		}
		if logs != 1 {
			return nil, expForm{}, false
		}
		var k ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
		if len(coef) > 0 {
			k = buildMulFromFactors(coef)
		}
		kForm, okForm := parseExpForm(k)
		if !okForm {
			return nil, expForm{}, false
		}
		slope = slope.plus(kForm)
	}
	if slope.isZero() {
		return nil, expForm{}, false
	}
	return c0, slope, true
}

// matchHyperbolicLogPowerFactor recognizes a factor tanh(theta)^p or coth(theta)^p (sqrt and cbrt
// included) with theta = c0 + b*log(x) and p a non-integer rational or a symbolic x-free exponent.
func matchHyperbolicLogPowerFactor(f ast.Expr, variable string) (*hyperbolicLogPower, bool) {
	base, exp, expSym, ok := peelRadicalFactor(f, variable)
	if !ok {
		return nil, false
	}
	call, isCall := base.(*ast.CallExpr)
	if !isCall || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	hp := &hyperbolicLogPower{}
	switch strings.ToLower(call.Callee.Name) {
	case "tanh":
	case "coth":
		hp.isCoth = true
	default:
		return nil, false
	}
	if expSym != nil {
		// A constant in disguise (p-p+1/3) is a rational exponent.
		form, okForm := parseExpForm(expSym)
		if !okForm {
			return nil, false
		}
		if c, isConst := form.constant(); isConst {
			exp = c
		} else {
			hp.pSym = cloneExprAST(expSym)
		}
	}
	if hp.pSym == nil {
		if exp == nil || exp.IsInt() || !fitsInt64Rat(exp) {
			return nil, false // an integer power is elementary: the other routes own it
		}
		hp.p = new(big.Rat).Set(exp)
	}
	c0, slope, ok := splitLogLinearArgument(call.Args[0], variable)
	if !ok {
		return nil, false
	}
	hp.c0, hp.slope = c0, slope
	return hp, true
}

// matchHyperbolicLogPowerIntegrand reads C * x^m * T(c0 + b*log(x))^p, T = tanh or coth, as the
// two-binomial product (W-1)^p (W+1)^(-p), (1-W)^(-p) (-1-W)^p, of Lemma A with W = exp(2*c0) x^(2*b); the unwinding
// unit relating that product to the integrand is 1 (see the file comment). The returned product has
// the exponent n = 2*b (numeric n, or nSym when it is not an integer in [-64, 64]) and in.m / in.mSym
// for the power of x. Exactly one tanh/coth factor is allowed and no other x-dependent factor except
// powers of x.
func matchHyperbolicLogPowerIntegrand(expr ast.Expr, variable string) (*binomialProductIntegrand, bool) {
	if expr == nil {
		return nil, false
	}
	in := &binomialProductIntegrand{cRat: big.NewRat(1, 1), m: new(big.Rat)}
	var hp *hyperbolicLogPower
	for _, f := range flattenMulFactors(expr) {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				in.cRat.Mul(in.cRat, r)
				continue
			}
			in.cAST = append(in.cAST, f)
			continue
		}
		if e, ok := matchVarPowerFactor(f, variable); ok {
			in.m.Add(in.m, e)
			continue
		}
		if cand, ok := matchHyperbolicLogPowerFactor(f, variable); ok {
			if hp != nil {
				return nil, false
			}
			hp = cand
			continue
		}
		base, _, expSym, ok := peelRadicalFactor(f, variable)
		if ok && expSym != nil && isSymbolNamed(base, variable) {
			if !in.absorbSymbolicXExponent(expSym) {
				return nil, false
			}
			continue
		}
		return nil, false
	}
	if hp == nil || in.cRat.Sign() == 0 || !fitsInt64Rat(in.m) {
		return nil, false
	}
	nForm := hp.slope.scaled(big.NewRat(2, 1))
	if nc, isConst := nForm.constant(); isConst && nc.IsInt() && nc.Sign() != 0 &&
		nc.Cmp(big.NewRat(maxBinomialHypergeometricDegree, 1)) <= 0 &&
		nc.Cmp(big.NewRat(-maxBinomialHypergeometricDegree, 1)) >= 0 {
		in.n = nc.Num().Int64()
	} else {
		in.nSym = nForm.expr()
	}
	// W = exp(2*c0) x^n, B = exp(2*c0) (the literal 1 when theta has no constant part).
	var bAST ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	var bRat *big.Rat = big.NewRat(1, 1)
	if hp.c0 != nil {
		bAST = ast.NewCall("exp", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(hp.c0)))
		bRat = nil
	}
	cloneRat := func(r *big.Rat) *big.Rat {
		if r == nil {
			return nil
		}
		return new(big.Rat).Set(r)
	}
	wTerm := func() ast.Expr {
		if bRat != nil {
			return in.xPower(variable)
		}
		return ast.NewMul(cloneExprAST(bAST), in.xPower(variable))
	}
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	minusOne := func() ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: one()} }
	exp, expSym := hp.p, hp.pSym
	negExp, negSym := negateBinomialExponent(exp, expSym)
	// The unit U of the file comment is 1 for each pair, so the product IS the integrand and no
	// quotientUnit is recorded.
	var root, unit *binomialFactor
	if hp.isCoth {
		// (-1-W)^p (1-W)^(-p)
		negB := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(bAST)}
		negBRat := cloneRat(bRat)
		if negBRat != nil {
			negBRat.Neg(negBRat)
		}
		root = &binomialFactor{base: ast.NewSub(minusOne(), wTerm()), a: minusOne(), b: negB, aRat: big.NewRat(-1, 1), bRat: negBRat}
		unit = &binomialFactor{a: one(), b: cloneExprAST(negB), aRat: big.NewRat(1, 1), bRat: cloneRat(negBRat)}
	} else {
		// (W-1)^p (W+1)^(-p)
		root = &binomialFactor{base: ast.NewSub(wTerm(), one()), a: minusOne(), b: cloneExprAST(bAST), aRat: big.NewRat(-1, 1), bRat: cloneRat(bRat)}
		unit = &binomialFactor{a: one(), b: cloneExprAST(bAST), aRat: big.NewRat(1, 1), bRat: cloneRat(bRat)}
	}
	unit.base = in.ratioOf(unit, variable).onePlus() // spelled like Lemma B's 1+T, so the two cancel
	root.p, root.pSym = cloneRat(exp), cloneExprOrNil(expSym)
	unit.p, unit.pSym = negExp, negSym
	in.bases = []*binomialFactor{root, unit}
	return in, true
}

// cloneExprOrNil clones an expression, passing nil through.
func cloneExprOrNil(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	return cloneExprAST(e)
}

// appellF1HyperbolicLogPowerCandidate is the AppellF1 antiderivative of C * x^m * T(c0 + b*log(x))^p
// (T = tanh, coth) with its complex-AD certificate against the integrand as written.
func appellF1HyperbolicLogPowerCandidate(expr ast.Expr, variable string) (string, *VerificationResult, bool) {
	in, ok := matchHyperbolicLogPowerIntegrand(expr, variable)
	if !ok {
		return "", nil, false
	}
	return appellF1CandidateFromIntegrand(in, expr, variable)
}
