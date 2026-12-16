package polynomial

// Appell F1 antiderivatives of  C * x^m * (A1+B1*x^n)^p * (A2+B2*x^n)^q  when s = (m+1)/n is a
// NONPOSITIVE INTEGER (Ferratica-73gfl; RUBI 1.1.3.3 row 268, (a+b/x)^p*(c+d/x)^q, where
// m = 0, n = -1, s = -1).
//
// WHY THE BINOMIAL ROUTE DECLINES THERE. Lemma A of integrate_binomial_hypergeometric.go expands
// around x^n = 0: x^(m+1)/(m+1) * F1(s; -p, -q; s+1; ...). NIST Handbook (2010) eq 16.13.1 (p.413)
// needs ga = s+1 not a nonpositive integer, and s = 0 divides by zero, so s in {0,-1,-2,...} is
// excluded (binomialS). The integrand has a genuine pole of integer order at x^n = 0 there, and no
// power series in x^n starting at x^(m+1) is an antiderivative.
//
// THE MATH. n is a nonzero integer and s an integer, so m = n*s - 1 is an integer and w = x^n is a
// single-valued rational function of x. With integer powers only,
//
//	x^m = (x^n)^(s-1) * x^(n-1),   dw = n*x^(n-1) dx,
//
// so  C x^m (A1+B1 x^n)^p (A2+B2 x^n)^q dx = (C/n) w^(s-1) (A1+B1 w)^p (A2+B2 w)^q dw  exactly, the
// bases A_i + B_i w being the bases as written (same values, so the same principal powers). The
// right side is a product of three distinct linear bases in w: A1+B1*w, A2+B2*w and w itself with
// the integer exponent s-1 <= -1. That is the three-linear route (integrate_appell_three_linear.go,
// whose Lemma A -- NIST eq 16.13.1 again -- and Lemma B -- Corless & Jeffrey, The Unwinding Number,
// Thm 1 p.30 -- are used unchanged): it expands around u = A_i + B_i*w for a base whose exponent is
// not a rational integer, where s_u = p+1 is never a nonpositive integer. If G(w) is its answer,
// dG/dw = (C/n) w^(s-1) (A1+B1 w)^p (A2+B2 w)^q, then d/dx G(x^n) = G'(x^n) * n x^(n-1) is the
// integrand by the display above. For row 268 (u = a+b/x, w = 1/x, exponent of w: -2) this is
//
//	-b * u^(p+1) * R * F1(p+1; -q, 2; p+2; -d*u/(b*c-a*d), u/a) / (a^2 (p+1)),
//
// R = (c+d/x)^q / (b*(c+d/x)/(b*c-a*d))^q, which is RUBI's answer term for term.
//
// SCOPE. Exactly two binomial bases, rational m and integer n (a symbolic exponent of x has a
// generic s and belongs to the binomial route), s a nonpositive integer, and at least one base
// exponent that is not a rational integer (otherwise the integrand is rational). Products carrying
// (c*x)^r or quotient units are declined: their unit factors are not part of the three-linear
// answer. The route is a post-failure fallback inside appellF1FallbackOutcome, so elementary members
// of the family are found by the earlier routes first, and EVERY answer ships only if
// verifyHypergeometricAnswerByComplexAD certifies it against the integrand as written. ok=false is
// "not handled", never a verdict about elementarity.

import (
	"math/big"

	"ferratica/ast"
)

// binomialPullbackThreeLinear returns the product read in w = x^n as a three-linear integrand (see
// the header): lins[0], lins[1] are the binomial bases as written with coefficients (A_i, B_i),
// lins[2] is x^n with coefficients (0, 1) and the integer exponent s-1, and the constant is C/n.
func binomialPullbackThreeLinear(in *binomialProductIntegrand, variable string) (*threeLinearIntegrand, bool) {
	if in == nil || len(in.bases) != 2 || in.mSym != nil || in.nSym != nil || in.n == 0 {
		return nil, false
	}
	if len(in.scaled) != 0 || len(in.units) != 0 || in.cRat == nil || in.cRat.Sign() == 0 {
		return nil, false
	}
	one := big.NewRat(1, 1)
	n := big.NewRat(in.n, 1)
	s := new(big.Rat).Add(in.m, one)
	s.Quo(s, n)
	if !s.IsInt() || s.Sign() > 0 {
		return nil, false // Lemma A at x^n = 0 applies: the binomial route's
	}
	out := &threeLinearIntegrand{cRat: new(big.Rat).Quo(in.cRat, n)}
	for _, c := range in.cAST {
		out.cAST = append(out.cAST, cloneExprAST(c))
	}
	for i, bf := range in.bases {
		ef, ok := peeledExpForm(bf.p, bf.pSym)
		if !ok || ef.isZero() {
			return nil, false
		}
		if c, isConst := ef.constant(); isConst && (!c.Num().IsInt64() || !c.Denom().IsInt64()) {
			return nil, false
		}
		out.lins[i] = &xPolynomial{deg: 1, base: bf.base}
		out.lins[i].coef[0], out.lins[i].coef[1] = bf.a, bf.b
		out.exps[i] = ef
	}
	wExp := new(big.Rat).Sub(s, one)
	if !wExp.Num().IsInt64() {
		return nil, false
	}
	out.lins[2] = &xPolynomial{deg: 1, base: in.xPower(variable)}
	out.lins[2].coef[0], out.lins[2].coef[1] = orLiteralZero(nil), ast.NewNumberLiteral(big.NewRat(1, 1))
	out.exps[2] = newExpForm(wExp)
	return out, true
}

// appellF1BinomialPullbackCandidate is the F1 builder for a binomial product whose s = (m+1)/n is a
// nonpositive integer, with its certificate: it returns the answer only when the branch-aware
// complex-AD helper certifies it against the integrand as written (Valid and not Skipped).
func appellF1BinomialPullbackCandidate(expr ast.Expr, variable string) (string, bool) {
	in, ok := matchBinomialProductIntegrand(expr, variable)
	if !ok || len(in.bases) != 2 || !binomialFreeConstantsNondegenerate(in, variable) {
		return "", false
	}
	tl, ok := binomialPullbackThreeLinear(in, variable)
	if !ok {
		return "", false
	}
	// The base taken as u is the first whose exponent is not a rational integer; x^n (index 2)
	// never is one, and when neither binomial exponent qualifies the integrand is rational.
	i, ok := tl.chooseBase()
	if !ok || i == 2 || !tl.nondegenerate(expr, variable, i) {
		return "", false
	}
	out, ok := tl.answer(i)
	if !ok {
		return "", false
	}
	answer := formatExpr(out)
	if ver := verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable); !ver.Certifies() {
		return "", false
	}
	return answer, true
}
