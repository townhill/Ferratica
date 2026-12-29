package polynomial

// The Gauss 2F1 antiderivative of a differential binomial whose radicand contains a power of x (Ferratica-2j83o).
//
// THE ERROR. (x^h*(a+b*x^n))^p was read as x^(h*p)*(a+b*x^n)^p. For principal powers the two differ by a locally constant
// unit (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 1996, Theorem 5(b) p.31), so 2*x^(1/2)*2F1(1/2, 1/4; 5/4;
// -x^2), printed for 1/sqrt(x^3+x), has the derivative -1/sqrt(x^3+x) at x = 0.2+1.5*i. The final check could not see it
// until it could evaluate 2F1 at 256 bits.
//
// MATHEMATICS. Let f be the integrand as written, s = (m+1)/n, W = 1+(b/a)*x^n, and
//
//	F = f*x/((m+1)*W^p) * 2F1(s, -p; s+1; -(b/a)*x^n).
//
// f and x^m*W^p have the same logarithmic derivative, so C = f/(x^m*W^p) is locally constant, and F = C*G with
// G = x^(m+1)/(m+1)*2F1(...). DG = x^m*W^p: by the Gauss series, (s)_k/(s+1)_k = s/(s+k), and by continuation elsewhere
// (DLMF 15.2.1). Hence DF = C*x^m*W^p = f, on the sheets of f.

import (
	"math/big"

	"ferratica/ast"
)

// integrateChebyshevContentByHypergeometric is F for the integrand expr, which matchChebyshevBinomialIntegrand read as in.
func integrateChebyshevContentByHypergeometric(expr ast.Expr, in *chebyshevIntegrand, variable string) (string, bool) {
	// The plain answer decides whether the family applies: n a positive integer, none of the three elementary cases.
	if _, ok := integrateChebyshevByHypergeometric(in, variable); !ok {
		return "", false
	}
	one := big.NewRat(1, 1)
	mPlusOne := new(big.Rat).Add(in.m, one)
	s := new(big.Rat).Quo(mPlusOne, in.n)
	ratio := binomialRatioFromRats(in.b, in.a, variable, in.n)
	special := ast.NewCall("Hypergeometric2F1",
		ast.NewNumberLiteral(s),
		ast.NewNumberLiteral(new(big.Rat).Neg(in.p)),
		ast.NewNumberLiteral(new(big.Rat).Add(s, one)),
		ratio.argument(),
	)
	// One product, so that the numbers and the powers of x in f and beside it are collected.
	product := newHepProduct(nil)
	for _, factor := range []ast.Expr{
		ast.NewNumberLiteral(new(big.Rat).Inv(mPlusOne)),
		ast.NewVariable(variable),
		expr,
		rationalPowerExpr(ratio.onePlus(), new(big.Rat).Neg(in.p)),
		special,
	} {
		product.add(factor, 1)
	}
	return formatExpr(simplifyOutputAST(product.ast(), variable)), true
}
