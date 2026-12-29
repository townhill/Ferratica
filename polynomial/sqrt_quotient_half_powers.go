package polynomial

// One radical for all half-powers of a quotient (Ferratica-zm7jq).
//
// The normalization writes sqrt(p/q) as sqrt(p)/sqrt(q) and then as p/sqrt(p*q)
// (rewriteSqrtRationalArgument, rewriteSqrtQuotientForVar). It used to do so for the square root alone
// and to leave (p/q)^(3/2) as it was. An integrand with both, such as the derivative of
// f/(1+sqrt(1/x+5)), then reached the field builder with two radicands in one square class:
//
//	y1^2 = 5x^2 + x,   y2^2 = (5x+1)/x,   although   y2 = y1/x.
//
// Two radicals generate an extension of degree 4 only when their radicands are independent in
// F^*/F^*2 (Lang, Algebra, Ch. VI Thm 8.1-8.2, pp.294-295). Here the product of the radicands is a
// square, so K(x)[y1, y2] has zero divisors and is not a field, and no exact step above it can decide
// anything: the Risch differential equation solver declined, and searches ran instead.
//
// The repair is made before the split. For an odd n,
//
//	u^(n/2) = u^((n-1)/2) * sqrt(u),
//
// with an integer exponent (n-1)/2. Both sides are exp((n/2) Log u), so the identity holds on principal
// branches wherever u is neither 0 nor infinity (Corless-Jeffrey, pp.28-31: no unwinding term arises when
// the exponents of one logarithm are added). Every half-power of u is then written with the one square
// root that the normalization rewrites.
//
// Only a half-power whose base EQUALS the radicand of a split square root is rewritten. A base that is
// merely in the same square class, sqrt(x^2+x) beside ((x+1)/x)^(3/2), is another function on principal
// branches (they differ by a sign for x < -1), and the branch transport handles it.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// expressHalfPowersThroughSplitRoots rewrites u^(n/2), n odd, as u^((n-1)/2)*sqrt(u) for every quotient u
// whose square root occurs in expr as a sqrt call that rewriteSqrtRationalArgument is about to split.
func expressHalfPowersThroughSplitRoots(expr ast.Expr) ast.Expr {
	radicands := splitRootRadicands(expr)
	if len(radicands) == 0 {
		return expr
	}
	return rewriteHalfPowersOf(expr, radicands)
}

// splitRootRadicands collects the radicands p/q, q != 1, of the sqrt calls of expr, as rational functions.
func splitRootRadicands(expr ast.Expr) []*RationalFunc {
	var out []*RationalFunc
	mapExprAST(expr, func(e ast.Expr) ast.Expr {
		call, ok := e.(*ast.CallExpr)
		if !ok || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sqrt" || len(call.Args) != 1 {
			return e
		}
		if _, den, ok := splitRationalExpr(call.Args[0]); !ok || isExprOne(den) {
			return e
		}
		if u, ok := pwcRationalFunc(call.Args[0]); ok && u != nil && !u.IsZero() {
			out = append(out, u)
		}
		return e
	})
	return out
}

func rewriteHalfPowersOf(expr ast.Expr, radicands []*RationalFunc) ast.Expr {
	return mapExprAST(expr, func(e ast.Expr) ast.Expr {
		pow, ok := e.(*ast.BinaryExpr)
		if !ok || pow.Op != ast.BinaryPow {
			return e
		}
		exponent, ok := extractNumericConstant(pow.Right)
		if !ok || exponent == nil || exponent.Denom().Cmp(big.NewInt(2)) != 0 {
			return e
		}
		u, ok := pwcRationalFunc(pow.Left)
		if !ok || !isOneOfRationalFuncs(u, radicands) {
			return e
		}
		root := ast.NewCall("sqrt", pow.Left)
		whole := new(big.Rat).Sub(exponent, big.NewRat(1, 2))
		if whole.Sign() == 0 {
			return root
		}
		return ast.NewMul(&ast.BinaryExpr{Op: ast.BinaryPow, Left: pow.Left, Right: ast.NewNumberLiteral(whole)}, root)
	})
}

func isOneOfRationalFuncs(u *RationalFunc, list []*RationalFunc) bool {
	if u == nil {
		return false
	}
	for _, v := range list {
		if u.Sub(v).IsZero() {
			return true
		}
	}
	return false
}
