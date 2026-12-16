package polynomial

// A power of a power with integer exponents, (g^p)^n, written as g^(p*n) in the request (casbench H 268).
//
// (g^p)^n = exp(n*Log(g^p)) and Log(g^p) = p*Log(g) + 2*pi*i*K, so for an INTEGER n the unwinding term drops out and
// the two sides are equal on principal branches for every g != 0 (Corless-Jeffrey, The Unwinding Number, Thm 5(c),
// pp.30-31; the same rule as rewriteNestedRationalPowersBranchSafe, restricted to its unconditional case). A
// fractional or symbolic outer exponent is left as written.
//
// A fractional INNER exponent is left as written too, although the identity holds for it. (y^(1/3))^2 is the
// square of the radical y^(1/3); written y^(2/3) it is a second radical, which the field builder does not relate
// to a y^(1/3) elsewhere in the integrand. The mixed Risch equation of
// TestMixedRischEquationRegularOrbits (algebraic) has both and was no longer solved. With p and n integers the
// rewrite is rational arithmetic and changes no radical.
//
// The routes read the text of the request, and several read each factor base^exponent on its own. Given
// ((d+e*x^2)^2)^(-1) such a reader takes (d+e*x^2)^2 as the base, a quartic it then treats as generic; given
// (d+e*x^2)^(-2) it sees the double pole. The even-quartic reparametrization divided by the difference of the two
// "distinct" roots of that quartic in x^2, which is 0.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// mergeIntegerPowersOfPowers returns the text of expr with every (g^p)^n, p and n integer literals, written
// g^(p*n), and whether there was one.
func mergeIntegerPowersOfPowers(expr string) (string, bool) {
	if strings.Count(expr, "^") < 2 {
		return "", false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	before := formatExpr(parsed)
	merged := rewriteNestedRationalPowersGuarded(parsed, func(_ ast.Expr, inner, outer *big.Rat) bool { return inner.IsInt() && outer.IsInt() })
	after := formatExpr(merged)
	if after == before {
		return "", false
	}
	return strings.TrimSpace(after), true
}
