package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// DefiniteMethodRationalRoots: a rational function with rational coefficients, integrated between rational bounds by its residues at the roots of
// the denominator, which are written as algebraic numbers RootOf(P, k).
const DefiniteMethodRationalRoots DefiniteIntegralMethod = "rational_roots"

// definiteOverRoots is the integral of f = S + A/D over [a, b], S a polynomial, D squarefree and deg A < deg D:
//
//	integral of S  +  sum over the roots r of D of A(r)/D'(r) * (log(b - r) - log(a - r)).
//
// CONTINUITY. D has no root on [a, b], which Sturm's theorem decides, so f is continuous there. On the path t from a to b, t - r
// runs along a horizontal line. For a root that is not real the line does not meet the real axis, so it does not cross the cut of the
// principal logarithm. For a real root t - r keeps its sign. When it is negative, log(t - r) = log(r - t) + i*pi has the same i*pi
// at both ends, and the real logarithms log(r - t) are written. So every term is continuous, and the fundamental theorem holds.
//
// It answers after the other routes have declined. A denominator with multiple roots is not reduced here (CLAUDE.md §7: Hermite
// reduction in front of this step would complete it).
func definiteOverRoots(integrand ast.Expr, variable, lower, upper string) *DefiniteIntegralReport {
	num, den, err := dsRPQuotientFromAST(integrand, variable)
	if err != nil || len(den) < 2 {
		return nil
	}
	bound := func(text string) *big.Rat {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return nil
		}
		q, ok := rationalConstant(e)
		if !ok {
			return nil
		}
		return q
	}
	a, b := bound(lower), bound(upper)
	if a == nil || b == nil {
		return nil
	}
	common := dsRPGCD(num, den)
	if len(common) > 1 {
		num, _ = dsRPDivMod(num, common)
		den, _ = dsRPDivMod(den, common)
	}
	if len(den) < 2 || len(dsRPGCD(den, dsRPDeriv(den))) > 1 {
		return nil
	}
	lo, hi := a, b
	if lo.Cmp(hi) > 0 {
		lo, hi = hi, lo
	}
	if evalPolyAtRat(den, lo).Sign() == 0 || evalPolyAtRat(den, hi).Sign() == 0 {
		return nil
	}
	if n, err := dfCountRoots(den, lo, hi); lo.Cmp(hi) < 0 && (err != nil || n > 0) {
		return nil
	}
	whole, rest := dsRPDivMod(num, den)
	sum := new(big.Rat)
	for i, c := range whole {
		power := new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(int64(i+1)))
		power.Mul(power, new(big.Rat).Sub(ratPower(b, i+1), ratPower(a, i+1)))
		sum.Add(sum, power.Mul(power, c))
	}
	factors, err := cvFactorQ(den)
	if err != nil {
		return nil
	}
	x := &ast.Symbol{Name: "x"}
	polynomialAt := func(p []*big.Rat, at ast.Expr) ast.Expr {
		e, err := parseStandaloneExpr(formatRatPolynomial(p, "x"))
		if err != nil {
			return nil
		}
		return substituteSymbolAST(e, x.Name, at)
	}
	derivative := dsRPDeriv(den)
	var terms []string
	if sum.Sign() != 0 {
		terms = append(terms, formatRat(sum))
	}
	for _, factor := range factors {
		roots, err := rootsInOrder(factor)
		if err != nil {
			return nil
		}
		// A(r)/D'(r), reduced modulo the factor.
		above := dsRPRem(rest, factor)
		below := dsRPRem(derivative, factor)
		if len(above) == 0 {
			continue
		}
		if len(factor) <= 3 {
			inverse, ok := dsRPInverse(below, factor)
			if !ok {
				return nil
			}
			above, below = dsRPRem(dsRPMul(above, inverse), factor), dsRPInt(1)
		}
		for _, r := range roots {
			at := r.expr("x")
			top, bottom := polynomialAt(above, at), polynomialAt(below, at)
			if top == nil || bottom == nil {
				return nil
			}
			end := func(t *big.Rat) ast.Expr {
				value := ast.NewNumberLiteral(t)
				if r.isReal() && rootAbove(factor, r, hi) {
					return ast.NewLog(ast.NewSub(at, value))
				}
				return ast.NewLog(ast.NewSub(value, at))
			}
			term := ast.NewMul(ast.NewDiv(top, bottom), ast.NewSub(end(b), end(a)))
			terms = append(terms, "("+ast.Format(term)+")")
		}
	}
	if len(terms) == 0 {
		terms = []string{"0"}
	}
	value := TidyDisplayString(strings.Join(terms, " + "))
	lowerExpr, upperExpr := ast.Expr(ast.NewNumberLiteral(a)), ast.Expr(ast.NewNumberLiteral(b))
	if definiteQuadratureRefutes(ast.Format(integrand), variable, lowerExpr, upperExpr, value) {
		return nil
	}
	return &DefiniteIntegralReport{Value: value, Method: DefiniteMethodRationalRoots}
}

// rootAbove reports whether the real root r of p, which is not in the interval that ends at hi, lies above hi. The real roots come
// first in the order of the indices.
func rootAbove(p []*big.Rat, r rootNumber, hi *big.Rat) bool {
	below, err := dfCountRoots(p, new(big.Rat).Neg(new(big.Rat).Add(dfCauchyBound(p), new(big.Rat).Abs(hi))), hi)
	if err != nil {
		panic(fmt.Sprintf("internal error: the roots of %v below %s are not counted: %v", slices.Clone(p), hi.RatString(), err))
	}
	return r.index >= below
}
