package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// Legendre's elliptic integral of the first kind for the integrand k/sqrt(A + B*x^2 + C*x^4).
//
// The engine writes its antiderivative by one Moebius map for all quartics. Its amplitude may be a complex number
// between the bounds, where the pieces of the definite integral are not decided. With A > 0 and
//
//	A + B*x^2 + C*x^4 = A*(1 - a*x^2)*(1 - b*x^2),  a > 0, b < a,
//
// the antiderivative k/sqrt(A*a) * F(arcsin(sqrt(a)*x) | b/a) (NIST Handbook 19.2.4 with sin(theta) = sqrt(a)*x)
// is real and continuous on -1/sqrt(a) <= x <= 1/sqrt(a), the zeros of the quartic next to 0, since b/a < 1.
// The integral converges there, also up to the ends, where the integrand has inverse square roots.

func (r *dtReader) legendreFirstKind() *dtAnswer {
	v := r.v
	p := r.product(r.parsed)
	if !p.power.isZero() || len(p.rest) == 0 {
		return nil
	}
	lo, hi, ok := r.finite()
	if !ok {
		return nil
	}
	minusHalf := big.NewRat(-1, 2)
	quartic := dfOneForm
	for _, f := range p.rest {
		q, numeric := f.exp.rat()
		if !numeric || q.Cmp(minusHalf) != 0 {
			return nil
		}
		// The product of the principal roots is the root of the product where every factor is positive. No factor
		// has a zero between -1/sqrt(a) and 1/sqrt(a), so that its sign is the one at 0.
		base := v.fromAST(f.base)
		coefficients, ok := v.polynomialIn(base, r.variable)
		if !ok || len(coefficients) == 0 {
			return nil
		}
		if at, rational := coefficients[0].rat(); !rational || at.Sign() <= 0 {
			return nil
		}
		quartic = v.mul2(quartic, base)
	}
	coefficients, ok := v.polynomialIn(quartic, r.variable)
	if !ok || len(coefficients) != 5 || !coefficients[1].isZero() || !coefficients[3].isZero() {
		return nil
	}
	var c [3]*big.Rat
	for i := range c {
		if c[i], ok = coefficients[2*i].rat(); !ok {
			return nil
		}
	}
	// a and b are the zeros of t^2 - sum*t + product.
	sum := new(big.Rat).Quo(new(big.Rat).Neg(c[1]), c[0])
	product := new(big.Rat).Quo(c[2], c[0])
	discriminant := new(big.Rat).Sub(new(big.Rat).Mul(sum, sum), new(big.Rat).Mul(big.NewRat(4, 1), product))
	if discriminant.Sign() <= 0 {
		return nil
	}
	root := v.pow(dfRatForm(discriminant), dfHalfRat)
	a := v.scale(v.add(dfRatForm(sum), root), dfHalfRat)
	b := v.scale(v.sub(dfRatForm(sum), root), dfHalfRat)
	if v.sign(a) <= 0 {
		return nil
	}
	scale := v.pow(a, dfHalfRat)
	improper := false
	amplitude := func(x *dfForm) *dfForm {
		s := v.mul2(scale, x)
		gap := v.sub(dfOneForm, v.powInt(s, 2))
		switch {
		case gap.isZero():
			improper = true
		case !gap.isConstant() || v.sign(gap) <= 0:
			v.fail("a bound lies beyond a zero of the quartic")
		}
		return v.call("arcsin", []*dfForm{s})
	}
	m := v.div(b, a)
	first := func(x *dfForm) *dfForm { return v.call(dfEllipticF, []*dfForm{amplitude(x), m}) }
	value := v.div(v.mul2(p.coefficient, v.sub(first(hi), first(lo))), v.mul2(v.pow(dfRatForm(c[0]), dfHalfRat), scale))
	return &dtAnswer{
		value: value, improper: improper, absolute: true,
		formula: "Legendre's form, int dx/sqrt((1 - a*x^2)*(1 - b*x^2)) = F(arcsin(sqrt(a)*x) | b/a)/sqrt(a) for a > 0, b < a and a*x^2 <= 1 (NIST Handbook 19.2.4).",
	}
}

// definiteHasLargeModulus reports an elliptic integral with a rational parameter m > 1 in a value.
func definiteHasLargeModulus(value string) bool {
	e, err := parseStandaloneExpr(value)
	if err != nil {
		return false
	}
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if c, ok := n.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 2 {
			if key := ast.FunctionKey(c.Callee.Name, 2); key == "ellipticf" || key == "elliptice" {
				q, numeric := evalNumericRat(c.Args[1])
				found = found || numeric && q.Cmp(dfOneRat) > 0
			}
		}
		return n
	})
	return found
}
