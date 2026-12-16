package polynomial

import "math/big"

// sicfPlanAffinePower handles polynomial cofactors of a+b*(c+d*x)^q.
// First R=c+d*x, then U=R^q. For each monomial R^j the image is
// (1/(d*q))*kappa*U^s, s=(j+1)/q-1, where
// kappa=R^(j+1-q)*U^(-s) has logarithmic derivative zero. Keeping this
// factor as written transports every principal power without a branch choice.
// The linear/quadratic front ends retain their existing canonical forms.
// Source: Bronstein, Symbolic Integration I, Lemma 3.2.2, printed p.81
// (Bronstein/PDFs/3 Differential Fields.pdf, page 7, visually checked): the
// derivation of a substituted expression is its chain-rule derivative.
func sicfPlanAffinePower(d *sicfDecomp) (*sicfPlan, bool) {
	parts, ok := sicfSplitTheta(d.theta, d.variable)
	if !ok || parts.q.Sign() == 0 {
		return nil, false
	}
	base, ok := sicfPoly(parts.base, d.variable, 1)
	if !ok || len(base) != 2 || !sicfNonzero(base[1]) {
		return nil, false
	}
	P := []sicfCoef{sicfInt(1)}
	basePower := big.NewRat(0, 1)
	branchFactor := sicfInt(1)
	R := "(" + formatExpr(parts.base) + ")"
	for _, factor := range d.cof {
		if !factor.q.IsInt() || factor.q.Sign() < 0 || !factor.q.Num().IsInt64() || factor.q.Num().Int64() > sicfMaxExponent {
			// A rational power of L proportional to R is
			// (L^m/R^m)*R^m. The ratio is locally constant, but keeping
			// it explicitly is essential for principal complex powers.
			linear, ok := sicfPoly(factor.base, d.variable, 1)
			if !ok || len(linear) != 2 || !sicfNonzero(linear[1]) {
				return nil, false
			}
			determinant := sicfSub(sicfMul(linear[0], base[1]), sicfMul(linear[1], base[0]))
			if !determinant.isZero() && !radicalStringIsZero(determinant.text()) {
				return nil, false
			}
			basePower.Add(basePower, factor.q)
			if factor.q.IsInt() {
				// Integer powers distribute over a product without a
				// principal-branch correction: L^m/R^m=(L/R)^m.
				unit := sicfDiv(linear[1], base[1])
				if !unit.isOne() {
					branchFactor = sicfMul(branchFactor, sicfAtom(sicfRatPowStr(unit.str(), factor.q)))
				}
			} else {
				unit := "(" + sicfRatPowStr("("+formatExpr(factor.base)+")", factor.q) + "*" + sicfRatPowStr(R, new(big.Rat).Neg(factor.q)) + ")"
				branchFactor = sicfMul(branchFactor, sicfAtom(unit))
			}
			continue
		}
		p, ok := sicfPoly(factor.base, d.variable, sicfMaxExponent)
		if !ok {
			return nil, false
		}
		for j := int64(0); j < factor.q.Num().Int64(); j++ {
			P = sicfPolyMul(P, p)
			if len(P)-1 > sicfMaxExponent {
				return nil, false
			}
		}
	}
	invD := sicfDiv(sicfInt(1), base[1])
	Q := sicfPolySubst(P, invD, sicfNeg(sicfMul(base[0], invD)))
	// Recurrence emitters raise U to further powers, so its entire power
	// expression must be an operand (exponentiation is right associative).
	U := "(" + sicfRatPowStr(R, parts.q) + ")"
	return &sicfPlan{
		name: "F-affine-power",
		trig: func(kind, multiple int) (sicfSum, bool) {
			var out sicfSum
			for j, coeff := range Q {
				if coeff.isZero() {
					continue
				}
				powerPlusOne := new(big.Rat).Add(basePower, big.NewRat(int64(j+1), 1))
				s := new(big.Rat).Quo(powerPlusOne, parts.q)
				s.Sub(s, big.NewRat(1, 1))
				if !sicfExponentOK(s) {
					return sicfSum{}, false
				}
				qs := new(big.Rat).Mul(parts.q, s)
				kappa := sicfInt(1)
				// (R^q)^s=R^(q*s) for integer s, since any logarithm
				// winding contributes exp(2*pi*i*s*k)=1. For other s
				// retain the locally constant principal-branch factor.
				if !s.IsInt() {
					kappa = sicfAtom("(" + sicfRatPowStr(R, qs) + "*" + sicfRatPowStr("("+U+")", new(big.Rat).Neg(s)) + ")")
				}
				sub, ok := sicfIntegrateU(kind, sicfMul(sicfInteger(multiple), parts.a), sicfMul(sicfInteger(multiple), parts.b), s, U)
				if !ok {
					return sicfSum{}, false
				}
				scale := sicfMul(branchFactor, sicfMul(sicfDiv(sicfMul(coeff, invD), sicfNum(parts.q)), kappa))
				out.addSum(scale, sub)
			}
			return out, true
		},
		konst: func() (sicfSum, bool) {
			var out sicfSum
			for j, coeff := range Q {
				power := new(big.Rat).Add(basePower, big.NewRat(int64(j), 1))
				out.addSum(sicfMul(coeff, branchFactor), sicfMonomialIntegral(R, power, invD))
			}
			return out, true
		},
	}, true
}
