package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// quadraticRootSumLogDerivative differentiates a RootSum log term over a QUADRATIC relative residue
// field in closed form (Ferratica-xxwqk):
//
//	d/dx sum_{P(r)=0} c(r) * log v(r),   P = z^2 - e1*z + e2 monic with distinct roots r1, r2,
//
// where c(z) = c0 + c1*z and v(z) = N0 + z*N1 after reduction modulo P, with c0, c1, e1, e2 in K
// (constants) and N0, N1 in K(x)[y]/(F). With r' the other root,
//
//	sum_r c(r) * (N0' + r*N1') / (N0 + r*N1) = T / Norm,
//	Norm = (N0 + r1*N1)(N0 + r2*N1) = N0^2 + e1*N0*N1 + e2*N1^2,
//	T    = sum_r c(r) * (N0' + r*N1') * (N0 + r'*N1)
//	     = N0'N0*(2c0 + c1*e1) + N0'N1*(c0*e1 + 2c1*e2) + N1'N0*(c0*e1 + c1*(e1^2 - 2e2)) + N1'N1*e2*(2c0 + c1*e1),
//
// using r1 + r2 = e1, r1*r2 = e2 and r1^2 + r2^2 = e1^2 - 2e2. Every quantity is a symmetric
// function of the two roots, so the derivative is an element of K(x, y) obtained with no
// arithmetic in K(z): this is the same element the trace Tr_{K(z)/K}(c(z) v'/v) of
// solveAlgebraicDLogTraceOverField computes, without the 4x4 elimination over K(x, z) that
// does not finish over four symbolic parameters. ok=false means the shape is not covered.
func quadraticRootSumLogDerivative(
	P, vPoly, cPoly *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
) (*AlgebraicFunction, bool) {
	if P == nil || P.Degree() != 2 || P.Var == "" || vPoly == nil || ext == nil || D == nil {
		return nil, false
	}
	zVar := P.Var
	lc := P.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, false
	}
	P = P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	var p1, p0 *polynomial.RationalFunc = polynomial.NewRationalZero(), polynomial.NewRationalZero()
	if P.Const != nil {
		p0 = P.Const
	}
	for t := P.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 0:
			p0 = t.Coeff
		case 1:
			p1 = t.Coeff
		case 2:
		default:
			return nil, false
		}
	}
	isK := func(r *polynomial.RationalFunc) bool {
		if r == nil {
			return true
		}
		if polyMVContainsVar(r.Num, zVar) || polyMVContainsVar(r.Den, zVar) ||
			polyMVContainsVar(r.Num, ext.BaseVar) || polyMVContainsVar(r.Den, ext.BaseVar) ||
			polyMVContainsVar(r.Num, ext.ExtVar) || polyMVContainsVar(r.Den, ext.ExtVar) {
			return false
		}
		d := D.DerivRationalFunc(r)
		return d == nil || d.IsZero()
	}
	e1, e2 := p1.Neg(), p0
	if !isK(e1) || !isK(e2) {
		return nil, false
	}
	four := polynomial.NewRationalConst(big.NewRat(4, 1))
	if e1.Mul(e1).Sub(e2.Mul(four)).IsZero() {
		return nil, false // a double root: the sum runs over one root, not two
	}

	c0, c1 := polynomial.NewRationalZero(), polynomial.NewRationalOne()
	if cPoly != nil {
		if cPoly.Degree() > 1 {
			return nil, false
		}
		c1 = polynomial.NewRationalZero()
		if cPoly.Const != nil {
			c0 = cPoly.Const
		}
		for t := cPoly.Head; t != nil; t = t.Next {
			switch t.Exp {
			case 0:
				c0 = t.Coeff
			case 1:
				c1 = t.Coeff
			default:
				return nil, false
			}
		}
		if cPoly.Degree() == 1 && cPoly.Var != zVar {
			return nil, false
		}
	}
	if !isK(c0) || !isK(c1) {
		return nil, false
	}

	// v = N0 + z*N1, coefficientwise in y.
	n0 := polynomial.NewPolyOverFieldZero()
	n1 := polynomial.NewPolyOverFieldZero()
	add := func(coeff *polynomial.RationalFunc, exp int) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		even, odd, err := splitAlphaLinear(coeff, zVar, P)
		if err != nil || even == nil || odd == nil {
			return false
		}
		if exp == 0 {
			n0 = n0.Add(polynomial.NewPolyOverFieldConst(even))
			n1 = n1.Add(polynomial.NewPolyOverFieldConst(odd))
		} else {
			n0 = n0.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, even, exp))
			n1 = n1.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, odd, exp))
		}
		return true
	}
	if vPoly.Var != "" && vPoly.Var != ext.ExtVar {
		return nil, false
	}
	if !add(vPoly.Const, 0) {
		return nil, false
	}
	for t := vPoly.Head; t != nil; t = t.Next {
		if !add(t.Coeff, t.Exp) {
			return nil, false
		}
	}
	N0 := NewAlgebraicFunction(n0, ext)
	N1 := NewAlgebraicFunction(n1, ext)
	dN0, err := N0.Deriv(D)
	if err != nil || dN0 == nil {
		return nil, false
	}
	dN1, err := N1.Deriv(D)
	if err != nil || dN1 == nil {
		return nil, false
	}

	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	k00 := two.Mul(c0).Add(c1.Mul(e1))
	k01 := c0.Mul(e1).Add(two.Mul(c1).Mul(e2))
	k10 := c0.Mul(e1).Add(c1.Mul(e1.Mul(e1).Sub(two.Mul(e2))))
	k11 := e2.Mul(k00)
	T := dN0.Mul(N0).Scale(k00).
		Add(dN0.Mul(N1).Scale(k01)).
		Add(dN1.Mul(N0).Scale(k10)).
		Add(dN1.Mul(N1).Scale(k11))
	norm := N0.Mul(N0).Add(N0.Mul(N1).Scale(e1)).Add(N1.Mul(N1).Scale(e2))
	if algebraicFunctionIsZero(norm) {
		return nil, false
	}
	normInv, err := norm.Inv()
	if err != nil || normInv == nil {
		return nil, false
	}
	return T.Mul(normInv), true
}
