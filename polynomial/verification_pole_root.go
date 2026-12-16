package polynomial

import "fmt"

// differentiatePoleRootLogPart verifies the pullback of Bronstein Theorem 2.7.1
// (Chapter 2, printed pp.54-55, equation (2.10), squarefree case i=1):
//
//	D sum_{q(alpha)=0} c(alpha) log(s-alpha)
//	  = D(s) * (c*q' mod q)(s) / q(s).
//
// q and c must have differential-constant coefficients and q must be squarefree.
// The identity applies to a reducible q as well as an irreducible one, and s may
// lie in an algebraic tower after rational-parameter back-substitution.
func differentiatePoleRootLogPart(lp LogPart, D *DiffOperator, field *DifferentialField) (*logDerivContribution, error) {
	if D == nil || lp.CoeffPoly == nil || lp.RootCoeffPoly == nil || lp.ArgPoly == nil || lp.IsArctan {
		return nil, fmt.Errorf("pole-root derivative: incomplete logarithmic term")
	}
	q := normalizePolyOverFieldInput(lp.CoeffPoly)
	z := q.Var
	if z == "" || q.Degree() < 1 {
		return nil, fmt.Errorf("pole-root derivative: missing bound-root polynomial")
	}
	c := normalizePolyOverFieldInput(lp.RootCoeffPoly)
	if c.Var != "" && c.Var != z {
		return nil, fmt.Errorf("pole-root derivative: mismatched coefficient variable")
	}
	c = clonePolyOverFieldWithVar(c, z)
	if field != nil {
		var err error
		q, err = ReducePolyOverFieldModuloField(q, field)
		if err != nil {
			return nil, fmt.Errorf("pole-root derivative: root polynomial reduction: %w", err)
		}
		c, err = ReducePolyOverFieldModuloField(c, field)
		if err != nil {
			return nil, fmt.Errorf("pole-root derivative: coefficient reduction: %w", err)
		}
	}
	if q.Degree() < 1 || q.IsZero() || !poleRootPolynomialCoefficientsConstant(q, D, field) || !poleRootPolynomialCoefficientsConstant(c, D, field) {
		return nil, fmt.Errorf("pole-root derivative: coefficients are not certified constants")
	}
	// The argument shape is checked before the squarefree gcd: it is the cheap test, and most RootSums
	// reaching here from the bare-root shortcut of differentiateLogParts fail it.
	arg, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
	if err != nil || arg == nil || rationalFuncDependsOnVar(NewRationalFunc(arg.Den, polyOne), z) {
		return nil, fmt.Errorf("pole-root derivative: argument is not affine in the bound root")
	}
	argZ, err := polyMVToPolyOverFieldByVar(arg.Num, z)
	if err != nil {
		return nil, fmt.Errorf("pole-root derivative: argument conversion: %w", err)
	}
	argZ = argZ.Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, arg.Den)))
	if argZ.Degree() != 1 || !argZ.LeadingCoeff().Add(rationalOne).IsZero() {
		return nil, fmt.Errorf("pole-root derivative: argument is not s minus the bound root")
	}
	s := argZ.Const
	if s == nil {
		s = rationalZero
	}
	if rationalFuncDependsOnVar(s, z) {
		return nil, fmt.Errorf("pole-root derivative: pullback still contains the bound root")
	}
	qp, err := q.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("pole-root derivative: polynomial derivative: %w", err)
	}
	var gcd *PolyOverField
	if field != nil {
		gcd, err = PolyGCDModuloField(q, qp, field)
	} else {
		gcd, err = PolyGCD(q, qp)
	}
	if err != nil || gcd == nil || gcd.IsZero() || gcd.Degree() != 0 {
		return nil, fmt.Errorf("pole-root derivative: root polynomial is not certified squarefree: %v", err)
	}

	ds := D.DerivRationalFunc(s)
	if ds == nil {
		return nil, fmt.Errorf("pole-root derivative: could not differentiate the pullback")
	}
	p, err := polyReduceMod(c.Mul(qp), q)
	if err != nil {
		return nil, fmt.Errorf("pole-root derivative: residue reconstruction: %w", err)
	}
	ps := evaluatePolyOverFieldAtConstant(p, z, s)
	qs := evaluatePolyOverFieldAtConstant(q, z, s)
	if ps == nil || qs == nil || qs.IsZero() {
		return nil, fmt.Errorf("pole-root derivative: undefined pullback")
	}
	if field != nil && CertifyZeroInField(qs, field).Status != ZeroInFieldNonZero {
		return nil, fmt.Errorf("pole-root derivative: pullback denominator is not certified nonzero")
	}
	deriv := ds.Mul(ps).Div(qs)
	topVar := lp.ArgPoly.Var
	if topVar == "" || topVar == z {
		return &logDerivContribution{num: NewPolyOverFieldConst(deriv), den: NewPolyOverFieldConst(rationalOne)}, nil
	}
	return &logDerivContribution{
		num: convertPolyMVToPolyOverField(deriv.Num, topVar),
		den: convertPolyMVToPolyOverField(deriv.Den, topVar),
	}, nil
}

func poleRootPolynomialCoefficientsConstant(p *PolyOverField, D *DiffOperator, field *DifferentialField) bool {
	if p == nil || D == nil {
		return false
	}
	constant := func(c *RationalFunc) bool {
		if c == nil {
			return true
		}
		if p.Var != "" && rationalFuncDependsOnVar(c, p.Var) {
			return false
		}
		// The polynomial gcd below works over the declared constant field.
		// A hidden constant involving function generators can have algebraic
		// relations not visible to that gcd, even when its derivative is zero.
		if field != nil {
			for _, ext := range field.Extensions {
				if ext != nil && ext.Var != "" && rationalFuncDependsOnVar(c, ext.Var) {
					return false
				}
			}
		}
		dc := D.DerivRationalFunc(c)
		return dc != nil && (dc.IsZero() || (field != nil && CertifyZeroInField(dc, field).Status == ZeroInFieldZero))
	}
	if !constant(p.Const) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !constant(t.Coeff) {
			return false
		}
	}
	return true
}
