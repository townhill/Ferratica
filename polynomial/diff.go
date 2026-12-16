package polynomial

import "math/big"

// DiffOperator defines a derivation on the polynomial ring. It maps each
// variable name to its derivative as a rational function. Missing variables
// default to zero.
type DiffOperator struct {
	VarDeriv map[string]*RationalFunc

	// ConstantVars are symbolic parameters where D(param) = 0.
	// This enables expressions like x^n where n is a parameter constant.
	// Variables in this set are treated as elements of the constant field ℚ(params).
	ConstantVars map[string]bool
}

// Clone creates a deep copy of the DiffOperator.
func (D *DiffOperator) Clone() *DiffOperator {
	if D == nil {
		return nil
	}
	newD := &DiffOperator{
		VarDeriv:     make(map[string]*RationalFunc, len(D.VarDeriv)),
		ConstantVars: make(map[string]bool, len(D.ConstantVars)),
	}
	for k, v := range D.VarDeriv {
		newD.VarDeriv[k] = v // RationalFunc is immutable, shallow copy is fine
	}
	for k, v := range D.ConstantVars {
		newD.ConstantVars[k] = v
	}
	return newD
}

// newPolyVarExp returns v^exp (exp >= 0) as a PolyMV; exp <= 0 returns 1.
func newPolyVarExp(v string, exp int) *PolyMV {
	if exp <= 0 {
		return newPolyOneDetached()
	}
	return &PolyMV{
		Var:  v,
		Head: newTermMV(newPolyOneDetached(), exp, nil),
	}
}

// DerivPolyMV differentiates a multivariate polynomial under D, returning a
// rational function since D(x_i) can itself be rational.
func (D *DiffOperator) DerivPolyMV(p *PolyMV) *RationalFunc {
	if d, ok := D.derivOverCommonDenominator(p, polyOne); ok {
		return d
	}
	return D.termwiseDerivPolyMV(p)
}

// DerivRationalFunc applies the quotient rule: D(P/Q) = (D(P)Q - P D(Q))/Q^2.
func (D *DiffOperator) DerivRationalFunc(r *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}
	if d, ok := D.derivOverCommonDenominator(r.Num, r.Den); ok {
		return d
	}
	return D.termwiseDerivRationalFunc(r)
}

// termwiseDerivPolyMV accumulates D(p) term by term.
func (D *DiffOperator) termwiseDerivPolyMV(p *PolyMV) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}
	if p.Var == "" {
		return rationalZero
	}
	result := rationalZero
	varName := p.Var
	for t := p.Head; t != nil; t = t.Next {
		dCoeff := D.termwiseDerivPolyMV(t.Coeff)
		varPow := newPolyVarExp(varName, t.Exp)
		term1 := dCoeff.Mul(NewRationalFunc(varPow, polyOne))
		term2 := rationalZero
		if t.Exp > 0 {
			varDeriv := rationalZero
			if D != nil && D.VarDeriv != nil {
				if rf, ok := D.VarDeriv[varName]; ok {
					varDeriv = rf
				}
			}
			if varDeriv != nil && !varDeriv.IsZero() {
				powMinusOne := newPolyVarExp(varName, t.Exp-1)
				polyTerm := t.Coeff.Mul(powMinusOne)
				rfTerm := NewRationalFunc(polyTerm, polyOne)
				prod := varDeriv.Mul(rfTerm)
				expRat := big.NewRat(int64(t.Exp), 1)
				term2 = prod.Mul(NewRationalConst(expRat))
			}
		}
		result = result.Add(term1).Add(term2)
	}
	return result
}

// termwiseDerivRationalFunc applies the quotient rule to the term-by-term derivatives.
func (D *DiffOperator) termwiseDerivRationalFunc(r *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}
	if r.Num.Var == "" && r.Num.Head == nil && r.Den.Var == "" && r.Den.Head == nil {
		return rationalZero
	}
	dNum := D.termwiseDerivPolyMV(r.Num)
	dDen := D.termwiseDerivPolyMV(r.Den)
	term1 := dNum.Mul(NewRationalFunc(r.Den, polyOne))
	term2 := dDen.Mul(NewRationalFunc(r.Num, polyOne))
	num := term1.Sub(term2)
	denSquared := r.Den.Mul(r.Den)
	return num.Div(NewRationalFunc(denSquared, polyOne))
}

// DerivPolyOverField differentiates a polynomial over the field using the
// chain rule: differentiate coefficients with D and apply D(t) * dp/dt.
func (D *DiffOperator) DerivPolyOverField(p *PolyOverField) (*PolyOverField, error) {
	pNorm := normalizePolyOverFieldInput(p)
	if pNorm.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	varName := pNorm.Var
	kd := NewPolyOverFieldZero()
	for t := pNorm.Head; t != nil; t = t.Next {
		dCoeff := D.DerivRationalFunc(t.Coeff)
		mon := NewPolyOverFieldMonomial(varName, dCoeff, t.Exp)
		kd = kd.Add(mon)
	}
	if pNorm.Const != nil {
		dConst := D.DerivRationalFunc(pNorm.Const)
		kd = kd.Add(NewPolyOverFieldConst(dConst))
	}
	dpdt, err := pNorm.Differentiate()
	if err != nil {
		return nil, err
	}
	dt := rationalZero
	if D != nil && D.VarDeriv != nil {
		if rf, ok := D.VarDeriv[varName]; ok {
			dt = rf
		}
	}
	chainTerm := NewPolyOverFieldZero()
	if dt != nil && !dt.IsZero() && !dpdt.IsZero() {
		// Convert the RationalFunc dt to a PolyOverField
		// dt may be a polynomial in the same variable (e.g., Dt = η*t for hyperexponential)
		dtPoly := RationalFuncToPolyOverField(dt, varName)
		chainTerm = dpdt.Mul(dtPoly)
	}
	return kd.Add(chainTerm), nil
}
