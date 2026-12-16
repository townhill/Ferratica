package polynomial

import (
	"fmt"
	"math/big"
)

// This file implements trace-based verification for Rothstein–Trager log parts with
// CoeffPoly degree >= 3 (and is also usable for any degree >= 2).
//
// For a LogPart with CoeffPoly s(z) (irreducible) and ArgPoly v(x,z), we need:
//
//   Σ_{α: s(α)=0} α * D(v(x,α)) / v(x,α)
//
// This is the field trace:
//
//   Tr_{K(z)/K}( z * D(v)/v )
//
// where K is the base differential field (e.g., Q(x)), z is the class of the
// indeterminate modulo s(z), and D treats z as constant.

func differentiateHighDegreeLogPartByTrace(lp LogPart, D *DiffOperator, zVar string) (*logDerivContribution, error) {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return nil, fmt.Errorf("nil CoeffPoly/ArgPoly")
	}
	if D == nil {
		return nil, fmt.Errorf("nil DiffOperator")
	}

	deg := lp.CoeffPoly.Degree()
	if deg < 2 {
		return nil, fmt.Errorf("trace method requires degree >= 2, got %d", deg)
	}

	// Ensure modulus uses the same z variable name as ArgPoly.
	mod := lp.CoeffPoly
	if zVar != "" && mod.Var != "" && mod.Var != zVar {
		mod = clonePolyOverFieldWithVar(mod, zVar)
	}

	// Make modulus monic for stable reduction / Newton sums.
	modMonic, _, err := PolyMonic(mod)
	if err != nil {
		return nil, fmt.Errorf("make CoeffPoly monic failed: %w", err)
	}

	// Convert ArgPoly and D(ArgPoly) into polynomials in z with coefficients in K (which may include x).
	argZ, err := polyOverFieldToZElement(lp.ArgPoly, zVar, modMonic)
	if err != nil {
		return nil, fmt.Errorf("convert ArgPoly to z-element failed: %w", err)
	}
	if argZ == nil || argZ.IsZero() {
		return nil, fmt.Errorf("log argument reduced to zero in the residue field")
	}

	dArg, err := D.DerivPolyOverField(lp.ArgPoly)
	if err != nil {
		return nil, fmt.Errorf("D(ArgPoly) failed: %w", err)
	}
	dArgZ, err := polyOverFieldToZElement(dArg, zVar, modMonic)
	if err != nil {
		return nil, fmt.Errorf("convert D(ArgPoly) to z-element failed: %w", err)
	}

	// Compute u = z * D(arg) / arg in K(x)[z]/(modMonic).
	zPoly := NewPolyOverFieldVar(modMonic.Var)
	invArg, err := PolyModInverse(argZ, modMonic)
	if err != nil {
		return nil, fmt.Errorf("invert ArgPoly in residue field failed: %w", err)
	}
	u := zPoly.Mul(dArgZ).Mul(invArg)
	u, err = polyReduceMod(u, modMonic)
	if err != nil {
		return nil, fmt.Errorf("reduce u modulo CoeffPoly failed: %w", err)
	}

	traceRF, err := traceOfZElement(u, modMonic)
	if err != nil {
		return nil, fmt.Errorf("trace computation failed: %w", err)
	}

	// IMPORTANT: return traceRF as an explicit numerator/denominator in the integration
	// variable, not as a single RationalFunc coefficient. Our RationalFunc simplifier
	// does not cancel general polynomial factors (only monomial/constant gcd), so keeping
	// the denominator as a PolyOverField is necessary for exact verification by
	// cross-multiplication.
	//
	// Use the ArgPoly's main variable as the field variable for the returned fraction.
	topVar := lp.ArgPoly.Var
	if topVar == "" {
		// Degenerate case: argument doesn't depend on an integration variable.
		return &logDerivContribution{
			num: NewPolyOverFieldConst(traceRF),
			den: NewPolyOverFieldConst(rationalOne),
		}, nil
	}

	numPOF := convertPolyMVToPolyOverField(traceRF.Num, topVar)
	denPOF := convertPolyMVToPolyOverField(traceRF.Den, topVar)
	return &logDerivContribution{num: numPOF, den: denPOF}, nil
}

func clonePolyOverFieldWithVar(p *PolyOverField, newVar string) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return NewPolyOverFieldZero()
	}
	out := &PolyOverField{
		Var:   newVar,
		Const: p.Const,
	}
	var head, tail *TermOverField
	for t := p.Head; t != nil; t = t.Next {
		nt := &TermOverField{Coeff: t.Coeff, Exp: t.Exp}
		if head == nil {
			head, tail = nt, nt
		} else {
			tail.Next = nt
			tail = nt
		}
	}
	out.Head = head
	return out
}

// polyReduceMod returns p mod mod (remainder on division in the main variable).
func polyReduceMod(p, mod *PolyOverField) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	mod = normalizePolyOverFieldInput(mod)
	if mod.IsZero() {
		return nil, fmt.Errorf("zero modulus")
	}
	if p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	_, rem, err := PolyDivide(p, mod)
	if err != nil {
		return nil, err
	}
	return rem, nil
}

// polyOverFieldToZElement converts a PolyOverField p (in some main variable like x)
// into an element of K[z]/(mod) represented as a polynomial in z (degree < deg(mod)),
// where coefficients are RationalFuncs in the remaining variables (including x).
func polyOverFieldToZElement(p *PolyOverField, zVar string, modMonic *PolyOverField) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	modMonic = normalizePolyOverFieldInput(modMonic)
	if p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if modMonic.IsZero() {
		return nil, fmt.Errorf("nil/zero modulus")
	}
	if modMonic.Var == "" {
		return nil, fmt.Errorf("modulus has empty variable")
	}
	if zVar == "" {
		zVar = modMonic.Var
	}

	// Constant polynomial in p.Var: just convert its coefficient.
	if p.Var == "" {
		return rationalFuncToZElement(p.Const, zVar, modMonic)
	}

	acc := NewPolyOverFieldZero()

	// Constant term (x^0)
	if p.Const != nil && !p.Const.IsZero() {
		c0, err := rationalFuncToZElement(p.Const, zVar, modMonic)
		if err != nil {
			return nil, err
		}
		acc = acc.Add(c0)
	}

	// Each term: coeff(x) * (p.Var^exp)
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		ci, err := rationalFuncToZElement(t.Coeff, zVar, modMonic)
		if err != nil {
			return nil, err
		}
		if t.Exp > 0 {
			scalar := NewRationalFunc(newPolyVarExp(p.Var, t.Exp), polyOne)
			ci = scalePolyOverField(ci, scalar)
		}
		acc = acc.Add(ci)
	}

	// Ensure reduced modulo modMonic.
	return polyReduceMod(acc, modMonic)
}

// rationalFuncToZElement maps a RationalFunc into K[z]/(mod) by reducing its
// numerator/denominator polynomials in z and inverting the denominator modulo mod.
func rationalFuncToZElement(r *RationalFunc, zVar string, modMonic *PolyOverField) (*PolyOverField, error) {
	if r == nil || r.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if zVar == "" {
		zVar = modMonic.Var
	}
	if !rationalFuncDependsOnVar(r, zVar) {
		// Scalar in the base field.
		return NewPolyOverFieldConst(r), nil
	}

	numZ, err := polyMVToZPoly(r.Num, zVar)
	if err != nil {
		return nil, err
	}
	denZ, err := polyMVToZPoly(r.Den, zVar)
	if err != nil {
		return nil, err
	}

	numZ, err = polyReduceMod(numZ, modMonic)
	if err != nil {
		return nil, err
	}
	denZ, err = polyReduceMod(denZ, modMonic)
	if err != nil {
		return nil, err
	}
	if denZ.IsZero() {
		return nil, fmt.Errorf("denominator reduces to zero modulo CoeffPoly")
	}

	denInv, err := PolyModInverse(denZ, modMonic)
	if err != nil {
		return nil, err
	}

	elem := numZ.Mul(denInv)
	return polyReduceMod(elem, modMonic)
}

// polyMVToZPoly collects a multivariate PolyMV as a univariate PolyOverField in zVar,
// treating all other variables as coefficients (inside RationalFunc coefficients).
func polyMVToZPoly(p *PolyMV, zVar string) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if p.Var == "" {
		if p.Const == nil || p.Const.Sign() == 0 {
			return NewPolyOverFieldZero(), nil
		}
		return NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Set(p.Const))), nil
	}

	// res = const + Σ coeff * (var^exp)
	res := NewPolyOverFieldZero()
	if p.Const != nil && p.Const.Sign() != 0 {
		res = res.Add(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Set(p.Const))))
	}

	// varPoly is either z, or a scalar coefficient (other variables).
	varPoly := NewPolyOverFieldZero()
	if p.Var == zVar {
		varPoly = NewPolyOverFieldVar(zVar)
	} else {
		varPoly = NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(p.Var), polyOne))
	}

	for t := p.Head; t != nil; t = t.Next {
		coeffPoly, err := polyMVToZPoly(t.Coeff, zVar)
		if err != nil {
			return nil, err
		}
		pow := PolyPow(varPoly, t.Exp)
		res = res.Add(coeffPoly.Mul(pow))
	}

	return res, nil
}

// traceOfZElement computes Tr_{K(z)/K}(elem) where elem is represented as a polynomial
// in z of degree < deg(modMonic), and modMonic is monic.
func traceOfZElement(elem, modMonic *PolyOverField) (*RationalFunc, error) {
	elem = normalizePolyOverFieldInput(elem)
	modMonic = normalizePolyOverFieldInput(modMonic)
	if modMonic.IsZero() || modMonic.Degree() <= 0 {
		return nil, fmt.Errorf("invalid modulus")
	}
	n := modMonic.Degree()

	// Precompute Tr(z^k) for k=0..n-1 using Newton sums.
	trPows, err := tracePowersFromMonic(modMonic)
	if err != nil {
		return nil, err
	}
	if len(trPows) != n {
		return nil, fmt.Errorf("trace powers length mismatch")
	}

	// trace(elem) = Σ c_k * Tr(z^k)
	trace := rationalZero

	// Constant term
	if elem.Const != nil && !elem.Const.IsZero() {
		trace = trace.Add(elem.Const.Mul(trPows[0]))
	}

	for t := elem.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp >= n {
			return nil, fmt.Errorf("z exponent %d out of range for degree-%d modulus", t.Exp, n)
		}
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		trace = trace.Add(t.Coeff.Mul(trPows[t.Exp]))
	}

	return trace.Simplify(), nil
}

// tracePowersFromMonic returns Tr(z^k) for k=0..n-1 where n=deg(modMonic) and modMonic is monic:
//
//	modMonic(z) = z^n + a_{n-1} z^{n-1} + ... + a_0
//
// Uses Newton identities to compute power sums s_k = Σ α_i^k, and Tr(z^k) = s_k.
func tracePowersFromMonic(modMonic *PolyOverField) ([]*RationalFunc, error) {
	modMonic = normalizePolyOverFieldInput(modMonic)
	n := modMonic.Degree()
	if n <= 0 {
		return nil, fmt.Errorf("invalid degree %d", n)
	}
	// Verify monic.
	if lc := modMonic.LeadingCoeff(); lc == nil || !lc.IsOne() {
		return nil, fmt.Errorf("modulus is not monic")
	}

	// a[i] = coefficient of z^i for i=0..n-1
	a := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		a[i] = rationalZero
	}
	if modMonic.Const != nil {
		a[0] = modMonic.Const
	}
	for t := modMonic.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp < n {
			a[t.Exp] = rfOrZero(t.Coeff)
		}
	}

	s := make([]*RationalFunc, n)
	// s0 = n
	s[0] = NewRationalConst(big.NewRat(int64(n), 1))

	// For m=1..n-1:
	// s_m + a_{n-1}s_{m-1} + ... + a_{n-m+1}s_1 + m a_{n-m} = 0
	for m := 1; m < n; m++ {
		sum := rationalZero
		for j := 1; j <= m-1; j++ {
			sum = sum.Add(a[n-j].Mul(s[m-j]))
		}
		mRF := NewRationalConst(big.NewRat(int64(m), 1))
		sum = sum.Add(mRF.Mul(a[n-m]))
		s[m] = sum.Neg()
	}

	return s, nil
}
