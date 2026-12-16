package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

// AlgPolyMod represents a polynomial in k(x)[y] modulo a minimal polynomial m(y).
// Coeffs[i] stores the coefficient of y^i reduced modulo the modulus degree.
type AlgPolyMod struct {
	Coeffs  []*polynomial.RationalFunc
	Modulus *polynomial.PolyOverField
	Degree  int
}

// NewAlgPolyMod constructs the modular representation from an AlgebraicFunction.
// Coefficients above deg(modulus)-1 are reduced using polynomial division.
func NewAlgPolyMod(f *AlgebraicFunction) *AlgPolyMod {
	if f == nil || f.Rep == nil || f.Extension == nil {
		return nil
	}
	mod := f.Extension.MinimalPoly
	deg := mod.Degree()
	if deg <= 0 {
		return nil
	}
	coeffs := coeffsFromPoly(f.Rep, deg)
	return &AlgPolyMod{
		Coeffs:  coeffs,
		Modulus: mod,
		Degree:  deg,
	}
}

// toPoly converts the modular element back to a PolyOverField in y.
func (a *AlgPolyMod) toPoly() *polynomial.PolyOverField {
	if a == nil {
		return polynomial.NewPolyOverFieldZero()
	}
	varName := a.Modulus.Var
	res := polynomial.NewPolyOverFieldZero()
	for exp, coeff := range a.Coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		res = res.Add(polynomial.NewPolyOverFieldMonomial(varName, coeff, exp))
	}
	return res
}

func coeffsFromPoly(p *polynomial.PolyOverField, deg int) []*polynomial.RationalFunc {
	coeffs := make([]*polynomial.RationalFunc, deg)
	zero := polynomial.NewRationalZero()
	for i := range coeffs {
		coeffs[i] = zero
	}
	if p == nil || p.IsZero() {
		return coeffs
	}
	if p.Const != nil {
		coeffs[0] = p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < deg {
			coeffs[t.Exp] = t.Coeff
		}
	}
	return coeffs
}

// normalize trims or pads coefficients to the modulus degree.
func (a *AlgPolyMod) normalize() {
	if a == nil {
		return
	}
	if len(a.Coeffs) < a.Degree {
		zero := polynomial.NewRationalZero()
		for len(a.Coeffs) < a.Degree {
			a.Coeffs = append(a.Coeffs, zero)
		}
	} else if len(a.Coeffs) > a.Degree {
		a.Coeffs = a.Coeffs[:a.Degree]
	}
}

// Mul multiplies two modular polynomials and reduces modulo the modulus.
func (a *AlgPolyMod) Mul(b *AlgPolyMod) *AlgPolyMod {
	if a == nil || b == nil {
		return nil
	}
	if a.Degree != b.Degree || a.Modulus != b.Modulus {
		panic("AlgPolyMod.Mul: incompatible moduli")
	}
	deg := a.Degree
	zero := polynomial.NewRationalZero()
	prodCoeffs := make([]*polynomial.RationalFunc, len(a.Coeffs)+len(b.Coeffs)-1)
	for i := range prodCoeffs {
		prodCoeffs[i] = zero
	}
	for i, ac := range a.Coeffs {
		if ac == nil || ac.IsZero() {
			continue
		}
		for j, bc := range b.Coeffs {
			if bc == nil || bc.IsZero() {
				continue
			}
			idx := i + j
			prodCoeffs[idx] = prodCoeffs[idx].Add(ac.Mul(bc))
		}
	}

	varName := a.Modulus.Var
	prodPoly := polynomial.NewPolyOverFieldZero()
	for exp, coeff := range prodCoeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		prodPoly = prodPoly.Add(polynomial.NewPolyOverFieldMonomial(varName, coeff, exp))
	}
	_, rem, err := polynomial.PolyDivide(prodPoly, a.Modulus)
	if err != nil {
		panic(fmt.Sprintf("AlgPolyMod.Mul: division failed: %v", err))
	}
	res := &AlgPolyMod{
		Coeffs:  coeffsFromPoly(rem, deg),
		Modulus: a.Modulus,
		Degree:  deg,
	}
	res.normalize()
	return res
}

// Inv computes the multiplicative inverse modulo the modulus, if it exists.
func (a *AlgPolyMod) Inv() (*AlgPolyMod, error) {
	if a == nil {
		return nil, fmt.Errorf("AlgPolyMod.Inv: nil receiver")
	}
	polyA := a.toPoly()
	invPoly, err := polynomial.PolyModInverse(polyA, a.Modulus)
	if err != nil {
		return nil, err
	}
	res := &AlgPolyMod{
		Coeffs:  coeffsFromPoly(invPoly, a.Degree),
		Modulus: a.Modulus,
		Degree:  a.Degree,
	}
	res.normalize()
	return res, nil
}

// Pow computes a^n with n >= 0 via binary exponentiation.
func (a *AlgPolyMod) Pow(n int) *AlgPolyMod {
	if a == nil {
		return nil
	}
	if n < 0 {
		return nil
	}
	one := make([]*polynomial.RationalFunc, a.Degree)
	for i := range one {
		one[i] = polynomial.NewRationalZero()
	}
	one[0] = polynomial.NewRationalOne()
	result := &AlgPolyMod{Coeffs: one, Modulus: a.Modulus, Degree: a.Degree}
	base := a
	exp := n
	for exp > 0 {
		if exp&1 == 1 {
			result = result.Mul(base)
		}
		exp >>= 1
		if exp > 0 {
			base = base.Mul(base)
		}
	}
	return result
}
