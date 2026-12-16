package polynomial

import (
	"fmt"
	"math"
	"math/big"
)

// Differentiate computes the formal derivative of a polynomial with respect
// to its main variable.
func (p *PolyOverField) Differentiate() (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() || p.Degree() <= 0 {
		// Derivative of a constant is zero.
		return NewPolyOverFieldZero(), nil
	}

	// The new polynomial will have the same variable.
	varName := p.Var
	// Create a fresh zero PolyOverField to avoid global state issues
	result := &PolyOverField{
		Var:   varName,
		Head:  nil,
		Const: NewRationalZero(),
	}

	// Iterate through the terms of the original polynomial.
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == 0 {
			// This shouldn't happen for terms in Head, but as a safeguard.
			continue
		}

		// Apply the power rule: d/dx (c * x^n) = (c*n) * x^(n-1)
		// New coefficient is original coefficient * exponent.
		expRat := big.NewRat(int64(t.Exp), 1)
		newCoeff := t.Coeff.Mul(NewRationalConst(expRat))

		// New exponent is original exponent - 1.
		newExp := t.Exp - 1

		// Create the new term and add it to the result.
		newTerm := NewPolyOverFieldMonomial(varName, newCoeff, newExp)
		if result.IsZero() {
			result = newTerm
		} else {
			result = result.Add(newTerm)
		}
	}

	return result, nil
}

// ValuationAtInfinity computes the valuation at infinity (nu_infinity) for a
// polynomial over the field.
//
// For a polynomial p in k[t], nu_infinity(p) = -deg(p).
// For the zero polynomial, we return +infinity (represented as math.MaxInt).
//
// This corresponds to the order of vanishing at infinity: a polynomial of
// degree n behaves like t^n as t -> infinity, so its "order" at infinity is -n.
func (p *PolyOverField) ValuationAtInfinity() int {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return math.MaxInt // +infinity for zero
	}
	return -p.Degree()
}

// RationalFuncValuationAtInfinity computes the valuation at infinity for a
// rational function represented as numerator/denominator polynomials.
//
// For f = num/den, nu_infinity(f) = deg(den) - deg(num).
//
// If num is zero, returns +infinity (math.MaxInt).
// If den is zero, this is undefined (returns math.MinInt as error indicator).
func RationalFuncValuationAtInfinity(num, den *PolyOverField) int {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)

	if den.IsZero() {
		return math.MinInt // undefined (division by zero)
	}
	if num.IsZero() {
		return math.MaxInt // +infinity
	}

	return den.Degree() - num.Degree()
}

// ValueAtInfinity computes Bronstein's π∞ map for a rational function f:
//
//	f = a/b,  a,b in K[t]
//	- if f = 0, return 0
//	- if deg(b) > deg(a), return 0
//	- otherwise return lc(a)/lc(b)
//
// This helper is for RationalFunc in PolyMV form.
func ValueAtInfinity(f *RationalFunc) (*RationalFunc, error) {
	if f == nil || f.IsZero() {
		return rationalZero, nil
	}
	if f.Den == nil || f.Den.IsZero() {
		return nil, fmt.Errorf("ValueAtInfinity: zero denominator")
	}
	num := f.Num
	den := f.Den
	if num == nil || num.IsZero() {
		return rationalZero, nil
	}
	if den.Degree() > num.Degree() {
		return rationalZero, nil
	}
	lcDen := den.LeadingCoeff()
	if lcDen == nil || lcDen.IsZero() {
		return nil, fmt.Errorf("ValueAtInfinity: denominator leading coefficient is zero")
	}
	return NewRationalFunc(num.LeadingCoeff(), lcDen).Simplify(), nil
}

// ValueAtInfinityPolyOverField computes π∞ for a ratio a/b with a,b in K[t]
// represented in PolyOverField form.
func ValueAtInfinityPolyOverField(a, b *PolyOverField) (*RationalFunc, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)

	if b.IsZero() {
		return nil, fmt.Errorf("ValueAtInfinityPolyOverField: zero denominator")
	}
	if a.IsZero() {
		return rationalZero, nil
	}
	if b.Degree() > a.Degree() {
		return rationalZero, nil
	}
	lcB := b.LeadingCoeff()
	if lcB == nil || lcB.IsZero() {
		return nil, fmt.Errorf("ValueAtInfinityPolyOverField: denominator leading coefficient is zero")
	}
	return a.LeadingCoeff().Div(lcB).Simplify(), nil
}

// Differentiate computes the derivative of a PolyMV with respect to its main variable.
// It assumes the polynomial is univariate in that variable (coefficients are constant w.r.t that variable).
// If the polynomial is multivariate, this computes the partial derivative w.r.t p.Var,
// assuming coefficients do not depend on p.Var.
func (p *PolyMV) Differentiate() *PolyMV {
	if p.IsZero() || p.Const != nil {
		return NewPolyZero()
	}

	res := NewPolyZero()
	x := NewPolyVar(p.Var)

	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == 0 {
			continue
		}
		// d/dx (c * x^n) = c * n * x^(n-1)
		// We assume c (t.Coeff) does not depend on x.
		// If t.Coeff DOES depend on x (nested PolyMV?), that would be complex.
		// But PolyMV canonical form usually orders variables.
		// If p.Var is the main variable, coefficients are in "lesser" variables.

		n := big.NewRat(int64(t.Exp), 1)
		nPoly := NewPolyConst(n)

		// term = coeff * n * x^(n-1)
		term := t.Coeff.Mul(nPoly)

		// x^(n-1)
		powX := NewPolyConst(big.NewRat(1, 1))
		for k := 0; k < t.Exp-1; k++ {
			powX = powX.Mul(x)
		}

		term = term.Mul(powX)
		res = res.Add(term)
	}
	return res
}

// Differentiate computes the derivative of a RationalFunc.
// It assumes the function is univariate in the variable of Num/Den.
func (r *RationalFunc) Differentiate() *RationalFunc {
	if r.IsZero() {
		return NewRationalZero()
	}
	if r.IsConstant() {
		return NewRationalZero()
	}

	// (u/v)' = (u'v - uv') / v^2
	u := r.Num
	v := r.Den

	du := u.Differentiate()
	dv := v.Differentiate()

	// u'v
	term1 := NewRationalFunc(du, NewPolyConst(big.NewRat(1, 1))).Mul(NewRationalFunc(v, NewPolyConst(big.NewRat(1, 1))))
	// uv'
	term2 := NewRationalFunc(u, NewPolyConst(big.NewRat(1, 1))).Mul(NewRationalFunc(dv, NewPolyConst(big.NewRat(1, 1))))

	num := term1.Sub(term2)
	den := NewRationalFunc(v, NewPolyConst(big.NewRat(1, 1))).Mul(NewRationalFunc(v, NewPolyConst(big.NewRat(1, 1))))

	return num.Div(den)
}
