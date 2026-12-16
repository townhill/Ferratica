package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// PolynomialReduce implements the polynomial reduction algorithm for nonlinear monomials.
//
// Given a derivation D on k(t) and p in k[t] where t is a nonlinear monomial over k,
// it returns q, r in k[t] such that p = Dq + r, and deg(r) < delta(t), where delta(t) = deg(Dt).
//
// If p is a constant polynomial, it returns (0, p).
func PolynomialReduce(p *PolyOverField, D CustomDerivFunc) (*PolyOverField, *PolyOverField, error) {
	if D == nil {
		return nil, nil, errors.New("polynomial: derivation is nil")
	}
	// Base case: if p is nil or zero, return (0, 0)
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldZero(), nil
	}

	// If p is constant (degree 0 or less, or no variable set), we cannot determine t
	// from p, but for the reduction property, if deg(p) < delta(t), then q=0, r=p.
	// Since t is nonlinear, delta(t) >= 2. A constant has degree 0 < 2.
	if p.Degree() <= 0 {
		return NewPolyOverFieldZero(), p, nil
	}

	// Identify variable t
	tVar := p.Var
	tPoly := NewPolyOverFieldVar(tVar)

	// Compute Dt = D(t)
	Dt, err := D(tPoly)
	if err != nil {
		return nil, nil, err
	}

	// delta(t) = deg(Dt)
	deltaT := Dt.Degree()
	if deltaT < 2 {
		return nil, nil, fmt.Errorf("polynomial: PolynomialReduce requires nonlinear monomial, deg(D(t))=%d", deltaT)
	}

	// Check termination condition: deg(p) < delta(t)
	if p.Degree() < deltaT {
		return NewPolyOverFieldZero(), p, nil
	}

	// lambda(t) = lc(Dt)
	lambdaT := Dt.LeadingCoeff()
	if lambdaT.IsZero() {
		// This implies Dt is zero, which shouldn't happen for a nonlinear monomial.
		return nil, nil, errors.New("derivative of variable is zero")
	}

	// m = deg(p) - delta(t) + 1
	m := p.Degree() - deltaT + 1

	// Calculate c = lc(p) / (m * lambda(t))
	// First, compute m * lambda(t)
	mRat := big.NewRat(int64(m), 1)
	mPoly := NewRationalConst(mRat)
	denom := lambdaT.Mul(mPoly)

	if denom.IsZero() {
		return nil, nil, errors.New("division by zero in coefficient calculation")
	}

	lcP := p.LeadingCoeff()
	c := lcP.Div(denom)

	// q0 = c * t^m
	q0 := NewPolyOverFieldMonomial(tVar, c, m)

	// Compute Dq0 = D(q0)
	Dq0, err := D(q0)
	if err != nil {
		return nil, nil, err
	}

	// r0 = p - Dq0
	r0 := p.Sub(Dq0)

	// Recursively call PolynomialReduce(r0, D)
	q1, r, err := PolynomialReduce(r0, D)
	if err != nil {
		return nil, nil, err
	}

	// return (q0 + q1, r)
	q := q0.Add(q1)
	return q, r, nil
}
