package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// SubstituteToPuiseux converts f(x,y) into a Puiseux series using xSeries and ySeries.
// Truncates to maxOrder terms.
func SubstituteToPuiseux(f *AlgebraicFunction, xSeries, ySeries *PuiseuxPower, maxOrder int) (*PuiseuxPower, error) {
	if f == nil || f.Rep == nil {
		return PuiseuxFromRational(big.NewRat(0, 1), 1), nil
	}
	if xSeries == nil || ySeries == nil {
		return nil, fmt.Errorf("SubstituteToPuiseux: missing series")
	}
	acc := PuiseuxFromRational(big.NewRat(0, 1), xSeries.Ramification)
	// Constant term
	if f.Rep.Const != nil {
		cs, err := RationalFuncToPuiseux(f.Rep.Const, xSeries, maxOrder)
		if err != nil {
			return nil, err
		}
		acc = acc.Add(cs)
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		coeffSeries, err := RationalFuncToPuiseux(t.Coeff, xSeries, maxOrder)
		if err != nil {
			return nil, err
		}
		ypow := PuiseuxFromRational(big.NewRat(1, 1), ySeries.Ramification)
		for i := 0; i < t.Exp; i++ {
			ypow = ypow.Mul(ySeries, maxOrder)
		}
		acc = acc.Add(coeffSeries.Mul(ypow, maxOrder))
	}
	return acc, nil
}

// RationalFuncToPuiseux approximates r(x) by expanding numerator/denominator leading terms.
func RationalFuncToPuiseux(r *polynomial.RationalFunc, xSeries *PuiseuxPower, maxOrder int) (*PuiseuxPower, error) {
	if r == nil || r.IsZero() {
		return PuiseuxFromRational(big.NewRat(0, 1), xSeries.Ramification), nil
	}
	// Simple leading monomial approximation: (lc(num)/lc(den)) * x^{deg}
	deg := r.Num.Degree() - r.Den.Degree()
	coeff := big.NewRat(1, 1)
	if r.Num.Const != nil && r.Den.Const != nil && r.Den.Const.Sign() != 0 {
		coeff = new(big.Rat).Quo(r.Num.Const, r.Den.Const)
	}
	mon := PuiseuxFromMonomial(coeff, deg*xSeries.Ramification, 1)
	return mon, nil
}
