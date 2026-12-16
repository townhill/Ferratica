// polynomial/discriminant.go

package polynomial

import (
	"fmt"
)

// ComputeDiscriminant computes the discriminant of P(x,y) with respect to y.
// P is represented as a PolyOverField in y (where coefficients are in k(x)).
//
// Formula: Disc_y(P) = (-1)^(n(n-1)/2) * Res_y(P, ∂P/∂y) / lc_y(P)
func ComputeDiscriminant(P *PolyOverField) (*RationalFunc, error) {
	n := P.Degree()
	if n <= 0 {
		return NewRationalOne(), nil
	}

	// 1. Compute derivative ∂P/∂y
	dPdy, err := P.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("discriminant: differentiation failed: %w", err)
	}

	// 2. Compute Resultant Res_y(P, ∂P/∂y)
	// Resultant should be available in subresultant.go
	resPoly, err := Resultant(P, dPdy)
	if err != nil {
		return nil, fmt.Errorf("discriminant: resultant failed: %w", err)
	}

	// Extract the RationalFunc from the constant polynomial
	if resPoly.Degree() > 0 {
		return nil, fmt.Errorf("discriminant: resultant degree > 0, expected constant in y")
	}

	resultant := resPoly.Const
	if resultant == nil {
		resultant = NewRationalZero()
	}

	// 3. Apply sign correction: (-1)^(n(n-1)/2)
	sign := 1
	exponent := (n * (n - 1)) / 2
	if exponent%2 != 0 {
		sign = -1
	}

	// 4. Divide by leading coefficient lc_y(P)
	lc := P.LeadingCoeff()
	if lc.IsZero() {
		return nil, fmt.Errorf("discriminant: leading coefficient is zero")
	}

	// Disc = sign * Resultant / lc
	res := resultant
	if sign == -1 {
		res = res.Neg()
	}

	finalDisc := res.Div(lc)

	return finalDisc, nil
}
