package polynomial

import (
	"fmt"
	"math/big"
)

// ComposeModXk computes g(h) modulo x^k in Q(x)-coefficient polynomial arithmetic.
//
// This is the power-series composition primitive behind MCA 12.20 use-cases.
func ComposeModXk(g, h *PolyOverField, k int, varName string) (*PolyOverField, error) {
	if g == nil || h == nil {
		return nil, fmt.Errorf("compose mod x^k: inputs must be non-nil")
	}
	if k <= 0 {
		return nil, fmt.Errorf("compose mod x^k: k must be positive")
	}
	g = normalizePolyOverFieldInput(g)
	h = normalizePolyOverFieldInput(h)
	// g(h) is a polynomial in h's variable, and "mod x^k" truncates in that variable. g's own
	// variable is the one h is substituted for, so it is not the result variable; defaulting to it
	// relabelled h's variable and then multiplied two different variables as if they were one
	// (Ferratica-suq03).
	if varName == "" {
		if h.Var != "" {
			varName = h.Var
		} else if g.Var != "" {
			varName = g.Var
		} else {
			varName = "x"
		}
	}
	if h.Var != "" && h.Var != varName {
		return nil, fmt.Errorf("compose mod x^k: h is a polynomial in %q but the truncation variable is %q", h.Var, varName)
	}

	acc := NewPolyOverFieldZero()
	for i := g.Degree(); i >= 0; i-- {
		acc = polyTruncateXk(acc.Mul(h), k, varName)
		coeff := polyOverFieldCoeffAt(g, i)
		if coeff != nil && !coeff.IsZero() {
			acc = polyTruncateXk(acc.Add(NewPolyOverFieldConst(coeff)), k, varName)
		}
	}
	return polyTruncateXk(acc, k, varName), nil
}

// ComposeModXkModP computes g(h) modulo x^k over F_p.
func ComposeModXkModP(g, h *PolyModP, k int) (*PolyModP, error) {
	if g == nil || h == nil {
		return nil, fmt.Errorf("compose mod x^k mod p: inputs must be non-nil")
	}
	if k <= 0 {
		return nil, fmt.Errorf("compose mod x^k mod p: k must be positive")
	}
	if g.P.Cmp(h.P) != 0 {
		return nil, fmt.Errorf("compose mod x^k mod p: modulus mismatch")
	}
	modulus := polyModPMonomialXk(k, g.P)
	res, err := FastModularCompositionModP(g, h, modulus)
	if err != nil {
		return nil, err
	}
	return polyModPTruncateXk(res, k), nil
}

func polyModPMonomialXk(k int, p *big.Int) *PolyModP {
	coeffs := make([]*big.Int, k+1)
	for i := 0; i <= k; i++ {
		coeffs[i] = big.NewInt(0)
	}
	coeffs[k] = big.NewInt(1)
	return NewPolyModP(coeffs, p)
}
