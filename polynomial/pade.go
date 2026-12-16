package polynomial

import (
	"fmt"
)

// PadeApproximationResult stores the outcome of a (k, n-k)-Pade problem
// modulo x^n for a truncated series.
type PadeApproximationResult struct {
	Solvable bool

	Numerator   *PolyOverField
	Denominator *PolyOverField

	TruncatedSeries *PolyOverField
}

// PadeApproximationFromSeries computes a (k, n-k)-Pade approximant from the
// first n coefficients of a formal power series.
//
// The returned denominator is normalized to constant term 1 (standard Padé
// convention) when solvable.
func PadeApproximationFromSeries(coeffs []*RationalFunc, n, k int, varName string) (*PadeApproximationResult, error) {
	if n <= 0 {
		return nil, fmt.Errorf("pade: n must be positive")
	}
	if len(coeffs) < n {
		return nil, fmt.Errorf("pade: need at least %d coefficients, got %d", n, len(coeffs))
	}
	if varName == "" {
		return nil, fmt.Errorf("pade: variable must be non-empty")
	}
	g := NewPolyOverFieldZero()
	for i := 0; i < n; i++ {
		ci := coeffs[i]
		if ci == nil || ci.IsZero() {
			continue
		}
		if i == 0 {
			g = g.Add(NewPolyOverFieldConst(ci))
			continue
		}
		g = g.Add(NewPolyOverFieldMonomial(varName, ci, i))
	}
	return PadeApproximationFromPolynomial(g, n, k, varName)
}

// PadeApproximationFromPolynomial solves the (k, n-k)-Padé problem for a
// truncated series polynomial g modulo x^n.
func PadeApproximationFromPolynomial(g *PolyOverField, n, k int, varName string) (*PadeApproximationResult, error) {
	if n <= 0 {
		return nil, fmt.Errorf("pade: n must be positive")
	}
	if k < 0 || k > n {
		return nil, fmt.Errorf("pade: k=%d out of range [0,%d]", k, n)
	}
	if varName == "" {
		return nil, fmt.Errorf("pade: variable must be non-empty")
	}

	g = normalizePolyOverFieldInput(g)
	g = polyTruncateXk(g, n, varName)
	modulus := NewPolyOverFieldMonomial(varName, rationalOne, n)

	rec, err := RationalFunctionReconstruction(g, modulus, k)
	if err != nil {
		return nil, err
	}
	out := &PadeApproximationResult{
		Solvable:        false,
		Numerator:       nil,
		Denominator:     nil,
		TruncatedSeries: g,
	}
	if rec == nil || !rec.Solvable || rec.Numerator == nil || rec.Denominator == nil {
		return out, nil
	}

	// For Padé we normalize by t(0)=1 (not by leading coefficient).
	t0 := rec.Denominator.Const
	if t0 == nil || t0.IsZero() {
		return out, nil
	}
	scale := NewPolyOverFieldConst(t0.Inv())
	num := rec.Numerator.Mul(scale)
	den := rec.Denominator.Mul(scale)
	if den.Const == nil || !den.Const.Simplify().IsOne() {
		return out, nil
	}

	// Final congruence check modulo x^n.
	_, rem, err := PolyDivide(num.Sub(den.Mul(g)), modulus)
	if err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		return out, nil
	}

	out.Solvable = true
	out.Numerator = normalizePolyOverFieldInput(num)
	out.Denominator = normalizePolyOverFieldInput(den)
	return out, nil
}
