package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// PolyModP represents a polynomial over the finite field Z_p.
// Coefficients are stored in increasing order of degree (index i is coeff of x^i).
// p is the modulus (prime).
type PolyModP struct {
	Coeffs []*big.Int
	P      *big.Int
}

// NewPolyModP creates a new polynomial over Z_p.
func NewPolyModP(coeffs []*big.Int, p *big.Int) *PolyModP {
	poly := &PolyModP{
		Coeffs: make([]*big.Int, len(coeffs)),
		P:      new(big.Int).Set(p),
	}
	for i, c := range coeffs {
		if c == nil {
			poly.Coeffs[i] = big.NewInt(0)
		} else {
			poly.Coeffs[i] = new(big.Int).Mod(c, p)
		}
	}
	poly.normalize()
	return poly
}

// normalize removes trailing zero coefficients.
func (f *PolyModP) normalize() {
	for len(f.Coeffs) > 0 && f.Coeffs[len(f.Coeffs)-1].Sign() == 0 {
		f.Coeffs = f.Coeffs[:len(f.Coeffs)-1]
	}
}

// Degree returns the degree of the polynomial. Returns -1 for the zero polynomial.
func (f *PolyModP) Degree() int {
	if len(f.Coeffs) == 0 {
		return -1
	}
	return len(f.Coeffs) - 1
}

// IsZero returns true if f is the zero polynomial.
func (f *PolyModP) IsZero() bool {
	return len(f.Coeffs) == 0
}

// IsOne returns true if f is the constant polynomial 1.
func (f *PolyModP) IsOne() bool {
	return len(f.Coeffs) == 1 && f.Coeffs[0].Cmp(big.NewInt(1)) == 0
}

// LeadingCoeff returns the leading coefficient. Returns 0 for zero polynomial.
func (f *PolyModP) LeadingCoeff() *big.Int {
	if f.IsZero() {
		return big.NewInt(0)
	}
	return new(big.Int).Set(f.Coeffs[len(f.Coeffs)-1])
}

// Add computes f + g.
func (f *PolyModP) Add(g *PolyModP) (*PolyModP, error) {
	if f.P.Cmp(g.P) != 0 {
		return nil, errors.New("moduli mismatch")
	}
	n := len(f.Coeffs)
	if len(g.Coeffs) > n {
		n = len(g.Coeffs)
	}
	newCoeffs := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		sum := new(big.Int)
		if i < len(f.Coeffs) {
			sum.Add(sum, f.Coeffs[i])
		}
		if i < len(g.Coeffs) {
			sum.Add(sum, g.Coeffs[i])
		}
		sum.Mod(sum, f.P)
		newCoeffs[i] = sum
	}
	return NewPolyModP(newCoeffs, f.P), nil
}

// Sub computes f - g.
func (f *PolyModP) Sub(g *PolyModP) (*PolyModP, error) {
	if f.P.Cmp(g.P) != 0 {
		return nil, errors.New("moduli mismatch")
	}
	n := len(f.Coeffs)
	if len(g.Coeffs) > n {
		n = len(g.Coeffs)
	}
	newCoeffs := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		diff := new(big.Int)
		if i < len(f.Coeffs) {
			diff.Add(diff, f.Coeffs[i])
		}
		if i < len(g.Coeffs) {
			diff.Sub(diff, g.Coeffs[i])
		}
		diff.Mod(diff, f.P)
		newCoeffs[i] = diff
	}
	return NewPolyModP(newCoeffs, f.P), nil
}

// Mul computes f * g.
func (f *PolyModP) Mul(g *PolyModP) (*PolyModP, error) {
	if f.P.Cmp(g.P) != 0 {
		return nil, errors.New("moduli mismatch")
	}
	if f.IsZero() || g.IsZero() {
		return NewPolyModP(nil, f.P), nil
	}
	newCoeffs := mulModPCoeffAdaptive(f.Coeffs, g.Coeffs, f.P)
	return NewPolyModP(newCoeffs, f.P), nil
}

// Div computes q, r such that f = g*q + r.
func (f *PolyModP) Div(g *PolyModP) (*PolyModP, *PolyModP, error) {
	if f.P.Cmp(g.P) != 0 {
		return nil, nil, errors.New("moduli mismatch")
	}
	if g.IsZero() {
		return nil, nil, errors.New("division by zero")
	}

	q := NewPolyModP(nil, f.P)
	r := NewPolyModP(f.Coeffs, f.P)

	degG := g.Degree()
	lcG := g.LeadingCoeff()
	invLcG := new(big.Int).ModInverse(lcG, f.P)
	if invLcG == nil {
		return nil, nil, fmt.Errorf("inverse of leading coefficient does not exist (mod %s)", f.P)
	}

	for r.Degree() >= degG {
		degDiff := r.Degree() - degG
		lcR := r.LeadingCoeff()
		scale := new(big.Int).Mul(lcR, invLcG)
		scale.Mod(scale, f.P)

		// Create term scale * x^degDiff
		termCoeffs := make([]*big.Int, degDiff+1)
		termCoeffs[degDiff] = scale
		term := NewPolyModP(termCoeffs, f.P)

		var err error
		q, err = q.Add(term)
		if err != nil {
			return nil, nil, err
		}
		gTerm, err := g.Mul(term)
		if err != nil {
			return nil, nil, err
		}
		r, err = r.Sub(gTerm)
		if err != nil {
			return nil, nil, err
		}
	}
	return q, r, nil
}

// GCD computes the greatest common divisor of f and g.
// The result is made monic.
func (f *PolyModP) GCD(g *PolyModP) (*PolyModP, error) {
	if f.P.Cmp(g.P) != 0 {
		return nil, errors.New("moduli mismatch")
	}
	a := NewPolyModP(f.Coeffs, f.P)
	b := NewPolyModP(g.Coeffs, g.P)

	for !b.IsZero() {
		_, r, err := a.Div(b)
		if err != nil {
			return nil, fmt.Errorf("GCD: division failed: %w", err)
		}
		a = b
		b = r
	}
	return a.Monic(), nil
}

// Monic returns f divided by its leading coefficient.
func (f *PolyModP) Monic() *PolyModP {
	if f.IsZero() {
		return f
	}
	lc := f.LeadingCoeff()
	if lc.Cmp(big.NewInt(1)) == 0 {
		return f
	}
	invLc := new(big.Int).ModInverse(lc, f.P)
	if invLc == nil {
		// Should not happen if P is prime and f is not zero
		return f
	}

	newCoeffs := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		newCoeffs[i] = new(big.Int).Mul(c, invLc)
		newCoeffs[i].Mod(newCoeffs[i], f.P)
	}
	return NewPolyModP(newCoeffs, f.P)
}

// Scale multiplies all coefficients of f by scalar.
func (f *PolyModP) Scale(scalar *big.Int) *PolyModP {
	if f.IsZero() {
		return f
	}
	newCoeffs := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		newCoeffs[i] = new(big.Int).Mul(c, scalar)
		newCoeffs[i].Mod(newCoeffs[i], f.P)
	}
	return NewPolyModP(newCoeffs, f.P)
}

// PowMod computes (f^exp) mod modPoly.
func (f *PolyModP) PowMod(exp *big.Int, modPoly *PolyModP) (*PolyModP, error) {
	if f.P.Cmp(modPoly.P) != 0 {
		return nil, errors.New("moduli mismatch")
	}
	res := NewPolyModP([]*big.Int{big.NewInt(1)}, f.P)
	base := NewPolyModP(f.Coeffs, f.P)

	e := new(big.Int).Set(exp)
	zero := big.NewInt(0)
	one := big.NewInt(1)
	two := big.NewInt(2)

	for e.Cmp(zero) > 0 {
		if new(big.Int).And(e, one).Cmp(one) == 0 {
			prod, err := res.Mul(base)
			if err != nil {
				return nil, err
			}
			_, rem, err := prod.Div(modPoly)
			if err != nil {
				return nil, err
			}
			res = rem
		}
		e.Div(e, two)
		if e.Cmp(zero) > 0 {
			sq, err := base.Mul(base)
			if err != nil {
				return nil, err
			}
			_, rem, err := sq.Div(modPoly)
			if err != nil {
				return nil, err
			}
			base = rem
		}
	}
	return res, nil
}
