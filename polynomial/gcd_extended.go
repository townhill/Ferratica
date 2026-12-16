package polynomial

import (
	"fmt"
)

// PolyXGCD computes the Extended Greatest Common Divisor of two polynomials a and b.
// It returns (g, s, t) such that g = s*a + t*b = gcd(a, b).
// The result g is normalized (monic or positive leading coeff).
func PolyXGCD(a, b *PolyOverField) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)

	// Base cases
	if a.IsZero() {
		return b, NewPolyOverFieldZero(), NewPolyOverFieldConst(NewRationalOne()), nil
	}
	if b.IsZero() {
		return a, NewPolyOverFieldConst(NewRationalOne()), NewPolyOverFieldZero(), nil
	}

	// Initialize
	// r0 = a, r1 = b
	// s0 = 1, s1 = 0
	// t0 = 0, t1 = 1
	r0 := a
	r1 := b
	s0 := NewPolyOverFieldConst(NewRationalOne())
	s1 := NewPolyOverFieldZero()
	t0 := NewPolyOverFieldZero()
	t1 := NewPolyOverFieldConst(NewRationalOne())

	for !r1.IsZero() {
		// q = r0 / r1
		q, rem, err := PolyDivide(r0, r1)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("PolyXGCD: division failed: %w", err)
		}

		// r0, r1 = r1, rem
		r0 = r1
		r1 = rem

		// s0, s1 = s1, s0 - q*s1
		newS := s0.Sub(q.Mul(s1))
		s0 = s1
		s1 = newS

		// t0, t1 = t1, t0 - q*t1
		newT := t0.Sub(q.Mul(t1))
		t0 = t1
		t1 = newT
	}

	// Normalize g (r0) to be monic (or at least have lc=1 if field).
	// Since coefficients are RationalFuncs (field), we can make it monic.
	lc := r0.LeadingCoeff()
	if !lc.IsOne() {
		invLc := lc.Inv()
		invLcPoly := NewPolyOverFieldConst(invLc)

		r0 = r0.Mul(invLcPoly)
		s0 = s0.Mul(invLcPoly)
		t0 = t0.Mul(invLcPoly)
	}

	return r0, s0, t0, nil
}

// polyXGCDWeightBudgeted is PolyXGCD with a structural budget on the coefficient weight (term
// count of numerators and denominators) of every remainder and cofactor: once a step exceeds
// weightLimit it returns errPolynomialCoefficientWorkBudget. Over K = Q(params) the field
// Euclidean algorithm compounds the coefficient fractions at every step, so on parametric inputs
// of modest degree the cofactors can swell without bound while the degrees stay small; the budget
// makes that a bounded decline instead of a hang (Ferratica-g85c4). The result, when one is
// returned, is PolyXGCD's.
func polyXGCDWeightBudgeted(a, b *PolyOverField, weightLimit int) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() {
		return b, NewPolyOverFieldZero(), NewPolyOverFieldConst(NewRationalOne()), nil
	}
	if b.IsZero() {
		return a, NewPolyOverFieldConst(NewRationalOne()), NewPolyOverFieldZero(), nil
	}
	over := func(ps ...*PolyOverField) bool {
		for _, q := range ps {
			if polyOverFieldCoefficientWeight(q, weightLimit) > weightLimit {
				return true
			}
		}
		return false
	}
	if over(a, b) {
		return nil, nil, nil, fmt.Errorf("PolyXGCD: input coefficient weight exceeds %d: %w", weightLimit, errPolynomialCoefficientWorkBudget)
	}
	r0, r1 := a, b
	s0, s1 := NewPolyOverFieldConst(NewRationalOne()), NewPolyOverFieldZero()
	t0, t1 := NewPolyOverFieldZero(), NewPolyOverFieldConst(NewRationalOne())
	for !r1.IsZero() {
		q, rem, err := PolyDivide(r0, r1)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("PolyXGCD: division failed: %w", err)
		}
		// The cofactor products are where the work is. A product's weight is at most the product
		// of the weights, but that bound is loose by orders of magnitude on the rational RUBI rows
		// this fallback answers in seconds ((f+g*x+h*x^2)/((d+e*x)^2*(a+b*x+c*x^2)^2) was cut off
		// at the cap itself), so the estimate is checked against a 100x looser bound before the
		// product is formed and the real weight against the cap after it.
		wq := polyOverFieldCoefficientWeight(q, weightLimit)
		estimateLimit := 100 * weightLimit
		if wq > weightLimit || wq*polyOverFieldCoefficientWeight(s1, weightLimit) > estimateLimit ||
			wq*polyOverFieldCoefficientWeight(t1, weightLimit) > estimateLimit {
			return nil, nil, nil, fmt.Errorf("PolyXGCD: cofactor product weight estimate exceeds %d: %w", estimateLimit, errPolynomialCoefficientWorkBudget)
		}
		r0, r1 = r1, rem
		s0, s1 = s1, s0.Sub(q.Mul(s1))
		t0, t1 = t1, t0.Sub(q.Mul(t1))
		if over(r1, s1, t1) {
			return nil, nil, nil, fmt.Errorf("PolyXGCD: remainder or cofactor coefficient weight exceeds %d: %w", weightLimit, errPolynomialCoefficientWorkBudget)
		}
	}
	lc := r0.LeadingCoeff()
	if !lc.IsOne() {
		invLcPoly := NewPolyOverFieldConst(lc.Inv())
		r0 = r0.Mul(invLcPoly)
		s0 = s0.Mul(invLcPoly)
		t0 = t0.Mul(invLcPoly)
	}
	return r0, s0, t0, nil
}

// polyModInverseWeightBudgeted is PolyModInverse through polyXGCDWeightBudgeted.
func polyModInverseWeightBudgeted(a, m *PolyOverField, weightLimit int) (*PolyOverField, error) {
	g, s, _, err := polyXGCDWeightBudgeted(a, m, weightLimit)
	if err != nil {
		return nil, err
	}
	if g == nil || g.IsZero() {
		return nil, fmt.Errorf("PolyModInverse: gcd(a, m) = 0 (both inputs are zero), so a is not invertible")
	}
	if g.Degree() > 0 {
		return nil, fmt.Errorf("PolyModInverse: elements are not coprime (gcd degree %d)", g.Degree())
	}
	if !g.IsOne() {
		if lc := g.LeadingCoeff(); !lc.IsOne() {
			s = s.Mul(NewPolyOverFieldConst(lc.Inv()))
		}
	}
	return s, nil
}

// PolyModInverse computes the modular multiplicative inverse of a modulo m.
// Returns inv such that a*inv = 1 (mod m).
// Returns error if a is not invertible (i.e., gcd(a, m) != 1).
func PolyModInverse(a, m *PolyOverField) (*PolyOverField, error) {
	g, s, _, err := PolyXGCD(a, m)
	if err != nil {
		return nil, err
	}

	// gcd(0, 0) = 0 has degree 0 but no inverse leading coefficient.
	if g == nil || g.IsZero() {
		return nil, fmt.Errorf("PolyModInverse: gcd(a, m) = 0 (both inputs are zero), so a is not invertible")
	}
	if g.Degree() > 0 {
		return nil, fmt.Errorf("PolyModInverse: elements are not coprime (gcd degree %d)", g.Degree())
	}

	// If g is constant but not 1, we need to scale s.
	// PolyXGCD normalizes g to be monic (1), so g should be 1 if coprime.
	if !g.IsOne() {
		// Should be 1 if normalized.
		// If not, try to normalize.
		lc := g.LeadingCoeff()
		if !lc.IsOne() {
			// This implies g is a unit in the ring of coeffs (RationalFuncs), so it is invertible.
			// s needs to be scaled by 1/g.
			invG := lc.Inv()
			s = s.Mul(NewPolyOverFieldConst(invG))
		}
	}

	return s, nil
}
