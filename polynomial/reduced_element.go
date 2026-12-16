package polynomial

import (
	"fmt"
	"math/big"
)

// ReducedElement represents an element of k⟨t⟩ = {f/(t²+1)^m : f ∈ k[t], m ≥ 0}
// This is the proper representation for hypertangent integration that tracks
// the (t²+1)^m denominator explicitly.
//
// Invariants:
//   - Num is a polynomial in k[t]
//   - DenPower ≥ 0
//   - If DenPower = 0, this is just a polynomial in k[t]
//   - The actual value is Num / (t²+1)^DenPower
type ReducedElement struct {
	Num      *PolyOverField // Numerator polynomial f ∈ k[t]
	DenPower int            // Power m in denominator (t²+1)^m
	FieldVar string         // The variable name (e.g., "t")
}

// NewReducedElement creates a new k⟨t⟩ element.
func NewReducedElement(num *PolyOverField, denPower int, fieldVar string) *ReducedElement {
	if denPower < 0 {
		denPower = 0
	}
	return &ReducedElement{
		Num:      normalizePolyOverFieldInput(num),
		DenPower: denPower,
		FieldVar: fieldVar,
	}
}

// NewReducedElementFromPoly creates a k⟨t⟩ element from a polynomial (denominator = 1).
func NewReducedElementFromPoly(p *PolyOverField, fieldVar string) *ReducedElement {
	return NewReducedElement(p, 0, fieldVar)
}

// NewReducedElementZero creates the zero element in k⟨t⟩.
func NewReducedElementZero(fieldVar string) *ReducedElement {
	return &ReducedElement{
		Num:      NewPolyOverFieldZero(),
		DenPower: 0,
		FieldVar: fieldVar,
	}
}

// IsZero checks if this element is zero.
func (r *ReducedElement) IsZero() bool {
	return r == nil || r.Num == nil || r.Num.IsZero()
}

// IsPoly checks if this element is a polynomial (denominator = 1).
func (r *ReducedElement) IsPoly() bool {
	return r.DenPower == 0
}

// ToPoly converts to a polynomial, returning an error if DenPower > 0.
func (r *ReducedElement) ToPoly() (*PolyOverField, error) {
	if r.DenPower > 0 {
		return nil, fmt.Errorf("ReducedElement has non-trivial denominator (t²+1)^%d", r.DenPower)
	}
	return r.Num, nil
}

// Valuation returns m = -ν_{t²+1}(element).
// This is the power of (t²+1) in the denominator minus that in the numerator.
func (r *ReducedElement) Valuation() int {
	if r.IsZero() {
		return 0
	}
	// The denominator power is DenPower
	// We should also check if numerator is divisible by (t²+1)
	numPower := countTSquaredPlusOnePowerInPoly(r.Num, r.FieldVar)
	return r.DenPower - numPower
}

// Normalize reduces the element by canceling common (t²+1) factors.
func (r *ReducedElement) Normalize() *ReducedElement {
	if r.IsZero() {
		return NewReducedElementZero(r.FieldVar)
	}

	// Count how many (t²+1) factors divide the numerator
	numPower := countTSquaredPlusOnePowerInPoly(r.Num, r.FieldVar)
	if numPower == 0 || r.DenPower == 0 {
		return r
	}

	// Cancel common factors
	cancel := numPower
	if cancel > r.DenPower {
		cancel = r.DenPower
	}

	newNum := divideBySqPlusOnePower(r.Num, cancel, r.FieldVar)
	newDenPower := r.DenPower - cancel

	return &ReducedElement{
		Num:      newNum,
		DenPower: newDenPower,
		FieldVar: r.FieldVar,
	}
}

// Add computes r + s in k⟨t⟩.
// a/(t²+1)^m + b/(t²+1)^n = [a·(t²+1)^(n-m) + b] / (t²+1)^n  (if n ≥ m)
func (r *ReducedElement) Add(s *ReducedElement) *ReducedElement {
	if r.IsZero() {
		return s
	}
	if s.IsZero() {
		return r
	}

	fieldVar := r.FieldVar
	tSqPlusOne := createTSquaredPlusOne(fieldVar)

	// Find common denominator power
	maxPower := r.DenPower
	if s.DenPower > maxPower {
		maxPower = s.DenPower
	}

	// Scale numerators to common denominator
	rScale := maxPower - r.DenPower
	sScale := maxPower - s.DenPower

	rScaled := r.Num
	if rScale > 0 {
		rScaled = r.Num.Mul(polyPowHypertan(tSqPlusOne, rScale))
	}

	sScaled := s.Num
	if sScale > 0 {
		sScaled = s.Num.Mul(polyPowHypertan(tSqPlusOne, sScale))
	}

	// Add numerators
	sumNum := rScaled.Add(sScaled)

	result := &ReducedElement{
		Num:      sumNum,
		DenPower: maxPower,
		FieldVar: fieldVar,
	}

	return result.Normalize()
}

// Sub computes r - s in k⟨t⟩.
func (r *ReducedElement) Sub(s *ReducedElement) *ReducedElement {
	return r.Add(s.Neg())
}

// Neg returns -r.
func (r *ReducedElement) Neg() *ReducedElement {
	if r.IsZero() {
		return r
	}
	return &ReducedElement{
		Num:      r.Num.Neg(),
		DenPower: r.DenPower,
		FieldVar: r.FieldVar,
	}
}

// MulTSqPlusOnePower multiplies by (t²+1)^n.
// (f/(t²+1)^m) * (t²+1)^n = f / (t²+1)^(m-n)  if m > n
//
//	= f * (t²+1)^(n-m)   if n > m
func (r *ReducedElement) MulTSqPlusOnePower(n int) *ReducedElement {
	if r.IsZero() {
		return r
	}

	newDenPower := r.DenPower - n
	if newDenPower < 0 {
		// Need to multiply numerator by (t²+1)^(-newDenPower)
		tSqPlusOne := createTSquaredPlusOne(r.FieldVar)
		newNum := r.Num.Mul(polyPowHypertan(tSqPlusOne, -newDenPower))
		return &ReducedElement{
			Num:      newNum,
			DenPower: 0,
			FieldVar: r.FieldVar,
		}
	}

	return &ReducedElement{
		Num:      r.Num,
		DenPower: newDenPower,
		FieldVar: r.FieldVar,
	}
}

// Deriv computes D(r) for a k⟨t⟩ element.
//
// For r = f / (t²+1)^m, we compute:
//
//	D(f / (t²+1)^m) = [Df · (t²+1)^m - f · m · (t²+1)^{m-1} · D(t²+1)] / (t²+1)^{2m}
//
// Since D(t²+1) = 2t · Dt = 2t · (t²+1) · α where α = Dt/(t²+1), we have:
//
//	D(t²+1) = 2t · (t²+1) · α
//
// Substituting:
//
//	D(f/(t²+1)^m) = [Df · (t²+1)^m - f · m · (t²+1)^{m-1} · 2t · (t²+1) · α] / (t²+1)^{2m}
//	              = [Df · (t²+1)^m - f · 2mα · t · (t²+1)^m] / (t²+1)^{2m}
//	              = [Df - f · 2mα · t] / (t²+1)^m
//
// So the result has denominator (t²+1)^m, NOT (t²+1)^{m+1}!
func (r *ReducedElement) Deriv(D *DiffOperator) (*ReducedElement, error) {
	if r.IsZero() {
		return NewReducedElementZero(r.FieldVar), nil
	}

	fieldVar := r.FieldVar
	m := r.DenPower
	f := r.Num

	// Compute Df
	Df, err := D.DerivPolyOverField(f)
	if err != nil {
		return nil, fmt.Errorf("Deriv: failed to compute Df: %w", err)
	}

	if m == 0 {
		// Just a polynomial, derivative is Df
		return NewReducedElementFromPoly(Df, fieldVar), nil
	}

	// Get α = Dt/(t²+1)
	alpha := getHypertangentAlpha(D, fieldVar)
	if alpha == nil || alpha.IsZero() {
		return nil, fmt.Errorf("Deriv: could not compute α = Dt/(t²+1)")
	}

	// Compute t
	tPoly := NewPolyOverFieldVar(fieldVar)

	// Compute 2m·α
	twoMAlpha := alpha.Mul(NewRationalConst(big.NewRat(int64(2*m), 1)))

	// Compute f·2m·α·t
	term2 := f.Mul(NewPolyOverFieldConst(twoMAlpha)).Mul(tPoly)

	// Numerator = Df - f·2m·α·t
	newNum := Df.Sub(term2)

	// Denominator = (t²+1)^m (same as input!)
	newDenPower := m

	result := &ReducedElement{
		Num:      newNum,
		DenPower: newDenPower,
		FieldVar: fieldVar,
	}

	return result.Normalize(), nil
}

// ================================================================================
// Helper functions for ReducedElement
// ================================================================================

// countTSquaredPlusOnePowerInPoly counts powers of (t²+1) dividing a polynomial.
func countTSquaredPlusOnePowerInPoly(p *PolyOverField, fieldVar string) int {
	if p == nil || p.IsZero() {
		return 0
	}

	tSqPlusOne := createTSquaredPlusOne(fieldVar)
	count := 0
	current := p

	for {
		q, rem, err := PolyDivide(current, tSqPlusOne)
		if err != nil || !rem.IsZero() {
			break
		}
		count++
		current = q
		if current.IsZero() || current.IsOne() {
			break
		}
	}

	return count
}

// divideBySqPlusOnePower divides polynomial by (t²+1)^n.
func divideBySqPlusOnePower(p *PolyOverField, n int, fieldVar string) *PolyOverField {
	if n <= 0 {
		return p
	}

	tSqPlusOne := createTSquaredPlusOne(fieldVar)
	current := p

	for i := 0; i < n; i++ {
		q, _, err := PolyDivide(current, tSqPlusOne)
		if err != nil {
			return current
		}
		current = q
	}

	return current
}

// ReducedElementFromValuation creates a k⟨t⟩ element from a polynomial
// that may have (t²+1) factors in coefficient denominators.
// This converts from the old representation to the new one.
func ReducedElementFromValuation(p *PolyOverField, fieldVar string) *ReducedElement {
	if p == nil || p.IsZero() {
		return NewReducedElementZero(fieldVar)
	}

	// Check coefficient denominators for (t²+1) factors
	maxDenPower := 0

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			power := countTSquaredPlusOnePower(t.Coeff.Den, fieldVar)
			if power > maxDenPower {
				maxDenPower = power
			}
		}
	}

	if p.Const != nil && !p.Const.IsZero() {
		power := countTSquaredPlusOnePower(p.Const.Den, fieldVar)
		if power > maxDenPower {
			maxDenPower = power
		}
	}

	if maxDenPower == 0 {
		// No (t²+1) in denominators, it's just a polynomial
		return NewReducedElementFromPoly(p, fieldVar)
	}

	// Clear denominators by multiplying by (t²+1)^maxDenPower
	tSqPlusOne := createTSquaredPlusOne(fieldVar)
	cleared := p.Mul(polyPowHypertan(tSqPlusOne, maxDenPower))

	return NewReducedElement(cleared, maxDenPower, fieldVar)
}

// ReducedElementFromFraction creates a k⟨t⟩ element from a fraction num/den
// where den may contain (t²+1) factors.
// Computes how many times (t²+1) divides den and represents as num / (t²+1)^m.
func ReducedElementFromFraction(num, den *PolyOverField, fieldVar string) (*ReducedElement, error) {
	if num == nil || num.IsZero() {
		return NewReducedElementZero(fieldVar), nil
	}
	if den == nil || den.IsZero() {
		return nil, fmt.Errorf("ReducedElementFromFraction: zero denominator")
	}

	// Count how many times (t²+1) divides den
	tSqPlusOne := createTSquaredPlusOne(fieldVar)
	denPower := 0
	currentDen := den

	for {
		q, rem, err := PolyDivide(currentDen, tSqPlusOne)
		if err != nil || !rem.IsZero() {
			break
		}
		denPower++
		currentDen = q
		if currentDen.IsZero() || currentDen.IsOne() {
			break
		}
	}

	// If there's a remainder in den (factors other than t²+1), we need to
	// handle remaining factors.
	if currentDen != nil && !currentDen.IsOne() && !currentDen.IsZero() {
		// den = currentDen * (t²+1)^denPower.
		// If currentDen is a non-zero constant in the coefficient field, scale
		// numerator by its inverse and keep k⟨t⟩ representation exact.
		if currentDen.Degree() == 0 {
			c := currentDen.LeadingCoeff()
			if c == nil || c.IsZero() {
				return nil, fmt.Errorf("ReducedElementFromFraction: zero constant factor in denominator")
			}
			num = num.Mul(NewPolyOverFieldConst(c.Inv()))
		} else {
			// Otherwise we can represent this exactly only if currentDen cancels from num.
			q, rem, err := PolyDivide(num, currentDen)
			if err == nil && rem.IsZero() {
				num = q
			} else {
				return nil, fmt.Errorf("ReducedElementFromFraction: denominator has non-(t²+1) factor")
			}
		}
	}

	return NewReducedElement(num, denPower, fieldVar), nil
}
