package polynomial

import "fmt"

// SplitFactor performs the splitting factorisation of p with respect to the
// derivation D, returning (pn, ps) such that p = pn*ps, ps is special, and
// each squarefree factor of pn is normal.
func SplitFactor(p *PolyOverField, D *DiffOperator) (*PolyOverField, *PolyOverField, error) {
	if D == nil {
		return nil, nil, fmt.Errorf("SplitFactor: DiffOperator must not be nil")
	}
	pNorm := normalizePolyOverFieldInput(p)
	if pNorm.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), nil
	}

	// Use Squarefree factorization to separate factors
	factors, err := Squarefree(pNorm)
	if err != nil {
		return nil, nil, fmt.Errorf("SplitFactor: Squarefree failed: %w", err)
	}

	pn := NewPolyOverFieldConst(rationalOne)
	ps := NewPolyOverFieldConst(rationalOne)

	// factors[0] is the content/unit.
	// In K[t], units are normal (gcd(u, D(u)) = 1).
	if len(factors) > 0 {
		pn = pn.Mul(factors[0])
	}

	for i := 1; i < len(factors); i++ {
		s := factors[i]
		if s.Degree() < 1 {
			continue
		}

		// Check if s is special or normal.
		// s is square-free.
		// Normal if gcd(s, D(s)) = 1 (unit).
		// Special if gcd(s, D(s)) != 1.

		Ds, err := D.DerivPolyOverField(s)
		if err != nil {
			return nil, nil, fmt.Errorf("SplitFactor: derivation failed: %w", err)
		}

		// Use the same PRS-backed gcd strategy as Squarefree to avoid
		// Euclidean coefficient blow-ups on sparse high-degree inputs.
		g, err := squarefreeGCD(s, Ds)
		if err != nil {
			return nil, nil, fmt.Errorf("SplitFactor: gcd failed: %w", err)
		}

		normalPart := s
		specialPart := NewPolyOverFieldConst(rationalOne)
		if g.Degree() > 0 {
			// s is squarefree, so gcd(s, D(s)) is exactly the product of special
			// irreducible factors of s. Split s into normal/special parts before
			// reapplying multiplicity i.
			var rem *PolyOverField
			var divErr error
			normalPart, rem, divErr = PolyDivide(s, g)
			if divErr != nil || !rem.IsZero() {
				// Conservative fallback: use the recursive split that handles mixed
				// normal/special factors directly.
				derived := func(q *PolyOverField) (*PolyOverField, error) {
					return D.DerivPolyOverField(q)
				}
				normalPart, specialPart, err = CustomSplitFactor(s, derived)
				if err != nil {
					return nil, nil, fmt.Errorf("SplitFactor: fallback split failed: %w", err)
				}
			} else {
				specialPart = g
			}
		}

		if normalPart != nil && !normalPart.IsOne() {
			pn = pn.Mul(PolyPow(normalPart, i))
		}
		if specialPart != nil && !specialPart.IsOne() {
			ps = ps.Mul(PolyPow(specialPart, i))
		}
	}

	return pn, ps, nil
}
