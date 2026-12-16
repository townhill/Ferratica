package polynomial

import "math/big"

// clearPolyDenominators computes the LCM of all denominators in a PolyOverField.
// It returns a map of coefficient index to its contribution (if needed) and the total LCM.
func clearPolyDenominators(p *PolyOverField) (map[int]*PolyMV, *PolyMV) {
	// Collect all denominators
	dens := []*PolyMV{}
	if p.Const != nil && !p.Const.Den.IsOne() {
		dens = append(dens, p.Const.Den)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.Den.IsOne() {
			dens = append(dens, t.Coeff.Den)
		}
	}

	if len(dens) == 0 {
		return nil, NewPolyConst(big.NewRat(1, 1))
	}

	// Compute LCM of denominators
	lcm := NewPolyConst(big.NewRat(1, 1))
	first := true
	for _, d := range dens {
		if first {
			lcm = d
			first = false
		} else {
			lcm = polyMVLCM(lcm, d)
		}
	}
	return nil, lcm
}

// makeIntegralPoly multiplies p by lcm to clear denominators.
// Returns a new PolyOverField where all coefficients have Den=1.
func makeIntegralPoly(p *PolyOverField, lcm *PolyMV) *PolyOverField {
	if lcm.IsOne() {
		return p
	}
	// lcm is a common multiple of every coefficient denominator, so a coefficient n/d becomes
	// n·(lcm/d) by one EXACT division. Multiplying p by lcm and letting the product re-simplify
	// ran a multivariate gcd on every enlarged coefficient instead; over Q(a,b,c,d,e) with a
	// 900-term lcm that was the hot spot of the 5 TB run of ∫1/((d+e·x)(a+b·x+c·x²)⁵)dx
	// (Ferratica-47d15). The product path remains the fallback should a quotient not
	// divide exactly, which cannot happen for a true common multiple.
	if out, ok := makeIntegralPolyByExactDivision(p, lcm); ok {
		return out
	}

	lcmRat := NewRationalFunc(lcm, NewPolyConst(big.NewRat(1, 1)))

	scale := NewPolyOverFieldConst(lcmRat)

	res := p.Mul(scale)
	return res
}

// makeIntegralPolyByExactDivision returns Σ (n_i·(lcm/d_i)) t^i for p = Σ (n_i/d_i) t^i, with
// each quotient lcm/d_i computed exactly. ok=false when some division is not exact.
func makeIntegralPolyByExactDivision(p *PolyOverField, lcm *PolyMV) (*PolyOverField, bool) {
	if p == nil {
		return nil, false
	}
	scaleCoeff := func(c *RationalFunc) (*RationalFunc, bool) {
		if c == nil || c.IsZero() {
			return NewRationalZero(), true
		}
		if c.Den == nil || c.Den.IsOne() {
			return &RationalFunc{Num: c.Num.Mul(lcm), Den: polyOne}, true
		}
		q, err := PolyMVExactDiv(lcm, c.Den)
		if err != nil || q == nil || q.IsZero() {
			return nil, false
		}
		return &RationalFunc{Num: c.Num.Mul(q), Den: polyOne}, true
	}
	if p.Head == nil {
		if p.Const == nil {
			return p, true
		}
		c, ok := scaleCoeff(p.Const)
		if !ok {
			return nil, false
		}
		return NewPolyOverFieldConst(c), true
	}
	out := NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := scaleCoeff(p.Const)
		if !ok {
			return nil, false
		}
		out = out.Add(NewPolyOverFieldConst(c))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := scaleCoeff(t.Coeff)
		if !ok {
			return nil, false
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return out, true
}

// polyMVLCM computes the Least Common Multiple of two PolyMVs.
// LCM(A, B) = (A * B) / GCD(A, B)
func polyMVLCM(A, B *PolyMV) *PolyMV {
	if A.IsZero() || B.IsZero() {
		return NewPolyZero()
	}

	// Compute GCD
	g := PolyMVGCD(A, B)

	// LCM = (A / GCD) * B
	// Divide A by GCD. Division should be exact.
	aDivG, err := PolyMVExactDiv(A, g)
	if err != nil {
		// Fallback: just multiply
		return A.Mul(B)
	}

	return aDivG.Mul(B)
}
