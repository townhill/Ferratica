package polynomial

import (
	"fmt"
)

// RationalReconstructionResult stores the outcome of solving
//
//	r ≡ t*g (mod m), deg(r) < k, deg(t) <= deg(m)-k, gcd(t,m)=1
//
// over the coefficient field.
//
// When Solvable is true, Numerator/Denominator hold the canonical solution
// (denominator monic). CandidateNumerator/CandidateDenominator always store the
// EEA candidate for the weaker congruence system before the gcd(t,m)=1 filter.
type RationalReconstructionResult struct {
	Solvable bool

	Numerator   *PolyOverField
	Denominator *PolyOverField

	CandidateNumerator   *PolyOverField
	CandidateDenominator *PolyOverField
}

// RationalFunctionReconstruction solves the MCA §5.7 reconstruction problem.
//
// Input:
//   - g: residue class representative (reduced modulo m internally)
//   - m: modulus polynomial with deg(m) > 0
//   - k: split index with 0 <= k <= deg(m)
//
// Output:
//   - canonical (r,t) with t monic when solvable
//   - or Solvable=false with EEA candidate certificate otherwise
func RationalFunctionReconstruction(g, m *PolyOverField, k int) (*RationalReconstructionResult, error) {
	g = normalizePolyOverFieldInput(g)
	m = normalizePolyOverFieldInput(m)
	if m.IsZero() || m.Degree() <= 0 {
		return nil, fmt.Errorf("rational reconstruction: modulus must have positive degree")
	}
	if k < 0 || k > m.Degree() {
		return nil, fmt.Errorf("rational reconstruction: k=%d out of range [0,%d]", k, m.Degree())
	}
	varName, err := resolveFieldVarErr(m, g)
	if err != nil {
		return nil, err
	}

	// Ensure deg(g) < deg(m).
	_, gMod, err := PolyDivide(g, m)
	if err != nil {
		return nil, err
	}
	g = gMod

	// Extended Euclidean rows for (m, g):
	// r_i = s_i*m + t_i*g
	rPrev, rCurr := m, g
	sPrev, sCurr := NewPolyOverFieldConst(rationalOne), NewPolyOverFieldZero()
	tPrev, tCurr := NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)

	// j minimal such that deg(r_j) < k.
	if rCurr.Degree() >= k {
		for !rCurr.IsZero() && rCurr.Degree() >= k {
			q, rem, divErr := PolyDivide(rPrev, rCurr)
			if divErr != nil {
				return nil, divErr
			}
			rPrev, rCurr = rCurr, rem
			sPrev, sCurr = sCurr, sPrev.Sub(q.Mul(sCurr))
			tPrev, tCurr = tCurr, tPrev.Sub(q.Mul(tCurr))
		}
	}

	candR := normalizePolyOverFieldInput(rCurr)
	candT := normalizePolyOverFieldInput(tCurr)

	out := &RationalReconstructionResult{
		Solvable:             false,
		CandidateNumerator:   candR,
		CandidateDenominator: candT,
		Numerator:            nil,
		Denominator:          nil,
	}

	// Denominator must be nonzero for a valid rational function.
	if candT.IsZero() {
		return out, nil
	}

	// Check gcd(candR, candT) is a unit (constant nonzero).
	gcdRT, err := PolyGCD(candR, candT)
	if err != nil {
		return nil, err
	}
	if !isUnitPolynomial(gcdRT) {
		return out, nil
	}

	// Canonicalize: denominator monic.
	lcT := candT.LeadingCoeff()
	if lcT == nil || lcT.IsZero() {
		return out, nil
	}
	scale := NewPolyOverFieldConst(lcT.Inv())
	r := candR.Mul(scale)
	t := candT.Mul(scale)
	if t.Var == "" && varName != "" {
		t = NewPolyOverFieldConst(t.Const)
	}

	// Verify strict constraints.
	if !t.IsZero() && t.Degree() > m.Degree()-k {
		return out, nil
	}
	if !r.IsZero() && r.Degree() >= k {
		return out, nil
	}

	// Verify congruence r - t*g ≡ 0 mod m.
	_, remCong, err := PolyDivide(r.Sub(t.Mul(g)), m)
	if err != nil {
		return nil, err
	}
	if !remCong.IsZero() {
		return out, nil
	}

	// Verify gcd(t,m)=1 (unit gcd).
	gcdTM, err := PolyGCD(t, m)
	if err != nil {
		return nil, err
	}
	if !isUnitPolynomial(gcdTM) {
		return out, nil
	}

	out.Solvable = true
	out.Numerator = normalizePolyOverFieldInput(r)
	out.Denominator = normalizePolyOverFieldInput(t)
	return out, nil
}

func isUnitPolynomial(p *PolyOverField) bool {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return false
	}
	if p.Head != nil {
		return false
	}
	return p.Const != nil && !p.Const.IsZero()
}
