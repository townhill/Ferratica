package polynomial

import (
	"fmt"
)

// SplitSquarefreeFactor computes a splitting square-free factorization of p.
// It returns two slices of polynomials (N_1, ..., N_m) and (S_1, ..., S_m)
// and the content c such that p = c * (N_1 * N_2^2 * ... * N_m^m) * (S_1 * S_2^2 * ... * S_m^m),
// where the N_i are normal and S_i are special with respect to D.
// The returned slices are 0-indexed, where index i corresponds to the factor of multiplicity i+1.
func SplitSquarefreeFactor(p *PolyOverField, D *DiffOperator) (
	normalFactors []*PolyOverField, specialFactors []*PolyOverField, content *PolyOverField, err error) {

	// Squarefree returns [content, A1, A2, ...]
	factors, err := Squarefree(p)
	if err != nil {
		return nil, nil, nil, err
	}

	if len(factors) == 0 {
		return nil, nil, nil, nil
	}

	m := len(factors) - 1
	content = factors[0]

	// If p is a constant, m=0. Return empty factor lists and the content.
	if m == 0 {
		return []*PolyOverField{}, []*PolyOverField{}, content, nil
	}

	normalFactors = make([]*PolyOverField, m)
	specialFactors = make([]*PolyOverField, m)

	for i := 1; i <= m; i++ {
		pi := factors[i]
		if pi.IsOne() {
			normalFactors[i-1] = NewPolyOverFieldConst(rationalOne)
			specialFactors[i-1] = NewPolyOverFieldConst(rationalOne)
			continue
		}

		Dpi, err := D.DerivPolyOverField(pi)
		if err != nil {
			return nil, nil, nil, err
		}

		Si, err := PolyGCD(pi, Dpi)
		if err != nil {
			return nil, nil, nil, err
		}

		Ni, err := PolyDivideExact(pi, Si)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("SplitSquarefreeFactor: division failed for factor %d: %w", i, err)
		}

		normalFactors[i-1] = Ni
		specialFactors[i-1] = Si
	}

	return normalFactors, specialFactors, content, nil
}

// PolyDivideExact divides a by b and returns the quotient, ensuring the remainder is zero.
func PolyDivideExact(a, b *PolyOverField) (*PolyOverField, error) {
	q, r, err := PolyDivide(a, b)
	if err != nil {
		return nil, err
	}
	if !r.IsZero() {
		return nil, fmt.Errorf("polynomial division was not exact")
	}
	return q, nil
}

// CanonicalRepresentationResult holds the components of the canonical representation f = p + b/ds + c/dn.
type CanonicalRepresentationResult struct {
	PolyPart   *PolyOverField // p
	SpecialNum *PolyOverField // b
	SpecialDen *PolyOverField // ds
	NormalNum  *PolyOverField // c
	NormalDen  *PolyOverField // dn
}

// CanonicalRepresentation computes the canonical representation of a rational function f = a/d.
// It returns f represented as f_p + f_s + f_n, where f_p is a polynomial,
// f_s is the special fractional part, and f_n is the normal fractional part.
// This corresponds to the algorithm on page 103 of Bronstein's book.
func CanonicalRepresentation(a, d *PolyOverField, D *DiffOperator) (*CanonicalRepresentationResult, error) {
	// Ensure d is monic to make the representation unique.
	a, d, err := makeMonic(a, d)
	if err != nil {
		return nil, err
	}

	// 1. Euclidean Division: f = q + r/d
	q, r, err := PolyDivide(a, d)
	if err != nil {
		return nil, err
	}

	// 2. Split Factorization of denominator: d = dn * ds
	dn, ds, err := SplitFactor(d, D)
	if err != nil {
		return nil, err
	}

	// 3. Extended Euclidean to separate normal and special parts of the fraction.
	// We want b, c such that b*dn + c*ds = r, with deg(b) < deg(ds).
	// PolyExtendedDiophantine(dn, ds, r) returns s, t such that s*dn + t*ds = r
	// and either s=0 or deg(s) < deg(ds).
	// So we map: b = s, c = t.
	b, c, err := PolyExtendedDiophantine(dn, ds, r)
	if err != nil {
		return nil, err
	}

	return &CanonicalRepresentationResult{
		PolyPart:   q,
		SpecialNum: b,
		SpecialDen: ds,
		NormalNum:  c,
		NormalDen:  dn,
	}, nil
}

// // makeMonic scales numerator and denominator so that the denominator is monic.
// // (Duplicate of the helper in hermite.go for package visibility)
// func makeMonic(num, den *PolyOverField) (*PolyOverField, *PolyOverField, error) {
// 	lc := den.LeadingCoeff()
// 	if lc.IsOne() {
// 		return num, den, nil
// 	}

// 	// Divide both num and den by the leading coefficient of den
// 	denNorm, err := den.DivByCoeff(lc)
// 	if err != nil {
// 		return nil, nil, err
// 	}
// 	numNorm, err := num.DivByCoeff(lc)
// 	if err != nil {
// 		return nil, nil, err
// 	}
// 	return numNorm, denNorm, nil
// }
