package polynomial

import "fmt"

// GcdE computes the difference-gcd gcd_E(f) = gcd(f, E(f)) for the unit-shift
// automorphism E: x -> x+1 (MCA Ch.23).
func GcdE(f *PolyOverField) (*PolyOverField, error) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("GcdE: input must be non-zero")
	}
	if f.Degree() <= 0 {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	shifted, err := gosperShiftPolyByInt(f, 1)
	if err != nil {
		return nil, fmt.Errorf("GcdE: shift failed: %w", err)
	}
	g, err := PolyGCD(f, shifted)
	if err != nil {
		return nil, fmt.Errorf("GcdE: gcd failed: %w", err)
	}
	if g == nil || g.IsZero() {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	gMonic, _, err := PolyMonic(g)
	if err != nil {
		return nil, fmt.Errorf("GcdE: monic normalization failed: %w", err)
	}
	return normalizePolyOverFieldInput(gMonic), nil
}

// GFF computes the greatest factorial factorization tuple gff(f) for monic f
// following MCA Algorithm 23.13 (characteristic-zero shift setting).
//
// The result is a slice [f1, f2, ..., fm] such that
//
//	f = f1^1 * f2^2 * ... * fm^m,
//
// and recursively gff(gcd_E(f)) = [f2, ..., fm].
func GFF(f *PolyOverField) ([]*PolyOverField, error) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("GFF: input must be non-zero")
	}
	if f.Degree() <= 0 {
		return []*PolyOverField{}, nil
	}

	fMonic, _, err := PolyMonic(f)
	if err != nil {
		return nil, fmt.Errorf("GFF: monic normalization failed: %w", err)
	}
	return gffRec(normalizePolyOverFieldInput(fMonic))
}

func gffRec(f *PolyOverField) ([]*PolyOverField, error) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() {
		return nil, fmt.Errorf("gffRec: invalid zero input")
	}
	if f.Degree() <= 0 {
		return []*PolyOverField{}, nil
	}

	g, err := GcdE(f)
	if err != nil {
		return nil, err
	}
	if g.IsOne() {
		return []*PolyOverField{f}, nil
	}

	rest, err := gffRec(g)
	if err != nil {
		return nil, err
	}

	denom := g
	for i := 0; i < len(rest); i++ {
		// Algorithm 23.13 step 3:
		// f1 = f / (gcdE(f) * (E^{-1}g1) * ... * (E^{-m+1}g_{m-1})).
		shifted, err := gosperShiftPolyByInt(rest[i], -(i + 1))
		if err != nil {
			return nil, fmt.Errorf("gffRec: backward shift failed: %w", err)
		}
		denom = denom.Mul(shifted)
	}

	f1, rem, err := PolyDivide(f, denom)
	if err != nil {
		return nil, fmt.Errorf("gffRec: exact division for f1 failed: %w", err)
	}
	if rem != nil && !rem.IsZero() {
		return nil, fmt.Errorf("gffRec: recursion invariant failed (non-zero remainder)")
	}

	f1 = normalizePolyOverFieldInput(f1)
	if f1 == nil || f1.IsZero() {
		return nil, fmt.Errorf("gffRec: invalid zero f1")
	}
	f1Monic, _, err := PolyMonic(f1)
	if err == nil && f1Monic != nil {
		f1 = normalizePolyOverFieldInput(f1Monic)
	}

	out := make([]*PolyOverField, 0, len(rest)+1)
	out = append(out, f1)
	out = append(out, rest...)
	return out, nil
}
