package polynomial

import "fmt"

// FullPartialFraction computes a complete partial fraction decomposition of f.
//
// It follows the Chapter 2.7 structure:
//  1. polynomial division,
//  2. squarefree decomposition of denominator,
//  3. Laurent/partial-fraction contributions per multiplicity block.
//
// The result is represented over irreducible denominator factors in K[x].
func FullPartialFraction(f *RationalFunc, fieldVar string) (*PartialFractionResult, error) {
	if f == nil {
		return &PartialFractionResult{
			PolynomialPart: NewPolyOverFieldZero(),
			Terms:          nil,
		}, nil
	}
	if fieldVar == "" {
		fieldVar = f.Num.Var
		if fieldVar == "" {
			fieldVar = f.Den.Var
		}
		if fieldVar == "" {
			return nil, fmt.Errorf("FullPartialFraction: unable to infer main variable")
		}
	}

	num, err := PolyMVToPolyOverFieldSafe(f.Num, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("FullPartialFraction: numerator conversion failed: %w", err)
	}
	den, err := PolyMVToPolyOverFieldSafe(f.Den, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("FullPartialFraction: denominator conversion failed: %w", err)
	}
	return fullPartialFractionFromNumDen(num, den)
}

// LaurentSeries returns the contribution of a multiplicity block F^n to the full
// partial fraction decomposition of A/D.
func LaurentSeries(A, D, F *PolyOverField, n int) (*PartialFractionResult, error) {
	if A == nil || D == nil {
		return nil, fmt.Errorf("LaurentSeries: nil polynomial input")
	}
	if D.IsZero() {
		return nil, fmt.Errorf("LaurentSeries: zero denominator polynomial")
	}
	if F == nil || F.Degree() <= 0 || n <= 0 {
		return &PartialFractionResult{
			PolynomialPart: NewPolyOverFieldZero(),
			Terms:          nil,
		}, nil
	}

	full, err := fullPartialFractionFromNumDen(A, D)
	if err != nil {
		return nil, err
	}
	if full == nil {
		return &PartialFractionResult{
			PolynomialPart: NewPolyOverFieldZero(),
			Terms:          nil,
		}, nil
	}

	terms := make([]PartialFractionTerm, 0, len(full.Terms))
	for _, term := range full.Terms {
		if term.Denominator == nil || term.Denominator.IsZero() {
			continue
		}
		if len(term.Numerators) != n {
			continue
		}
		_, rem, err := PolyDivide(F, term.Denominator)
		if err != nil || !rem.IsZero() {
			continue
		}
		terms = append(terms, term)
	}

	return &PartialFractionResult{
		PolynomialPart: NewPolyOverFieldZero(),
		Terms:          terms,
	}, nil
}

func fullPartialFractionFromNumDen(num, den *PolyOverField) (*PartialFractionResult, error) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if den == nil || den.IsZero() {
		return nil, fmt.Errorf("FullPartialFraction: zero denominator")
	}

	q, r, err := PolyDivide(num, den)
	if err != nil {
		return nil, fmt.Errorf("FullPartialFraction: polynomial division failed: %w", err)
	}
	if r.IsZero() {
		return &PartialFractionResult{
			PolynomialPart: q,
			Terms:          nil,
		}, nil
	}

	denominators, exponents, content, err := extractCRTPartialFractionFactors(den)
	if err != nil {
		return nil, fmt.Errorf("FullPartialFraction: denominator factor extraction failed: %w", err)
	}
	if len(denominators) == 0 {
		// No non-constant factors => denominator is constant content.
		if content == nil || content.IsZero() {
			return nil, fmt.Errorf("FullPartialFraction: invalid constant denominator content")
		}
		scaledR := r.Mul(NewPolyOverFieldConst(content.Inv()))
		return &PartialFractionResult{
			PolynomialPart: q.Add(scaledR),
			Terms:          nil,
		}, nil
	}

	adjustedNum := r
	if content != nil && !content.IsZero() && !content.IsOne() {
		adjustedNum = adjustedNum.Mul(NewPolyOverFieldConst(content.Inv()))
	}
	pf, err := PartialFraction(adjustedNum, denominators, exponents)
	if err != nil {
		return nil, fmt.Errorf("FullPartialFraction: PartialFraction failed: %w", err)
	}
	if pf.PolynomialPart == nil {
		pf.PolynomialPart = NewPolyOverFieldZero()
	}
	pf.PolynomialPart = pf.PolynomialPart.Add(q)
	return pf, nil
}
