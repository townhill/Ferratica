package polynomial

import "sort"

// factorMonicOverRationalFunctions factors the monic polynomial p over the field of rational functions in
// the symbols of its coefficients. The squarefree part p/gcd(p, p') is factored by Hensel lifting
// (factor_monic_hensel.go), and the multiplicities are found by division. The monic factors are listed
// with multiplicity, and their product is recomputed and compared with p. nil means that p was not
// factored; it says nothing about p.
func factorMonicOverRationalFunctions(p *PolyOverField) []*PolyOverField {
	if p == nil || p.Degree() < 1 || !p.LeadingCoeff().IsOne() {
		return nil
	}
	factors, ok, maybeRepeated := factorMonicSquarefreeByHensel(p)
	if ok && productIs(factors, p) {
		return factors
	}
	if !maybeRepeated {
		return nil
	}
	derivative, err := p.Differentiate()
	if err != nil {
		return nil
	}
	repeated, err := PolyGCDTuned(p, derivative)
	if err != nil || repeated == nil || repeated.Degree() < 1 {
		return nil
	}
	radical, ok := polyExactQuotient(p, repeated)
	if !ok {
		return nil
	}
	radical = polyOverFieldScaled(radical, radical.LeadingCoeff().Inv())
	simple, ok, _ := factorMonicSquarefreeByHensel(radical)
	if !ok {
		return nil
	}
	factors = nil
	rest := p
	for _, q := range simple {
		for {
			quotient, divides := polyExactQuotient(rest, q)
			if !divides {
				break
			}
			factors, rest = append(factors, q), quotient
		}
	}
	if !productIs(factors, p) {
		return nil
	}
	return factors
}

func productIs(factors []*PolyOverField, p *PolyOverField) bool {
	product := NewPolyOverFieldConst(rationalOne)
	for _, f := range factors {
		product = product.Mul(f)
	}
	return polyOverFieldCoefficientsEqual(product, p)
}

// FactorMonicOverRationalFunctions is factorMonicOverRationalFunctions for the other packages: the monic
// irreducible factors of the monic polynomial p over the field of rational functions in the symbols of its
// coefficients, listed with multiplicity, or nil when p was not factored (which says nothing about p).
func FactorMonicOverRationalFunctions(p *PolyOverField) []*PolyOverField {
	return factorMonicOverRationalFunctions(p)
}

// PolyOverFieldCoefficientVariables lists the symbols that occur in the coefficients of p.
func PolyOverFieldCoefficientVariables(p *PolyOverField) []string {
	seen := map[string]bool{}
	addPolyOverFieldCoefficientVariables(p, seen)
	out := make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Strings(out)
	return out
}
