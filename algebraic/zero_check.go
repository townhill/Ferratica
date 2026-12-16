package algebraic

import "ferratica/polynomial"

func polyOverFieldZeroInField(p *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if field != nil {
		if rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(p); err == nil && rf != nil {
			if reduced, err := polynomial.ReduceRationalFuncModuloField(rf, field); err == nil && reduced != nil {
				// Zero detection only depends on the numerator being zero; full
				// RationalFunc simplification here is unnecessary and can be
				// prohibitively expensive for large algebraic reductions.
				if reduced.IsZero() {
					return true
				}
			}
		}
	}
	if p.Const != nil && !polynomial.IsZeroInField(p.Const, field) {
		return false
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !polynomial.IsZeroInField(term.Coeff, field) {
			return false
		}
	}
	return true
}
