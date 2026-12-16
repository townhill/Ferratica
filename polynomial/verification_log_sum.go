package polynomial

import "fmt"

// logDerivSum accumulates the derivative D(Σ cᵢ log vᵢ) = Σ cᵢ D(vᵢ)/vᵢ of several log parts
// (Ferratica-suq03).
//
// Each part contributes a fraction of PolyOverField values whose main variable is whichever of the
// base variable x and a generator such as y1 the part's argument is written in. Two genuine
// polynomials in different variables cannot be combined in PolyOverField, so
//
//   - while every contribution shares one main variable, the sum is the ordinary PolyOverField
//     fraction (a/b + c/d = (ad + bc)/(bd)), exactly as before;
//   - at the first contribution whose variable differs from the others, the sum so far and the
//     contribution are moved into the multivariate RationalFunc (polyOverFieldFracToRationalFuncMultivariate),
//     where x and y1 are two variables of one ring, and the sum stays there. result then returns it as
//     a constant PolyOverField over 1, the encoding differentiateRealLogParts and
//     differentiateArctanParts use.
type logDerivSum struct {
	num, den *PolyOverField // the sum while all contributions share a main variable
	flat     *RationalFunc  // the sum in the multivariate field once they do not; nil before then
}

func newLogDerivSum() *logDerivSum {
	return &logDerivSum{num: NewPolyOverFieldZero(), den: NewPolyOverFieldConst(rationalOne)}
}

// add adds the fraction num/den to the sum.
func (s *logDerivSum) add(num, den *PolyOverField) error {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if s.flat == nil && polyOverFieldsShareMainVar(s.num, s.den, num, den) {
		s.num, s.den = addRationalFunctions(s.num, s.den, num, den)
		return nil
	}
	cur := s.flat
	if cur == nil {
		var err error
		if cur, err = polyOverFieldFracToRationalFuncMultivariate(s.num, s.den); err != nil {
			return fmt.Errorf("log derivative sum: %w", err)
		}
	}
	term, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return fmt.Errorf("log derivative sum: %w", err)
	}
	s.flat = cur.Add(term).Simplify()
	return nil
}

// result returns the sum as a fraction num/den.
func (s *logDerivSum) result() (num, den *PolyOverField) {
	if s.flat == nil {
		return s.num, s.den
	}
	if s.flat.IsZero() {
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)
	}
	return NewPolyOverFieldConst(s.flat), NewPolyOverFieldConst(rationalOne)
}

// polyOverFieldsShareMainVar reports whether the non-constant polynomials among ps all have one main
// variable, i.e. whether they can be added and multiplied as PolyOverField values. A constant
// carries no main variable and combines with every polynomial.
func polyOverFieldsShareMainVar(ps ...*PolyOverField) bool {
	main := ""
	for _, p := range ps {
		p = normalizePolyOverFieldInput(p)
		if p.Var == "" {
			continue
		}
		if main == "" {
			main = p.Var
		} else if p.Var != main {
			return false
		}
	}
	return true
}
