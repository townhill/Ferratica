package polynomial

import (
	"math/big"
	"sort"
)

// A proof that D(f) != 0 over a tower with algebraic FUNCTION generators (Ferratica-8rv3v).
//
// constantTower.derivativeNonzeroAtPoint does this over a tower of algebraic CONSTANTS and gives up as
// soon as sqrt(1+x) appears. Every slow call of IsConstantUnderFieldDerivation in the inverse-secant rows
// with half powers is over such a tower, and returns "not constant" after forming and reducing D(f).
//
// THE LEMMA. Let X be the generators that are not algebraic (the base variable, the transcendental
// monomials, the parameters), and y_1, ..., y_s the algebraic ones, bottom of the tower first, y_j with
// relation m_j. For f = A/B and D(v) = n_v/d_v the chain rule, which is what DerivPolyMV computes, gives
//
//	N := B^2 * prod_v d_v * D(f) = sum_v (A_v*B - A*B_v) * n_v * prod_{w != v} d_w,
//
// the sums and products over the variables v of f with D(v) != 0; A_v = dA/dv, B_v = dB/dv. Let p assign a
// rational number to every element of X that occurs, and let O be the ring of the rational functions in X
// whose denominators do not vanish at p. Suppose the coefficients of m_j are polynomials in
// y_1, ..., y_{j-1} over O and its leading coefficient is a unit of O. Then:
//
//  1. R = O[y_1..y_s]/(m_1..m_s) is a free O-module on the power products y^e, 0 <= e_j < deg m_j: division
//     with remainder by a polynomial whose leading coefficient is a unit exists and is unique over any
//     commutative ring (Lang, Algebra, Ch. IV §1, Theorem 1.1, printed pp.173-174).
//  2. Evaluation at p is a ring homomorphism from R onto S = Q[y_1..y_s]/(m_1(p)..m_s(p)), because the
//     m_j(p) keep their degrees.
//  3. N lies in R. If its image in S is nonzero, N is not zero modulo the relations.
//
// S need not be a field, and no denominator of f or of a D(v) has to be nonzero at p: they are multiplied
// out before evaluating. A zero image decides nothing.
//
// AGREEMENT WITH THE EXACT TEST. The exact test writes the same D(f) in lower terms N'/M', N = g*N', and
// answers "constant" only when N' reduces to zero modulo the relations; then so does N. So "nonzero at p"
// implies that the exact test would answer "not constant": this is a shortcut, never a different verdict.
//
// COST. Substitutions and remainders by polynomials with rational leading coefficients: no gcd of
// multivariate polynomials, no inversion and no derivative of a rational function.
//
// THE CASE s = 0 (Ferratica-90ddx). With no algebraic generator, R = O and S = Q: evaluation at p is
// a ring homomorphism from O to Q, and every generator of the tower (x, the logarithms, exponentials and
// tangents, the parameters) gets a value. N(p) != 0 then proves N != 0, so D(f) = N/(B^2 * prod_v d_v) != 0.
// The plain test IsConstantWithDerivation works in the same free polynomial ring: it answers "constant"
// only when the numerator of D(f) is the zero polynomial, and then N is zero too. So, again, a claim is a
// shortcut and never a different verdict. provesDerivativeNonzeroOverTranscendentalTower is this case.

// algebraicTowerPointAttempts bounds the points tried. All 1,569 slow calls measured were decided at the
// first one; a point that decides nothing only hands the question to the exact test.
const algebraicTowerPointAttempts = 2

// algebraicRelation is one algebraic generator and its relation as a polynomial in that generator.
type algebraicRelation struct {
	name string
	mod  *PolyOverField
}

// algebraicTowerRelations lists the algebraic generators of field, bottom first: the algebraic constants,
// then the algebraic extensions. ok is false when one of them cannot be read.
func algebraicTowerRelations(field *DifferentialField) (relations []algebraicRelation, ok bool) {
	if field.ConstField != nil {
		for _, ac := range field.ConstField.AlgebraicConstants {
			name := algebraicConstantVariable(ac)
			if name == "" {
				return nil, false
			}
			mod, err := polyMVToPolyOverFieldByVar(ac.MinimalPoly, name)
			if err != nil {
				return nil, false
			}
			relations = append(relations, algebraicRelation{name: name, mod: normalizePolyOverFieldInput(mod)})
		}
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
			continue
		}
		mod := normalizePolyOverFieldInput(ext.MinimalPoly)
		name := ext.Var
		if name == "" {
			name = mod.Var
		}
		relations = append(relations, algebraicRelation{name: name, mod: mod})
	}
	seen := map[string]bool{}
	for _, rel := range relations {
		if rel.name == "" || rel.mod.Var != rel.name || rel.mod.Degree() < 1 || seen[rel.name] {
			return nil, false
		}
		seen[rel.name] = true
	}
	return relations, true
}

// provesDerivativeNonzeroOverAlgebraicTower returns true only when it has PROVED D(f) != 0 in field, by the
// lemma in the file comment. false means "not decided here".
func provesDerivativeNonzeroOverAlgebraicTower(f *RationalFunc, field *DifferentialField) bool {
	if f == nil || f.IsZero() || field == nil || field.DerivOp == nil {
		return false
	}
	relations, ok := algebraicTowerRelations(field)
	if !ok || len(relations) == 0 {
		return false
	}
	return provesDerivativeNonzeroAtRationalPoints(f, field.DerivOp, relations)
}

// provesDerivativeNonzeroOverTranscendentalTower returns true only when it has PROVED D(f) != 0 in a field
// with no algebraic constant and no algebraic extension, by the case s = 0 of the lemma in the file comment.
// false means "not decided here"; a tower with algebraic generators is declined, because its point must
// respect their relations (provesDerivativeNonzeroOverAlgebraicTower).
func provesDerivativeNonzeroOverTranscendentalTower(f *RationalFunc, field *DifferentialField) bool {
	if f == nil || f.IsZero() || field == nil || field.DerivOp == nil || fieldHasAlgebraicExtension(field) {
		return false
	}
	return provesDerivativeNonzeroAtRationalPoints(f, field.DerivOp, nil)
}

// provesDerivativeNonzeroAtRationalPoints is the lemma of the file comment for the given relations, bottom
// first, which may be none: it evaluates N at up to algebraicTowerPointAttempts rational points and returns
// true only when one image is nonzero.
func provesDerivativeNonzeroAtRationalPoints(f *RationalFunc, D *DiffOperator, relations []algebraicRelation) bool {
	derivatives := D.VarDeriv
	var moving []string // the variables of f with a nonzero derivative
	mentioned := map[string]bool{}
	for _, v := range rdeSortedVariables(f) {
		mentioned[v] = true
		dv := derivatives[v]
		if dv == nil || dv.IsZero() {
			continue
		}
		moving = append(moving, v)
		collectRationalFuncVars(dv, mentioned)
	}
	if len(moving) == 0 {
		return false
	}
	// Every generator counts, also one that relationsReaching leaves out: a generator must never get a value.
	isGenerator := map[string]bool{}
	for _, rel := range relations {
		isGenerator[rel.name] = true
	}
	relations = relationsReaching(relations, mentioned)
	var names []string
	for v := range mentioned {
		if !isGenerator[v] {
			names = append(names, v)
		}
	}
	sort.Strings(names)

	primes := rtSpecializationPrimes(algebraicTowerPointAttempts * len(names))
	for attempt := 0; attempt < algebraicTowerPointAttempts; attempt++ {
		point := make(map[string]*big.Rat, len(names))
		for j, v := range names {
			// Denominators 3 and 5: the branch points and poles of these towers are mostly integers.
			point[v] = big.NewRat(int64(primes[attempt*len(names)+j]), int64(3+2*attempt))
		}
		special, ok := specializeAlgebraicTower(relations, point)
		if !ok {
			continue
		}
		if special.derivativeNumeratorIsNonzero(f, moving, derivatives) {
			return true
		}
	}
	return false
}

// relationsReaching returns the relations (bottom first) of the generators in mentioned and of the
// generators their coefficients mention, and adds the coefficients' variables to mentioned. A relation
// mentions lower generators only, so one pass from the top is enough. specializeAlgebraicTower declines a
// relation that breaks this: the higher generator has no value and is not below.
func relationsReaching(relations []algebraicRelation, mentioned map[string]bool) []algebraicRelation {
	used := make([]bool, len(relations))
	for i := len(relations) - 1; i >= 0; i-- {
		if mentioned[relations[i].name] {
			used[i] = true
			collectPolyOverFieldCoeffVars(relations[i].mod, mentioned)
		}
	}
	var out []algebraicRelation
	for i, rel := range relations {
		if used[i] {
			out = append(out, rel)
		}
	}
	return out
}

// specializedAlgebraicTower is the ring S of the file comment: the relations at a rational point, bottom
// first, and the point.
type specializedAlgebraicTower struct {
	point     map[string]*big.Rat
	relations []algebraicRelation
}

// specializeAlgebraicTower evaluates the relations (bottom first) at point, which assigns every variable
// that is not a generator. ok is false when a hypothesis of the lemma fails there: a coefficient's
// denominator mentions a generator or vanishes at the point, a coefficient mentions a generator that is not
// lower in the tower, or the leading coefficient mentions a generator or vanishes.
func specializeAlgebraicTower(relations []algebraicRelation, point map[string]*big.Rat) (*specializedAlgebraicTower, bool) {
	special := &specializedAlgebraicTower{point: point}
	lower := map[string]bool{}
	for _, rel := range relations {
		degree := rel.mod.Degree()
		mod := NewPolyOverFieldZero()
		add := func(c *RationalFunc, exp int) bool {
			if c == nil || c.IsZero() {
				return true
			}
			den, num := special.at(c.Den), special.at(c.Num)
			if den.IsZero() || !den.IsConstant() {
				return false
			}
			// What the point leaves in num are generators.
			for _, v := range collectPolyVariables(c.Num) {
				if _, assigned := point[v]; !assigned && (exp == degree || !lower[v]) {
					return false
				}
			}
			mod = mod.Add(NewPolyOverFieldMonomial(rel.name, NewRationalFunc(num, den), exp))
			return true
		}
		if !add(rel.mod.Const, 0) {
			return nil, false
		}
		for t := rel.mod.Head; t != nil; t = t.Next {
			if !add(t.Coeff, t.Exp) {
				return nil, false
			}
		}
		mod = normalizePolyOverFieldInput(mod)
		if mod.Degree() != degree {
			return nil, false // the leading coefficient vanishes at the point
		}
		special.relations = append(special.relations, algebraicRelation{name: rel.name, mod: mod})
		lower[rel.name] = true
	}
	return special, true
}

// at substitutes the point for the generators that are not algebraic.
func (s *specializedAlgebraicTower) at(p *PolyMV) *PolyMV {
	return substituteRatAssignmentPolyMV(p, s.point)
}

// reduce writes p, a polynomial in the algebraic generators over Q, in the power-product basis of S. ok is
// false when the conversion fails; the value is exact, since the caller adds reduced terms.
func (s *specializedAlgebraicTower) reduce(p *PolyMV) (*PolyMV, bool) {
	for i := len(s.relations) - 1; i >= 0 && !p.IsZero(); i-- {
		inGenerator, err := polyMVToPolyOverFieldByVar(p, s.relations[i].name)
		if err != nil {
			return nil, false
		}
		remainder, err := polyReduceMod(inGenerator, s.relations[i].mod)
		if err != nil {
			return nil, false
		}
		value, err := PolyOverFieldToRationalFuncMultivariate(remainder)
		if err != nil || value == nil || value.Den.IsZero() || !value.Den.IsConstant() {
			return nil, false
		}
		p = value.Num.Mul(NewPolyConst(new(big.Rat).Inv(value.Den.Const)))
	}
	return p, true
}

// derivativeNumeratorIsNonzero reports whether the image of N (file comment) in S is proved nonzero.
func (s *specializedAlgebraicTower) derivativeNumeratorIsNonzero(f *RationalFunc, moving []string, derivatives map[string]*RationalFunc) bool {
	failed := false
	value := func(p *PolyMV) *PolyMV {
		reduced, ok := s.reduce(p)
		if !ok {
			failed = true
			return polyZero
		}
		return reduced
	}
	a, b := value(s.at(f.Num)), value(s.at(f.Den))
	nums, dens := make([]*PolyMV, len(moving)), make([]*PolyMV, len(moving))
	for i, v := range moving {
		nums[i], dens[i] = value(s.at(derivatives[v].Num)), value(s.at(derivatives[v].Den))
	}
	sum := polyZero
	for i, v := range moving {
		av, bv := value(s.at(partialDerivative(f.Num, v))), value(s.at(partialDerivative(f.Den, v)))
		term := value(value(av.Mul(b).Sub(a.Mul(bv))).Mul(nums[i]))
		for j := range moving {
			if j != i {
				term = value(term.Mul(dens[j]))
			}
		}
		sum = sum.Add(term)
	}
	return !failed && !sum.IsZero()
}
