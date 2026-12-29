package polynomial

// Two steps of the weak normalizer (Bronstein, Symbolic Integration I, WeakNormalizer, p.183), split from
// rde_driver.go (Ferratica-mjw0q): "(a, b) <- ExtendedEuclidean(den(f)/d1, d1, num(f))", taken in K[t]
// when the field has algebraic constants, and "(n_1, ..., n_s) <- positive integer roots of r",
// r = resultant_t(a - z*Dd1, d1).

import (
	"fmt"
	"math/big"
	"sort"
)

// weakNormalizerNumerator is the step (a, b) <- ExtendedEuclidean(den(f)/d1, d1, num(f)) of WeakNormalizer
// (p.183): a = num(f) * (den(f)/d1)^(-1) mod d1. d1 comes from gcds taken in K[t], K carrying the field's
// algebraic constants (rdeSimplePoleFactor), so with such constants the division and the inverse are taken in
// K[t] too: plain arithmetic reads i as a free symbol, and den(f) = d1 * cof can hold only modulo i^2 + 1
// ("d1 does not divide den(f)" left the equation undecided, Ferratica-mjw0q). Without algebraic
// constants it is the plain computation.
func (d *rdeDriver) weakNormalizerNumerator(fNum, fDen, d1 *PolyOverField) (*PolyOverField, error) {
	if !noCancelAlgebraic(d.field) {
		cof, rem, err := PolyDivide(fDen, d1)
		if err != nil {
			return nil, err
		}
		if !normalizePolyOverFieldInput(rem).IsZero() {
			return nil, fmt.Errorf("weakNormalizer: d1 does not divide den(f)")
		}
		_, cofMod, err := PolyDivide(cof, d1)
		if err != nil {
			return nil, err
		}
		cofInv, err := PolyModInverse(normalizePolyOverFieldInput(cofMod), d1)
		if err != nil {
			return nil, err
		}
		_, a, err := PolyDivide(fNum.Mul(cofInv), d1)
		if err != nil {
			return nil, err
		}
		return normalizePolyOverFieldInput(a), nil
	}
	cof, rem, err := rdeNDDivide(fDen, d1, d.field)
	if err != nil {
		return nil, err
	}
	if rem, err = noCancelReduce(rem, d.field); err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("weakNormalizer: d1 does not divide den(f) in K[t]")
	}
	// cof * a = num(f) (mod d1), deg a < deg d1: the congruence form of the extended Euclidean step.
	a, _, err := ExtendedEuclideanWithField(normalizePolyOverFieldInput(cof), d1, fNum, d.field)
	if err != nil {
		return nil, err
	}
	return noCancelReduce(a, d.field)
}

// positiveIntegerRootCandidates returns a finite set of positive integers that contains every
// positive integer root of r(z) = resultant_t(d1, a - z*Dd1).
//
// The coefficients live in k, a purely transcendental extension of Q when every variable is
// transcendental. A substitution sigma of rational numbers for those variables that keeps
// deg_t(d1) is a ring homomorphism on the coefficients, and
// resultant_t(sigma d1, sigma B) = sigma(lc d1)^(deg sigma B - deg B) * sigma(r), so every
// integer root of r is a root of the specialized resultant (if that is not identically zero).
// Its integer roots come from a certified factorization over Q. Spurious candidates are harmless:
// the caller keeps only those n with gcd(a - n*Dd1, d1) nontrivial, which is exactly r(n) = 0.
//
// Every admissible substitution gives such a superset, so their INTERSECTION is one too. Up to
// rdeRootCandidateSpecializations of them are intersected: a residue that depends on a parameter
// (m at the pole of (1 + i*u)^m) specializes to a different integer at each point and drops out,
// while a true integer root is in every set. Each spurious candidate would otherwise cost an exact
// gcd over the parametric field (seconds to minutes over Q(i)(c, d, m, n)).
func (d *rdeDriver) positiveIntegerRootCandidates(d1, a, dd1 *PolyOverField) ([]int, bool) {
	varSet := map[string]bool{}
	for _, p := range []*PolyOverField{d1, a, dd1} {
		p = normalizePolyOverFieldInput(p)
		coeffs := []*RationalFunc{p.Const}
		for term := p.Head; term != nil; term = term.Next {
			coeffs = append(coeffs, term.Coeff)
		}
		for _, c := range coeffs {
			if c == nil {
				continue
			}
			for _, v := range rdeSortedVariables(c) {
				varSet[v] = true
			}
		}
	}
	// A single algebraic constant alpha stays symbolic: the resultant is reduced to its power-basis
	// representative sum_j R_j(z) alpha^j, and since 1, alpha, ... are linearly independent over
	// the other variables, an integer root of r is a root of every R_j. Other algebraic constants of
	// the field that d1, a and Dd1 do not mention are irrelevant: r has its coefficients in the
	// subfield Q(vars)(alpha) of the constant field, so r(n) = 0 is decided there
	// (rdeSingleConstantField).
	vars := make([]string, 0, len(varSet))
	alpha := ""
	algField := d.k.algebraicField()
	for v := range varSet {
		if d.k.varIsTranscendental(v) {
			vars = append(vars, v)
			continue
		}
		if alpha != "" || algField == nil || algField.GetAlgebraicConstant(v) == nil {
			return nil, false
		}
		alpha = v
	}
	if alpha != "" {
		if algField = rdeSingleConstantField(algField, alpha); algField == nil {
			return nil, false
		}
	}
	sort.Strings(vars)
	pureCoeffs := func(p *PolyOverField) bool {
		if alpha == "" {
			return polyOverFieldCoeffsArePureRationals(p)
		}
		p = normalizePolyOverFieldInput(p)
		coeffs := []*RationalFunc{p.Const}
		for term := p.Head; term != nil; term = term.Next {
			coeffs = append(coeffs, term.Coeff)
		}
		for _, c := range coeffs {
			if c == nil {
				continue
			}
			for _, v := range rdeSortedVariables(c) {
				if v != alpha {
					return false
				}
			}
		}
		return true
	}
	zName := generateUniqueVarName(d1, a, "rdeWZ")
	primes := rtSpecializationPrimes(8*len(vars) + 8)
	// specialized returns the positive integer roots of the specialized resultant at one point:
	// rdeSolved with the roots, rdeUndecided when the point is not admissible (try the next one),
	// rdeDecidedNoSolution when the roots cannot be determined at all.
	specialized := func(attempt int) ([]*big.Int, rdeDecision) {
		subs := map[string]*RationalFunc{}
		for i, v := range vars {
			subs[v] = NewRationalConst(big.NewRat(int64(primes[i+attempt*len(vars)]+attempt), 1))
		}
		sd1, sa, sdd1 := d1, a, dd1
		if len(subs) > 0 {
			var e1, e2, e3 error
			sd1, e1 = substituteInPolyOverFieldCoeffs(d1, subs)
			sa, e2 = substituteInPolyOverFieldCoeffs(a, subs)
			sdd1, e3 = substituteInPolyOverFieldCoeffs(dd1, subs)
			if e1 != nil || e2 != nil || e3 != nil || sd1 == nil || sa == nil || sdd1 == nil {
				return nil, rdeUndecided
			}
		}
		if normalizePolyOverFieldInput(sd1).Degree() != d1.Degree() ||
			!pureCoeffs(sd1) || !pureCoeffs(sa) || !pureCoeffs(sdd1) {
			return nil, rdeUndecided
		}
		// r(z) = resultant_t(d1, a - z*Dd1) at this point, by evaluation and interpolation in z
		// (rde_z_resultant.go), in the power basis of alpha. An integer root of r is a root of every
		// coordinate polynomial R_j, so the candidates are the integer roots they share.
		coords, ok := rdeZResultantCoords(sd1, sa, sdd1, alpha, algField)
		if !ok || rdeZDegree(coords) < 0 {
			return nil, rdeUndecided
		}
		var roots []*big.Int
		first := true
		for _, cj := range coords {
			rz := rdeQPolyIn(cj, zName)
			if rz.IsZero() {
				continue
			}
			rj, _, decided := rdeIntegerRootsQ(rz)
			if !decided {
				return nil, rdeDecidedNoSolution
			}
			if first {
				roots, first = rj, false
			} else {
				roots = rdeIntersectIntegers(roots, rj)
			}
		}
		positive := make([]*big.Int, 0, len(roots))
		for _, r := range roots {
			if r.Sign() > 0 {
				positive = append(positive, r)
			}
		}
		return positive, rdeSolved
	}
	return intersectRootCandidates(len(vars), specialized)
}

// intersectRootCandidates intersects the candidate sets of up to rdeRootCandidateSpecializations
// admissible specialization points of numVars variables. specialized returns rdeSolved with the
// positive integer roots at a point, rdeUndecided when the point is not admissible, and
// rdeDecidedNoSolution when the roots cannot be determined at all.
func intersectRootCandidates(numVars int, specialized func(attempt int) ([]*big.Int, rdeDecision)) ([]int, bool) {
	// kept is the intersection so far, in the order of the first admissible point; a later point
	// that cannot be used leaves it as it is (each admissible point alone gives a superset).
	var kept []*big.Int
	admissible := 0
	for attempt := 0; attempt < 8 && admissible < rdeRootCandidateSpecializations; attempt++ {
		roots, dec := specialized(attempt)
		if dec == rdeUndecided {
			continue
		}
		if dec == rdeDecidedNoSolution {
			if admissible == 0 {
				return nil, false
			}
			break
		}
		if admissible == 0 {
			kept = roots
		} else {
			kept = rdeIntersectIntegers(kept, roots)
		}
		admissible++
		// Without transcendental variables every point is the identity, and an empty set stays empty.
		if numVars == 0 || len(kept) == 0 {
			break
		}
	}
	if admissible == 0 {
		return nil, false
	}
	out := make([]int, 0, len(kept))
	for _, r := range kept {
		if !r.IsInt64() || r.Int64() > rdeMaxIndex {
			return nil, false
		}
		out = append(out, int(r.Int64()))
	}
	return out, true
}

// rdeRootCandidateSpecializations is the number of admissible specialization points whose
// candidate sets positiveIntegerRootCandidates intersects. Any number >= 1 is correct (each set
// contains every positive integer root); more points only remove more spurious candidates.
const rdeRootCandidateSpecializations = 3

// rdeIntersectIntegers returns the elements of first that also occur in second, in first's order.
func rdeIntersectIntegers(first, second []*big.Int) []*big.Int {
	out := make([]*big.Int, 0, len(first))
	for _, x := range first {
		for _, y := range second {
			if x.Cmp(y) == 0 {
				out = append(out, x)
				break
			}
		}
	}
	return out
}

// rdeSingleConstantField returns a field whose constant field is Q(alpha) alone, with alpha's
// minimal polynomial and root index taken from fld, or nil when fld has no such constant or alpha's
// minimal polynomial mentions another of fld's algebraic constants (a nested constant). With one
// algebraic constant in fld it returns fld itself, unchanged.
//
// It is for computations whose inputs mention no algebraic constant other than alpha and no
// algebraic function generator: their coefficients lie in Q(vars)(alpha), a subfield of the true
// constant field, and an identity holds in the subfield iff it holds in the field. Other constants
// of fld may even be dependent on alpha (a parallel-Risch factorization adjoins sqrt(-4) next to an
// i that is already there, which makes fld a product of fields); they cannot affect the result.
func rdeSingleConstantField(fld *DifferentialField, alpha string) *DifferentialField {
	if fld == nil || fld.ConstField == nil {
		return nil
	}
	ac := fld.GetAlgebraicConstant(alpha)
	if ac == nil || ac.MinimalPoly == nil {
		return nil
	}
	if len(fld.ConstField.AlgebraicConstants) == 1 {
		return fld
	}
	// A nested constant (c1^2 = a + i*b, built from sqrt(a+i*b)) has a relation over the OTHER constants; alone,
	// those would be free symbols and the power basis of alpha would not be one (review of mjw0q: an element equal
	// to 3 read as "not an integer"). No such field.
	for _, v := range collectPolyVariables(ac.MinimalPoly) {
		if v != alpha && fld.GetAlgebraicConstant(v) != nil {
			return nil
		}
	}
	out := NewDifferentialField(fld.BaseVar)
	if err := out.AddAlgebraicConstant(ac.MinimalPoly, alpha, ac.RootIndex); err != nil {
		return nil
	}
	return out
}
