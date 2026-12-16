package polynomial

import (
	"errors"
	"fmt"
)

// Inversion in K(x) = k(x)[z]/(P(z)) by a multiplication-matrix solve rather than by an
// extended Euclidean remainder sequence.
//
// Why the degree cannot simply be avoided: Trager Ch.5 (printed p.276) is explicit that the
// roots of R are nonzero rational multiples of the residues, so the splitting field of R is
// the minimal extension containing all of them, and "there is no escaping this expense since
// this is the smallest extension in which the answer can be expressed". For the cubic-radical
// family the residue field is genuinely of degree six — on y³ = 1−x³ the poles q = x²−x+1
// carry residues z = y/(2x−1) satisfying 27z⁶+4 = 0 — so the only thing open to improvement
// is the arithmetic performed inside that field, not the field itself.
//
// Why the Euclidean route was the wrong arithmetic: polyOverFieldExtGCD runs a classical
// (not fraction-free) remainder sequence over PolyOverField, whose coefficients are
// RationalFuncs in x. Every PolyDivide step divides through by a leading coefficient, and
// each resulting RationalFunc operation calls Simplify — i.e. PolyMVGCD on multivariate
// operands whose degrees grow with each iteration. At degree six over ℚ(x) the coefficients
// swell without bound and verification never returns.
//
// Solving a·u ≡ 1 (mod P) for the n unknown coefficients of u is the same mathematics with
// structurally bounded work: the multiplication matrix has exactly n columns, each obtained
// by one multiply-and-reduce, and the solve is a single O(n³) elimination. There is no
// remainder sequence, hence no degree-growing GCD chain.

// InvertModMinimalPolynomial returns u with a·u ≡ 1 (mod minPoly), as a polynomial in algVar
// of degree < deg(minPoly), computed by the multiplication-matrix solve described below.
//
// Callers should prefer this to an extended Euclidean remainder sequence (PolyXGCD,
// polyOverFieldExtGCD) whenever the coefficients are RationalFuncs: the Bézout cofactor those
// produce is correct but wildly unreduced, because every step cross multiplies without
// reducing. In the cubic-radical case v⁻¹ came back with a degree-32 denominator in x carrying
// fifty-digit integer coefficients where the true inverse has a handful of terms, and that
// size then propagated into every downstream residue-field operation.
func InvertModMinimalPolynomial(a, minPoly *PolyOverField, algVar string, fields ...*DifferentialField) (*PolyOverField, error) {
	return invertModMinimalPolynomialMetered(a, minPoly, algVar, fields, nil)
}

// invertModMinimalPolynomialMetered is InvertModMinimalPolynomial with the work of the
// multiplication-matrix solve charged to meter (Ferratica-nsczg); a nil meter is the
// unmetered call.
func invertModMinimalPolynomialMetered(a, minPoly *PolyOverField, algVar string, fields []*DifferentialField, meter *fieldWorkMeter) (*PolyOverField, error) {
	if inv, ok := invertScalarOrMonomialModMinimalPolynomial(a, minPoly, algVar, fields); ok {
		return inv, nil
	}
	return invertInKByMultiplicationMatrixMetered(a, minPoly, algVar, constantFieldNormalizer(fields), meter)
}

// invertInKByMultiplicationMatrix returns u with a·u ≡ 1 (mod minPoly), as a polynomial in
// algVar of degree < deg(minPoly). It reports an error when a is not invertible.
// norm bounds the representation of every intermediate in the coefficient field. It is required
// when minPoly's coefficients themselves live in an algebraic extension: the reduction below only
// recombines them, and Simplify is a rational-function gcd that cannot collapse c1^2 -> 3, so the
// CONSTANT's degree would otherwise grow without bound even though its true degree is < [K:Q].
// A nil norm reproduces the historic behaviour exactly.
func invertInKByMultiplicationMatrix(a, minPoly *PolyOverField, algVar string, norm RFNormalizer) (*PolyOverField, error) {
	return invertInKByMultiplicationMatrixMetered(a, minPoly, algVar, norm, nil)
}

// invertInKByMultiplicationMatrixMetered charges every column of the multiplication matrix, every
// Bareiss intermediate and the inverse itself to meter, so an inversion whose representation
// swells is declined with errPolynomialCoefficientWorkBudget instead of running on
// (Ferratica-nsczg).
func invertInKByMultiplicationMatrixMetered(a, minPoly *PolyOverField, algVar string, norm RFNormalizer, meter *fieldWorkMeter) (*PolyOverField, error) {
	if minPoly == nil {
		return nil, fmt.Errorf("invertInKByMultiplicationMatrix: nil minimal polynomial")
	}
	n := minPoly.Degree()
	if n < 1 {
		return nil, fmt.Errorf("invertInKByMultiplicationMatrix: minimal polynomial must have positive degree")
	}
	if a == nil || a.IsZero() {
		return nil, fmt.Errorf("invertInKByMultiplicationMatrix: cannot invert zero")
	}

	// Column j of the multiplication-by-a matrix is the coefficient vector of a·z^j mod P.
	// Building it by repeated multiply-by-z keeps every intermediate reduced, so no
	// coefficient ever carries more than deg(P) terms.
	// Normalize the coefficients after every reduction. RationalFunc.Add cross multiplies
	// rather than reducing, so a/b + c/d becomes (ad+cb)/(bd) even when b = d — repeated
	// reduction squares the denominators and the columns swell even though the true
	// coefficients stay small (P has coefficients in the constant field, so reduction only
	// ever recombines them with constants). Re-canonicalizing each coefficient keeps every
	// entry at its actual size, and each Simplify acts on one small coefficient rather than
	// on an accumulated product.
	z := NewPolyOverFieldMonomial(algVar, NewRationalOne(), 1)
	aug := NewRFMatrix(n, n+1)
	cur := normalizePolyOverFieldCoeffs(norm, simplifyPolyOverFieldCoeffs(reduceModMinPoly(a, minPoly, algVar)))
	if cur == nil || cur.IsZero() {
		return nil, fmt.Errorf("invertInKByMultiplicationMatrix: element reduces to zero modulo the minimal polynomial")
	}
	if err := meter.chargePOF(cur); err != nil {
		return nil, err
	}
	for j := 0; j < n; j++ {
		if j > 0 {
			cur = normalizePolyOverFieldCoeffs(norm, simplifyPolyOverFieldCoeffs(reduceModMinPoly(cur.Mul(z), minPoly, algVar)))
			if err := meter.chargePOF(cur); err != nil {
				return nil, err
			}
		}
		col := polyOverFieldCoeffVector(cur, algVar, n)
		for i := 0; i < n; i++ {
			aug.Set(i, j, col[i])
		}
	}

	// Solve M·u = e₀ in one fraction-free Bareiss pass. The former Cramer
	// implementation computed one n×n determinant and n separate (n-1)×(n-1)
	// minors. Bareiss elimination applies the same Sylvester minor identity once
	// to the augmented system, then back-substitutes exactly.
	aug.Set(0, n, NewRationalOne())
	u, err := solveLinearSystemAugmentedBareissMetered(aug, norm, meter)
	if err != nil {
		if errors.Is(err, errPolynomialCoefficientWorkBudget) {
			return nil, err
		}
		return nil, fmt.Errorf(
			"invertInKByMultiplicationMatrix: multiplication solve failed: %w",
			err,
		)
	}

	inv := NewPolyOverFieldZero()
	for i := 0; i < n; i++ {
		if u[i] == nil || u[i].IsZero() {
			continue
		}
		inv = inv.Add(NewPolyOverFieldMonomial(algVar, u[i], i))
	}
	if inv.IsZero() {
		return nil, fmt.Errorf("invertInKByMultiplicationMatrix: element is not invertible modulo the minimal polynomial")
	}
	if err := meter.chargePOF(inv); err != nil {
		return nil, err
	}
	if err := meter.chargeProduct(a, inv); err != nil {
		return nil, err
	}

	// A singular multiplication matrix means a is a zero divisor — which happens when
	// minPoly is reducible. SolveLinearSystemAugmented reports free variables as 0 rather
	// than failing, so confirm the result really is an inverse instead of trusting it.
	// Normalize before the identity test. Over a coefficient field K the product reduces to 1
	// only AFTER the constant's relation is applied (c1^2 -> 3), so an un-normalized check would
	// reject a correct inverse as "not invertible". Same reason the Bareiss residual check
	// normalizes.
	check := normalizePolyOverFieldCoeffs(norm,
		reduceModMinPoly(reduceModMinPoly(a, minPoly, algVar).Mul(inv), minPoly, algVar))
	if !polyOverFieldIsOne(check) {
		return nil, fmt.Errorf("invertInKByMultiplicationMatrix: element is not invertible modulo the minimal polynomial")
	}

	return inv, nil
}

// polyOverFieldCoeffVector returns the coefficients of p by degree in algVar for degrees
// 0..n-1. A p whose variable is not algVar is a scalar with respect to algVar and lands
// entirely in position 0.
func polyOverFieldCoeffVector(p *PolyOverField, algVar string, n int) []*RationalFunc {
	v := make([]*RationalFunc, n)
	for i := range v {
		v[i] = NewRationalZero()
	}
	if p == nil || p.IsZero() || n <= 0 {
		return v
	}
	if p.Var != algVar {
		if rf, err := polyOverFieldToRationalFuncMultivariate(p); err == nil && rf != nil {
			v[0] = rf
		}
		return v
	}
	if p.Const != nil && !p.Const.IsZero() {
		v[0] = v[0].Add(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() || t.Exp < 0 || t.Exp >= n {
			continue
		}
		v[t.Exp] = v[t.Exp].Add(t.Coeff)
	}
	return v
}

// polyOverFieldIsOne reports whether p is the constant 1.
func polyOverFieldIsOne(p *PolyOverField) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if p.Degree() > 0 {
		return false
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil || rf == nil {
		return false
	}
	return rf.Sub(NewRationalOne()).Simplify().IsZero()
}

// normalizePolyOverFieldCoeffs maps norm over every coefficient of p.
func normalizePolyOverFieldCoeffs(norm RFNormalizer, p *PolyOverField) *PolyOverField {
	if norm == nil || p == nil || p.IsZero() {
		return p
	}
	out := &PolyOverField{Var: p.Var, Const: applyRFNorm(norm, p.Const)}
	for t := p.Head; t != nil; t = t.Next {
		c := applyRFNorm(norm, t.Coeff)
		if c == nil || c.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return out
}

// invertScalarOrMonomialModMinimalPolynomial inverts the two shapes that need no linear algebra:
//   - a SCALAR c (free of algVar): the inverse is 1/c;
//   - a MONOMIAL c*y^k (1 <= k < n) modulo a binomial minimal polynomial y^n - R: since
//     c*y^k * y^(n-k) = c*R, the inverse is y^(n-k)/(c*R).
//
// The general multiplication-matrix solve returns the same (unique) inverse, but by fraction-free
// elimination: on the diagonal matrix of a scalar its minors are powers of c, which over
// Q(params)(x) did not finish for the Trager App. A.1 descent of
// 1/(((a+b*x)^(1/3)+sqrt(c+d*x))*sqrt(e+f*x)) (Ferratica-vz4t). Skipped when a field
// carries algebraic constants, whose canonical representation the general path maintains.
func invertScalarOrMonomialModMinimalPolynomial(a, minPoly *PolyOverField, algVar string, fields []*DifferentialField) (*PolyOverField, bool) {
	for _, f := range fields {
		if f != nil && f.HasAlgebraicConstants() {
			return nil, false
		}
	}
	a = normalizePolyOverFieldInput(a)
	if a == nil || a.IsZero() || minPoly == nil || minPoly.Degree() < 1 || algVar == "" {
		return nil, false
	}
	if a.Var != algVar || a.Degree() == 0 {
		rf, err := polyOverFieldToRationalFuncMultivariate(a)
		if err != nil || rf == nil || rf.IsZero() || rationalFuncDependsOnVar(rf, algVar) {
			return nil, false
		}
		return NewPolyOverFieldConst(rationalOne.Div(rf).Simplify()), true
	}
	// Monomial c*y^k.
	if a.Head == nil || a.Head.Next != nil || (a.Const != nil && !a.Const.IsZero()) {
		return nil, false
	}
	k := a.Head.Exp
	c := a.Head.Coeff
	n := minPoly.Degree()
	if c == nil || c.IsZero() || k < 1 || k >= n || rationalFuncDependsOnVar(c, algVar) {
		return nil, false
	}
	mp := normalizePolyOverFieldInput(minPoly)
	if mp.Var != algVar || mp.Head == nil || mp.Head.Exp != n || mp.Head.Next != nil ||
		mp.Head.Coeff == nil || !mp.Head.Coeff.Simplify().IsOne() || mp.Const == nil || mp.Const.IsZero() {
		return nil, false
	}
	R := mp.Const.Neg().Simplify()
	if rationalFuncDependsOnVar(R, algVar) {
		return nil, false
	}
	return NewPolyOverFieldMonomial(algVar, rationalOne.Div(c.Mul(R)).Simplify(), n-k), true
}
