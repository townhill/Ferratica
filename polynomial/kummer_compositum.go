package polynomial

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

const maxKummerInverseBasisDimension = 12

const (
	kummerReasonInvalidInput                        = "invalid_input"
	kummerReasonRadicalCountBelowThreshold          = "radical_count_below_threshold"
	kummerReasonFieldBuildFailed                    = "field_build_failed"
	kummerReasonUnsupportedRadicalTower             = "unsupported_radical_tower"
	kummerReasonRadicandDependsOnRadical            = "radicand_depends_on_radical"
	kummerReasonUnsupportedKummerBasisDecomposition = "unsupported_kummer_basis_decomposition"
	kummerReasonUnsupportedKummerMultiplication     = "unsupported_kummer_multiplication"
	kummerReasonZeroDenominator                     = "zero_denominator"
	kummerReasonNormModelTooLarge                   = "norm_model_too_large"
	kummerReasonKummerNormFailed                    = "kummer_norm_failed"
	kummerReasonZeroKummerNorm                      = "zero_kummer_norm"
	kummerReasonKummerNormNotRadicalFree            = "kummer_norm_not_radical_free"
	kummerReasonKummerInverseSolveFailed            = "kummer_inverse_solve_failed"
	kummerReasonKummerInverseNotCertified           = "kummer_inverse_not_certified"
	kummerReasonNoDenominatorTerms                  = "no_denominator_terms"
	kummerReasonMonomialDenominator                 = "monomial_denominator_path"
	kummerReasonDegree2SignFlipPath                 = "degree2_sign_flip_path"
	kummerReasonEmptyKummerDecomposition            = "empty_kummer_decomposition"
	kummerReasonRationalPieceNotIntegrated          = "rational_piece_not_integrated"
	kummerReasonCrossRadicalDegreeBudget            = "cross_radical_degree_budget"
	kummerReasonSingleRadicalDenominatorCertBudget  = "single_radical_denominator_certificate_budget"
	kummerReasonSingleRadicalPieceNotIntegrated     = "single_radical_piece_not_integrated"
	kummerReasonKummerPieceCertificationFailed      = "kummer_piece_certification_failed"
	kummerReasonKummerRadicalsDependent             = "kummer_radicals_dependent"
	kummerReasonUnsupportedKummerDependenceDecision = "unsupported_kummer_dependence_decision"
)

type kummerElement struct {
	rads  []monomialRadical
	terms map[string]*RationalFunc
}

func newKummerElement(rads []monomialRadical) *kummerElement {
	return &kummerElement{
		rads:  rads,
		terms: make(map[string]*RationalFunc),
	}
}

func kummerBasisPowers(rads []monomialRadical) [][]int {
	if len(rads) == 0 {
		return [][]int{{}}
	}
	var out [][]int
	var rec func(int, []int)
	rec = func(i int, cur []int) {
		if i == len(rads) {
			cp := append([]int(nil), cur...)
			out = append(out, cp)
			return
		}
		for k := 0; k < rads[i].d; k++ {
			cur[i] = k
			rec(i+1, cur)
		}
	}
	rec(0, make([]int, len(rads)))
	return out
}

func kummerElementFromPolyMV(p *PolyMV, rads []monomialRadical) (*kummerElement, bool) {
	red := reduceRadicalsModTower(p, rads)
	basis, ok := radicalTowerBasis(red, rads)
	if !ok {
		return nil, false
	}
	elem := newKummerElement(rads)
	for _, comp := range basis {
		elem.addTerm(comp.powers, NewRationalFunc(comp.coeff, polyOne))
	}
	return elem, true
}

func kummerMonomialElement(rads []monomialRadical, powers []int, coeff *RationalFunc) *kummerElement {
	elem := newKummerElement(rads)
	elem.addTerm(powers, coeff)
	return elem
}

func (e *kummerElement) addTerm(powers []int, coeff *RationalFunc) {
	if e == nil || coeff == nil || coeff.IsZero() {
		return
	}
	key := powersKey(powers)
	if old := e.terms[key]; old != nil {
		coeff = old.Add(coeff).Simplify()
	} else {
		coeff = coeff.Simplify()
	}
	if coeff.IsZero() {
		delete(e.terms, key)
		return
	}
	e.terms[key] = coeff
}

func (e *kummerElement) coeff(powers []int) *RationalFunc {
	if e == nil {
		return rationalZero
	}
	if c := e.terms[powersKey(powers)]; c != nil {
		return c
	}
	return rationalZero
}

func (e *kummerElement) mul(other *kummerElement) (*kummerElement, bool) {
	if e == nil || other == nil || len(e.rads) != len(other.rads) {
		return nil, false
	}
	out := newKummerElement(e.rads)
	for keyA, coeffA := range e.terms {
		powA, ok := parsePowersKey(keyA, len(e.rads))
		if !ok {
			return nil, false
		}
		for keyB, coeffB := range other.terms {
			powB, ok := parsePowersKey(keyB, len(e.rads))
			if !ok {
				return nil, false
			}
			resPowers := make([]int, len(e.rads))
			scale := rationalOne
			for i, r := range e.rads {
				sum := powA[i] + powB[i]
				q := sum / r.d
				resPowers[i] = sum % r.d
				if q > 0 {
					scale = scale.Mul(NewRationalFunc(polyMVPow(r.g, q), polyOne)).Simplify()
				}
			}
			out.addTerm(resPowers, coeffA.Mul(coeffB).Mul(scale).Simplify())
		}
	}
	return out, true
}

func (e *kummerElement) isOne() bool {
	if e == nil {
		return false
	}
	basis := kummerBasisPowers(e.rads)
	for _, powers := range basis {
		c := e.coeff(powers).Simplify()
		allZero := true
		for _, p := range powers {
			if p != 0 {
				allZero = false
				break
			}
		}
		if allZero {
			if !c.IsOne() {
				return false
			}
			continue
		}
		if !c.IsZero() {
			return false
		}
	}
	return true
}

func parsePowersKey(key string, n int) ([]int, bool) {
	if n == 0 {
		return []int{}, key == ""
	}
	parts := strings.Split(key, ",")
	if len(parts) != n {
		return nil, false
	}
	out := make([]int, n)
	for i, part := range parts {
		v, err := strconv.Atoi(part)
		if err != nil || v < 0 {
			return nil, false
		}
		out[i] = v
	}
	return out, true
}

func kummerMultiplicationMatrix(elem *kummerElement, basis [][]int) (*RFMatrix, string, bool) {
	if elem == nil || len(basis) == 0 {
		return nil, kummerReasonUnsupportedKummerBasisDecomposition, false
	}
	dim := len(basis)
	keyIndex := make(map[string]int, dim)
	for i, powers := range basis {
		keyIndex[powersKey(powers)] = i
	}

	matrix := NewRFMatrix(dim, dim)
	for col, powers := range basis {
		unit := kummerMonomialElement(elem.rads, powers, rationalOne)
		prod, ok := elem.mul(unit)
		if !ok {
			return nil, kummerReasonUnsupportedKummerMultiplication, false
		}
		for key, coeff := range prod.terms {
			row, ok := keyIndex[key]
			if !ok {
				return nil, kummerReasonUnsupportedKummerBasisDecomposition, false
			}
			matrix.Set(row, col, coeff)
		}
	}
	return matrix, "", true
}

// rfMatrixDeterminant computes det(m) exactly over Q(x) using fraction-free Bareiss
// elimination. By Sylvester's identity each intermediate entry is a minor of the original
// matrix, so when the inputs are polynomials the entries stay polynomial and their degrees
// grow additively rather than compounding — avoiding the intermediate-expression swell of
// naive Gaussian elimination, where dividing every row by the pivot multiplies denominators
// together. The single division by the PREVIOUS pivot at each step is exact: over the field
// Q(x), RationalFunc.Div always returns the true quotient, and Bareiss guarantees that
// quotient is the next minor (low degree). Correctness therefore holds for arbitrary
// RationalFunc entries; the fraction-free size benefit is realized whenever the entries are
// polynomials (the Kummer multiplication-matrix case). Partial pivoting is restricted to
// rows ≥ k, so the leading-minor structure the divisibility relies on is preserved; the
// row-swap parity is tracked in sign. Returns rationalZero for a singular matrix.
func rfMatrixDeterminant(m *RFMatrix) (*RationalFunc, error) {
	if m == nil || m.Rows != m.Cols {
		return nil, fmt.Errorf("rfMatrixDeterminant: matrix must be square")
	}
	n := m.Rows
	if n == 0 {
		return rationalOne, nil
	}
	work := m.Clone()
	sign := 1
	prev := rationalOne // previous pivot; the divisor for the first step is 1
	for k := 0; k < n-1; k++ {
		if work.Get(k, k).Simplify().IsZero() {
			pivotRow := -1
			for row := k + 1; row < n; row++ {
				if !work.Get(row, k).Simplify().IsZero() {
					pivotRow = row
					break
				}
			}
			if pivotRow < 0 {
				return rationalZero, nil // entire remaining column is zero: singular
			}
			work.SwapRows(k, pivotRow)
			sign = -sign
		}
		pivot := work.Get(k, k).Simplify()
		for i := k + 1; i < n; i++ {
			for j := k + 1; j < n; j++ {
				// M[i][j] <- (pivot*M[i][j] - M[i][k]*M[k][j]) / prev, an exact division
				// (the numerator is divisible by the previous pivot by Sylvester's identity).
				num := pivot.Mul(work.Get(i, j)).Sub(work.Get(i, k).Mul(work.Get(k, j)))
				work.Set(i, j, num.Div(prev).Simplify())
			}
		}
		prev = pivot
	}
	det := work.Get(n-1, n-1).Simplify()
	if sign < 0 {
		det = det.Neg().Simplify()
	}
	return det, nil
}

func kummerNormRadicalFree(norm *RationalFunc, rads []monomialRadical) bool {
	if norm == nil || norm.Num == nil || norm.Den == nil {
		return false
	}
	for _, r := range rads {
		if r.v == "" {
			continue
		}
		if polyMVDependsOnVar(norm.Num, r.v) || polyMVDependsOnVar(norm.Den, r.v) {
			return false
		}
	}
	return true
}

// kummerRadicalsIndependent decides, over Q(x), whether the radical generators
// y_i = g_i^{1/d_i} are multiplicatively independent, so that the monomial basis
// prod y_i^{e_i} (0 <= e_i < d_i) is a genuine Q(x)-basis of dimension prod d_i. The y_i are
// dependent iff some nonzero exponent vector u (0 <= u_i < d_i) has prod y_i^{u_i} in Q(x);
// since (prod y_i^{u_i})^L = prod g_i^{u_i*L/d_i} =: W_u with L = lcm d_i, a NECESSARY
// condition for that membership is W_u being a perfect L-th power in Q(x). We therefore PROVE
// independence by checking that no nonzero u makes W_u a perfect L-th power: when none does,
// prod y_i^{u_i} is irrational for every nonzero u and the basis is genuine, so the
// multiplication-matrix norm and the D*E=1 solve run on a correctly-sized model. If some W_u
// is a perfect L-th power the radicals may be dependent and we decline conservatively (the
// only gap, an L-th root of unity preventing actual collapse, can cause an over-decline, never
// an unsound proceed). If a radicand cannot be analyzed as a univariate polynomial over Q the
// dependence is undecidable and we decline. This is the Phase A1 dependence procedure; it runs
// before the norm/inverse so a non-basis never reaches that code. The exact D*E=1 in-basis
// certification downstream remains the final acceptance gate regardless.
func kummerRadicalsIndependent(rads []monomialRadical, variable string) (bool, string) {
	if len(rads) < 2 {
		return true, ""
	}
	if variable == "" {
		return false, kummerReasonUnsupportedKummerDependenceDecision
	}
	L := 1
	for _, r := range rads {
		if r.d < 1 {
			return false, kummerReasonUnsupportedKummerDependenceDecision
		}
		L = lcmInt(L, r.d)
	}
	for _, u := range kummerBasisPowers(rads) {
		if allPowersZero(u) {
			continue
		}
		W := polyOne
		for i, r := range rads {
			if u[i] == 0 {
				continue
			}
			W = W.Mul(polyMVPow(r.g, u[i]*L/r.d))
		}
		pof := convertPolyMVToPolyOverField(W, variable)
		if pof == nil {
			return false, kummerReasonUnsupportedKummerDependenceDecision
		}
		if _, isPow, err := nthRootPolyOverFieldIfPerfectPower(pof, L); err != nil {
			return false, kummerReasonUnsupportedKummerDependenceDecision
		} else if isPow {
			return false, kummerReasonKummerRadicalsDependent
		}
	}
	return true, ""
}

func kummerInvertPolyMVWithNorm(den *PolyMV, rads []monomialRadical, variable string) (*kummerElement, *RationalFunc, string, bool) {
	if den == nil || den.IsZero() {
		return nil, nil, kummerReasonZeroDenominator, false
	}
	basis := kummerBasisPowers(rads)
	dim := len(basis)
	if dim == 0 || dim > maxKummerInverseBasisDimension {
		return nil, nil, kummerReasonNormModelTooLarge, false
	}
	// Phase A1: prove the radical tower is independent so the basis is a genuine Q(x)-basis.
	if ok, reason := kummerRadicalsIndependent(rads, variable); !ok {
		return nil, nil, reason, false
	}
	denElem, ok := kummerElementFromPolyMV(den, rads)
	if !ok {
		return nil, nil, kummerReasonUnsupportedKummerBasisDecomposition, false
	}
	// The norm and inverse by iterated generator norms (Ferratica-vz4t), exact and far
	// cheaper than the dim x dim determinant and solve below, which over Q(params) did not finish
	// for 1/(((a+b*x)^(1/3)+sqrt(c+d*x))*sqrt(e+f*x)) (dim 12). The product is certified below
	// exactly as the linear-algebra inverse is.
	if cof, nrm, fullNorm, cok := kummerCofactorByGeneratorNorms(den, rads); cok {
		normRF := NewRationalFunc(nrm, polyOne).Simplify()
		if normRF != nil && !normRF.IsZero() && kummerNormRadicalFree(normRF, rads) {
			if cofElem, eok := kummerElementFromPolyMV(cof, rads); eok {
				inv := newKummerElement(rads)
				scale := rationalOne.Div(normRF)
				for key, c := range cofElem.terms {
					if powers, pok := parsePowersKey(key, len(rads)); pok {
						inv.addTerm(powers, c.Mul(scale).Simplify())
					}
				}
				if check, mok := denElem.mul(inv); mok && check.isOne() {
					return inv, NewRationalFunc(fullNorm, polyOne).Simplify(), "", true
				}
			}
		}
	}
	matrix, reason, ok := kummerMultiplicationMatrix(denElem, basis)
	if !ok {
		return nil, nil, reason, false
	}
	norm, err := rfMatrixDeterminant(matrix)
	if err != nil {
		return nil, nil, fmt.Sprintf("%s: %v", kummerReasonKummerNormFailed, err), false
	}
	if norm == nil || norm.IsZero() {
		return nil, nil, kummerReasonZeroKummerNorm, false
	}
	norm = norm.Simplify()
	if !kummerNormRadicalFree(norm, rads) {
		return nil, nil, kummerReasonKummerNormNotRadicalFree, false
	}

	aug := NewRFMatrix(dim, dim+1)
	for row := 0; row < dim; row++ {
		for col := 0; col < dim; col++ {
			aug.Set(row, col, matrix.Get(row, col))
		}
	}
	for row, powers := range basis {
		if allPowersZero(powers) {
			aug.Set(row, dim, rationalOne)
		} else {
			aug.Set(row, dim, rationalZero)
		}
	}

	sol, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		return nil, nil, fmt.Sprintf("%s: %v", kummerReasonKummerInverseSolveFailed, err), false
	}
	inv := newKummerElement(rads)
	for i, coeff := range sol {
		inv.addTerm(basis[i], coeff)
	}
	check, ok := denElem.mul(inv)
	if !ok || !check.isOne() {
		return nil, nil, kummerReasonKummerInverseNotCertified, false
	}
	return inv, norm, "", true
}

// kummerCofactorByGeneratorNorms returns C and N = den*C with N free of every radical, by the
// per-generator norms of radicalNormalFormByGeneratorNorms (Trager App. A.1 automorphism
// y -> zeta*y, zeta adjoined modulo Phi_d; see that function for why C is zeta-free and N is
// y-free). Both are polynomials, since every radicand g is. ok=false leaves the caller on its
// determinant path.
//
// fullNorm is N_{A/F}(den) = det of multiplication by den, the value the determinant path reports.
// A generator den does not involve is skipped for the inverse, but it contributes N(e) = e^d there,
// so fullNorm = norm^(product of the skipped degrees) (norms are multiplicative).
func kummerCofactorByGeneratorNorms(den *PolyMV, rads []monomialRadical) (cof, norm, fullNorm *PolyMV, ok bool) {
	cur := reduceRadicalsModTower(den, rads)
	cof = polyOne
	skippedPower := 1
	reduceZeta := func(p *PolyMV, phi *PolyOverField) (*PolyMV, bool) {
		if phi == nil || p == nil || p.IsZero() || !polyHasVariable(p, radicalZetaVar) {
			return p, true
		}
		pz, err := polyMVToPolyOverFieldByVar(p, radicalZetaVar)
		if err != nil {
			return nil, false
		}
		_, rem, err := PolyDivide(pz, phi)
		if err != nil {
			return nil, false
		}
		rf, err := polyOverFieldToRationalFuncMultivariate(rem)
		if err != nil || !rf.Den.IsConstant() {
			return nil, false
		}
		dv, dok := polyMVConstStrict(rf.Den)
		if !dok {
			return nil, false
		}
		return rf.Num.Mul(NewPolyConst(new(big.Rat).Inv(dv))), true
	}
	for _, r := range rads {
		if !polyHasVariable(cur, r.v) {
			skippedPower *= r.d
			continue
		}
		var phi *PolyOverField
		if r.d > 2 {
			var err error
			if phi, err = CyclotomicPolynomial(r.d, radicalZetaVar); err != nil {
				return nil, nil, nil, false
			}
		}
		step := polyOne
		for j := 1; j < r.d; j++ {
			var image *PolyMV
			if r.d == 2 {
				image = NewPolyVar(r.v).Neg()
			} else {
				zj := polyOne
				for t := 0; t < j; t++ {
					zj = zj.Mul(NewPolyVar(radicalZetaVar))
				}
				image = zj.Mul(NewPolyVar(r.v))
			}
			conj := substituteVarInPolyMV(cur, r.v, NewRationalFunc(image, polyOne))
			if conj == nil {
				return nil, nil, nil, false
			}
			cv, cok := polyMVConstStrict(conj.Den)
			if !cok {
				return nil, nil, nil, false
			}
			step = reduceRadicalsModTower(step.Mul(conj.Num.Mul(NewPolyConst(new(big.Rat).Inv(cv)))), rads)
			var zok bool
			if step, zok = reduceZeta(step, phi); !zok {
				return nil, nil, nil, false
			}
		}
		if polyHasVariable(step, radicalZetaVar) {
			return nil, nil, nil, false
		}
		cof = reduceRadicalsModTower(cof.Mul(step), rads)
		cur = reduceRadicalsModTower(cur.Mul(step), rads)
		if cur.IsZero() || polyHasVariable(cur, r.v) {
			return nil, nil, nil, false
		}
	}
	for _, r := range rads {
		if polyHasVariable(cur, r.v) {
			return nil, nil, nil, false
		}
	}
	full := polyOne
	for i := 0; i < skippedPower; i++ {
		full = full.Mul(cur)
	}
	return cof, cur, full, true
}

// polyMVConstStrict returns the nonzero value of a constant PolyMV, or ok=false.
func polyMVConstStrict(p *PolyMV) (*big.Rat, bool) {
	if p == nil || !p.IsConstant() {
		return nil, false
	}
	v := brownPolyMVConstValue(p)
	if v == nil || v.Sign() == 0 {
		return nil, false
	}
	return v, true
}

func kummerInvertPolyMV(den *PolyMV, rads []monomialRadical, variable string) (*kummerElement, string, bool) {
	inv, _, reason, ok := kummerInvertPolyMVWithNorm(den, rads, variable)
	if !ok {
		return nil, reason, false
	}
	return inv, "", true
}

func allPowersZero(powers []int) bool {
	for _, p := range powers {
		if p != 0 {
			return false
		}
	}
	return true
}

func kummerRationalizeByInverse(num, den *PolyMV, rads []monomialRadical, variable string) (*kummerElement, string, bool) {
	out, _, reason, ok := kummerRationalizeByInverseWithNorm(num, den, rads, variable)
	if !ok {
		return nil, reason, false
	}
	return out, "", true
}

func kummerRationalizeByInverseWithNorm(num, den *PolyMV, rads []monomialRadical, variable string) (*kummerElement, *RationalFunc, string, bool) {
	numElem, ok := kummerElementFromPolyMV(num, rads)
	if !ok {
		return nil, nil, kummerReasonUnsupportedKummerBasisDecomposition, false
	}
	inv, norm, reason, ok := kummerInvertPolyMVWithNorm(den, rads, variable)
	if !ok {
		return nil, nil, reason, false
	}
	out, ok := numElem.mul(inv)
	if !ok {
		return nil, nil, kummerReasonUnsupportedKummerMultiplication, false
	}
	return out, norm, "", true
}
