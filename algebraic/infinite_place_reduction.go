package algebraic

import (
	"fmt"
	"math"
	"math/big"

	"ferratica/polynomial"
)

// Infinite-place reduction (Ferratica-tyluj).
//
// THE GAP. Hermite reduction (hermite.go, Trager Ch.4 §4.2) only ever divides by finite
// denominators in K[x], so it removes every pole of order > 1 EXCEPT those over x = ∞. Trager
// avoids the question by moving a regular point to infinity before Hermite reduction (Ch.4 §4.2,
// printed p.265, Trager/images/Chapter 4/page_264.png: "we will transform the integral so that
// there are no poles or branch points at infinity"); Theorem 4.5 / Corollary 4.6 (printed p.270,
// page_269.png) are stated under that precondition. The pipeline does not move the point, so a
// Hermite remainder can keep poles of order >= 2 at the places over x = ∞. For degree-2 curves
// the quadratic routes (reducePolynomialNumeratorQuadratic, extractExactPartQuadratic,
// reduceQuadraticPolynomialRemainder) peel that part off when the remainder is POLYNOMIAL in x; for
// degree >= 3 nothing did, and the logarithmic stage then worked on a differential whose infinite
// places are not simple poles. On degree 2 the same gap remained for a remainder with a finite
// pole: y/x on y^2 = a+b*x^2+c*x^4 (sqrt(a+b*x^2+c*x^4)/x) has a triple pole at each place over
// ∞ and an x-denominator, so reduceQuadraticPolynomialRemainder does not apply, the residues at
// infinity were declined (Thm 5.1 precondition) and the core ended undecided
// (Ferratica-umy91). The reduction below finds v = y/2 there; it is stated for any degree,
// and degree 2 now runs it too.
//
// The observed failure: on y^3 = x^3 + 2 the integrand D((2x+3)y) + D(log(y+x-1)) has a Hermite
// remainder equal to itself (no finite multiple poles) with a TRIPLE pole at each of the three
// places over ∞. The residues at those places (Schultz eq. (4.11), p.15) are values only for a
// simple pole, so the log part was built from the finite residues alone, and the generator it
// chose, (y+x-1)/(y-x), has the right finite divisor and the wrong divisor at infinity (y - x is
// a unit: its norm is y^3 - x^3 = 2). The exact derivative gate then refused the whole integral.
//
// THE REDUCTION. Schultz §4.3 (pp.11-13, pdf/Schultz_Tragers_Algorithm_for_Integration_of_
// Algebraic_Functions_Revisited.pdf) removes those poles directly, without a change of variable.
// Write ω = Σ_i (a_i/b) η_i dx in an integral basis η that is NORMAL AT INFINITY, i.e. with
// integers δ_i such that {x^(-δ_i) η_i} is a local integral basis at infinity (Schultz Lemma 4.1,
// p.8; Trager Ch.2 §2.3, printed pp.253-254). Then:
//
//   - Lemma 4.4(2) (p.11, proof p.12): ω has at most simple poles at every infinite place iff
//     deg(a_i) + δ_i < deg(b) for every i, i.e. ord_∞(a_i/b) >= δ_i + 1.
//   - (4.7)-(4.9) (p.13): seek ∫ω = Σ f_i η_i + ∫ Σ (g_i/b) η_i dx with polynomials f_i and
//     deg(g_i) + δ_i < deg(b). With N = max_i(deg(a_i) + δ_i + 1 - deg(b)), (4.8) gives
//     ord_P(ω) >= -rN - 1 at an infinite place of ramification r, whence (4.9) deg(f_i) <= N - δ_i.
//     The conditions on the g_i are linear in the coefficients of the f_i.
//
// WHY THE ANSATZ IS COMPLETE (the argument behind (4.9); re-derived here because the code relies
// on it). If ∫ω is elementary, Liouville gives ω = dv + Σ c_j dlog(u_j) with v in K̄(x,y). A
// logarithmic derivative has at most simple poles, and ord_P(dv) = ord_P(v) - 1 wherever v has a
// pole (Trager Lemma 4.4, printed p.269), so v has no finite pole once ω has none of order > 1,
// i.e. v ∈ O^∞ = ⊕ K̄[x] η_i, and ord_P(v) >= -rN at every infinite place, i.e. x^(-N) v ∈ O_∞,
// i.e. deg(f_i) <= N - δ_i because {x^(-δ_i) η_i} is a local integral basis there. The system has
// coefficients in K, so a solution over K̄ gives one over K. The solution is unique up to an
// additive constant: two solutions differ by an integral v whose dv has at most simple poles at
// infinity, which forces v to be pole-free, hence constant.
//
// HOW THIS FILE USES IT. Only the CONSTRUCTIVE direction is taken: when the linear system has a
// solution v, h = D(v) + h' is an exact identity in the function field with h' dx having at most
// simple poles at every infinite place (re-checked exactly below), so the logarithmic stage sees
// the integrand Corollary 4.6 promises it and the residues at infinity are genuine values. When
// the system has NO solution the reduction declines and the caller keeps its previous route;
// this file never reports a non-elementary verdict (declining is not a proof, and the decline
// keeps every existing verdict unchanged). The non-elementary conclusion that Schultz draws on
// p.13 is valid only under every precondition above (simple finite poles, normal basis, d/dx over
// the constants); it is left for a follow-up that certifies them all.
//
// SCOPE. Curves of degree >= 2 over K(x) with the derivation d/dx and every other symbol a
// constant. Algebraic constants may occur in h when the curve and basis are
// defined over the smaller field (see reduceInfinityOverConstants below).
// Degree 2 was excluded until Ferratica-umy91 only because the review finding behind tyluj
// was cubic; nothing in Schultz §4.3 or in the code depends on n >= 3.

// infinitePlaceReduction is the outcome of reduceInfinitePlacePoles: h = D(Exact) + Remainder.
type infinitePlaceReduction struct {
	Exact     *AlgebraicFunction
	Remainder *AlgebraicFunction
	// N is Schultz's pole bound (4.8) of the input: the largest x-degree by which some coordinate
	// exceeds the simple-pole bound of Lemma 4.4(2).
	N int
	// Unknowns is the number of polynomial coefficients in the (4.9) ansatz.
	Unknowns int
}

// infinitePlaceReductionStatus distinguishes the outcomes the caller treats differently.
type infinitePlaceReductionStatus int

const (
	// infinitePlaceReductionNotNeeded: h dx already has at most simple poles over x = ∞
	// (Lemma 4.4(2) holds), so the input is left exactly as it was.
	infinitePlaceReductionNotNeeded infinitePlaceReductionStatus = iota
	// infinitePlaceReductionApplied: a solution was found and verified.
	infinitePlaceReductionApplied
	// infinitePlaceReductionNoSolution: the (4.7)-(4.9) system is inconsistent. Not used as a
	// verdict here (see the file comment).
	infinitePlaceReductionNoSolution
	// infinitePlaceReductionDeclined: a precondition does not hold or a step could not be
	// carried out exactly.
	infinitePlaceReductionDeclined
)

func (s infinitePlaceReductionStatus) String() string {
	switch s {
	case infinitePlaceReductionNotNeeded:
		return "not needed"
	case infinitePlaceReductionApplied:
		return "applied"
	case infinitePlaceReductionNoSolution:
		return "no solution"
	default:
		return "declined"
	}
}

// reduceInfinitePlacePoles performs Schultz's infinite-place reduction (4.7)-(4.9) on the
// Hermite remainder h. See the file comment for the mathematics and the scope.
func reduceInfinitePlacePoles(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*infinitePlaceReduction, infinitePlaceReductionStatus, string) {
	if h == nil || h.Rep == nil || h.Rep.IsZero() {
		return nil, infinitePlaceReductionNotNeeded, "zero integrand"
	}
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || len(basis.Elements) == 0 {
		return nil, infinitePlaceReductionDeclined, "no integral basis"
	}
	ext := basis.Extension
	x := ext.BaseVar
	if x == "" || ext.ExtVar == "" {
		return nil, infinitePlaceReductionDeclined, "extension without named variables"
	}
	n := ext.MinimalPoly.Degree()
	if n < 2 || len(basis.Elements) != n {
		return nil, infinitePlaceReductionDeclined, "degree < 2 or incomplete basis"
	}
	// AlgebraicFunction arithmetic panics on an extension pointer mismatch, and h is combined
	// with functions built from the basis below.
	if h.Extension != ext {
		return nil, infinitePlaceReductionDeclined, "integrand and basis live on different extension objects"
	}
	if reason, ok := infinitePlaceReductionDerivationOK(h, ext, D); !ok {
		return nil, infinitePlaceReductionDeclined, reason
	}
	if D == nil {
		D = polynomial.CreateBaseDiffOperator(x)
	}

	if field != nil && field.HasAlgebraicConstants() {
		return reduceInfinityOverConstants(h, basis, D, field)
	}

	// Basis-independent gate (Lemma 4.4(2) restated): h dx has at most simple poles at every
	// place over ∞ iff x·h has no pole there, which finiteAtAllPlacesOverInfinity decides from
	// the power traces. Anything already in that form is returned untouched.
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(x), polynomial.NewPolyConst(big.NewRat(1, 1)))
	simple, err := finiteAtAllPlacesOverInfinity(h.Scale(xRF), ext)
	if err != nil {
		return nil, infinitePlaceReductionDeclined, fmt.Sprintf("pole test at infinity: %v", err)
	}
	if simple {
		return nil, infinitePlaceReductionNotNeeded, "at most simple poles over x = ∞"
	}

	// A basis normal at infinity with its exponents δ_i (Trager §2.3; Schultz Lemma 4.1).
	eta, delta, reason := normalBasisAtInfinityWithExponents(basis)
	if eta == nil {
		return nil, infinitePlaceReductionDeclined, reason
	}
	etaBasis := &IntegralBasis{Elements: eta, Extension: ext, Degree: n, Discriminant: basis.Discriminant}

	coords, err := getCoordinates(h, etaBasis, nil)
	if err != nil || len(coords) != n {
		return nil, infinitePlaceReductionDeclined, fmt.Sprintf("coordinates of h: %v", err)
	}

	// N = max_i (δ_i + 1 - ord_∞(c_i)), Schultz (4.8).
	N := math.MinInt
	for i, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		ord, ok := rationalFuncOrderAtInfinity(c, x)
		if !ok {
			return nil, infinitePlaceReductionDeclined, "coordinate is not a rational function of the base variable"
		}
		if v := delta[i] + 1 - ord; v > N {
			N = v
		}
	}
	if N <= 0 {
		// The trace test saw a higher-order pole that the coordinates do not show: the two
		// descriptions of the same differential disagree, so something upstream is off.
		return nil, infinitePlaceReductionDeclined, "trace test and normal-basis coordinates disagree"
	}

	// Coordinates of D(η_i); then D(x^k η_i) = k x^(k-1) η_i + x^k D(η_i).
	dEta := make([][]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		if N-delta[i] < 0 {
			continue
		}
		de, derr := eta[i].Deriv(D)
		if derr != nil {
			return nil, infinitePlaceReductionDeclined, fmt.Sprintf("D(η_%d): %v", i, derr)
		}
		if de == nil || de.Rep == nil || de.Rep.IsZero() {
			dEta[i] = make([]*polynomial.RationalFunc, n)
			for j := range dEta[i] {
				dEta[i][j] = polynomial.NewRationalZero()
			}
			continue
		}
		cd, cerr := getCoordinates(de, etaBasis, nil)
		if cerr != nil || len(cd) != n {
			return nil, infinitePlaceReductionDeclined, fmt.Sprintf("coordinates of D(η_%d): %v", i, cerr)
		}
		dEta[i] = cd
	}

	type unknown struct{ i, k int }
	var unknowns []unknown
	var columns [][]*polynomial.RationalFunc // columns[u][j] = coordinate j of D(x^k η_i)
	for i := 0; i < n; i++ {
		maxK := N - delta[i]
		for k := 0; k <= maxK; k++ {
			col := make([]*polynomial.RationalFunc, n)
			allZero := true
			for j := 0; j < n; j++ {
				c := dEta[i][j].Mul(baseVarPowerRational(x, k))
				if j == i && k > 0 {
					c = c.Add(baseVarPowerRational(x, k-1).Mul(polynomial.NewRationalConst(big.NewRat(int64(k), 1))))
				}
				c = c.Simplify()
				col[j] = c
				if !c.IsZero() {
					allZero = false
				}
			}
			if allZero {
				continue // D(constant) = 0: the free additive constant of ∫ω
			}
			unknowns = append(unknowns, unknown{i, k})
			columns = append(columns, col)
		}
	}
	if len(unknowns) == 0 {
		return nil, infinitePlaceReductionNoSolution, "the (4.9) ansatz is empty"
	}

	// Conditions: for every j, the polynomial part of x^(δ_j)·(c_j(h) - Σ_u λ_u c_j(D φ_u))
	// vanishes (Lemma 4.4(2): ord_∞ >= δ_j + 1). Each polynomial part is K-linear in its
	// argument, so the conditions are its coefficients.
	type rowKey struct{ j, m int }
	rhs := map[rowKey]*polynomial.RationalFunc{}
	lhs := map[rowKey][]*polynomial.RationalFunc{}
	var keys []rowKey
	touch := func(key rowKey) {
		if _, ok := lhs[key]; ok {
			return
		}
		lhs[key] = make([]*polynomial.RationalFunc, len(unknowns))
		for u := range unknowns {
			lhs[key][u] = polynomial.NewRationalZero()
		}
		rhs[key] = polynomial.NewRationalZero()
		keys = append(keys, key)
	}
	for j := 0; j < n; j++ {
		pp, ok := polynomialPartTimesXPower(coords[j], x, delta[j])
		if !ok {
			return nil, infinitePlaceReductionDeclined, "polynomial part of a coordinate of h"
		}
		for m, c := range pp {
			key := rowKey{j, m}
			touch(key)
			rhs[key] = c
		}
		for u, col := range columns {
			pu, ok := polynomialPartTimesXPower(col[j], x, delta[j])
			if !ok {
				return nil, infinitePlaceReductionDeclined, "polynomial part of a derivative coordinate"
			}
			for m, c := range pu {
				key := rowKey{j, m}
				touch(key)
				lhs[key][u] = c
			}
		}
	}
	if len(keys) == 0 {
		return nil, infinitePlaceReductionDeclined, "no conditions although the pole test failed"
	}
	aug := polynomial.NewRFMatrix(len(keys), len(unknowns)+1)
	for r, key := range keys {
		for u := range unknowns {
			aug.Set(r, u, lhs[key][u])
		}
		aug.Set(r, len(unknowns), rhs[key])
	}
	sol, serr := polynomial.SolveLinearSystemAugmented(aug)
	if serr != nil {
		return &infinitePlaceReduction{N: N, Unknowns: len(unknowns)}, infinitePlaceReductionNoSolution,
			fmt.Sprintf("the (4.7)-(4.9) system with N = %d and %d unknowns is inconsistent", N, len(unknowns))
	}

	v := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for u, un := range unknowns {
		if sol[u] == nil || sol[u].IsZero() {
			continue
		}
		v = v.Add(eta[un.i].Scale(baseVarPowerRational(x, un.k).Mul(sol[u])))
	}
	dv, derr := v.Deriv(D)
	if derr != nil {
		return nil, infinitePlaceReductionDeclined, fmt.Sprintf("D(v): %v", derr)
	}
	remainder := h.Add(dv.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))

	// Exact post-condition, decided independently of the coordinates used to solve: the
	// remainder has at most simple poles at every place over ∞.
	if remainder != nil && remainder.Rep != nil && !remainder.Rep.IsZero() {
		ok, perr := finiteAtAllPlacesOverInfinity(remainder.Scale(xRF), ext)
		if perr != nil || !ok {
			return nil, infinitePlaceReductionDeclined, "the solved remainder still has a multiple pole over x = ∞"
		}
	}
	return &infinitePlaceReduction{Exact: v, Remainder: remainder, N: N, Unknowns: len(unknowns)},
		infinitePlaceReductionApplied, ""
}

// infinitePlaceReductionDerivationOK checks that D is d/dx on the base variable and that every
// other symbol in the curve and the integrand is a constant of D, the setting of Schultz §4
// (k(x) with k the constants).
func infinitePlaceReductionDerivationOK(h *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator) (string, bool) {
	x, y := ext.BaseVar, ext.ExtVar
	if !infinitePlaceReductionBaseDerivationOK(ext, D) {
		return "the base derivation is not d/dx", false
	}
	vars := map[string]bool{}
	for _, p := range []*polynomial.PolyOverField{ext.MinimalPoly, h.Rep} {
		for _, c := range paisAllCoeffs(p) {
			for v := range polyMVVars(c.Num) {
				vars[v] = true
			}
			for v := range polyMVVars(c.Den) {
				vars[v] = true
			}
		}
	}
	delete(vars, x)
	delete(vars, y)
	for v := range vars {
		if D == nil {
			continue // D = d/dx implicitly: every other symbol is a constant
		}
		if dv := D.VarDeriv[v]; dv != nil && !dv.IsZero() {
			return fmt.Sprintf("symbol %s is not a constant of the derivation", v), false
		}
	}
	return "", true
}

// infinitePlaceReductionBaseDerivationOK is the part of infinitePlaceReductionDerivationOK that
// does not depend on the integrand: Schultz's reduction (Sec 4.3) is stated for d/dx on the base
// variable of the curve, so any other base derivation declines it whatever h is.
func infinitePlaceReductionBaseDerivationOK(ext *AlgebraicExtension, D *polynomial.DiffOperator) bool {
	if D == nil {
		return true
	}
	dx := D.VarDeriv[ext.BaseVar]
	return dx != nil && dx.IsOne()
}

// normalBasisAtInfinityWithExponents returns an integral basis normal at infinity together with
// the exponents δ_i for which {x^(-δ_i) η_i} is a local integral basis at infinity. The basis is
// basis.Elements itself when that is already normal; otherwise Trager's §2.3 unimodular update
// (normalizeGlobalBasisAtInfinity) produces one that is still a global integral basis.
func normalBasisAtInfinityWithExponents(basis *IntegralBasis) ([]*AlgebraicFunction, []int, string) {
	ext := basis.Extension
	local, err := localIntegralBasisAtInfinity(ext)
	if err != nil {
		return nil, nil, fmt.Sprintf("local integral basis at infinity: %v", err)
	}
	eta, r, err := normalizeGlobalBasisAtInfinity(ext, local, basis.Elements)
	if err != nil {
		return nil, nil, fmt.Sprintf("normalization at infinity: %v", err)
	}
	if len(eta) != len(basis.Elements) || len(r) != len(eta) {
		return nil, nil, "normalization at infinity returned a basis of the wrong size"
	}
	delta := make([]int, len(eta))
	for i, ri := range r {
		// r_i = x^(k_i) with r_i·η_i a local integral basis element, so δ_i = -k_i = ord_∞(r_i).
		ord, ok := rationalFuncOrderAtInfinity(ri, ext.BaseVar)
		if !ok || ord == math.MaxInt {
			return nil, nil, "normalization scaling is not a power of the base variable"
		}
		delta[i] = ord
	}
	return eta, delta, ""
}

// rationalFuncOrderAtInfinity returns ord_∞(r) = deg(den) - deg(num) in the variable x.
func rationalFuncOrderAtInfinity(r *polynomial.RationalFunc, x string) (int, bool) {
	if r == nil || r.IsZero() {
		return math.MaxInt, true
	}
	num, err := polyMVToPolyOverField(r.Num, x)
	if err != nil {
		return 0, false
	}
	den, err := polyMVToPolyOverField(r.Den, x)
	if err != nil {
		return 0, false
	}
	v := polynomial.RationalFuncValuationAtInfinity(num, den)
	if v == math.MinInt {
		return 0, false
	}
	return v, true
}

// polynomialPartTimesXPower returns the coefficients (keyed by x-degree) of the polynomial part
// of x^e·r, i.e. the Laurent coefficients of r at ∞ in degrees >= -e. ord_∞(r) >= e + 1 iff the
// result is empty. The map is K-linear in r.
func polynomialPartTimesXPower(r *polynomial.RationalFunc, x string, e int) (map[int]*polynomial.RationalFunc, bool) {
	out := map[int]*polynomial.RationalFunc{}
	if r == nil || r.IsZero() {
		return out, true
	}
	num, err := polyMVToPolyOverField(r.Num, x)
	if err != nil {
		return nil, false
	}
	den, err := polyMVToPolyOverField(r.Den, x)
	if err != nil || den == nil || den.IsZero() {
		return nil, false
	}
	if e > 0 {
		num = num.Mul(polynomial.NewPolyOverFieldMonomial(x, polynomial.NewRationalOne(), e))
	} else if e < 0 {
		den = den.Mul(polynomial.NewPolyOverFieldMonomial(x, polynomial.NewRationalOne(), -e))
	}
	if num.IsZero() || polyOverFieldDegree(num) < polyOverFieldDegree(den) {
		return out, true
	}
	q, _, err := polynomial.PolyDivide(num, den)
	if err != nil {
		return nil, false
	}
	if q == nil || q.IsZero() {
		return out, true
	}
	for m := 0; m <= polyOverFieldDegree(q); m++ {
		c := polyOverFieldCoeffAt(q, m)
		if c != nil && !c.IsZero() {
			out[m] = c
		}
	}
	return out, true
}

// hIsZeroAlgebraic reports whether a is the zero function (nil counts as zero).
func hIsZeroAlgebraic(a *AlgebraicFunction) bool {
	return a == nil || a.Rep == nil || a.Rep.IsZero()
}

// In Schultz (4.7)–(4.9), p.13, the matrix depends only on the
// curve and the normal basis. If both descend from K to k, express h
// in the power basis of K/k with denominators in k[x]. All the
// operations on that right hand side (coordinate change, polynomial
// part and elimination) are then k-linear. Solving with the basis
// symbols present is simultaneous elimination on the k components:
// no algebraic generator occurs in a pivot or a leading denominator.
// A curve or basis over K itself still needs relative arithmetic for
// normalization at infinity (Ferratica-ufayw).
func reduceInfinityOverConstants(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*infinitePlaceReduction, infinitePlaceReductionStatus, string) {
	ext := basis.Extension
	constants := polynomial.NewDifferentialField(ext.BaseVar)
	constants.ConstField = field.ConstField
	model := []*polynomial.PolyOverField{ext.MinimalPoly}
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Extension != ext {
			return nil, infinitePlaceReductionDeclined, "invalid basis over constants"
		}
		model = append(model, b.Rep)
	}
	for _, ac := range constants.ConstField.AlgebraicConstants {
		if ac == nil || ac.Rep == nil || ac.Rep.Var == "" || ac.MinimalPoly == nil {
			return nil, infinitePlaceReductionDeclined, "missing algebraic constant relation"
		}
		v := ac.Rep.Var
		if v == ext.BaseVar || v == ext.ExtVar || !mxRFZero(D.VarDeriv[v]) {
			return nil, infinitePlaceReductionDeclined, "invalid algebraic constant"
		}
		for _, p := range model {
			for _, coeff := range paisAllCoeffs(p) {
				if rationalFuncHasVar(coeff, v) {
					return nil, infinitePlaceReductionDeclined, "curve or basis needs relative arithmetic over algebraic constants"
				}
			}
		}
	}
	rep, err := polynomial.CanonicalizePolyOverFieldInConstantField(h.Rep, constants)
	if err != nil || rep == nil {
		return nil, infinitePlaceReductionDeclined, "constant-field power basis unavailable"
	}
	for _, coeff := range paisAllCoeffs(rep) {
		for _, ac := range constants.ConstField.AlgebraicConstants {
			if rationalFuncDenominatorHasVar(coeff, ac.Rep.Var) {
				return nil, infinitePlaceReductionDeclined, "coefficient denominator still involves a constant generator"
			}
		}
	}
	normalized := NewAlgebraicFunction(rep, ext)
	if !decomposesExactly(h, nil, normalized, D, field) {
		return nil, infinitePlaceReductionDeclined, "power-basis expansion failed its identity check"
	}
	red, status, why := reduceInfinitePlacePoles(normalized, basis, D, nil)
	if status == infinitePlaceReductionApplied && !decomposesExactly(h, red.Exact, red.Remainder, D, field) {
		return nil, infinitePlaceReductionDeclined, "reduction failed the original constant-field identity"
	}
	return red, status, why
}
