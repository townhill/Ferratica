package algebraic

// Exact local expansions at the places over x = ∞.
//
// This is the primitive the direct principal-generator construction needs and the repository
// did not have. riemannRochBasisGeneralExact says so in as many words:
//
//	// Required zeros AT INFINITY are not expressible as conditions in this candidate
//	// model yet; the span would be a superset and emptiness would prove nothing.
//
// and it also collapses every infinite place into a single scalar pole order, so it cannot
// distinguish Q_0 from Q_1 + Q_2 on y³ = 1 − x³.
//
// What makes the expansion possible here is the monic reciprocal model built for the
// infinite-place decomposition (infinite_places.go): G(t, Y) = t^{mn}·F(1/t, Y/t^m) is monic in
// Y, so Y is integral at t = 0 and the places over t = 0 are in bijection with the irreducible
// factors of the characteristic polynomial χ. Each factor π names one place P, its residue
// field is K_P = ℚ[c]/(π(c)), and Hensel lifting gives the branch
//
//	Y_P(t) = y_0 + y_1 t + y_2 t² + …,   y_i ∈ K_P,  y_0 = c.
//
// A function f = Σ_j a_j(x)·y^j is then expanded by substituting x = 1/t and y = Y_P(t)/t^m,
// which yields an exact Laurent series over K_P whose valuation is v_P(f) and whose vanishing
// coefficients are exactly the linear conditions "f has a zero of order ≥ k at P".
//
// SCOPE: unramified places (e_P = 1). A ramified place needs a Puiseux parameter t^{1/e} and is
// declined rather than approximated. Every infinite place of the target family y^n = M with
// gcd(deg M, n) = 1 or M's leading behaviour separable is unramified, and infinitePlacesAtInfinity
// reports e_P so the caller can check.

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// resElem is an element of the residue field K_P, a dense coordinate vector.
type resElem = []*big.Rat

// resSeries is a truncated power series over K_P.
type resSeries = fSeries

// newResFieldOverQ builds ℚ[c]/(π) as an exactField. The bespoke implementation this replaces
// duplicated arithmetic that SplitField already provides; routing through resExtField keeps one
// representation of a residue extension and lets the same code run over a nontrivial base.
func newResFieldOverQ(pi *polynomial.PolyOverField) (*resExtField, bool) {
	d := pi.Degree()
	if d < 1 {
		return nil, false
	}
	base := ratField{}
	coeffs := make([][]*big.Rat, d+1)
	for i := range coeffs {
		coeffs[i] = base.Zero()
	}
	if pi.Const != nil && !pi.Const.IsZero() {
		c, ok := rationalFuncConstant(pi.Const)
		if !ok {
			return nil, false
		}
		coeffs[0] = base.FromRat(c)
	}
	for t := pi.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp > d {
			return nil, false
		}
		c, ok := rationalFuncConstant(t.Coeff)
		if !ok {
			return nil, false
		}
		coeffs[t.Exp] = base.FromRat(c)
	}
	return newResExtField(base, coeffs)
}

func rationalFuncConstant(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return new(big.Rat), true
	}
	if r.Den == nil || !r.Den.IsOne() {
		return nil, false
	}
	return polyMVRationalConst(r.Num)
}

// infiniteBranch is the exact local data of one place over x = ∞.
type infiniteBranch struct {
	Field  exactField // K_P = K[c]/(π); K = ℚ for a rational curve
	Scale  int        // m from Y = y·t^m
	Y      resSeries  // Y_P(t), the Hensel-lifted branch
	Terms  int        // number of computed terms
	ResDeg int        // f_P = deg(π) over the base field
}

// computeInfiniteBranches Hensel-lifts one branch per place over x = ∞.
//
// ok=false is an honest decline: a ramified place (e_P > 1), a shape buildScaledReciprocalModel
// rejects, or a characteristic polynomial the factorizer cannot split.
func computeInfiniteBranches(ext *AlgebraicExtension, terms int) ([]*infiniteBranch, bool) {
	if terms < 2 {
		terms = 2
	}
	model, ok := buildScaledReciprocalModel(ext)
	if !ok {
		return nil, false
	}
	infos, ok := infinitePlacesAtInfinity(ext)
	if !ok {
		return nil, false
	}
	for _, info := range infos {
		if info.Ramification != 1 {
			return nil, false // Puiseux parameter needed; not approximated here
		}
	}
	// χ(c) = G(0, c): with every place unramified the Newton polygon is the single flat
	// segment, so the characteristic polynomial is just the constant term in t.
	chi := polynomial.NewPolyOverFieldZero()
	for j := 0; j <= model.Degree; j++ {
		row := model.Coeffs[j]
		if row == nil || len(row) == 0 || row[0] == nil || row[0].Sign() == 0 {
			continue
		}
		chi = chi.Add(polynomial.NewPolyOverFieldMonomial(
			"c", polynomial.NewRationalConst(row[0]), j))
	}
	if chi.Degree() != model.Degree {
		return nil, false
	}
	factors, err := polynomial.FactorUnivariateQ(chi)
	if err != nil {
		return nil, false
	}

	var branches []*infiniteBranch
	for _, pi := range factors {
		if pi == nil || pi.Degree() < 1 {
			continue
		}
		rf, ok := newResFieldOverQ(pi)
		if !ok {
			return nil, false
		}
		br, ok := henselLiftBranch(model, rf, terms)
		if !ok {
			return nil, false
		}
		br.ResDeg = pi.Degree()
		branches = append(branches, br)
	}
	if len(branches) != len(infos) {
		return nil, false
	}
	return branches, true
}

// henselLiftBranch solves G(t, Y) = 0 for Y ∈ K_P[[t]] with Y(0) = c, by Newton iteration.
func henselLiftBranch(model *scaledReciprocalModel, rf *resExtField, terms int) (*infiniteBranch, bool) {
	// G_j(t) as series over K_P.
	gs := make([]resSeries, model.Degree+1)
	for j := 0; j <= model.Degree; j++ {
		s := seriesZeroF(rf, terms)
		row := model.Coeffs[j]
		for e := 0; e < len(row) && e < terms; e++ {
			if row[e] == nil || row[e].Sign() == 0 {
				continue
			}
			s[e] = rf.FromRat(row[e])
		}
		gs[j] = s
	}
	evalG := func(Y resSeries, n int) (resSeries, bool) {
		acc := seriesZeroF(rf, n)
		for j := model.Degree; j >= 0; j-- {
			m, ok := seriesMulF(rf, acc, Y, n)
			if !ok {
				return nil, false
			}
			acc = seriesAddF(rf, m, gs[j], n)
		}
		return acc, true
	}
	evalGy := func(Y resSeries, n int) (resSeries, bool) {
		acc := seriesZeroF(rf, n)
		for j := model.Degree; j >= 1; j-- {
			m, ok := seriesMulF(rf, acc, Y, n)
			if !ok {
				return nil, false
			}
			term := seriesZeroF(rf, n)
			for i := range gs[j] {
				if i < n {
					sc, ok := rf.Mul(gs[j][i], rf.FromRat(big.NewRat(int64(j), 1)))
					if !ok {
						return nil, false
					}
					term[i] = sc
				}
			}
			acc = seriesAddF(rf, m, term, n)
		}
		return acc, true
	}

	Y := seriesZeroF(rf, terms)
	Y[0] = rf.gen()
	// Lift one coefficient at a time: Y_{k+1} = Y_k − G(Y_k)/G_Y(Y_k) truncated at t^{k+1}.
	for prec := 1; prec < terms; prec++ {
		n := prec + 1
		g, ok1 := evalG(Y, n)
		gy, ok2 := evalGy(Y, n)
		if !ok1 || !ok2 {
			return nil, false
		}
		if rf.IsZero(gy[0]) {
			return nil, false // singular branch: the place is ramified or not separated
		}
		gyInv, ok := seriesInvF(rf, gy, n)
		if !ok {
			return nil, false
		}
		corr, ok := seriesMulF(rf, g, gyInv, n)
		if !ok {
			return nil, false
		}
		for i := 0; i < n; i++ {
			Y[i] = rf.Sub(Y[i], corr[i])
		}
	}
	// Certify: G(t, Y(t)) ≡ 0 to the computed precision.
	check, ok := evalG(Y, terms)
	if !ok {
		return nil, false
	}
	for i := 0; i < terms; i++ {
		if !rf.IsZero(check[i]) {
			return nil, false
		}
	}
	return &infiniteBranch{Field: rf, Scale: model.Scale, Y: Y, Terms: terms}, true
}

// laurentAtInfinitePlace expands f = Σ_j a_j(x)·y^j along the branch, returning the Laurent
// coefficients indexed from lowest exponent. It reports lowExp, the exponent of coeffs[0].
//
// The substitution is x = 1/t and y = Y_P(t)/t^Scale, both exact.
func laurentAtInfinitePlace(
	f *AlgebraicFunction,
	br *infiniteBranch,
	baseVar string,
	terms int,
) (coeffs []resElem, lowExp int, ok bool) {
	if f == nil || f.Rep == nil || br == nil || terms < 1 {
		return nil, 0, false
	}
	rf := br.Field
	if terms > br.Terms {
		terms = br.Terms
	}

	// Laurent series held as (shift, series): the value is t^{-shift}·series.
	type lseries struct {
		shift int
		s     fSeries
	}
	mulL := func(a, b lseries) (lseries, bool) {
		m, ok := seriesMulF(rf, a.s, b.s, terms)
		if !ok {
			return lseries{}, false
		}
		return lseries{shift: a.shift + b.shift, s: m}, true
	}
	addL := func(a, b lseries) lseries {
		sh := a.shift
		if b.shift > sh {
			sh = b.shift
		}
		align := func(x lseries) fSeries {
			out := seriesZeroF(rf, terms)
			for i := 0; i < terms; i++ {
				if j := i - (sh - x.shift); j >= 0 && j < len(x.s) {
					out[i] = x.s[j]
				}
			}
			return out
		}
		return lseries{shift: sh, s: seriesAddF(rf, align(a), align(b), terms)}
	}

	// A rational function of x becomes a Laurent series in t via x = 1/t.
	ratToL := func(r *polynomial.RationalFunc) (lseries, bool) {
		if r == nil || r.IsZero() {
			return lseries{shift: 0, s: seriesZeroF(rf, terms)}, true
		}
		conv := func(p *polynomial.PolyMV) (lseries, bool) {
			cs, ok := polyMVConstCoeffsInVar(p, baseVar)
			if !ok {
				return lseries{}, false
			}
			d := ratSliceDegree(cs)
			if d < 0 {
				return lseries{shift: 0, s: seriesZeroF(rf, terms)}, true
			}
			// Σ_k c_k x^k = t^{-d}·Σ_k c_k t^{d-k}
			s := seriesZeroF(rf, terms)
			for k := 0; k <= d; k++ {
				if cs[k] == nil || cs[k].Sign() == 0 {
					continue
				}
				if e := d - k; e < terms {
					s[e] = rf.Add(s[e], rf.FromRat(cs[k]))
				}
			}
			return lseries{shift: d, s: s}, true
		}
		num, ok1 := conv(r.Num)
		den, ok2 := conv(r.Den)
		if !ok1 || !ok2 {
			return lseries{}, false
		}
		lead := -1
		for i := 0; i < len(den.s); i++ {
			if !rf.IsZero(den.s[i]) {
				lead = i
				break
			}
		}
		if lead < 0 {
			return lseries{}, false
		}
		shifted := seriesZeroF(rf, terms)
		for i := 0; i+lead < len(den.s) && i < terms; i++ {
			shifted[i] = den.s[i+lead]
		}
		invS, ok := seriesInvF(rf, shifted, terms)
		if !ok {
			return lseries{}, false
		}
		return mulL(num, lseries{shift: -(den.shift - lead), s: invS})
	}

	// y = Y(t)·t^{-Scale}
	yL := lseries{shift: br.Scale, s: br.Y}

	acc := lseries{shift: 0, s: seriesZeroF(rf, terms)}
	addTerm := func(coeff *polynomial.RationalFunc, exp int) bool {
		term, ok := ratToL(coeff)
		if !ok {
			return false
		}
		for i := 0; i < exp; i++ {
			term, ok = mulL(term, yL)
			if !ok {
				return false
			}
		}
		acc = addL(acc, term)
		return true
	}
	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		if !addTerm(f.Rep.Const, 0) {
			return nil, 0, false
		}
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if !addTerm(t.Coeff, t.Exp) {
			return nil, 0, false
		}
	}
	return acc.s, -acc.shift, true
}

// valuationAtInfiniteBranch is the EXACT v_P(f), or ok=false when f vanishes to beyond the
// computed precision (the caller should retry with more terms).
func valuationAtInfiniteBranch(
	f *AlgebraicFunction,
	br *infiniteBranch,
	baseVar string,
	terms int,
) (int, bool) {
	coeffs, lowExp, ok := laurentAtInfinitePlace(f, br, baseVar, terms)
	if !ok {
		return 0, false
	}
	for i, c := range coeffs {
		if !br.Field.IsZero(c) {
			return lowExp + i, true
		}
	}
	return 0, false
}

// describeInfiniteBranches renders the branches for diagnostics.
func describeInfiniteBranches(brs []*infiniteBranch) string {
	out := ""
	for i, b := range brs {
		if i > 0 {
			out += "; "
		}
		out += fmt.Sprintf("P%d: f=%d scale=%d", i, b.ResDeg, b.Scale)
	}
	return out
}
