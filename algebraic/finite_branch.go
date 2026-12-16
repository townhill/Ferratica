package algebraic

// Exact local expansions at FINITE places, over the same coefficient abstraction the infinite
// places use.
//
// The mathematics mirrors henselLiftBranch: at a finite place over x = ρ the local parameter is
// t = x − ρ, the residue field is K_P = K[c]/(π) for π an irreducible factor of F(ρ, Y) over K,
// and Newton iteration lifts the branch y = y_P(t) ∈ K_P[[t]] from y_P(0) = c. A candidate
// f = Σ_j a_j(x)·y^j is then expanded by substituting x = ρ + t and y = y_P(t).
//
// This deliberately reuses the pattern in kBranchSeries rather than that code directly:
// kBranchSeries lifts over K = ℚ[z]/(P) represented as RationalFunc, whereas the Riemann–Roch
// constructor needs the same object over the exactField abstraction so that finite and infinite
// conditions can be assembled into one linear system. The lifting recurrence, the Newton
// denominator and the exactness requirement are identical.
//
// SCOPE: unramified places, i.e. F(ρ, Y) squarefree, which is exactly the condition that makes
// G_Y(0) invertible. A ramified place needs a Puiseux parameter and is declined, never
// approximated.

import (
	"math/big"

	"ferratica/polynomial"
)

// finiteBranch is the exact local data of one place over a finite x = ρ.
type finiteBranch struct {
	Field  exactField // K_P
	Rho    *big.Rat   // x(P)
	Y      fSeries    // y_P(t), t = x − ρ
	Terms  int
	ResDeg int // f_P = deg(π)
}

// computeFiniteBranches lifts one branch per place above x = ρ.
//
// ok=false is an honest decline: a non-polynomial defining coefficient, a ramified place, or a
// characteristic polynomial the factorizer cannot split.
func computeFiniteBranches(ext *AlgebraicExtension, rho *big.Rat, terms int) ([]*finiteBranch, bool) {
	if ext == nil || ext.MinimalPoly == nil || terms < 2 {
		return nil, false
	}
	n := ext.MinimalPoly.Degree()
	if n < 1 {
		return nil, false
	}
	base := ratField{}

	// a[j] = coefficients of a_j(x); the defining polynomial must be polynomial in x.
	a := make([][]*big.Rat, n+1)
	cs, ok := rationalFuncPolyCoeffs(ext.MinimalPoly.Const, ext.BaseVar)
	if !ok {
		return nil, false
	}
	a[0] = cs
	for t := ext.MinimalPoly.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > n {
			return nil, false
		}
		cs, ok := rationalFuncPolyCoeffs(t.Coeff, ext.BaseVar)
		if !ok {
			return nil, false
		}
		a[t.Exp] = cs
	}

	// a_j(ρ + t) as an exact finite t-series (binomial expansion).
	shifted := make([]fSeries, n+1)
	for j := 0; j <= n; j++ {
		s := seriesZeroF(base, terms)
		for k, c := range a[j] {
			if c == nil || c.Sign() == 0 {
				continue
			}
			// (ρ+t)^k = Σ_i C(k,i)·ρ^{k-i}·t^i
			for i := 0; i <= k && i < terms; i++ {
				coef := new(big.Rat).SetInt(binomialInt(k, i))
				coef.Mul(coef, c)
				coef.Mul(coef, ratPow(rho, k-i))
				s[i] = base.Add(s[i], base.FromRat(coef))
			}
		}
		shifted[j] = s
	}

	// χ(Y) = F(ρ, Y): the constant term in t.
	chi := polynomial.NewPolyOverFieldZero()
	for j := 0; j <= n; j++ {
		if base.IsZero(shifted[j][0]) {
			continue
		}
		chi = chi.Add(polynomial.NewPolyOverFieldMonomial(
			"c", polynomial.NewRationalConst(shifted[j][0][0]), j))
	}
	if chi.Degree() != n {
		return nil, false // x = ρ is a pole of the model, not a place of this shape
	}
	factors, err := polynomial.FactorUnivariateQ(chi)
	if err != nil {
		return nil, false
	}

	var out []*finiteBranch
	for _, pi := range factors {
		if pi == nil || pi.Degree() < 1 {
			continue
		}
		rf, ok := newResFieldOverQ(pi)
		if !ok {
			return nil, false
		}
		br, ok := henselLiftFiniteBranch(shifted, n, rf, terms)
		if !ok {
			return nil, false
		}
		br.Rho = new(big.Rat).Set(rho)
		br.ResDeg = pi.Degree()
		out = append(out, br)
	}
	if len(out) == 0 {
		return nil, false
	}
	// Σ f_P = n for an unramified fibre; anything else means a ramified or missed place.
	total := 0
	for _, b := range out {
		total += b.ResDeg
	}
	if total != n {
		return nil, false
	}
	return out, true
}

// henselLiftFiniteBranch is the finite-place counterpart of henselLiftBranch.
func henselLiftFiniteBranch(shifted []fSeries, n int, rf *resExtField, terms int) (*finiteBranch, bool) {
	gs := make([]fSeries, n+1)
	for j := 0; j <= n; j++ {
		s := seriesZeroF(rf, terms)
		for i := 0; i < len(shifted[j]) && i < terms; i++ {
			if shifted[j][i] == nil || shifted[j][i][0].Sign() == 0 {
				continue
			}
			s[i] = rf.FromRat(shifted[j][i][0])
		}
		gs[j] = s
	}
	evalF := func(Y fSeries, m int) (fSeries, bool) {
		acc := seriesZeroF(rf, m)
		for j := n; j >= 0; j-- {
			p, ok := seriesMulF(rf, acc, Y, m)
			if !ok {
				return nil, false
			}
			acc = seriesAddF(rf, p, gs[j], m)
		}
		return acc, true
	}
	evalFy := func(Y fSeries, m int) (fSeries, bool) {
		acc := seriesZeroF(rf, m)
		for j := n; j >= 1; j-- {
			p, ok := seriesMulF(rf, acc, Y, m)
			if !ok {
				return nil, false
			}
			scaled, ok := seriesScaleF(rf, gs[j], rf.FromRat(big.NewRat(int64(j), 1)), m)
			if !ok {
				return nil, false
			}
			acc = seriesAddF(rf, p, scaled, m)
		}
		return acc, true
	}

	Y := seriesZeroF(rf, terms)
	Y[0] = rf.gen()
	for prec := 1; prec < terms; prec++ {
		m := prec + 1
		fv, ok1 := evalF(Y, m)
		fy, ok2 := evalFy(Y, m)
		if !ok1 || !ok2 {
			return nil, false
		}
		if rf.IsZero(fy[0]) {
			return nil, false // ramified: F(ρ,Y) is not squarefree at this root
		}
		fyInv, ok := seriesInvF(rf, fy, m)
		if !ok {
			return nil, false
		}
		corr, ok := seriesMulF(rf, fv, fyInv, m)
		if !ok {
			return nil, false
		}
		for i := 0; i < m; i++ {
			Y[i] = rf.Sub(Y[i], corr[i])
		}
	}
	check, ok := evalF(Y, terms)
	if !ok {
		return nil, false
	}
	for i := 0; i < terms; i++ {
		if !rf.IsZero(check[i]) {
			return nil, false
		}
	}
	return &finiteBranch{Field: rf, Y: Y, Terms: terms}, true
}

// laurentAtFinitePlace expands f along the branch in t = x − ρ, returning Laurent coefficients
// from lowExp upward. A pole appears when a coefficient's denominator vanishes at ρ.
func laurentAtFinitePlace(
	f *AlgebraicFunction,
	br *finiteBranch,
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
	type lseries struct {
		shift int // value is t^{-shift}·s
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
	// A polynomial in x becomes a t-series by binomial expansion about ρ.
	polyToSeries := func(p *polynomial.PolyMV) (fSeries, bool) {
		cs, ok := polyMVConstCoeffsInVar(p, baseVar)
		if !ok {
			return nil, false
		}
		s := seriesZeroF(rf, terms)
		for k, c := range cs {
			if c == nil || c.Sign() == 0 {
				continue
			}
			for i := 0; i <= k && i < terms; i++ {
				coef := new(big.Rat).SetInt(binomialInt(k, i))
				coef.Mul(coef, c)
				coef.Mul(coef, ratPow(br.Rho, k-i))
				s[i] = rf.Add(s[i], rf.FromRat(coef))
			}
		}
		return s, true
	}
	ratToL := func(r *polynomial.RationalFunc) (lseries, bool) {
		if r == nil || r.IsZero() {
			return lseries{shift: 0, s: seriesZeroF(rf, terms)}, true
		}
		num, ok1 := polyToSeries(r.Num)
		den, ok2 := polyToSeries(r.Den)
		if !ok1 || !ok2 {
			return lseries{}, false
		}
		lead := -1
		for i := 0; i < len(den); i++ {
			if !rf.IsZero(den[i]) {
				lead = i
				break
			}
		}
		if lead < 0 {
			return lseries{}, false
		}
		shiftedDen := seriesZeroF(rf, terms)
		for i := 0; i+lead < len(den) && i < terms; i++ {
			shiftedDen[i] = den[i+lead]
		}
		invS, ok := seriesInvF(rf, shiftedDen, terms)
		if !ok {
			return lseries{}, false
		}
		return mulL(lseries{shift: 0, s: num}, lseries{shift: lead, s: invS})
	}

	yL := lseries{shift: 0, s: br.Y}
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

// valuationAtFiniteBranch is the EXACT v_P(f), or ok=false when f vanishes beyond the computed
// precision.
func valuationAtFiniteBranch(f *AlgebraicFunction, br *finiteBranch, baseVar string, terms int) (int, bool) {
	coeffs, lowExp, ok := laurentAtFinitePlace(f, br, baseVar, terms)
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

func binomialInt(n, k int) *big.Int {
	if k < 0 || k > n {
		return big.NewInt(0)
	}
	return new(big.Int).Binomial(int64(n), int64(k))
}

func ratPow(r *big.Rat, k int) *big.Rat {
	out := big.NewRat(1, 1)
	if r == nil {
		if k == 0 {
			return out
		}
		return new(big.Rat)
	}
	for i := 0; i < k; i++ {
		out.Mul(out, r)
	}
	return out
}
