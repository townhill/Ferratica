package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Exact residues at the places over x = ∞ for the first/second-kind obstruction
// (Ferratica-zoqh1).
//
// Schultz §5 (printed p.17) defines the SECOND-kind differentials as
//
//	Ω₂ = {ω ∈ Ω : res_P(ω) = 0 for all places P},
//
// finite AND infinite. Lemma 5.5 (p.20) selects class representatives from S = {xˡ·ηᵢ dx}
// modulo the exact span T and then says: "After choosing such representatives from S, the
// residues at the infinite places need to be removed via Lemma 5.2." Lemma 5.2 (p.18) is the
// tool: with m the number of places over x = ∞, dim Ω₃^∞ = g + m − 1, and for a k-basis
// π₁,…,π_{m−1} of Ω₃^∞ modulo Ω₁ every ω ∈ Ω^∞ has unique constants rⱼ with
// ω − Σ rⱼ·πⱼ ∈ Ω₂^∞. Worked case: Example 6.2 (pp.23-24), y² = x(x+5)(x−4)(x−3), where
// x·dx/y spans Ω₃^∞/Ω₁ and (x²−x)·dx/y spans Ω₂^∞/(Ω_ex^∞ + Ω₃^∞).
//
// Skipping that removal is the A1 defect: a candidate such as y·dx on y² = x⁴+2x has residues
// ∓1 at ∞±, so it is NOT second kind, and a "certificate" built on it declared elementary
// integrals (e.g. ∫(3x⁴+4x)/√(x⁴+2x) dx = x·y + log(x³+1+x·y)/3) non-elementary.
//
// The residue data below covers exactly the models CertifyFirstSecondKindObstruction accepts.
//
//   - y^n = M(x) with gcd(n, deg M) = 1 (odd-degree hyperelliptic curves, and every cubic model
//     the obstruction supports): v_∞(M) = −deg M is prime to n, so x = ∞ is TOTALLY ramified,
//     e = n (Stichtenoth Prop. 3.7.3, printed p.122). There is ONE place over ∞, also after
//     extending the constants to the algebraic closure. A differential regular at every finite
//     place therefore has residue 0 there by the residue theorem (Stichtenoth Cor. 4.3.3,
//     printed p.171). m = 1 and Ω₃^∞ = Ω₁: there is nothing to remove.
//
//   - y² = q(x) with deg q = 2h even: x = ∞ is unramified and splits into TWO geometric places
//     ∞± (conjugate over Q(√lc) when lc(q) is not a rational square). m = 2. With x = 1/t,
//
//     y = ±√lc · t^(−h) · σ(t),   σ(t)² = t^(2h)·q(1/t)/lc,   σ(0) = 1,
//
//     and σ has RATIONAL coefficients. Writing w = A(x) + B(x)·y and using dx = −dt/t²,
//
//     res_{∞±}(w dx) = R_A ± √lc·ρ_B,   R_A = −[t¹] A(1/t),   ρ_B = −[t¹] (B(1/t)·t^(−h)·σ(t)).
//
//     Both residues vanish iff R_A = 0 and ρ_B = 0 (when √lc ∉ Q the two numbers are
//     Q-independent coordinates; when √lc ∈ Q add and subtract the two residues). R_A vanishes
//     for every finite-regular differential (residue theorem: R_A is half the residue sum), so
//     it is a consistency check; ρ_B is the single free coordinate spanning the residues of
//     Ω₃^∞ modulo Ω₁.
//
// Everything is exact rational arithmetic on truncated power series; a model or coefficient
// outside this scope is a DECLINE (ok=false), never a guess.
type infinityResidueModel struct {
	n       int        // deg_y of the minimal polynomial y^n − M
	places  int        // m: places over x = ∞ after extending constants to the algebraic closure
	baseVar string     // x
	extVar  string     // y
	q       []*big.Rat // hyperelliptic radicand q (dense, rational); nil when n ≠ 2
	half    int        // deg q / 2 when places == 2
	lc      *big.Rat   // lc(q) when n == 2
	method  string     // how the residues at ∞ are decided, for the certificate
}

// newInfinityResidueModel builds the residue model for the obstruction's supported shapes.
// why != "" is a decline.
func newInfinityResidueModel(ext *AlgebraicExtension) (*infinityResidueModel, string) {
	if ext == nil || ext.MinimalPoly == nil || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, "missing extension"
	}
	n := ext.MinimalPoly.Degree()
	M, ok := extensionRadicand(ext)
	if !ok {
		return nil, "minimal polynomial is not a pure binomial y^n − M(x)"
	}
	coeffs, ok := univariateRatCoeffs(M, ext.BaseVar)
	if !ok {
		return nil, "radicand does not have rational coefficients in the base variable"
	}
	coeffs = infResTrim(coeffs)
	d := len(coeffs) - 1
	if d < 1 {
		return nil, "constant radicand"
	}
	model := &infinityResidueModel{n: n, baseVar: ext.BaseVar, extVar: ext.ExtVar}
	if new(big.Int).GCD(nil, nil, big.NewInt(int64(n)), big.NewInt(int64(d))).Cmp(big.NewInt(1)) == 0 {
		model.places = 1
		model.method = fmt.Sprintf(
			"gcd(n=%d, deg M=%d) = 1: x = ∞ is totally ramified (Stichtenoth Prop. 3.7.3, p.122), one place over ∞, whose residue vanishes for a finite-regular differential by the residue theorem (Stichtenoth Cor. 4.3.3, p.171)",
			n, d)
	} else if n == 2 {
		model.places = 2
		model.half = d / 2
		model.method = "y² = q with deg q even: two places ∞± at infinity; residues R_A ± √lc·ρ_B computed exactly from the Laurent expansion y = ±√lc·t^(−deg q/2)·σ(t) at t = 1/x"
	} else {
		return nil, fmt.Sprintf("gcd(n=%d, deg M=%d) > 1 with n > 2: several places over ∞ without an exact residue model", n, d)
	}
	if n == 2 {
		model.q = coeffs
		model.lc = new(big.Rat).Set(coeffs[d])
	}
	return model, ""
}

// residueCoordinates returns exact rational coordinates of the residues of w·dx at the places
// over x = ∞: all coordinates are zero ⟺ w·dx has residue 0 at EVERY infinite place.
//
//	n = 2, m = 2: [R_A, ρ_B]   (res_{∞±} = R_A ± √lc·ρ_B)
//	n = 2, m = 1: [R_A]        (the single ramified place: res = 2·R_A, see below)
//	n ≥ 3, m = 1: []           (residue theorem; valid for finite-regular w only — callers
//	                            prove finite regularity separately)
//
// For n = 2 with odd deg q the place is ramified (t = s², y odd in s), so only A contributes:
// A(1/s²)·(−2/s³)ds has residue −2·[t¹]A(1/t) = 2·R_A. ok=false declines.
func (m *infinityResidueModel) residueCoordinates(w *AlgebraicFunction) ([]*big.Rat, bool) {
	if m == nil || w == nil || w.Rep == nil {
		return nil, false
	}
	if m.n != 2 {
		return []*big.Rat{}, true
	}
	A, B, ok := m.splitEvenOdd(w)
	if !ok {
		return nil, false
	}
	RA, ok := infResSumEven(A)
	if !ok {
		return nil, false
	}
	if m.places == 1 {
		return []*big.Rat{RA}, true
	}
	rhoB, ok := m.sumOdd(B)
	if !ok {
		return nil, false
	}
	return []*big.Rat{RA, rhoB}, true
}

// freeCoordinates lists the indices of residueCoordinates that carry the m − 1 independent
// residue directions of Ω₃^∞ modulo Ω₁ (Schultz Lemma 5.2); the other coordinates vanish on
// every finite-regular differential and serve as consistency checks.
func (m *infinityResidueModel) freeCoordinates() []int {
	if m != nil && m.n == 2 && m.places == 2 {
		return []int{1}
	}
	return nil
}

// infResTerm is one coefficient c(x) = num/den (dense rational coefficients) of a power of y.
type infResTerm struct {
	num, den []*big.Rat
}

// splitEvenOdd writes w = A + B·y with A = Σ_{i even} cᵢ·q^{i/2} and B = Σ_{i odd} cᵢ·q^{(i−1)/2},
// as lists of rational-function terms (never summed, so no rational-function gcds are needed).
func (m *infinityResidueModel) splitEvenOdd(w *AlgebraicFunction) ([]infResTerm, []infResTerm, bool) {
	var A, B []infResTerm
	add := func(rf *polynomial.RationalFunc, exp int) bool {
		if rf == nil || rf.IsZero() {
			return true
		}
		if exp < 0 {
			return false
		}
		num, okN := univariateRatCoeffs(rf.Num, m.baseVar)
		den, okD := univariateRatCoeffs(rf.Den, m.baseVar)
		if !okN || !okD {
			return false
		}
		num, den = infResTrim(num), infResTrim(den)
		if infResIsZero(den) {
			return false
		}
		for k := 0; k < exp/2; k++ {
			num = infResPolyMul(num, m.q)
		}
		if exp%2 == 0 {
			A = append(A, infResTerm{num: num, den: den})
		} else {
			B = append(B, infResTerm{num: num, den: den})
		}
		return true
	}
	if w.Rep.Var != "" && w.Rep.Var != m.extVar {
		return nil, nil, false
	}
	if !add(w.Rep.Const, 0) {
		return nil, nil, false
	}
	for t := w.Rep.Head; t != nil; t = t.Next {
		if !add(t.Coeff, t.Exp) {
			return nil, nil, false
		}
	}
	return A, B, true
}

// infResSumEven returns R_A = −Σ [t¹] num(1/t)/den(1/t), i.e. res_{x=∞}(A dx).
func infResSumEven(terms []infResTerm) (*big.Rat, bool) {
	total := new(big.Rat)
	for _, tm := range terms {
		c, ok := infResCoeffAtOne(tm.num, tm.den, 0, nil)
		if !ok {
			return nil, false
		}
		total.Sub(total, c)
	}
	return total, true
}

// sumOdd returns ρ_B = −Σ [t¹] (num(1/t)/den(1/t)·t^(−h)·σ(t)).
func (m *infinityResidueModel) sumOdd(terms []infResTerm) (*big.Rat, bool) {
	total := new(big.Rat)
	for _, tm := range terms {
		c, ok := infResCoeffAtOne(tm.num, tm.den, m.half, m.sigmaSeries)
		if !ok {
			return nil, false
		}
		total.Sub(total, c)
	}
	return total, true
}

// sigmaSeries returns σ(t) = √(t^(2h)·q(1/t)/lc) through order K (σ(0) = 1, rational).
func (m *infinityResidueModel) sigmaSeries(K int) ([]*big.Rat, bool) {
	rev, _ := infResPolyRev(m.q)
	inv := new(big.Rat).Inv(m.lc)
	a := make([]*big.Rat, K+1)
	for i := range a {
		a[i] = new(big.Rat)
		if i < len(rev) {
			a[i].Mul(rev[i], inv)
		}
	}
	return infResSeriesSqrtOne(a, K)
}

// infResCoeffAtOne returns [t¹] of num(1/t)/den(1/t)·t^(−shift)·extra(t), where extra is a power
// series with extra(0) ≠ 0 (nil means 1). num(1/t)/den(1/t) = t^(deg den − deg num)·rev(num)/rev(den).
func infResCoeffAtOne(num, den []*big.Rat, shift int, extra func(int) ([]*big.Rat, bool)) (*big.Rat, bool) {
	num, den = infResTrim(num), infResTrim(den)
	if infResIsZero(num) {
		return new(big.Rat), true
	}
	if infResIsZero(den) {
		return nil, false
	}
	nRev, degN := infResPolyRev(num)
	dRev, degD := infResPolyRev(den)
	K := 1 - (degD - degN) + shift // the power-series index that lands on t¹
	if K < 0 {
		return new(big.Rat), true
	}
	dInv, ok := infResSeriesInv(dRev, K)
	if !ok {
		return nil, false
	}
	s := infResSeriesMul(infResPad(nRev, K), dInv, K)
	if extra != nil {
		e, okE := extra(K)
		if !okE {
			return nil, false
		}
		s = infResSeriesMul(s, e, K)
	}
	return new(big.Rat).Set(s[K]), true
}

// ---- dense rational polynomial / truncated power-series helpers (index = power) ----

func infResTrim(p []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(p))
	for i, c := range p {
		if c == nil {
			out[i] = new(big.Rat)
		} else {
			out[i] = new(big.Rat).Set(c)
		}
	}
	for len(out) > 1 && out[len(out)-1].Sign() == 0 {
		out = out[:len(out)-1]
	}
	if len(out) == 0 {
		out = []*big.Rat{new(big.Rat)}
	}
	return out
}

func infResIsZero(p []*big.Rat) bool {
	for _, c := range p {
		if c != nil && c.Sign() != 0 {
			return false
		}
	}
	return true
}

// infResPolyRev returns (t^deg·p(1/t) as coefficients from t⁰, deg p).
func infResPolyRev(p []*big.Rat) ([]*big.Rat, int) {
	p = infResTrim(p)
	deg := len(p) - 1
	rev := make([]*big.Rat, deg+1)
	for j := 0; j <= deg; j++ {
		rev[j] = new(big.Rat).Set(p[deg-j])
	}
	return rev, deg
}

func infResPolyMul(a, b []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, av := range a {
		if av == nil || av.Sign() == 0 {
			continue
		}
		for j, bv := range b {
			if bv == nil || bv.Sign() == 0 {
				continue
			}
			out[i+j].Add(out[i+j], new(big.Rat).Mul(av, bv))
		}
	}
	return infResTrim(out)
}

// infResPad returns a copy of a with exactly K+1 coefficients (zero-padded or truncated).
func infResPad(a []*big.Rat, K int) []*big.Rat {
	out := make([]*big.Rat, K+1)
	for i := range out {
		out[i] = new(big.Rat)
		if i < len(a) && a[i] != nil {
			out[i].Set(a[i])
		}
	}
	return out
}

func infResSeriesMul(a, b []*big.Rat, K int) []*big.Rat {
	out := make([]*big.Rat, K+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i := 0; i <= K && i < len(a); i++ {
		if a[i] == nil || a[i].Sign() == 0 {
			continue
		}
		for j := 0; i+j <= K && j < len(b); j++ {
			if b[j] == nil || b[j].Sign() == 0 {
				continue
			}
			out[i+j].Add(out[i+j], new(big.Rat).Mul(a[i], b[j]))
		}
	}
	return out
}

// infResSeriesInv inverts a power series with a[0] ≠ 0 through order K.
func infResSeriesInv(a []*big.Rat, K int) ([]*big.Rat, bool) {
	a = infResPad(a, K)
	if a[0].Sign() == 0 {
		return nil, false
	}
	inv := make([]*big.Rat, K+1)
	a0inv := new(big.Rat).Inv(a[0])
	inv[0] = a0inv
	for k := 1; k <= K; k++ {
		acc := new(big.Rat)
		for j := 1; j <= k; j++ {
			if a[j].Sign() == 0 {
				continue
			}
			acc.Add(acc, new(big.Rat).Mul(a[j], inv[k-j]))
		}
		inv[k] = acc.Neg(acc).Mul(acc, a0inv)
	}
	return inv, true
}

// infResSeriesSqrtOne is the square root s of a power series with a[0] = 1, s[0] = 1, through
// order K: s_k = (a_k − Σ_{j=1}^{k−1} s_j·s_{k−j}) / 2.
func infResSeriesSqrtOne(a []*big.Rat, K int) ([]*big.Rat, bool) {
	a = infResPad(a, K)
	if a[0].Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	s := make([]*big.Rat, K+1)
	s[0] = big.NewRat(1, 1)
	half := big.NewRat(1, 2)
	for k := 1; k <= K; k++ {
		acc := new(big.Rat).Set(a[k])
		for j := 1; j < k; j++ {
			acc.Sub(acc, new(big.Rat).Mul(s[j], s[k-j]))
		}
		s[k] = acc.Mul(acc, half)
	}
	return s, true
}

// residueFreeAtInfinity reports whether every residue coordinate of w is zero (ok=false: the
// residues could not be decided, which callers must treat as a decline).
func (m *infinityResidueModel) residueFreeAtInfinity(w *AlgebraicFunction) (free bool, ok bool) {
	coords, ok := m.residueCoordinates(w)
	if !ok {
		return false, false
	}
	for _, c := range coords {
		if c == nil || c.Sign() != 0 {
			return false, true
		}
	}
	return true, true
}

// splitSecondAndThirdKind applies Schultz Lemma 5.2(3) to the non-holomorphic class
// candidates: it picks m − 1 PIVOTS whose free residue coordinates are independent (they span
// Ω₃^∞ modulo Ω₁) and subtracts their multiples from the remaining candidates so that every
// remaining candidate has residue 0 at EVERY place over ∞. The remaining candidates are the
// second-kind representatives of Lemma 5.5; each one is RE-VERIFIED residue-free by recomputing
// its residues from scratch (not inferred from the elimination). ok=false is a decline.
//
// Finite places need no work here: every candidate is xˡ·ηᵢ with ηᵢ integral, so xˡ·ηᵢ·dx has
// no finite pole at all, and combinations keep that property.
func (m *infinityResidueModel) splitSecondAndThirdKind(cands []*AlgebraicFunction) (second, third []*AlgebraicFunction, ok bool) {
	free := m.freeCoordinates()
	k := len(free)
	work := append([]*AlgebraicFunction{}, cands...)
	vecs := make([][]*big.Rat, len(work))
	for i, c := range work {
		coords, okC := m.residueCoordinates(c)
		if !okC {
			return nil, nil, false
		}
		// Consistency: every non-free coordinate must already vanish (residue theorem for a
		// finite-regular differential). A nonzero value means the candidate is not finite-regular.
		for j, v := range coords {
			isFree := false
			for _, f := range free {
				if f == j {
					isFree = true
				}
			}
			if !isFree && v.Sign() != 0 {
				return nil, nil, false
			}
		}
		vecs[i] = make([]*big.Rat, k)
		for j, f := range free {
			vecs[i][j] = new(big.Rat).Set(coords[f])
		}
	}
	isPivot := make([]bool, len(work))
	for col := 0; col < k; col++ {
		p := -1
		for i := range work {
			if !isPivot[i] && vecs[i][col].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			// The candidates do not reach this residue direction although they are supposed to
			// span Ω^∞ modulo exact differentials (Lemma 5.2: dim Ω₃^∞/Ω₁ = m − 1). Decline.
			return nil, nil, false
		}
		isPivot[p] = true
		for i := range work {
			if i == p || vecs[i][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Quo(vecs[i][col], vecs[p][col])
			work[i] = work[i].Add(work[p].Scale(polynomial.NewRationalConst(new(big.Rat).Neg(factor))))
			for j := 0; j < k; j++ {
				vecs[i][j] = new(big.Rat).Sub(vecs[i][j], new(big.Rat).Mul(factor, vecs[p][j]))
			}
		}
	}
	for i := range work {
		if isPivot[i] {
			third = append(third, work[i])
			continue
		}
		if work[i] == nil || work[i].Rep == nil || work[i].Rep.IsZero() {
			return nil, nil, false
		}
		// Independent re-verification: recompute every residue coordinate from scratch.
		freeOK, okR := m.residueFreeAtInfinity(work[i])
		if !okR || !freeOK {
			return nil, nil, false
		}
		second = append(second, work[i])
	}
	return second, third, true
}
