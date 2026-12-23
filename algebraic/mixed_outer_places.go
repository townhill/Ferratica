// algebraic/mixed_outer_places.go
//
// Algebraic residues at the places OUTSIDE the finite normal ones (Ferratica-klnpt): the
// places over θ = ∞ in the logarithmic case, and the special places over θ = 0 and θ = ∞ in the
// exponential case. mixed_log_part_algebraic.go builds, for each residue value c, the divisor δ(c)
// of the places with that value; this file gives the part of δ(c) at those places.
//
// SOURCES, each read on the page.
//
//   - Bronstein 1990, Def 2.10 (p.140): τ_p at an infinite place of the logarithmic case, and
//     Prop 2.11 (pp.140–141), τ_p = Σ c_i·ν_p(u_i) at EVERY place, infinite ones included.
//   - Def 2.21 (p.153) and Prop 2.22 (p.154): the same at the special places of the exponential
//     case, relative to a fixed special place p̄.
//   - Props 2.13 and 2.24 (pp.141–142, 154–155): V is the Q-span of the τ_p at ALL the places,
//     and the divisors D_i run over all of them.
//   - Stichtenoth Thm 3.3.7 (Kummer, p.86): the places of a fibre are the irreducible factors of
//     its residue polynomial (mixed_infinite_residues.go and mixed_risch_fibre.go apply it).
//
// THE PLACES. In the normalized coordinate W of a fibre (W = y^r/θ^(d/g) over θ = ∞; the same with
// θ in place of 1/θ over θ = 0), W^g = a₀·(a unit that is 1 on the fibre), a₀ ∈ k. With
// a₀ = q·s^l, q ∈ Q, and m = g/l, the k-places of the fibre are the Q-irreducible factors φ of
// Z^l − q: at the place of φ, W^m = s·ω with φ(ω) = 0, and ω is a CONSTANT. Over C̄k the place
// splits into deg φ places, one per root ω' of φ, each of degree m over C̄k, where W^m = s·ω'.
//
// THE VALUES. τ_p/r_p at the place of φ is v(ω) for a polynomial v ∈ Q[W] of degree < deg φ, and
// at the conjugate place of the root ω' it is v(ω'): a field automorphism over k applied to the
// equation that defines τ (Def 2.10, Def 2.21) gives the equation at the conjugate place, because
// it commutes with the derivation and fixes η'. So for G ∈ E[w], E a number field,
//
//	ψ_G(W) = gcd(φ(W), G(v(W)))   in E[W]
//
// has as roots exactly the ω' whose place has τ_p/r_p a root of G, and those places form the place
// group with the factor s^(deg ψ)·ψ(W^m/s) over E(x) (MixedPlaceGroup: a factor of the fibre
// polynomial W^g − a₀). Nothing is factored: ψ is a gcd.
//
// THE EXPONENTIAL CASE: WHICH τ. Def 2.21 measures v_p(f) against v_p̄(f) at one fixed place p̄ of
// C̄K. When p̄ lies over a k-place whose own value has an irrational part, that part κ₀ is
// subtracted at every special place. This file uses instead
//
//	τ̃_p = τ_p + κ₀·ν_p(θ),
//
// which measures the constant coordinate against the constant coordinate of p̄'s k-place and leaves
// the other coordinates alone (mixedExpProblem.specialValues). Props 2.22–2.24 hold for τ̃:
// given a solution of (E₄) with Σ c_i·ν_p(u_i) = τ_p at every place (Prop 2.22), adding the term
// κ₀·θ'/θ = κ₀·η' and replacing v by v − κ₀·η gives a solution with Σ c_i·ν_p(u_i) = τ̃_p (v is then
// in C̄k, which the proof of Prop 2.13 does not use: it reads the divisors of the w_i off the
// numbers Σ c_i·ν_p(u_i) alone). ν_p(θ) = ±r_p at the special places and 0 elsewhere. With every
// special τ rational, κ₀ = 0 and τ̃ = τ.
//
// SCOPE (CLAUDE.md §7: each case DECLINES, it never decides). The value coordinates must be
// rational numbers (no symbolic parameter in them). A fibre whose k-places were not split
// (MixedInfinitePlace.Grouped) carries one rational τ and never an algebraic one. A general
// (non-radical) curve is not handled here.
package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// mixedOuterPlace is one k-place outside the finite normal ones whose τ_p is not a rational number.
type mixedOuterPlace struct {
	atInfinity bool
	// prime is θ for a place over θ = 0, nil over θ = ∞.
	prime *polynomial.RationalFunc
	// ram is r_p, the ramification index over k(θ).
	ram int
	// power is m and scale is s: W^m = s·ω at the place.
	power int
	scale *polynomial.RationalFunc
	// phi is the monic minimal polynomial of ω over Q (index = degree).
	phi hzPoly
	// value is v: τ_p/r_p = v(ω), reduced modulo phi.
	value hzPoly
}

// hzDerivative is dP/dz.
func hzDerivative(a hzPoly) hzPoly {
	a = hzTrim(a)
	if len(a) < 2 {
		return hzPoly{}
	}
	out := make(hzPoly, len(a)-1)
	for i := 1; i < len(a); i++ {
		out[i-1] = new(big.Rat).Mul(a[i], big.NewRat(int64(i), 1))
	}
	return hzTrim(out)
}

// valueMinPoly returns the monic minimal polynomial P of v(ω) over Q and e = deg φ / deg P: each
// root of P is the value at e of the deg φ conjugate places. ok=false is a decline.
//
// The characteristic polynomial χ of multiplication by v(ω) on Q[W]/(φ) is P^e, because φ is
// irreducible; P is its squarefree part, and the identity χ = P^e is checked.
func (p *mixedOuterPlace) valueMinPoly() (hzPoly, int, bool) {
	d := hzDeg(p.phi)
	if d < 1 || p.ram < 1 || p.power < 1 {
		return nil, 0, false
	}
	M := make([][]hzPoly, d)
	for i := range M {
		M[i] = make([]hzPoly, d)
	}
	col := hzMod(p.value, p.phi) // v·W^j modulo φ
	for j := 0; j < d; j++ {
		for i := 0; i < d; i++ {
			entry := hzConst(new(big.Rat).Neg(hzCoef(col, i)))
			if i == j {
				entry = hzAdd(entry, hzVar())
			}
			M[i][j] = entry
		}
		col = hzMod(hzMul(col, hzVar()), p.phi)
	}
	chi := hzDetBareiss(M)
	if hzDeg(chi) != d {
		return nil, 0, false
	}
	chi = hzMonic(chi)
	P, rem, ok := hzDivMod(chi, hzGCD(chi, hzDerivative(chi)))
	if !ok || !hzIsZero(rem) || hzDeg(P) < 1 || d%hzDeg(P) != 0 {
		return nil, 0, false
	}
	P = hzMonic(P)
	e := d / hzDeg(P)
	if !hzEq(hzPow(P, e), chi) {
		return nil, 0, false
	}
	return P, e, true
}

// hzToMx reads a polynomial over Q as one over k.
func hzToMx(a hzPoly) mxPoly {
	a = hzTrim(a)
	out := make(mxPoly, len(a))
	for i, c := range a {
		out[i] = polynomial.NewRationalConst(c)
	}
	return out
}

// cut returns ψ_G (file comment) for G(w) = Σ G[i]·w^i over the field of F, deg G ≥ 1: the monic
// gcd in E[W] of φ and G(v(W)). Its degree is the number of conjugate places met.
func (p *mixedOuterPlace) cut(F *mxField, G []*polynomial.RationalFunc) (mxPoly, bool) {
	m := len(G) - 1
	if m < 1 || mxRFZero(G[m]) {
		return nil, false
	}
	phi, v := hzToMx(p.phi), hzToMx(p.value)
	acc := mxConst(G[m])
	for i := m - 1; i >= 0; i-- {
		acc = F.mod(F.mul(acc, v), phi)
		if !mxRFZero(G[i]) {
			acc = mxAdd(acc, mxConst(G[i]))
		}
	}
	acc = F.canonPoly(acc)
	if mxIsZero(acc) {
		return phi, true
	}
	return F.gcd(phi, acc), true
}

// factorPoly returns s^(deg ψ)·ψ(W^m/s) as a polynomial in W over E(x): the factor of the fibre
// polynomial that vanishes exactly at the places with ω a root of ψ.
func (p *mixedOuterPlace) factorPoly(F *mxField, psi mxPoly) mxPoly {
	d := mxDeg(psi)
	var out mxPoly
	for i := 0; i <= d; i++ {
		c := mxAt(psi, i)
		if mxRFZero(c) {
			continue
		}
		out = mxAdd(out, mxMonomial(F.canon(c.Mul(powRationalFunc(p.scale, d-i))), i*p.power))
	}
	return out
}

// mixedOuterCut is the part of one outer place met by a cut: the places with ω a root of psi, and
// their factor of the fibre polynomial (factorPoly).
type mixedOuterCut struct {
	place  *mixedOuterPlace
	psi    mxPoly
	factor mxPoly
}

// cutOuter is cut as a mixedOuterCut; none=true when no conjugate place is met.
func (p *mixedOuterPlace) cutOuter(F *mxField, G []*polynomial.RationalFunc) (cut mixedOuterCut, none, ok bool) {
	psi, ok := p.cut(F, G)
	if !ok {
		return mixedOuterCut{}, false, false
	}
	if mxDeg(psi) < 1 {
		return mixedOuterCut{}, true, true
	}
	return mixedOuterCut{place: p, psi: psi, factor: p.factorPoly(F, psi)}, false, true
}

// weight is Σ r_p·deg(p) over the places of the cut.
func (c mixedOuterCut) weight() int { return c.place.ram * c.place.power * mxDeg(c.psi) }

// group is the place group of the cut with the coefficient coeff.
func (c mixedOuterCut) group(y string, coeff int) MixedPlaceGroup {
	return MixedPlaceGroup{
		AtInfinity: c.place.atInfinity,
		Prime:      c.place.prime,
		Factor:     mrAsPolynomial(c.factor, y),
		Coeff:      coeff,
	}
}

// mixedOuterFactors adds to the factors of R(z) the minimal polynomials of the values at the outer
// places: the factor P of a value gains outer = Σ r_p·deg(p) over the places with τ_p/r_p one
// given root of P, which is r_p·m·e for the place with valueMinPoly (P, e). ok=false is a decline.
func mixedOuterFactors(factors []mixedResidueFactor, outer []mixedOuterPlace) ([]mixedResidueFactor, bool) {
	out := append([]mixedResidueFactor(nil), factors...)
	for i := range outer {
		P, e, ok := outer[i].valueMinPoly()
		if !ok {
			return nil, false
		}
		weight := outer[i].ram * outer[i].power * e
		found := false
		for k := range out {
			if hzEq(out[k].P, P) {
				out[k].outer += weight
				found = true
				break
			}
		}
		if !found {
			out = append(out, mixedResidueFactor{P: P, outer: weight})
		}
	}
	return out, true
}

// mixedLogOuterPlaces reads the places over θ = ∞ of the logarithmic case off the result of
// MixedInfiniteResidues: the places with an irrational τ_p, and whether some τ_p there is a nonzero
// rational number. ok=false when a τ_p is not defined, or has a coordinate that is not a rational
// number, or belongs to a place whose factor is not certified.
func mixedLogOuterPlaces(inf *MixedInfiniteResidueResult) (places []mixedOuterPlace, rational, ok bool) {
	if inf == nil || inf.Reason != "" || len(inf.Places) == 0 || inf.Ramification < 1 {
		return nil, false, false
	}
	r := big.NewRat(int64(inf.Ramification), 1)
	for _, p := range inf.Places {
		if p.Status != InfiniteResidueDefined || len(p.Tau) == 0 {
			return nil, false, false
		}
		value := make(hzPoly, len(p.Tau))
		for i, c := range p.Tau {
			value[i] = new(big.Rat)
			if c == nil || c.IsZero() {
				continue
			}
			v, isRat := mxRFRat(c.Simplify())
			if !isRat {
				return nil, false, false
			}
			value[i].Quo(v, r)
		}
		if hzDeg(value) < 1 {
			rational = rational || !hzIsZero(value)
			continue
		}
		d := len(p.OmegaMinPoly) - 1
		if p.Grouped || p.RhoScale == nil || p.RhoPower < 1 || d < 2 || len(p.Tau) > d || p.RhoPower*d != p.Degree {
			return nil, false, false
		}
		places = append(places, mixedOuterPlace{
			atInfinity: true,
			ram:        inf.Ramification,
			power:      p.RhoPower,
			scale:      p.RhoScale,
			phi:        hzMonic(hzPoly(p.OmegaMinPoly)),
			value:      value,
		})
	}
	return places, rational, true
}

// THE ORBIT ENGINE'S CUTS (mixed_log_part_algebraic.go): the finite and the outer places together.

// mixedResidueCut is the set of places whose τ_p/r_p is a root of one polynomial over E: the finite
// normal ones (finite, never nil) and the outer ones. count is Σ r_p·deg(p) over all of them.
type mixedResidueCut struct {
	finite *mixedPlaceCut
	outer  []mixedOuterCut
	count  int
}

// withOuter adds the outer places whose value is a root of G to a cut of the finite ones.
func (e *mixedOrbitEngine) withOuter(F *mxField, finite *mixedPlaceCut, G []*polynomial.RationalFunc) (*mixedResidueCut, bool) {
	out := &mixedResidueCut{finite: finite, count: finite.count}
	for i := range e.outer {
		cut, none, ok := e.outer[i].cutOuter(F, G)
		if !ok {
			return nil, false
		}
		if none {
			continue
		}
		out.outer = append(out.outer, cut)
		out.count += cut.weight()
	}
	return out, true
}

// cutValue finds the places, finite normal and outer, with τ_p/r_p = z0, a constant of the field
// of F. ok=false is a decline.
func (e *mixedOrbitEngine) cutValue(F *mxField, z0 *polynomial.RationalFunc) (*mixedResidueCut, bool) {
	finite := &mixedPlaceCut{}
	if e.data != nil {
		var ok bool
		if finite, ok = e.data.cut(F, z0); !ok {
			return nil, false
		}
	}
	return e.withOuter(F, finite, []*polynomial.RationalFunc{z0.Neg(), polynomial.NewRationalOne()})
}

// cutPoly finds the places, finite normal and outer, with τ_p/r_p a root of G(w) = Σ G[i]·w^i, G of
// degree ≥ 1 over the field of F (mixedPlaceData.cutPoly for the finite ones).
func (e *mixedOrbitEngine) cutPoly(F *mxField, G []*polynomial.RationalFunc) (*mixedResidueCut, bool) {
	finite := &mixedPlaceCut{}
	if e.data != nil {
		var ok bool
		if finite, ok = e.data.cutPoly(F, G); !ok {
			return nil, false
		}
	}
	return e.withOuter(F, finite, G)
}

// yVar names the curve's algebraic variable.
func (e *mixedOrbitEngine) yVar() string {
	if e.ext != nil {
		return e.ext.ExtVar
	}
	return e.data.y
}

// groups turns a cut into place groups with the coefficient k·r_p.
func (e *mixedOrbitEngine) groups(cut *mixedResidueCut, k int) []MixedPlaceGroup {
	var out []MixedPlaceGroup
	if e.data != nil {
		out = e.data.cutGroups(cut.finite, k)
	}
	for _, oc := range cut.outer {
		out = append(out, oc.group(e.yVar(), k*oc.place.ram))
	}
	return out
}

// anchored returns n_B·δ − deg(δ)·B for the cut δ, B the sum of the places over θ = ∞ and n_B its
// degree. The places of δ over θ = ∞ get n_B·r_p − deg δ. A place group over one prime must not
// overlap another, so the rest of that fibre is given by its own factor: the quotient of the fibre
// polynomial W^(n_B) − lc(g) by the factors of δ's places, with the coefficient −deg δ.
func (e *mixedOrbitEngine) anchored(F *mxField, cut *mixedResidueCut, nB int) ([]MixedPlaceGroup, bool) {
	var out []MixedPlaceGroup
	if e.data != nil {
		out = e.data.cutGroups(cut.finite, nB)
	}
	taken := mxOne()
	atInfinity := false
	for _, oc := range cut.outer {
		coeff := nB * oc.place.ram
		if oc.place.atInfinity {
			coeff -= cut.count
			taken = F.mul(taken, oc.factor)
			atInfinity = true
		}
		if coeff != 0 {
			out = append(out, oc.group(e.yVar(), coeff))
		}
	}
	if !atInfinity {
		return append(out, MixedPlaceGroup{AtInfinity: true, Coeff: -cut.count}), true
	}
	fibre := mxSub(mxMonomial(polynomial.NewRationalOne(), nB), mxConst(mxLC(e.base.g)))
	rest, ok := F.exactDiv(fibre, taken)
	if !ok {
		return nil, false
	}
	if mxDeg(rest) >= 1 {
		out = append(out, MixedPlaceGroup{AtInfinity: true, Factor: mrAsPolynomial(F.monic(rest), e.yVar()), Coeff: -cut.count})
	}
	return out, true
}

// outerPlacesFit checks the outer places against the curve: r_p is n/gcd(n, ν) for ν the order of
// the radicand at θ = ∞ or θ = 0 (Stichtenoth Prop 3.7.3, p.122).
func (e *mixedOrbitEngine) outerPlacesFit() bool {
	low := 0
	for low < len(e.base.g) && mxRFZero(e.base.g[low]) {
		low++
	}
	for _, p := range e.outer {
		order := low
		if p.atInfinity {
			order = e.base.delta
		}
		if p.ram != e.n/gcdInt(e.n, order) || p.scale == nil || (p.prime == nil) != p.atInfinity {
			return false
		}
	}
	return true
}
