package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Completing a finite-residue log part by a unit at infinity (Ferratica-tyluj).
//
// THE DEFECT. The rational-residue log term is built from the residue divisor at the FINITE places
// (logTermFromResidueDivisor) and its generator is searched for that divisor balanced to degree 0
// by a multiple of ONE infinite place O (principalDivisorGeneratorExact, "D_bal := D - deg(D) O").
// That balance is Trager's divisor only when the integrand has no residues at infinity. Trager
// Ch.5 §5.3 (printed p.278) attaches to each basis element the divisor over ALL places where the
// integrand has a residue, the places over x = ∞ included, and the residues there are Schultz's
// eq. (4.11) (p.15). When they are nonzero the O-balanced generator has the right finite divisor and
// the wrong divisor at infinity: on y^3 = x^3 + 1 the integrand D(log(y + x - 1)) has residue 1 at
// each of the three finite zeros of y + x - 1 and residue -1 at each of the three places over ∞,
// and the search returned (y + x - 1)/(y - x), whose divisor is (zeros) - 3·∞_0 (y - x is a unit:
// y^3 - x^3 = 1). The exact derivative gate then refused the integral.
//
// THE COMPLETION. The candidate terms reproduce the finite residues, so the remainder
//
//	ω = h - Σ dlog(terms)
//
// has no finite residue. When h dx has at most simple poles at infinity (infinite_place_reduction.go
// establishes that before the log part), ω is regular at every finite place and has at most simple
// poles at the places over ∞, with residues ρ_P that sum to zero (residue theorem, Stichtenoth
// Cor 4.3.3, printed p.171). If every ρ_P is RATIONAL — the residues at the geometric points of one
// place are Galois conjugate, so this asks that they be equal — then Δ = Σ_P m·ρ_P·P (m clearing the
// denominators) is a degree-zero divisor over Q supported at infinity, exactly Trager's divisor for
// the residue basis element 1/m restricted to those places. A generator u of l·Δ (the minimal
// principal multiple, Trager p.276 / Ch.6) is a unit, and (1/(l·m))·log(u) carries residue ρ_P at
// every place over ∞ and none elsewhere (the residue of dlog(u) at P is ord_P(u), Trager p.272).
// The sum of the candidate terms and that term is a CANDIDATE: it is returned only after the exact
// derivative verification reproduces h.
//
// THE RESIDUES. At an unramified place P over ∞ with t = 1/x a uniformizer, h dx = -(x·h)(dt/t), so
// res_P(ω) = -(x·ω)(P), a value in the residue field K_P. It is computed exactly in Hess's model at
// infinity (riemann_roch_hess.go): the element x·ω is written in Y = y·t^m, reduced modulo the
// Hensel lift of the place's residue factor (hessUPlace.numeratorCoords), and read at t = 0 in the
// power basis of K_P = Q[W]/(φ). It is rational iff every coordinate of W^1..W^(f-1) vanishes.
//
// SCOPE AND DECLINES. Q coefficients (Hess's constant field), every place over ∞ unramified (a
// ramified place has no exact local evaluation here), at least two places over ∞ (with one place the
// residue theorem forces ρ = 0), rational residues, and a generator found by the existing exact
// principal-divisor search. Anything else declines; a decline here says nothing about elementarity.

// completeLogPartWithUnitAtInfinity returns terms plus one unit term at infinity when that sum
// reproduces h exactly.
func completeLogPartWithUnitAtInfinity(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, bool) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil || D == nil || len(terms) == 0 {
		return nil, false
	}
	ext := basis.Extension
	if ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 3 || h.Extension != ext {
		return nil, false
	}
	if field != nil && field.HasAlgebraicConstants() {
		return nil, false
	}
	if _, ok := infinitePlaceReductionDerivationOK(h, ext, D); !ok {
		return nil, false
	}

	omega := h
	for _, term := range terms {
		d, ok, err := logTermDerivativeVia(term, basis, D, field)
		if err != nil || !ok || d == nil || d.Rep == nil || d.Extension != ext {
			return nil, false
		}
		omega = omega.Add(d.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	}
	if hIsZeroAlgebraic(omega) {
		return nil, false // the terms already integrate h; nothing to complete
	}

	residues, degrees, ok := rationalResiduesAtInfinitePlaces(omega, ext)
	if !ok {
		return nil, false
	}

	// m clears the residue denominators; Δ = Σ m·ρ_P·P must have degree Σ m·ρ_P·f_P = 0.
	m := big.NewInt(1)
	for _, r := range residues {
		g := new(big.Int).GCD(nil, nil, m, r.Denom())
		m.Div(m, g).Mul(m, r.Denom())
	}
	if !m.IsInt64() {
		return nil, false
	}
	delta := NewDivisor(ext)
	weightedDeg := int64(0)
	nonzero := false
	for i, r := range residues {
		w := new(big.Rat).Mul(new(big.Rat).SetInt(m), r)
		if !w.IsInt() || !w.Num().IsInt64() {
			return nil, false
		}
		wi := w.Num().Int64()
		if wi == 0 {
			continue
		}
		nonzero = true
		weightedDeg += wi * int64(degrees[i])
		delta.AddPlace(Place{Kind: PlaceInfinite, BranchIdx: i}, int(wi))
	}
	if !nonzero || weightedDeg != 0 {
		// No residue at infinity to supply, or residues that do not balance among the infinite
		// places (the terms then do not reproduce the finite residues either).
		return nil, false
	}
	// Rational residues on a curve over Q: the divisor is Galois stable, so its class is in J(Q)
	// (the descent condition logTermFromResidueWeightedDivisor records for the same reason).
	if ambientFieldIsRationalOverQ(field) || field == nil {
		markDivisorDescentQ(delta)
	}

	gen, order, okGen, err := principalDivisorGeneratorWithOrder(basis, delta)
	if err != nil || !okGen || gen == nil || order < 1 {
		mrlDebugf("unit completion at infinity: no generator for %s (ok=%v err=%v)", delta.String(), okGen, err)
		return nil, false
	}
	scale := new(big.Int).Mul(big.NewInt(int64(order)), m)
	if !scale.IsInt64() {
		return nil, false
	}
	// The generator search does not fix the orientation (div(gen) = ±l·Δ); the exact gate does.
	for _, sign := range []int64{1, -1} {
		unitTerm := LogTerm{
			Coeff:    polynomial.NewRationalConst(new(big.Rat).SetFrac(big.NewInt(sign), scale)),
			Argument: gen,
		}
		all := append(append([]LogTerm(nil), terms...), unitTerm)
		if verified, _, verr := verifyLogPartDerivative(h, all, basis, D, field); verr == nil && verified {
			mrlDebugf("unit completion at infinity: added (%d/%s)*log(%s), verified", sign, scale.String(), gen.String())
			return all, true
		}
	}
	return nil, false
}

// rationalResiduesAtInfinitePlaces returns, for every place over x = ∞ in the BranchIdx order of
// InfinitePlaces, the residue of omega·dx there and the place's residue degree, when every place
// is unramified, omega·dx has at most a simple pole at each, and every residue is rational.
// ok=false is a decline.
func rationalResiduesAtInfinitePlaces(omega *AlgebraicFunction, ext *AlgebraicExtension) ([]*big.Rat, []int, bool) {
	if omega == nil || ext == nil || ext.MinimalPoly == nil {
		return nil, nil, false
	}
	n := ext.MinimalPoly.Degree()
	details, why := infinitePlaceDetailsAtInfinityReason(ext)
	if why != "" || len(details) < 2 {
		return nil, nil, false
	}
	inf, mScale, whyModel := hessInfinityModel(ext)
	if inf == nil || whyModel != "" {
		return nil, nil, false
	}
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	g := omega.Scale(xRF)
	e, ok := hessElemFromAlg(g, ext.BaseVar, n)
	if !ok {
		return nil, nil, false
	}
	eInf := hessElemToInfinity(e, mScale)

	residues := make([]*big.Rat, len(details))
	degrees := make([]int, len(details))
	for i, d := range details {
		if d.Ramification != 1 {
			return nil, nil, false
		}
		up, whyU := hessInfinityUPlace(inf, d)
		if up == nil || whyU != "" {
			return nil, nil, false
		}
		val, okV := hessValueAtUnramifiedPlace(up, eInf)
		if !okV || len(val) == 0 {
			return nil, nil, false
		}
		for a := 1; a < len(val); a++ {
			if val[a].Sign() != 0 {
				return nil, nil, false // an irrational residue: the conjugate points differ
			}
		}
		residues[i] = new(big.Rat).Neg(val[0])
		degrees[i] = up.residueDegree()
	}
	return residues, degrees, true
}

// hessValueAtUnramifiedPlace returns the value at the unramified place up (uniformizer up.q = t)
// of an element that is regular there, as coordinates in the power basis 1, W, ..., W^(f-1) of the
// residue field Q[W]/(φ). ok=false when the element has a pole at the place or a step fails.
func hessValueAtUnramifiedPlace(up *hessUPlace, e hessElem) ([]*big.Rat, bool) {
	if up == nil || hzDeg(up.q) != 1 || hzIsZero(e.den) {
		return nil, false
	}
	if regular, err := up.valuationAtLeast(e, 0); err != nil || !regular {
		return nil, false
	}
	s := hzVal(e.den, up.q)
	coords, err := up.numeratorCoords(e.num, s+1)
	if err != nil {
		return nil, false
	}
	dprime, rem, okDiv := hzDivMod(e.den, hzPow(up.q, s))
	if !okDiv || !hzIsZero(rem) {
		return nil, false
	}
	// q = t - a is linear (a = 0 at infinity), so a value modulo q is an evaluation at a.
	a := new(big.Rat).Neg(hzCoef(hzMonic(up.q), 0))
	dval := hzEval(dprime, a)
	if dval == nil || dval.Sign() == 0 {
		return nil, false
	}
	out := make([]*big.Rat, len(coords))
	qs := hzPow(up.q, s)
	for i, c := range coords {
		quo, r, okQ := hzDivMod(c, qs)
		if !okQ || !hzIsZero(r) {
			return nil, false // not divisible by t^s: the element is not regular after all
		}
		v := hzEval(quo, a)
		if v == nil {
			return nil, false
		}
		out[i] = new(big.Rat).Quo(v, dval)
	}
	return out, true
}

// freshInfinityRootSumVar names the RootSum parameter of an infinity block: "z" unless the curve
// already uses that name.
func freshInfinityRootSumVar(ext *AlgebraicExtension) string {
	name := "z"
	for ext != nil && (name == ext.BaseVar || name == ext.ExtVar) {
		name += "_inf"
	}
	return name
}
