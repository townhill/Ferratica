// algebraic/mixed_log_part_algebraic.go
//
// The log part of the mixed case when a residue is an ALGEBRAIC number of any degree
// (Ferratica-klnpt). mixed_log_part.go covers rational residues, and
// mixed_quadratic_residue.go independent square roots of rational numbers.
//
// SOURCES, each read on the page.
//
//   - Bronstein 1990, Prop 2.13 (pp.141-142). V is the Q-span of the τ_p at all places, r_1..r_l a
//     basis, τ_p = Σ_i (q_ip/h_i)·r_i and D_i = Σ_p q_ip·p. If (E₂) has a solution, every D_i has a
//     principal multiple N_i·D_i = div(w_i), w_i ∈ C̄k(θ, y), and f − Σ (r_i/(N_i·h_i))·w_i'/w_i
//     satisfies (E₃). The printed coefficient r_i/h with div(w_i) = n_i·D_i is the paper's slip
//     (docs/bronstein_1990_mixed_case.md §5.5); the coefficient here follows from Prop 2.4 (p.135),
//     τ_p(w'/w) = ν_p(w), and every answer is verified exactly.
//   - Prop 2.6 (p.136): the τ_p/r_p at the finite places are the roots of R(z).
//   - Trager Ch.5 §5.2 (printed p.276): the Q-basis is taken over ALL residues, in a field that
//     contains them, by Gaussian elimination on their coordinate vectors.
//   - Trager Ch.6 Thm 6.4, Cor 6.5 and §6.3 (printed pp.283-284): torsion orders over a constant
//     field that is algebraic over Q (mixed_divisor_field.go).
//   - Stichtenoth Thm 3.6.3 (p.114), (d) and (f): a divisor that is not principal over
//     E(x)(θ, y) is not principal over Q̄(x)(θ, y), E(x) being the full constant field (the
//     radical is geometrically integral, MixedRadicalCurve.regular).
//   - Schultz §3 (pp.5-6): residues may be Q-dependent, and then only combinations of the δ(z)
//     along a Q-basis need a principal multiple (his example (3.5) has ±2√2 and ±√2).
//   - Lang, Algebra, VI §5 Thm 5.1 (p.285): the trace is transitive, and the trace of α over k
//     is minus the second coefficient of Irr(α, k, X). Used by mixedOrbitIndependent.
//
// THE CONSTRUCTION. The residue values are the roots of R (finite normal places) together with
// the algebraic values at the places over θ = ∞ and, for an exponential θ, at the special places
// (mixed_outer_places.go). Let P be a Q-irreducible polynomial of degree >= 2 with a root c among
// them, E = Q(c), and δ(c) = Σ r_p·p over the places with τ_p/r_p = c. δ(c) is defined over E(x):
// its finite places are found by gcds in E(x)[θ] (mixedPlaceData.cut) and their number is checked
// against the multiplicity of P in R; its other places are cut out of their fibre by a gcd in
// E[W] (mixedOuterPlace.cut), and their weight is checked against the one the minimal polynomial
// of the value predicts (mixedResidueFactor.outer). Two divisors of degree zero are built from it.
//
//	paired:    X(c)  = δ(c) − δ(−c)                  when −c is a residue of the same multiplicity
//	anchored:  X'(c) = n_B·δ(c) − deg δ(c)·B          B = Σ of the places over θ = ∞, n_B = deg B
//
// If N·X = div(W), W ∈ E(x)(θ, y), then by Prop 2.4 the conjugate sum
//
//	L = Σ_{P(z)=0} (z/(s·N))·log W(z)
//
// has τ_p(L') = τ_p(h) at every place whose τ_p/r_p is a root of P (and of P(−z) in the paired
// case), with s = 2 when P is even (each pair ±c is then met twice), s = 1 for P(−z) ≠ ±P(z), and
// s = n_B for the anchored divisor. Away from those places τ_p(L') = 0, except that the anchored
// sum has τ_p = −deg δ(c)·Tr(c)/n_B at the places over ∞, a RATIONAL number. When δ(c) has places
// over ∞ itself, they get n_B·r_p − deg δ(c) and the rest of that fibre −deg δ(c)
// (mixedOrbitEngine.anchored); the conjugate sum then has τ_p = r_p·c − deg δ(c)·Tr(c)/n_B at
// such a place, and h − L' keeps deg δ(c)·Tr(c)/n_B, rational again. So h − L' has no residue left on the orbit
// of c, and its remaining residues are those of h at the other places plus rational ones at
// infinity. After every orbit, the remainder goes through the rational procedure of
// mixed_log_part.go unchanged, which recomputes every residue of the remainder itself.
//
// WHY THIS DECIDES.
//
//   - An elementary answer needs no argument beyond its exact verification: h = L' + (h − L'),
//     and whatever is then found for h − L' is verified against the integrand.
//   - A proof that ∫(h − L') is not elementary is a proof for h, since L is elementary.
//   - "X(c) has no principal multiple" proves that ∫h is not elementary only when X(c) is one of
//     the D_i of Prop 2.13, i.e. when c is not a Q-combination of the other residue values. Then
//     r_1 = c extends to a basis of V by a basis of the span of the others, and the coordinate
//     q_1p is r_p at the places of δ(c), −r_p at those of δ(−c) and 0 elsewhere, so D_1 = X(c).
//     mixedOrbitIndependent decides that inside E = Q(c), without the splitting field L. Factor
//     the squarefree part of R over E (certified). Each root ρ ≠ ±c lies in one irreducible
//     factor G, whose roots sum to s_G ∈ E. If c = Σ q_ρ·ρ (+ q_0 when a rational residue
//     outside the finite normal places is nonzero), apply Tr_{L/E}/[L:E]: c is fixed and ρ goes
//     to s_G/deg G (Lang Thm 5.1), so c is in the Q-span of the s_G (and 1); conversely each s_G
//     is a sum of other roots. So c is independent of the other residues iff it is outside that
//     span, a rank computation in Q^[E:Q] (the coordinates Trager p.276 asks for, in E).
//     z^6 − 2 shows that the test is needed: its roots ±a, ±aω, ±aω² satisfy a + aω² + aω⁴ = 0.
//
// SCOPE (CLAUDE.md §7: each case below DECLINES, it never decides).
//
//  1. The fast place assignment of mixed_log_part.go step 1: g squarefree. A count that does not
//     match the multiplicity of P in R (split fibres with n > 2, repeated factors) declines;
//     mixedNormalizedResidues has no number-field form yet.
//  2. An algebraic τ_p over θ = ∞, or at a special place of the exponential case, needs its
//     fibre split into k-places with the value known as a polynomial in the fibre's constant ω
//     with rational coefficients (mixedLogOuterPlaces, mixedExpProblem.specialValues). A fibre
//     that was not split, a value with a symbolic parameter, and a curve that is not a radical
//     one decline.
//  3. A non-torsion X(c) whose c IS a Q-combination of the other residues is not a D_i. Then
//     mixed_log_part_trace.go tests the divisors D_λ of the forms λ = μ ∘ Tr_{L/E}/[L:E], μ(1) = 0,
//     which are defined over E; one without a principal multiple is a proof. When all of them
//     have one, the orbit declines: the answer then needs logarithms of functions that no single
//     X(c) gives (Schultz (3.5), p.6), from a Q-basis of all the residues over the field they
//     generate, which Schultz calls "computationally intractable" in general.
//  4. The anchored divisor never proves anything itself: Σ deg(p)·τ_p = 0 (Prop 2.12) ties c to
//     the residues at infinity, so X'(c) is not a D_i. A non-torsion X'(c) goes to the same test.
//  5. The arithmetic in E(x) is metered (mxFieldWorkLimit, mixed_divisor_field.go). Past the
//     limit the orbit declines.
package algebraic

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/polynomial"
)

// mixedResidueFactor is one monic Q-irreducible polynomial P (index = power of z) whose roots are
// values of τ_p/r_p. mult is its multiplicity in R(z), which is Σ r_p·deg(p) over the finite normal
// places with τ_p/r_p one given root of P; outer is the same sum over the places outside them
// (mixed_outer_places.go). A factor of R alone has outer = 0, a value met only outside mult = 0.
type mixedResidueFactor struct {
	P     hzPoly
	mult  int
	outer int
}

// mixedResidueFactorization factors R/lc(R) ∈ Q[z] into irreducibles with the CERTIFIED
// factorization, and re-checks that the product of the factors is R/lc(R). A non-empty reason is a
// decline: R/lc(R) is not over Q, or the factorization is not certified complete.
func mixedResidueFactorization(R *polynomial.PolyOverField) ([]mixedResidueFactor, string) {
	m := R.Degree()
	cs := coeffsFromPoly(R, m+1)
	lc := cs[m]
	if lc == nil || lc.IsZero() {
		return nil, "R has no leading coefficient"
	}
	monic := make(hzPoly, m+1)
	for i, c := range cs {
		monic[i] = new(big.Rat)
		if c == nil || c.IsZero() {
			continue
		}
		v, ok := mxRFRat(c.Div(lc).Simplify())
		if !ok {
			return nil, "R/lc(R) is not in Q[z]"
		}
		monic[i] = v
	}
	factors, certified, err := polynomial.FactorUnivariateQCertified(hzToPOF(monic, mixedResultantZVar))
	if err != nil {
		return nil, "factoring R: " + err.Error()
	}
	if !certified {
		return nil, "the factorization of R over Q is not certified complete"
	}
	var out []mixedResidueFactor
	for _, fac := range factors {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		dense, ok := polyOverFieldDenseCoeffs(fac, fac.Degree()+1)
		if !ok {
			return nil, "a factor of R is not over Q"
		}
		p := hzMonic(hzPoly(dense))
		found := false
		for i := range out {
			if hzEq(out[i].P, p) {
				out[i].mult++
				found = true
				break
			}
		}
		if !found {
			out = append(out, mixedResidueFactor{P: p, mult: 1})
		}
	}
	product := hzInt(1)
	for _, fac := range out {
		product = hzMul(product, hzPow(fac.P, fac.mult))
	}
	if !hzEq(product, monic) {
		return nil, "the factors of R do not multiply back to R"
	}
	return out, ""
}

// mixedNegatedFactor returns the monic polynomial whose roots are the negatives of those of p.
func mixedNegatedFactor(p hzPoly) hzPoly {
	out := make(hzPoly, len(p))
	for i, c := range p {
		out[i] = new(big.Rat).Set(c)
		if i%2 == 1 {
			out[i].Neg(out[i])
		}
	}
	return hzMonic(out)
}

// mixedFreshRootVar names the variable of the conjugate sums: it must not occur in the tower, the
// curve or the remainder.
func mixedFreshRootVar(ext *AlgebraicExtension, field *polynomial.DifferentialField, h *AlgebraicFunction) string {
	used := func(z string) bool {
		if z == field.BaseVar || z == ext.BaseVar || z == ext.ExtVar || field.GetExtension(z) != nil {
			return true
		}
		if rationalFuncHasVar(ext.MinimalPoly.Const, z) {
			return true
		}
		for _, c := range coeffsFromPoly(h.Rep, ext.MinimalPoly.Degree()) {
			if c != nil && rationalFuncHasVar(c, z) {
				return true
			}
		}
		return false
	}
	z := "z"
	for used(z) {
		z += "z"
	}
	return z
}

// mixedOrbitLogs is what the algebraic residues of a remainder h give: the conjugate sums, their
// exact derivative, and one line per orbit for a certificate; or a proof that ∫h is not elementary.
type mixedOrbitLogs struct {
	terms []LogTerm
	deriv *AlgebraicFunction
	notes []string
	proof *MixedLogCaseCertificate
}

// mixedOrbitEngine carries the data shared by the orbits of one remainder.
type mixedOrbitEngine struct {
	ext      *AlgebraicExtension
	D        *polynomial.DiffOperator
	base     *MixedRadicalCurve // the curve over k: genus and the fibre at infinity
	radicand *polynomial.RationalFunc
	n        int
	data     *mixedPlaceData   // nil when the remainder has no pole over a finite θ
	outer    []mixedOuterPlace // the places outside the finite normal ones with an irrational τ_p
	factors  []mixedResidueFactor
	zVar     string
	withOne  bool // a rational residue outside the finite normal places is nonzero
	residues string
	equation string
	theorem  string
	done     []bool
	out      *mixedOrbitLogs
}

// mixedOrbitSetting says where the residues of the remainder outside the finite normal places
// stand, and which statement of the paper a proof rests on.
type mixedOrbitSetting struct {
	// outer lists the places outside the finite normal ones (over θ = ∞, and over θ = 0 for an
	// exponential θ) whose τ_p is not a rational number, with that value.
	outer []mixedOuterPlace
	// rationalElsewhere: some τ_p outside the finite normal places is a nonzero rational number.
	rationalElsewhere bool
	// definition names the definition of τ_p at the outer places, for a certificate.
	definition string
	equation   string // "(E₂)" or "(E₄)"
	theorem    string
}

// mixedLogOrbitSetting is the setting of the logarithmic case, or ok=false when a τ_p over θ = ∞
// is not defined or not an algebraic number with a certified place (mixedLogOuterPlaces).
func mixedLogOrbitSetting(inf *MixedInfiniteResidueResult) (mixedOrbitSetting, bool) {
	outer, nonzero, ok := mixedLogOuterPlaces(inf)
	return mixedOrbitSetting{
		outer:             outer,
		rationalElsewhere: nonzero,
		definition:        "the values of Def 2.10 (p.140) at the places over θ = ∞",
		equation:          "(E₂)",
		theorem:           "Bronstein 1990, Props 2.6 and 2.13, pp.136 and 141–142 (Props 1.16–1.17, pp.129–130)",
	}, ok
}

// mixedAlgebraicResidueLogs builds the conjugate sums for every irrational residue value of h: the
// roots of the irreducible factors of R of degree >= 2, and the irrational values at the places of
// setting.outer (file comment). ok=false is a decline. With ok=true either out.proof is set, or
// out.terms remove every algebraic residue of h, at the finite places and outside them.
//
// R is the residue polynomial of h, a remainder with simple poles at the finite normal places; the
// logarithmic and the exponential case both supply it through newMixedResultantInput. A remainder
// with no pole over a finite θ has no R: its residues are the ones of setting alone.
func mixedAlgebraicResidueLogs(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	setting mixedOrbitSetting,
) (*mixedOrbitLogs, bool) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil || D == nil || field == nil {
		return nil, false
	}
	ext := basis.Extension
	if !isRadicalMinimalPoly(ext) {
		return nil, false
	}
	T, _ := mixedPoleDenominator(h, ext.BaseVar)
	if T == nil {
		return nil, false
	}
	var data *mixedPlaceData
	var finite []mixedResidueFactor
	residues := "h has no pole over a finite θ"
	if T.Degree() >= 1 {
		in, _ := newMixedResultantInput(h, T, D, field)
		if in == nil {
			return nil, false // scope item 1
		}
		R, _ := in.residuePolynomial()
		if R == nil || R.Degree() != in.n*in.T.Degree() {
			return nil, false
		}
		var why string
		if finite, why = mixedResidueFactorization(R); why != "" {
			return nil, false
		}
		if data, why = newMixedPlaceData(in); why != "" {
			return nil, false
		}
		residues = "the τ_p/r_p at the finite places are the roots of R(z)"
	}
	factors, ok := mixedOuterFactors(finite, setting.outer)
	if !ok {
		return nil, false
	}
	algebraic := false
	for _, fac := range factors {
		if hzDeg(fac.P) >= 2 {
			algebraic = true
		}
	}
	if !algebraic {
		return nil, false // every residue is rational: mixed_log_part.go decides
	}
	if len(setting.outer) > 0 {
		residues += "; " + setting.definition + " are algebraic numbers computed exactly, and the places that carry each of them are cut out of their fibre by a gcd over the field of that number"
	}
	radicand := ext.MinimalPoly.Const.Neg()
	n := ext.MinimalPoly.Degree()
	base, err := NewMixedRadicalCurve(n, radicand, ext.BaseVar, ext.ExtVar)
	if err != nil {
		return nil, false
	}
	e := &mixedOrbitEngine{
		ext: ext, D: D, base: base, radicand: radicand, n: n, data: data, outer: setting.outer, factors: factors,
		zVar: mixedFreshRootVar(ext, field, h), withOne: setting.rationalElsewhere,
		residues: residues, equation: setting.equation, theorem: setting.theorem,
		done: make([]bool, len(factors)),
		out:  &mixedOrbitLogs{deriv: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)},
	}
	if (data != nil && data.n != n) || !e.outerPlacesFit() {
		return nil, false
	}
	for j, fac := range factors {
		if e.done[j] || hzDeg(fac.P) < 2 {
			continue
		}
		decided := false
		if err := mxFieldGuard(func() error {
			decided = e.orbit(j)
			return nil
		}); err != nil || !decided {
			return nil, false
		}
		if e.out.proof != nil {
			return e.out, true
		}
	}
	return e.out, true
}

// orbit handles the factor j: it appends the conjugate sum and its derivative, or sets the proof.
// false is a decline.
func (e *mixedOrbitEngine) orbit(j int) bool {
	fac := e.factors[j]
	P := hzToPOF(fac.P, e.zVar)
	F, err := newMxField(P)
	if err != nil {
		return false
	}
	// The places found must account for the whole weight of c: its multiplicity in R at the
	// finite places, and the weight of its minimal polynomial at the outer ones.
	plus, ok := e.cutValue(F, F.gen())
	if !ok || plus.finite.count != fac.mult || plus.count != fac.mult+fac.outer {
		return false // scope item 1
	}
	// −c is a root of the monic factor P(−z)·(±1), with that factor's weights.
	negated := mixedNegatedFactor(fac.P)
	partner := -1
	for k := range e.factors {
		if hzEq(e.factors[k].P, negated) {
			partner = k
			break
		}
	}
	// With no such factor, −c is not a root of R, so no finite place has τ_p/r_p = −c (Prop 2.6),
	// and it is not a value at an outer place, whose minimal polynomials are all in the list.
	minus := &mixedResidueCut{finite: &mixedPlaceCut{}}
	if partner >= 0 {
		neg := e.factors[partner]
		minus, ok = e.cutValue(F, F.gen().Neg())
		if !ok || minus.finite.count != neg.mult || minus.count != neg.mult+neg.outer {
			return false
		}
	}
	curve, err := newMixedRadicalCurveOver(F, e.n, e.radicand, e.ext.BaseVar, e.ext.ExtVar)
	if err != nil {
		return false
	}
	paired := minus.count == plus.count
	root := fmt.Sprintf("a root %s of %s", e.zVar, P)
	if e.base.genus == 0 || !paired {
		// Anchored at infinity. On a curve of genus 0 with a place of degree one every divisor of
		// degree zero is principal, and y − c·x is a simpler generator than a quotient.
		nB := gcdInt(e.n, e.base.delta)
		divisor, ok := e.anchored(F, plus, nB)
		if !ok {
			return false
		}
		tor, err := curve.DecideTorsion(divisor)
		if err != nil || tor == nil || tor.Status != MixedTorsionFinite {
			// The anchored divisor proves nothing itself (scope item 4). The divisors of the
			// forms that vanish on Q may (mixed_log_part_trace.go).
			return e.traceProof(F, curve, root)
		}
		return e.accept(F, P, tor, nB, fmt.Sprintf("for %s, %d·δ(%s) − %d·(the places over ∞) has order %d", root, nB, e.zVar, plus.count, tor.Order))
	}
	divisor := append(e.groups(plus, 1), e.groups(minus, -1)...)
	tor, err := curve.DecideTorsion(divisor)
	if err != nil || tor == nil {
		return false
	}
	described := fmt.Sprintf("for %s, δ(%s) − δ(−%s)", root, e.zVar, e.zVar)
	switch tor.Status {
	case MixedTorsionFinite:
		scale := 2
		if partner != j {
			scale = 1
			e.done[partner] = true
		}
		return e.accept(F, P, tor, scale, fmt.Sprintf("%s has order %d", described, tor.Order))
	case MixedTorsionInfinite:
		if why := mixedOrbitIndependent(F, e.factors, e.withOne); why != "" {
			// X(c) is not a D_i (scope item 3); another divisor over E may still decide.
			return e.traceProof(F, curve, root)
		}
		e.out.proof = &MixedLogCaseCertificate{
			Step: "log part",
			Reason: fmt.Sprintf("%s; %s, the places with τ_p/r_p = ±%s counted with r_p, is defined over Q(%s) and no positive multiple of it is principal: %s. %s is not a Q-combination of the other residues (exact linear algebra in Q(%s) on the root sums of the irreducible factors over Q(%s) of the minimal polynomials of the residues), so it belongs to a Q-basis of V whose divisor D_i is that one, and %s has no solution",
				e.residues, described, e.zVar, e.zVar, tor.Reason, e.zVar, e.zVar, e.zVar, e.equation),
			Theorem: e.theorem + "; Trager Ch.5 §5.2, p.276, and Ch.6 Thm 6.4, Cor 6.5 and §6.3, pp.283–284; Lang, Algebra, VI §5 Thm 5.1, p.285; Stichtenoth Thm 3.6.3, p.114",
		}
		return true
	default:
		return false
	}
}

// cutGroups turns a cut into place groups with the coefficient k·r_p.
func (d *mixedPlaceData) cutGroups(cut *mixedPlaceCut, k int) []MixedPlaceGroup {
	var out []MixedPlaceGroup
	if mxDeg(cut.ram) >= 1 {
		out = append(out, MixedPlaceGroup{Prime: mxToRF(cut.ram, d.t), Coeff: k * d.n})
	}
	if mxDeg(cut.whole) >= 1 {
		out = append(out, MixedPlaceGroup{Prime: mxToRF(cut.whole, d.t), Coeff: k})
	}
	if mxDeg(cut.half) >= 1 {
		out = append(out, MixedPlaceGroup{Prime: mxToRF(cut.half, d.t), Factor: d.halfFactor(cut), Coeff: k})
	}
	return out
}

// accept records Σ_{P(z)=0} (z/(scale·N))·log W(z) for N·X = div(W) and its exact derivative.
func (e *mixedOrbitEngine) accept(F *mxField, P *polynomial.PolyOverField, tor *MixedTorsionResult, scale int, note string) bool {
	if tor.Generator == nil || tor.Generator.Rep == nil || tor.Order < 1 {
		return false
	}
	// The generator in canonical form: every coefficient a polynomial in z of degree < deg P over
	// a denominator free of z (x and θ are parameters of the reduction).
	rep := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffsFromPoly(tor.Generator.Rep, e.n) {
		if c == nil || c.IsZero() {
			continue
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(e.ext.ExtVar, F.canon(c), i))
	}
	W := NewAlgebraicFunction(rep, e.ext)
	if W.Rep == nil || W.Rep.IsZero() {
		return false
	}
	den := new(big.Rat).SetInt64(int64(scale) * int64(tor.Order))
	deriv, ok := F.traceLogDerivative(W, e.D, den)
	if !ok {
		return false
	}
	term := LogTerm{CoeffPoly: P, AlgArgument: W.Rep}
	if den.Cmp(big.NewRat(1, 1)) != 0 {
		term.RootCoeffPoly = polynomial.NewPolyOverFieldMonomial(e.zVar, polynomial.NewRationalConst(new(big.Rat).Inv(den)), 1)
	}
	e.out.terms = append(e.out.terms, term)
	e.out.deriv = e.out.deriv.Add(deriv)
	e.out.notes = append(e.out.notes, note)
	return true
}

// traceLogDerivative returns Σ_{P(z)=0} (z/den)·DW/W = Tr_{E/Q}((z/den)·DW/W) as an element of
// k(θ, y): DW/W is computed in Q(z)(x, θ)(y) with z a constant of D, reduced modulo P coefficient by
// coefficient, and Tr(z·Σ a_k z^k) = Σ a_k·p_{k+1} with p_m the power sums of the roots of P.
func (F *mxField) traceLogDerivative(W *AlgebraicFunction, D *polynomial.DiffOperator, den *big.Rat) (*AlgebraicFunction, bool) {
	if F == nil || den.Sign() == 0 {
		return nil, false
	}
	dW, err := W.Deriv(D)
	if err != nil || dW == nil {
		return nil, false
	}
	Winv, err := W.Inv()
	if err != nil || Winv == nil {
		return nil, false
	}
	u := dW.Mul(Winv)
	if u == nil || u.Rep == nil {
		return nil, false
	}
	d := F.degree()
	sums, err := residueRootPowerSums(F.k.P, d)
	if err != nil || len(sums) < d+1 {
		return nil, false
	}
	ext := W.Extension
	n := ext.MinimalPoly.Degree()
	if u.Rep.Degree() >= n {
		return nil, false
	}
	scale := polynomial.NewRationalConst(new(big.Rat).Inv(den))
	out := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffsFromPoly(u.Rep, n) {
		if c == nil || c.IsZero() {
			continue
		}
		parts, ok := F.k.powerBasisCoeffs(F.canon(c))
		if !ok {
			return nil, false
		}
		tr := polynomial.NewRationalZero()
		for k, a := range parts {
			if a == nil || a.IsZero() || sums[k+1].Sign() == 0 {
				continue
			}
			tr = tr.Add(a.Mul(polynomial.NewRationalConst(sums[k+1])))
		}
		if tr.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, tr.Mul(scale).Simplify(), i))
	}
	return NewAlgebraicFunction(out, ext), true
}

// mixedOrbitIndependent certifies that the generator c of F = Q[z]/(P), a root of the factor P of
// R, is not a Q-combination of the other residue values: the roots of R other than ±c, together
// with 1 when a residue outside the finite normal places is a nonzero rational number. It returns
// "" when that is certified, and otherwise why it is not (c is dependent, or a factorization is
// not certified complete).
//
// THE TEST. Let S(w) be the product of the distinct irreducible factors of R with a nonzero root,
// and S = Π G its factorization into irreducibles over E = Q(c). For each G other than w − c and
// w + c let s_G ∈ E be the sum of its roots. Then
//
//	c ∈ span_Q(other roots, 1)  ⟺  c ∈ span_Q({s_G}, 1),
//
// and the right side is linear algebra in E, of dimension deg P, with no splitting field. Proof:
// let L ⊇ E be the splitting field of R. Tr_{L/E} is E-linear, Tr_{L/E}(c) = [L:E]·c, and for a
// root ρ of G, Tr_{L/E}(ρ) = [L:E(ρ)]·Tr_{E(ρ)/E}(ρ) = ([L:E]/deg G)·s_G (Lang, Algebra, VI §5,
// Thm 5.1, p.285: transitivity, and the trace of ρ is minus the second coefficient of its
// irreducible polynomial). Applying Tr_{L/E}/[L:E] to c = Σ q_ρ·ρ + q_0 gives
// c = Σ (q_ρ/deg G_ρ)·s_{G_ρ} + q_0. Conversely each s_G is a sum of roots other than ±c.
//
// The factors G must be IRREDUCIBLE: a product of two of them has the sum of both root sets, and
// a coarser list spans less. So the factorization over E is the certified one (Trager's
// squarefree-norm method with a certified rational factorization, certified_factorization.go).
//
// The Galois group permutes the roots of R and fixes 1, so the statement holds for one root of P
// iff it holds for all of them.
func mixedOrbitIndependent(F *mxField, factors []mixedResidueFactor, withOne bool) string {
	z, d := F.zVar(), F.degree()
	const w = mixedResultantZVar + "_w"
	squarefree := hzInt(1)
	for _, fac := range factors {
		if hzDeg(fac.P) == 1 && fac.P[0].Sign() == 0 {
			continue // the residue 0 spans nothing
		}
		squarefree = hzMul(squarefree, fac.P)
	}
	parts, certified, err := factorOverNumberFieldCertifiedFn(hzToPOF(squarefree, w), F.k.P, z, w)
	if err != nil {
		return "factoring R over Q(c): " + err.Error()
	}
	if !certified {
		return "the factorization of R over Q(c) is not certified complete"
	}
	coords := F.rationalCoords
	c, ok := coords(F.gen())
	if !ok {
		return "the generator has no coordinates"
	}
	var others [][]*big.Rat
	if withOne {
		one := make([]*big.Rat, d)
		for i := range one {
			one[i] = new(big.Rat)
		}
		one[0].SetInt64(1)
		others = append(others, one)
	}
	seenRoot, degree := false, 0
	for _, G := range parts {
		if G == nil || G.Degree() < 1 {
			continue
		}
		m := G.Degree()
		degree += m
		cs := coeffsFromPoly(G, m+1)
		if cs[m] == nil || !cs[m].Sub(polynomial.NewRationalOne()).IsZero() {
			return "a factor of R over Q(c) is not monic"
		}
		sum := polynomial.NewRationalZero()
		if cs[m-1] != nil {
			sum = cs[m-1].Neg()
		}
		v, ok := coords(sum)
		if !ok {
			return "a factor of R over Q(c) has a coefficient outside Q(c)"
		}
		if m == 1 {
			if mixedRatVecEqual(v, c, 1) {
				seenRoot = true
				continue // w − c
			}
			if mixedRatVecEqual(v, c, -1) {
				continue // w + c
			}
		}
		others = append(others, v)
	}
	if !seenRoot || degree != hzDeg(squarefree) {
		return "the factorization of R over Q(c) does not account for every root"
	}
	if mixedRatRank(append(append([][]*big.Rat(nil), others...), c)) != mixedRatRank(others)+1 {
		return "the residue is a Q-combination of the other residues"
	}
	return ""
}

// mixedRatVecEqual reports a = sign·b.
func mixedRatVecEqual(a, b []*big.Rat, sign int64) bool {
	if len(a) != len(b) {
		return false
	}
	s := big.NewRat(sign, 1)
	for i := range a {
		if a[i].Cmp(new(big.Rat).Mul(s, b[i])) != 0 {
			return false
		}
	}
	return true
}

// mixedRatRank is the rank of a rational matrix, by Gaussian elimination on a copy.
func mixedRatRank(rows [][]*big.Rat) int {
	m := make([][]*big.Rat, len(rows))
	cols := 0
	for i, r := range rows {
		m[i] = make([]*big.Rat, len(r))
		for k, v := range r {
			m[i][k] = new(big.Rat).Set(v)
		}
		cols = max(cols, len(r))
	}
	rank := 0
	for col := 0; col < cols && rank < len(m); col++ {
		piv := -1
		for r := rank; r < len(m); r++ {
			if col < len(m[r]) && m[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			continue
		}
		m[rank], m[piv] = m[piv], m[rank]
		for r := rank + 1; r < len(m); r++ {
			if col >= len(m[r]) || m[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(m[r][col], m[rank][col])
			for k := col; k < len(m[r]); k++ {
				m[r][k].Sub(m[r][k], new(big.Rat).Mul(f, m[rank][k]))
			}
		}
		rank++
	}
	return rank
}

// mixedAlgebraicResidueLogPart is the step of the logarithmic driver for a remainder h with an
// algebraic residue: the conjugate sums of the orbits, then the rational procedure on the rest.
func mixedAlgebraicResidueLogPart(
	f, g, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	inf *MixedInfiniteResidueResult,
) (*IntegrationResult, bool) {
	setting, ok := mixedLogOrbitSetting(inf)
	if !ok {
		return nil, false // scope item 2
	}
	logs, ok := mixedAlgebraicResidueLogs(h, basis, D, field, setting)
	if !ok {
		return nil, false
	}
	if logs.proof != nil {
		return mixedLogCaseNonElementary(g, h, basis, D, logs.proof)
	}
	// The derivative of the sums was computed by the trace above; check it with the verifier's
	// own differentiation before anything is concluded about the remainder.
	if _, ok := verifyMixedCaseResult(logs.deriv, &IntegrationResult{IsElementary: true, LogTerms: logs.terms}, basis, D, field); !ok {
		return nil, false
	}
	rest := h.Add(logs.deriv.Scale(polynomial.NewRationalFuncFromInt(-1)))
	if rest == nil || rest.Rep == nil {
		return nil, false
	}
	if rest.Rep.IsZero() {
		return verifyMixedCaseResult(f, &IntegrationResult{RationalPart: g, LogTerms: logs.terms, IsElementary: true}, basis, D, field)
	}
	sub, ok := mixedLogCaseOutcomeOf(rest, basis, D, field, false)
	if !ok || sub == nil {
		return nil, false
	}
	if sub.IsElementary {
		part := g
		if sub.RationalPart != nil {
			part = g.Add(sub.RationalPart)
		}
		return verifyMixedCaseResult(f, &IntegrationResult{
			RationalPart: part,
			LogTerms:     append(append([]LogTerm(nil), logs.terms...), sub.LogTerms...),
			ArctanTerms:  append([]*polynomial.RealLogTerm(nil), sub.ArctanTerms...),
			IsElementary: true,
		}, basis, D, field)
	}
	if sub.Certificate == nil || sub.Certificate.MixedLogCase == nil {
		return nil, false
	}
	inner := sub.Certificate.MixedLogCase
	return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
		Step: inner.Step,
		Reason: fmt.Sprintf("the algebraic residues are those of verified conjugate sums of logarithms (%s), so ∫h is elementary iff the integral of the remainder is; for the remainder: %s",
			strings.Join(logs.notes, "; "), inner.Reason),
		Theorem: "Bronstein 1990, Props 2.4 and 2.13, pp.135 and 141–142; " + inner.Theorem,
	})
}
