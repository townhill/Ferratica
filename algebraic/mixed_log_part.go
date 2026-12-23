// algebraic/mixed_log_part.go
//
// The logarithmic part of the logarithmic mixed case (Bronstein, "Integration of Elementary
// Functions", JSC 9 (1990) 117-173; pdf/Bronstein_Integration_of_Elementary_Functions_JSC_1990.pdf),
// for a Hermite remainder h on y^n = g(θ), θ = log η, whose τ_p are not all zero.
//
// Prop 2.13 (p.141): let V be the Q-span of the τ_p(h) at all places, with basis r_1..r_l, and
// D_i = Σ_p q_ip·p where τ_p = Σ_i (q_ip/h_i)·r_i. If (E₂) has a solution, every D_i has a principal
// positive multiple n_i·D_i = div(w_i), and h − Σ (r_i/(n_i·h_i))·w_i'/w_i satisfies (E₃).
//
// Scope of THIS file (CLAUDE.md §7: the rest declines here, it never decides): every τ_p is
// RATIONAL, so V = Q and l = 1. Algebraic residues at the finite places are peeled off first by
// mixed_log_part_algebraic.go, which then calls this procedure on what is left. With H the common
// denominator, D = Σ_p H·τ_p·p. Then:
//
//  1. The finite places come from R(z) = res_θ(res_y(A − z·T', F), T) (Prop 2.6, p.136), whose roots
//     are the τ_p/r_p. Its roots must all be rational. For each root z₀ the places with that
//     residue are found by gcds in k[θ], with no factoring (g is squarefree, so the integral basis
//     is {y^i} and every prime of g is totally ramified, y = 0 there):
//     - ramified: gcd(T, g, A₀ − z₀T'), r_p = n, τ_p = n·z₀;
//     - whole fibres over an unramified prime: gcd(T/gcd(T, g), A₀ − z₀T', A₁, …, A_{n−1}), since
//     A(α, y) − z₀T'(α) has degree < n in y and vanishes at the n distinct roots y^n = g(α);
//     - n = 2 only, one sheet: where A₁ is a unit, the place y = −(A₀ − z₀T')/A₁, over
//     gcd(T/gcd(T, g, A₁), (A₀ − z₀T')² − g·A₁²).
//     Each place over a root α of T contributes multiplicity r_p to its root in R (R is the product
//     of A(α, β) − z·T'(α) over the n roots β of y^n = g(α), counted with multiplicity). So the
//     groups found for z₀ must account for its multiplicity EXACTLY, and every root of R must be
//     rational. The fast assignment above is used only when the count agrees.
//     For arbitrary split fibres and repeated factors, mixedNormalizedResidues
//     works in W on the normalization and uses the complete residue gcd.
//  2. MixedInfiniteResidues (Def 2.10, p.140) supplies the places at infinity.
//     Their factors use the normalized coordinate W=y^r/θ^(d/g).
//  3. Σ deg(p)·τ_p = 0 is checked (Prop 2.12, p.141); a nonzero sum proves non-elementarity.
//  4. The torsion order of [D] (mixed_divisor_torsion.go). Infinite order: no positive multiple of D
//     is principal, so (E₂) has no solution and ∫h is not elementary (Prop 2.13).
//  5. Finite order N with N·D = div(W): τ_p((1/(N·H))·W'/W) = ν_p(W)/(N·H) = τ_p(h) (Prop 2.4,
//     p.135), so h₂ = h − (1/(N·H))·W'/W has every τ_p zero, which is re-checked exactly. Every
//     solution of (E₂) has its log part of this form up to constants of k̄ (the paper's w is
//     c·W^(n/N) with c ∈ C̄k, since a function without zeros or poles is a constant of C̄k(θ, y)), so
//     ∫h is elementary iff (E₃) is solvable for h₂, which (S_log2) decides (Prop 2.15, p.146).
//
// The paper's coefficient r_i/h with div(w_i) = n_i·D_i is a misprint for div(w_i) = (h/h_i)·D_i
// (proof on p.142); the coefficient 1/(N·H) above is derived from Prop 2.4, and every elementary
// result is verified exactly before it is returned (docs/bronstein_1990_mixed_case.md §5.5).
package algebraic

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/polynomial"
)

// mixedResidueGroup is a set of places with one common τ_p; degree is Σ deg(p) over its k-places.
type mixedResidueGroup struct {
	group  MixedPlaceGroup
	tau    *big.Rat
	degree int
}

// mixedLogCaseLogPart is step 4 of the driver for a remainder h with a nonzero τ_p. finiteZero
// says the finite τ_p are all zero (only the infinite places carry residues).
func mixedLogCaseLogPart(
	f, g, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	inf *MixedInfiniteResidueResult,
	finiteZero bool,
) (*IntegrationResult, bool) {
	ext := basis.Extension
	n := ext.MinimalPoly.Degree()
	curve, err := NewMixedRadicalCurve(n, ext.MinimalPoly.Const.Neg(), ext.BaseVar, ext.ExtVar)
	if err != nil {
		return nil, false
	}
	var groups []mixedResidueGroup
	if !finiteZero {
		fin, why := mixedFiniteResidueGroups(h, basis, D, field)
		if why != "" {
			return nil, false
		}
		groups = append(groups, fin...)
	}
	infGroups, why := mixedInfiniteResidueGroups(inf, curve, ext.ExtVar)
	if why != "" {
		return nil, false
	}
	groups = append(groups, infGroups...)

	finiteList := make([]MixedFiniteResidue, 0, len(groups))
	for _, rg := range groups {
		if !rg.group.AtInfinity {
			finiteList = append(finiteList, MixedFiniteResidue{Tau: polynomial.NewRationalConst(rg.tau), Degree: rg.degree})
		}
	}
	sum := CheckMixedResidueSum(finiteList, true, inf)
	if sum.ProvesNonElementary {
		return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
			Step:    "residue sum",
			Reason:  "the finite τ_p, read off R(z) place by place, and the infinite τ_p give " + sum.Reason,
			Theorem: "Bronstein 1990, Props 2.6 and 2.12, pp.136 and 141",
		})
	}
	if !sum.Decided || !sum.Zero {
		return nil, false
	}
	divisor, H, ok := mixedResidueDivisor(groups)
	if !ok {
		return nil, false
	}
	tor, err := curve.DecideTorsion(divisor)
	if err != nil || tor == nil {
		return nil, false
	}
	described := mixedDescribeDivisor(groups, H)
	switch tor.Status {
	case MixedTorsionInfinite:
		return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
			Step: "log part",
			Reason: fmt.Sprintf("every τ_p is rational, so V = Q and D = %s; no positive multiple of D is principal: %s",
				described, tor.Reason),
			Theorem: "Bronstein 1990, Prop 2.13, p.141 (Props 1.16–1.17, pp.129–130); Trager Ch. 6 Thm 6.4 and Cor 6.5, Silverman, Arithmetic of Elliptic Curves, Cor III.3.5 and Prop VII.3.1(b)",
		})
	case MixedTorsionFinite:
		return mixedLogCaseWithLogTerm(f, g, h, basis, D, field, tor, H, described)
	default:
		return nil, false
	}
}

// mixedLogCaseWithLogTerm removes (1/(N·H))·log W from h and decides the rest through (E₃).
func mixedLogCaseWithLogTerm(
	f, g, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	tor *MixedTorsionResult,
	H int64,
	described string,
) (*IntegrationResult, bool) {
	if tor.Generator == nil || tor.Generator.Rep == nil || tor.Order < 1 {
		return nil, false
	}
	W := NewAlgebraicFunction(tor.Generator.Rep, f.Extension)
	dW, err := W.Deriv(D)
	if err != nil || dW == nil {
		return nil, false
	}
	Winv, err := W.Inv()
	if err != nil || Winv == nil {
		return nil, false
	}
	denominator := new(big.Int).Mul(big.NewInt(int64(tor.Order)), big.NewInt(H))
	c := polynomial.NewRationalConst(new(big.Rat).SetFrac(big.NewInt(1), denominator))
	logTerm := LogTerm{Coeff: c, Argument: W}
	h2 := h.Add(dW.Mul(Winv).Scale(c.Neg()))
	if h2 == nil || h2.Rep == nil {
		return nil, false
	}
	if h2.Rep.IsZero() {
		return verifyMixedCaseResult(f, &IntegrationResult{
			RationalPart: g,
			LogTerms:     []LogTerm{logTerm},
			IsElementary: true,
		}, basis, D, field)
	}
	// h₂ has every τ_p zero by construction (Prop 2.4); re-check it, since the (E₃) verdict below
	// is a proof only for a remainder without residues.
	if zero, why := mixedFiniteResiduesAllZero(h2, basis, D, field); why != "" || !zero {
		return nil, false
	}
	if !mixedInfiniteResiduesAllZero(MixedInfiniteResidues(h2, basis, D, field)) {
		return nil, false
	}
	alg := SolveLogarithmicGlobalAlgebraicPart(h2, D, field)
	switch alg.Status {
	case GlobalAlgebraicPartSolved:
		return mixedLogCaseElementary(f, g, alg, basis, D, field, logTerm)
	case GlobalAlgebraicPartNoSolution:
		return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
			Step: "algebraic part",
			Reason: fmt.Sprintf("every τ_p is rational, D = %s has order %d, so ∫f is elementary iff (E₃) is solvable for h − (1/%d)·W'/W with div(W) = %d·D; equation %d of (S_log2): %s",
				described, tor.Order, denominator, tor.Order, alg.Equation, alg.Reason),
			Theorem: "Bronstein 1990, Props 2.4 and 2.13, pp.135 and 141; " + alg.Theorem + "; " + globalAlgebraicPartTheorem,
		})
	default:
		return nil, false
	}
}

// mixedResidueDivisor scales the groups by the common denominator H of their τ_p.
func mixedResidueDivisor(groups []mixedResidueGroup) ([]MixedPlaceGroup, int64, bool) {
	H := big.NewInt(1)
	for _, rg := range groups {
		d := rg.tau.Denom()
		H.Mul(H, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, H, d)))
	}
	if !H.IsInt64() {
		return nil, 0, false
	}
	out := make([]MixedPlaceGroup, 0, len(groups))
	for _, rg := range groups {
		coeff := new(big.Rat).Mul(rg.tau, new(big.Rat).SetInt(H))
		if !coeff.IsInt() || !coeff.Num().IsInt64() {
			return nil, 0, false
		}
		grp := rg.group
		grp.Coeff = int(coeff.Num().Int64())
		out = append(out, grp)
	}
	return out, H.Int64(), len(out) > 0
}

// mixedDescribeDivisor renders D = Σ H·τ_p·p for the certificate.
func mixedDescribeDivisor(groups []mixedResidueGroup, H int64) string {
	parts := make([]string, 0, len(groups))
	for _, rg := range groups {
		coeff := new(big.Rat).Mul(rg.tau, big.NewRat(H, 1))
		where := "∞"
		if !rg.group.AtInfinity && rg.group.Prime != nil {
			where = rg.group.Prime.String()
		}
		if rg.group.Factor != nil {
			where += ", " + rg.group.Factor.String()
		}
		parts = append(parts, fmt.Sprintf("%s·(%s)", coeff.RatString(), where))
	}
	return strings.Join(parts, " + ")
}

// mixedFiniteResidueGroups returns the places over finite θ with a nonzero τ_p, grouped by τ_p, or
// a non-empty reason when the place assignment is not certified complete.
func mixedFiniteResidueGroups(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) ([]mixedResidueGroup, string) {
	T, why := mixedPoleDenominator(h, basis.Extension.BaseVar)
	if T == nil {
		return nil, why
	}
	if T.Degree() < 1 {
		return nil, ""
	}
	in, why := newMixedResultantInput(h, T, D, field)
	if in == nil {
		return mixedNormalizedResidues(h, D, field)
	}
	R, why := in.residuePolynomial()
	if R == nil {
		return nil, "R(z): " + why
	}
	if R.Degree() != in.n*in.T.Degree() {
		return nil, "deg R ≠ n·deg T"
	}
	roots, mults, why := mixedRationalRootMultiplicities(R)
	if why != "" {
		return nil, why
	}
	data, why := newMixedPlaceData(in)
	if why != "" {
		return nil, why
	}
	var out []mixedResidueGroup
	for i, z0 := range roots {
		groups, count := data.placesWithResidue(z0)
		if count != mults[i] {
			return mixedNormalizedResidues(h, D, field)
		}
		out = append(out, groups...)
	}
	return out, ""
}

// mixedPlaceData holds T, T', g and the y-coefficients of A = h·T in k[θ].
type mixedPlaceData struct {
	t, y         string
	n            int
	T, TPrime, g mxPoly
	A            []mxPoly
	ram, un      mxPoly // gcd(T, g) and T/gcd(T, g)
}

func newMixedPlaceData(in *mixedResultantInput) (*mixedPlaceData, string) {
	if in.g == nil {
		// The fast place assignment below reads the places off the radicand. A general curve
		// (Ferratica-6nbz4) has none: its log part is mixed_general_log_part.go.
		return nil, "the curve is not a radical y^n − g"
	}
	d := &mixedPlaceData{t: in.t, y: in.y, n: in.n}
	var err error
	if d.T, err = mxFromPolyOverField(in.T, in.t); err != nil {
		return nil, "T: " + err.Error()
	}
	if d.TPrime, err = mxFromPolyOverField(in.TPrime, in.t); err != nil {
		return nil, "T': " + err.Error()
	}
	if d.g, err = mxFromPolyOverField(in.g, in.t); err != nil {
		return nil, "g: " + err.Error()
	}
	for _, c := range coeffsFromPoly(in.A, in.n) {
		if c == nil {
			d.A = append(d.A, nil)
			continue
		}
		a, err := mxPolyFromRF(c, in.t)
		if err != nil {
			return nil, "A: " + err.Error()
		}
		d.A = append(d.A, a)
	}
	d.ram = mxGCD(d.T, d.g)
	un, ok := mxExactDiv(d.T, d.ram)
	if !ok {
		return nil, "gcd(T, g) does not divide T"
	}
	d.un = un
	return d, ""
}

// mixedPlaceCut is the set of places whose τ_p/r_p is one given constant z0 (cut) or a root of one
// given polynomial (cutPoly), as the three kinds of the fast assignment (file comment, step 1):
// the ramified primes, the whole unramified fibres, and (n = 2) the single sheets y = −shift over
// half. count is the number of roots of R, with multiplicity, that these places account for, and
// also Σ r_p·deg(p) over them.
type mixedPlaceCut struct {
	ram, whole, half, shift mxPoly
	count                   int
}

// cut finds the places with τ_p/r_p = z0 for a constant z0 of the field F (nil: z0 ∈ Q(params)).
// T, T', g and A have their coefficients in k, so they are elements of k_E as they stand
// (mixed_divisor_field.go); only z0 brings the generator of F in. ok=false is a decline.
func (d *mixedPlaceData) cut(F *mxField, z0 *polynomial.RationalFunc) (*mixedPlaceCut, bool) {
	H := make([]mxPoly, d.n)
	copy(H, d.A)
	H[0] = mxSub(d.A[0], F.scale(d.TPrime, z0))
	return d.cutBy(F, H)
}

// cutBy finds the places over the roots of T at which H = Σ H[i]·y^i, an element of
// k_E[θ][y]/(y^n − g), vanishes: the ramified places over gcd(T, g, H₀) (y = 0 there), the whole
// fibres over gcd(U, H₀, …, H_{n−1}), U = T/gcd(T, g), and, for n = 2, the sheet y = −H₀/H₁ where
// H₁ is a unit, over gcd(U/gcd(U, H₁), H₀² − g·H₁²). cut is the case H = A − z₀·T'
// (mixed_log_part_trace.go has the case of a polynomial in the residue).
func (d *mixedPlaceData) cutBy(F *mxField, H []mxPoly) (*mixedPlaceCut, bool) {
	if len(H) != d.n {
		return nil, false
	}
	out := &mixedPlaceCut{ram: F.gcd(d.ram, H[0]), whole: F.gcd(d.un, H[0])}
	for i := 1; i < d.n; i++ {
		out.whole = F.gcd(out.whole, H[i])
	}
	out.count = d.n*mxDeg(out.ram) + d.n*mxDeg(out.whole)
	if d.n == 2 {
		unit, ok := F.exactDiv(d.un, F.gcd(d.un, H[1]))
		if !ok {
			return nil, false
		}
		out.half = F.gcd(unit, mxSub(F.mul(H[0], H[0]), F.mul(d.g, F.mul(H[1], H[1]))))
		if mxDeg(out.half) >= 1 {
			inv, ok := F.invMod(H[1], out.half)
			if !ok {
				return nil, false
			}
			out.shift = F.mod(F.mul(H[0], inv), out.half) // the place is y = −shift
		}
		out.count += mxDeg(out.half)
	}
	return out, true
}

// halfFactor is the factor y + shift that singles out the sheet y = −shift over cut.half.
func (d *mixedPlaceData) halfFactor(cut *mixedPlaceCut) *polynomial.PolyOverField {
	factor := polynomial.NewPolyOverFieldMonomial(d.y, polynomial.NewRationalOne(), 1)
	if !mxIsZero(cut.shift) {
		factor = factor.Add(polynomial.NewPolyOverFieldConst(mxToRF(cut.shift, d.t)))
	}
	return factor
}

// placesWithResidue returns the groups whose τ_p/r_p is z0 (none when z0 = 0) and the multiplicity
// of z0 in R that they account for.
func (d *mixedPlaceData) placesWithResidue(z0 *big.Rat) ([]mixedResidueGroup, int) {
	cut, ok := d.cut(nil, polynomial.NewRationalConst(z0))
	if !ok {
		return nil, -1
	}
	if z0.Sign() == 0 {
		return nil, cut.count
	}
	var out []mixedResidueGroup
	if mxDeg(cut.ram) >= 1 {
		out = append(out, mixedResidueGroup{
			group:  MixedPlaceGroup{Prime: mxToRF(cut.ram, d.t)},
			tau:    new(big.Rat).Mul(z0, big.NewRat(int64(d.n), 1)),
			degree: mxDeg(cut.ram),
		})
	}
	if mxDeg(cut.whole) >= 1 {
		out = append(out, mixedResidueGroup{
			group:  MixedPlaceGroup{Prime: mxToRF(cut.whole, d.t)},
			tau:    new(big.Rat).Set(z0),
			degree: d.n * mxDeg(cut.whole),
		})
	}
	if mxDeg(cut.half) >= 1 {
		out = append(out, mixedResidueGroup{
			group:  MixedPlaceGroup{Prime: mxToRF(cut.half, d.t), Factor: d.halfFactor(cut)},
			tau:    new(big.Rat).Set(z0),
			degree: mxDeg(cut.half),
		})
	}
	return out, cut.count
}

// mixedRationalRootMultiplicities returns the distinct roots of R and their multiplicities, or a
// reason when R/lc(R) is not in Q[z] or has a root outside Q (the multiplicities must add up to
// deg R, so a factorization that under-splits is caught here).
func mixedRationalRootMultiplicities(R *polynomial.PolyOverField) ([]*big.Rat, []int, string) {
	m := R.Degree()
	cs := coeffsFromPoly(R, m+1)
	lc := cs[m]
	if lc == nil || lc.IsZero() {
		return nil, nil, "R has no leading coefficient"
	}
	q := make([]*big.Rat, m+1)
	P := polynomial.NewPolyOverFieldZero()
	for i, c := range cs {
		q[i] = new(big.Rat)
		if c == nil || c.IsZero() {
			continue
		}
		v, ok := mxRFRat(c.Div(lc).Simplify())
		if !ok {
			return nil, nil, "R/lc(R) is not in Q[z]"
		}
		q[i] = v
		P = P.Add(polynomial.NewPolyOverFieldMonomial(mixedResultantZVar, polynomial.NewRationalConst(v), i))
	}
	factors, err := polynomial.FactorUnivariateQ(P)
	if err != nil {
		return nil, nil, "factoring R: " + err.Error()
	}
	var roots []*big.Rat
	var mults []int
	total := 0
	seen := map[string]bool{}
	for _, fac := range factors {
		if fac == nil || fac.Degree() != 1 {
			continue
		}
		lin := coeffsFromPoly(fac, 2)
		a, ok1 := mxRFRat(lin[1])
		b, ok0 := new(big.Rat), true
		if lin[0] != nil && !lin[0].IsZero() {
			b, ok0 = mxRFRat(lin[0])
		}
		if !ok1 || !ok0 || a.Sign() == 0 {
			return nil, nil, "a linear factor of R is not over Q"
		}
		root := new(big.Rat).Neg(new(big.Rat).Quo(b, a))
		if seen[root.RatString()] {
			continue
		}
		seen[root.RatString()] = true
		mult := 0
		for rest := q; ; mult++ {
			quo, rem := ratSyntheticDivide(rest, root)
			if rem.Sign() != 0 {
				break
			}
			rest = quo
		}
		roots = append(roots, root)
		mults = append(mults, mult)
		total += mult
	}
	if total != m {
		return nil, nil, fmt.Sprintf("R has %d roots in Q counted with multiplicity, of %d: a residue is irrational", total, m)
	}
	return roots, mults, ""
}

// ratSyntheticDivide divides Σ q_i z^i by z − r, returning the quotient and the remainder q(r).
func ratSyntheticDivide(q []*big.Rat, r *big.Rat) ([]*big.Rat, *big.Rat) {
	if len(q) == 0 {
		return nil, new(big.Rat)
	}
	quo := make([]*big.Rat, len(q)-1)
	acc := new(big.Rat).Set(q[len(q)-1])
	for i := len(q) - 2; i >= 0; i-- {
		quo[i] = new(big.Rat).Set(acc)
		acc = new(big.Rat).Add(q[i], new(big.Rat).Mul(acc, r))
	}
	return quo, acc
}

// mixedInfiniteResidueGroups returns the places over θ = ∞ with a nonzero τ_p, or a non-empty
// reason when a τ_p is not a rational number or the places cannot be told apart.
func mixedInfiniteResidueGroups(inf *MixedInfiniteResidueResult, curve *MixedRadicalCurve, y string) ([]mixedResidueGroup, string) {
	if inf == nil || inf.Reason != "" || len(inf.Places) == 0 {
		return nil, "the infinite τ_p were not computed"
	}
	split := len(inf.Places) > 1
	if curve == nil || inf.N != curve.n || inf.ThetaDegree != curve.delta || inf.Ramification != curve.n/gcdInt(curve.n, curve.delta) {
		return nil, "incompatible normalized infinity charts"
	}
	var out []mixedResidueGroup
	for _, p := range inf.Places {
		if p.Status != InfiniteResidueDefined {
			return nil, "an infinite τ_p is not defined"
		}
		tauRF, ok := p.TauInConstants()
		if !ok {
			return nil, "an infinite τ_p is not a constant of k"
		}
		tau, ok := mxRFRat(tauRF.Simplify())
		if !ok {
			return nil, "an infinite τ_p is not rational"
		}
		if tau.Sign() == 0 {
			continue
		}
		grp := MixedPlaceGroup{AtInfinity: true}
		if split {
			// W = y^r/θ^(d/g) has residue ρ with ρ^m = s·ω.
			// Clear s from φ(W^m/s) in the normalized chart.
			m, d := p.RhoPower, len(p.OmegaMinPoly)-1
			if p.Grouped || p.RhoScale == nil || m < 1 || d < 1 || m*d != p.Degree {
				return nil, "an infinite place has no certified factor"
			}
			var factor mxPoly
			for i, a := range p.OmegaMinPoly {
				v := polynomial.NewRationalConst(a).Mul(powRationalFunc(p.RhoScale, d-i))
				factor = mxAdd(factor, mxMonomial(v, i*m))
			}
			grp.Factor = mrAsPolynomial(factor, y)
		}
		out = append(out, mixedResidueGroup{group: grp, tau: tau, degree: p.Degree})
	}
	return out, ""
}
