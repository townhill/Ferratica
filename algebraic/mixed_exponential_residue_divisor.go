package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// The logarithmic part of the exponential mixed case: the residues τ_p at the normal AND the
// special places, the residue divisor over all of them, and the remainder (Ferratica-p72c5).
// Source: M. Bronstein, "Integration of elementary functions", JSC 9 (1990) 117–173: Lemmas
// 2.19–2.20 and Def 2.21 (p.153), Props 2.22–2.24 (pp.154–155). Notes:
// docs/bronstein_1990_mixed_case.md §5.4 step 4 and §5.5.
//
// INPUT. f ∈ K = k(θ, y), k = Q(x), θ = exp(η), y^n = a with a squarefree in θ, and f REDUCED:
// normal, and integral at every place over θ = 0 and θ = ∞ (p.148). Then any v in Liouville's form
// lies in k (Lemmas 1.8 and 2.7), which leaves (E₄), p.152:
//
//	f = v' + Σ d_j·v_j'/v_j + Σ c_i·u_i'/u_i,  v ∈ k, v_j ∈ C̄k, u_i ∈ C̄k(θ, y).
//
// τ AT THE SPECIAL PLACES. At a special place p of ramification index r,
//
//	v_p(u'/u) = (ε/r)·η'·ν_p(u) + α'/α,   ε = +1 over θ = 0, −1 over θ = ∞,
//
// with α the leading coefficient of u at p. This is Lemma 2.20 with the factor 1/r of its proof
// (the printed statement drops it; notes §8). Fix a special place p̄. Replacing u_i by
// u_i^r̄·θ^(−ε̄·ν_p̄(u_i)) and c_i by c_i/r̄ makes ν_p̄(u_i) = 0 without leaving K, and moves a
// constant multiple of η' = (log θ)' into v' (Lemma 2.19 for a ramified p̄). Taking values of (E₄)
// at p and p̄ and subtracting:
//
//	v_p(f) − v_p̄(f) = (ε/r)·η'·T_p + Σ c_i·δ_i'/δ_i,   T_p = Σ c_i·ν_p(u_i).
//
// η' is not a constant combination of logarithmic derivatives (mixedExponentialBase), so the
// constant c with v_p(f) − v_p̄(f) = c·η' + Σ c_i·δ_i'/δ_i is unique and τ_p(f) = ε·r·c (Def 2.21,
// p.153). If no such c exists, (E₄) has no solution (Prop 2.22, p.154).
//
// Over k = Q(x), for R ∈ k: R = c·η' + Σ c_i·δ_i'/δ_i with δ_i ∈ k̄ iff the Hermite rational part G
// of ∫R equals c·η up to a constant. With R = G' + S, S proper with a squarefree denominator, S is
// a sum of constant multiples of logarithmic derivatives, and (G − c·η)' is one only when it is
// zero: a nonconstant rational function has a derivative with a multiple pole or one that does not
// vanish at infinity. Algebraic δ_i change nothing, by taking a trace to k.
//
// THE SPECIAL PLACES (scope; everything else declines). Over θ = 0 the values of the basis
// y^i are y^i when θ ∤ a, and 0 for i ≥ 1 when θ | a. Over θ = ∞, with c = deg a/n an integer, the
// chart variable Y = y/θ^c has Y^n = lc(a) and f = Σ e_i·Y^i there with e_i the value of
// (coefficient of y^i)·θ^(i·c); when gcd(n, deg a) = 1 the place is totally ramified and its value
// is e_0. Handled:
//
//   - one totally ramified place (θ | a, or gcd(n, deg a) = 1): value e_0, r = n, degree 1;
//   - n = 2 and the constant s (a(0), or lc(a)) a square in k: two places of degree one, values
//     e_0 ± e_1·√s, r = 1;
//   - Z^n − s irreducible over C̄k (certified by a squarefree layer of s of multiplicity prime to n;
//     Capelli, Lang, Algebra VI §9 Thm 9.1) and e_i = 0 for i ≥ 1: one place of degree n, value e_0.
//
// CLAUDE.md §7 (partial): a fibre with Z^n − s irreducible and some e_i ≠ 0 (i ≥ 1) has its value in
// the residue field k(Z); Def 2.21 then needs ∫ Σ_{i≥1} e_i·Z^i over k(Z) to be a sum of logarithms,
// an integration in k̄ that is not wired here. Fibres that split only over C̄k, partially ramified
// fibres, irrational τ_p and a Q-span of dimension ≥ 2 decline as in the logarithmic case
// (mixed_log_part.go).
//
// THE LOG PART. With every τ_p rational, D = H·Σ τ_p·p. Σ deg(p)·τ_p = 0 (Prop 2.23) is checked as a
// guard on the place assignment.
// If N·D = div(W) with N minimal, the proof of Prop 2.13 (used verbatim for Prop 2.24) gives
// f − (1/(N·H))·W'/W ∈ C̄k ∩ K = k for every solution of (E₄); so a remainder outside k, or a D of
// infinite order, proves that ∫f is not elementary. A remainder in k = Q(x) is integrated there.
// Every elementary answer is verified exactly against the original integrand before it is returned.

// mixedExpSpecialPlace is a place over θ = 0 or θ = ∞ with the value of the reduced integrand.
type mixedExpSpecialPlace struct {
	group  MixedPlaceGroup
	ram    int
	degree int
	eps    int // +1 over θ = 0, −1 over θ = ∞
	value  *polynomial.RationalFunc
	where  string
}

// specialPlaces lists the places over θ = 0 and θ = ∞ with v_p(f) for the reduced f with basis
// coefficients comps (the radicand is squarefree, so the basis is 1, y, …, y^(n−1)).
func (p *mixedExpProblem) specialPlaces(comps []*polynomial.RationalFunc) ([]mixedExpSpecialPlace, string) {
	e := make([]*polynomial.RationalFunc, p.n)
	for i, c := range comps {
		v, ok := thetaValueAtZero(c, p.theta)
		if !ok {
			return nil, "the reduced integrand has a pole over θ = 0"
		}
		e[i] = v
	}
	radicand, err := polyOverFieldToRationalFuncExact(p.radicand)
	if err != nil || radicand == nil {
		return nil, "the radicand could not be converted"
	}
	a0, ok := thetaValueAtZero(radicand, p.theta)
	if !ok {
		return nil, "the radicand could not be evaluated at θ = 0"
	}
	zero, why := p.fibrePlaces(a0, e, 1, MixedPlaceGroup{Prime: thetaPower(p.theta, 1)}, "θ = 0", a0.IsZero())
	if why != "" {
		return nil, why
	}

	g := gcdInt(p.n, p.radDeg)
	if g != 1 && g != p.n {
		return nil, "the places over θ = ∞ are partially ramified"
	}
	eInf := make([]*polynomial.RationalFunc, p.n)
	for i, c := range comps {
		// κ_i = i·deg a/n when n | deg a: the coefficient of Y^i in the chart at infinity.
		v, ok := thetaValueAtInfinity(c, p.theta, p.kappa[i])
		if !ok {
			return nil, "the reduced integrand has a pole over θ = ∞"
		}
		eInf[i] = v
	}
	lc := p.radicand.LeadingCoeff().Simplify()
	inf, why := p.fibrePlaces(lc, eInf, -1, MixedPlaceGroup{AtInfinity: true}, "θ = ∞", g == 1)
	if why != "" {
		return nil, why
	}
	return append(zero, inf...), ""
}

// fibrePlaces resolves one special fibre: Z^n = s in the fibre's coordinate, f = Σ e_i·Z^i there.
func (p *mixedExpProblem) fibrePlaces(s *polynomial.RationalFunc, e []*polynomial.RationalFunc, eps int,
	whole MixedPlaceGroup, where string, ramified bool) ([]mixedExpSpecialPlace, string) {
	if ramified {
		return []mixedExpSpecialPlace{{group: whole, ram: p.n, degree: 1, eps: eps, value: e[0], where: where}}, ""
	}
	if s == nil || s.IsZero() {
		return nil, "the fibre over " + where + " has no constant"
	}
	if p.n == 2 {
		if b, ok := sqrtInLowerField(s); ok && !b.IsZero() {
			y := polynomial.NewPolyOverFieldMonomial(p.ext.ExtVar, polynomial.NewRationalOne(), 1)
			plus, minus := whole, whole
			plus.Factor = y.Sub(polynomial.NewPolyOverFieldConst(b))
			minus.Factor = y.Add(polynomial.NewPolyOverFieldConst(b))
			return []mixedExpSpecialPlace{
				{group: plus, ram: 1, degree: 1, eps: eps, value: e[0].Add(e[1].Mul(b)).Simplify(), where: where + ", sheet +"},
				{group: minus, ram: 1, degree: 1, eps: eps, value: e[0].Sub(e[1].Mul(b)).Simplify(), where: where + ", sheet −"},
			}, ""
		}
	}
	if !p.radicalIrreducibleOverConstants(s) {
		return nil, "the places over " + where + " are not certified: Z^n − s is not certified irreducible over C̄k (CLAUDE.md §7)"
	}
	for i := 1; i < p.n; i++ {
		if !e[i].IsZero() {
			return nil, "the value over " + where + " lies in a proper extension of k (CLAUDE.md §7: Def 2.21 then needs an integration in k̄)"
		}
	}
	return []mixedExpSpecialPlace{{group: whole, ram: 1, degree: p.n, eps: eps, value: e[0], where: where}}, ""
}

// radicalIrreducibleOverConstants certifies that Z^n − s is irreducible over C̄(x): the numerator or
// the denominator of s ∈ Q(x) has a squarefree layer of multiplicity prime to n, so s is not a
// constant times a p-th power for any prime p | n, nor a constant times a square when 4 | n
// (Capelli; Lang, Algebra, Ch. VI §9 Thm 9.1, p.297).
func (p *mixedExpProblem) radicalIrreducibleOverConstants(s *polynomial.RationalFunc) bool {
	s = s.Simplify()
	for _, part := range []*polynomial.PolyMV{s.Num, s.Den} {
		poly, err := polynomial.PolyMVToPolyOverFieldSafe(part, p.x)
		if err != nil || poly == nil || poly.Degree() < 1 {
			continue
		}
		layers, err := polynomial.Squarefree(poly)
		if err == nil && radicandHasCoprimeLayer(layers, p.n) {
			return true
		}
	}
	return false
}

// inBaseField reports that r involves neither θ nor y.
func (p *mixedExpProblem) inBaseField(r *polynomial.RationalFunc) bool {
	return !rationalFuncHasVar(r, p.theta) && !rationalFuncHasVar(r, p.ext.ExtVar)
}

// properWithSimplePoles reports that s ∈ Q(x) is zero, or has deg num < deg den and a squarefree
// denominator: exactly the sums of constant multiples of logarithmic derivatives over C̄(x).
func (p *mixedExpProblem) properWithSimplePoles(s *polynomial.RationalFunc) bool {
	s = s.Simplify()
	if s.IsZero() {
		return true
	}
	if !p.inBaseField(s) {
		return false
	}
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(s.Num, p.x)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(s.Den, p.x)
	if errN != nil || errD != nil || num == nil || den == nil {
		return false
	}
	return num.Degree() < den.Degree() && squarefreeInMainVar(den)
}

// mixedExpCoefficientStatus is the verdict of logDerivativeCoefficient.
type mixedExpCoefficientStatus int

const (
	mixedExpCoefficientDeclined mixedExpCoefficientStatus = iota
	mixedExpCoefficientDefined
	mixedExpCoefficientUndefined // proved: no constant c exists
)

// logDerivativeCoefficient decides whether R ∈ Q(x) is c·η' + Σ c_i·δ_i'/δ_i for a constant c, and
// returns the unique c (see the file comment).
func (p *mixedExpProblem) logDerivativeCoefficient(R *polynomial.RationalFunc) (*big.Rat, mixedExpCoefficientStatus) {
	R = R.Simplify()
	if !p.inBaseField(R) {
		return nil, mixedExpCoefficientDeclined
	}
	if p.properWithSimplePoles(R) {
		return new(big.Rat), mixedExpCoefficientDefined
	}
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(R.Num, p.x)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(R.Den, p.x)
	if errN != nil || errD != nil || num == nil || den == nil {
		return nil, mixedExpCoefficientDeclined
	}
	res, err := polynomial.Integrate(num, den, p.baseField, polynomial.NoOpTracer{})
	if err != nil || res == nil || !res.IsElementary {
		return nil, mixedExpCoefficientDeclined
	}
	G := polynomial.NewRationalZero()
	if res.RationalPartNum != nil && !res.RationalPartNum.IsZero() {
		g, err := polyOverFieldFracToRationalFuncExact(res.RationalPartNum, res.RationalPartDen)
		if err != nil || g == nil {
			return nil, mixedExpCoefficientDeclined
		}
		G = g.Simplify()
	}
	dG := p.baseField.DerivOp.DerivRationalFunc(G).Simplify()
	// R = G' + S with S a sum of logarithmic derivatives: checked here, not taken from the integrator.
	if !p.properWithSimplePoles(R.Sub(dG)) {
		return nil, mixedExpCoefficientDeclined
	}
	ratio := dG.Div(p.etaPrime).Simplify()
	if c, ok := mxRFRat(ratio); ok {
		return c, mixedExpCoefficientDefined
	}
	if p.baseField.DerivOp.DerivRationalFunc(ratio).Simplify().IsZero() {
		return nil, mixedExpCoefficientDeclined
	}
	return nil, mixedExpCoefficientUndefined
}

// mixedExpLogPartOutcome is the outcome of the residue-divisor stage.
type mixedExpLogPartOutcome struct {
	// Result is the elementary integral of the reduced integrand: log terms of the divisor step and
	// the integral of the remainder in k. Not yet verified against the original integrand.
	Result *IntegrationResult
	// Proof is set when the stage proved that the reduced integrand has no elementary integral.
	Proof *MixedExponentialCaseCertificate
}

// residueDivisorStage runs Props 2.22–2.24 on the reduced integrand fr. basis is the caller's
// integral basis (only its extension is used). ok = false is a decline.
func (p *mixedExpProblem) residueDivisorStage(fr *AlgebraicFunction, basis *IntegralBasis) (*mixedExpLogPartOutcome, bool) {
	if !squarefreeInMainVar(p.radicand) {
		return nil, false
	}
	comps, why := p.components(fr)
	if comps == nil || why != "" || !p.componentsNormal(comps) {
		return nil, false
	}
	prove := func(step, reason, theorem string) (*mixedExpLogPartOutcome, bool) {
		if p.proofBlock != "" {
			return nil, false
		}
		return &mixedExpLogPartOutcome{Proof: &MixedExponentialCaseCertificate{Step: step, Reason: reason, Theorem: theorem}}, true
	}

	// The special places and the values there; this also checks that fr is reduced.
	places, why := p.specialPlaces(comps)
	if why != "" || len(places) < 2 {
		return nil, false
	}

	// τ at the normal places, from R(z) (Prop 2.6, p.136).
	var groups []mixedResidueGroup
	T, _ := mixedPoleDenominator(fr, p.theta)
	if T == nil {
		return nil, false
	}
	if T.Degree() >= 1 {
		fin, why := mixedFiniteResidueGroups(fr, basis, p.D, p.field)
		if why != "" {
			if cert, _ := certifyMixedResultantCriterion(fr, T, p.D, p.field); cert != nil {
				return prove("normal residue", cert.Description+": "+cert.Proof, "Bronstein 1990, Props 2.6 and 2.9, pp.136 and 138")
			}
			return nil, false
		}
		groups = append(groups, fin...)
	}

	// τ at the special places (Def 2.21, p.153), with τ = 0 at the reference place.
	ref := places[0]
	for _, pl := range places[1:] {
		diff := pl.value.Sub(ref.value).Simplify()
		c, status := p.logDerivativeCoefficient(diff)
		switch status {
		case mixedExpCoefficientUndefined:
			return prove("special residue",
				fmt.Sprintf("the values of the reduced integrand at the special places (%s) and (%s) differ by %v, which is not c·η' + Σ c_i·δ_i'/δ_i for any constant c, so τ_p is undefined",
					pl.where, ref.where, diff),
				"Bronstein 1990, Lemma 2.20 and Def 2.21 (p.153), Prop 2.22 (p.154)")
		case mixedExpCoefficientDeclined:
			return nil, false
		}
		tau := new(big.Rat).Mul(c, big.NewRat(int64(pl.eps*pl.ram), 1))
		if tau.Sign() != 0 {
			groups = append(groups, mixedResidueGroup{group: pl.group, tau: tau, degree: pl.degree})
		}
	}

	// Σ deg(p)·τ_p = 0 (Prop 2.23, p.154). With every τ_p defined this follows from the residue
	// theorem for f·dθ/θ' (Stichtenoth Cor 4.3.3), so a nonzero sum means the place assignment above
	// is wrong, not that ∫f is non-elementary: decline.
	sum := new(big.Rat)
	for _, rg := range groups {
		sum.Add(sum, new(big.Rat).Mul(rg.tau, big.NewRat(int64(rg.degree), 1)))
	}
	if sum.Sign() != 0 {
		return nil, false
	}

	rest := fr
	var logs []LogTerm
	described := "0"
	if len(groups) > 0 {
		curve, err := NewMixedRadicalCurve(p.n, p.ext.MinimalPoly.Const.Neg(), p.theta, p.ext.ExtVar)
		if err != nil {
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
		described = mixedDescribeDivisor(groups, H)
		switch tor.Status {
		case MixedTorsionInfinite:
			return prove("log part",
				fmt.Sprintf("every τ_p is rational, so D = %s; no positive multiple of D is principal: %s", described, tor.Reason),
				"Bronstein 1990, Prop 2.24, pp.154–155 (Props 1.16–1.17, pp.129–130)")
		case MixedTorsionFinite:
		default:
			return nil, false
		}
		if tor.Generator == nil || tor.Generator.Rep == nil || tor.Order < 1 {
			return nil, false
		}
		W := NewAlgebraicFunction(tor.Generator.Rep, p.ext)
		dW, err := W.Deriv(p.D)
		if err != nil || dW == nil {
			return nil, false
		}
		Winv, err := W.Inv()
		if err != nil || Winv == nil {
			return nil, false
		}
		c := polynomial.NewRationalConst(big.NewRat(1, int64(tor.Order)*H))
		logs = append(logs, LogTerm{Coeff: c, Argument: W})
		rest = fr.Add(dW.Mul(Winv).Scale(c.Neg()))
		if rest == nil || rest.Rep == nil {
			return nil, false
		}
	}

	// The remainder must lie in k (Prop 2.24, p.155).
	rc := coeffsFromPoly(rest.Rep, p.n)
	r0 := rc[0].Simplify()
	inK := p.inBaseField(r0)
	for i := 1; i < p.n; i++ {
		inK = inK && rc[i].Simplify().IsZero()
	}
	if !inK {
		if len(logs) > 0 && !p.residuesVanish(rest, basis) {
			return nil, false
		}
		return prove("remainder",
			fmt.Sprintf("the reduced integrand has residue divisor D = %s, and after removing its logarithm the remainder %v is not in k = Q(%s)",
				described, rest, p.x),
			"Bronstein 1990, Lemmas 1.8 and 2.7 (pp.123, 138), Props 2.22 and 2.24 (pp.154–155)")
	}
	out := &IntegrationResult{RationalPart: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), p.ext), LogTerms: logs, IsElementary: true}
	if r0.IsZero() {
		return &mixedExpLogPartOutcome{Result: out}, true
	}
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(r0.Num, p.x)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(r0.Den, p.x)
	if errN != nil || errD != nil || num == nil || den == nil {
		return nil, false
	}
	res, err := polynomial.Integrate(num, den, p.baseField, polynomial.NoOpTracer{})
	if err != nil || res == nil || !res.IsElementary {
		return nil, false
	}
	base, why := baseFieldResultOnExtension(res, p.ext, "remainder in k")
	if base == nil || why != "" {
		return nil, false
	}
	out.RationalPart = base.RationalPart
	out.LogTerms = append(out.LogTerms, base.LogTerms...)
	out.ArctanTerms = append(out.ArctanTerms, base.ArctanTerms...)
	return &mixedExpLogPartOutcome{Result: out}, true
}

// residuesVanish re-derives, for the remainder left after the logarithm of the torsion generator W
// was removed, that every τ_p is zero: no residue at a normal place and no multiple of η' between
// the special places. That holds exactly when div(W) = N·D on the places the stage accounted for,
// so the "remainder" proof does not rest on the generator alone. Anything undecided is false.
func (p *mixedExpProblem) residuesVanish(rest *AlgebraicFunction, basis *IntegralBasis) bool {
	comps, why := p.components(rest)
	if comps == nil || why != "" || !p.componentsNormal(comps) {
		return false
	}
	places, why := p.specialPlaces(comps)
	if why != "" || len(places) < 2 {
		return false
	}
	for _, pl := range places[1:] {
		c, status := p.logDerivativeCoefficient(pl.value.Sub(places[0].value).Simplify())
		if status != mixedExpCoefficientDefined || c.Sign() != 0 {
			return false
		}
	}
	T, _ := mixedPoleDenominator(rest, p.theta)
	if T == nil {
		return false
	}
	if T.Degree() < 1 {
		return true
	}
	fin, why := mixedFiniteResidueGroups(rest, basis, p.D, p.field)
	if why != "" {
		return false
	}
	for _, rg := range fin {
		if rg.tau == nil || rg.tau.Sign() != 0 {
			return false
		}
	}
	return true
}
