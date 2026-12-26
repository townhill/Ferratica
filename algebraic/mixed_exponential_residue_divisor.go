package algebraic

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/polynomial"
)

// The logarithmic part of the exponential mixed case: the residues τ_p at the normal AND the
// special places, the residue divisor over all of them, and the remainder (Ferratica-p72c5).
// Source: M. Bronstein, "Integration of elementary functions", JSC 9 (1990) 117–173: Lemmas
// 2.19–2.20 and Def 2.21 (p.153), Props 2.22–2.24 (pp.154–155). Notes:
// docs/bronstein_1990_mixed_case.md §5.4 step 4 and §5.5.
//
// INPUT. f ∈ K = k(θ, y), k a log/exp tower over Q(x), θ = exp(η), y^n = a with a polynomial in θ, and f REDUCED:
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
// η' is not a constant combination of logarithmic derivatives (mixedExpLowerField), so the
// constant c with v_p(f) − v_p̄(f) = c·η' + Σ c_i·δ_i'/δ_i is unique and τ_p(f) = ε·r·c (Def 2.21,
// p.153). If no such c exists, (E₄) has no solution (Prop 2.22, p.154).
//
// Over k = Q(x), for R ∈ k: R = c·η' + Σ c_i·δ_i'/δ_i with δ_i ∈ k̄ iff the Hermite rational part G
// of ∫R equals c·η up to a constant. With R = G' + S, S proper with a squarefree denominator, S is
// a sum of constant multiples of logarithmic derivatives, and (G − c·η)' is one only when it is
// zero: a nonconstant rational function has a derivative with a multiple pole or one that does not
// vanish at infinity. Algebraic δ_i change nothing, by taking a trace to k.
//
// THE SPECIAL PLACES. Use the same normalized fibres as the Risch equation.
// For m = ord(a), h = gcd(n,m), the residue coordinate is W = y^(n/h) T^(-m/h).
// Reduce the constant coefficient modulo every closed factor of W^h − lc(a).
// For a moving residue field take the normalized trace over Q̄(x) on
// each geometric factor separately. If (E₄) holds, the η' coefficient
// is unchanged: the constants are fixed and the log derivatives trace
// to log derivatives of norms. This gives necessary valuations, not a
// sufficiency test for (E₄). Only a verified primitive establishes that.
// Distinct constant conjugates can have different η' coefficients;
// retain every constant-field coordinate and check that the forced
// valuations are rational before assembling one rational divisor.
//
// ALGEBRAIC RESIDUES, at the normal places and at the special ones, are peeled off first by
// algebraicResidueStage (mixed_log_part_algebraic.go): one divisor per Q-irreducible minimal
// polynomial of a residue, over the number field of one root. At a special place whose residue
// field Q(ω)(x) is a proper constant extension, the value is Σ_j V_j·ω^j with V_j ∈ k, and τ_p is a
// polynomial in ω: specialValues takes the η' coefficient of every coordinate
// (mixed_outer_places.go says which normalization of τ that is, and why Prop 2.24 holds for it).
//
// THE LOG PART. With every τ_p rational, D = H·Σ τ_p·p. Σ deg(p)·τ_p = 0 (Prop 2.23) is checked as a
// guard on the place assignment.
// If N·D = div(W) with N minimal, the proof of Prop 2.13 (used verbatim for Prop 2.24) gives
// f − (1/(N·H))·W'/W ∈ C̄k ∩ K = k for every solution of (E₄); so a remainder outside k, or a D of
// infinite order, proves that ∫f is not elementary. A remainder in k is integrated there.
// Every elementary answer is verified exactly against the original integrand before it is returned.

// mixedExpSpecialPlace is a place over θ = 0 or θ = ∞ with the value of the reduced integrand.
type mixedExpSpecialPlace struct {
	group  MixedPlaceGroup
	ram    int
	degree int
	eps    int    // +1 over θ = 0, −1 over θ = ∞
	value  mxPoly // normalized geometric trace in the constant power basis
	where  string
	// The residue field: W^power = scale·ω in the fibre coordinate W = y^ram/θ^(ord/g), with phi
	// the minimal polynomial of the constant ω over Q (nil for a fibre with one place).
	phi   hzPoly
	power int
	scale *polynomial.RationalFunc
}

// specialPlaces evaluates in the normalized residue coordinates. The integral
// basis components refer to y^i/d_i, while expand takes the power basis.
func (p *mixedExpProblem) specialPlaces(comps []*polynomial.RationalFunc) ([]mixedExpSpecialPlace, string) {
	rad, err := polyOverFieldToRationalFuncExact(p.radicand)
	if err != nil || rad == nil || len(comps) != p.n {
		return nil, "missing special-fibre data"
	}
	cv := &mrCurve{n: p.n, d: p.radDeg, x: p.x, theta: p.theta, isExp: true, a: rad, etaPrime: p.etaPrime, D: p.D, baseField: p.baseField}
	u := cv.zero()
	for i, c := range comps {
		u[i] = c.Div(p.dI[i]).Simplify()
	}
	var out []mixedExpSpecialPlace
	for _, zero := range []bool{true, false} {
		f, ok := cv.fibre(zero)
		if !ok {
			return nil, "failed to factor a special fibre"
		}
		series, ok := f.expand(u, 0)
		if !ok {
			return nil, "failed to expand at a special fibre"
		}
		for j, place := range f.places {
			group := MixedPlaceGroup{AtInfinity: !zero}
			where := "θ = ∞"
			if zero {
				group.Prime, where = thetaPower(p.theta, 1), "θ = 0"
			}
			if len(f.places) > 1 {
				group.Factor = mrAsPolynomial(f.coordinates(place.mod, 0), p.ext.ExtVar)
				where += fmt.Sprintf(", factor %d", j+1)
			}
			if series.highest(place, 0) > 0 {
				return nil, "the reduced integrand has a pole over " + where
			}
			v := mxMod(series[0], place.mod)
			// b^n = a0 = c h^l. Over the algebraic constants the
			// irreducible factors are b^(n/l)−hω. Trace kills all
			// powers except multiples of n/l. The retained ω powers
			// already have degree below that of its minimal polynomial.
			var trace mxPoly
			for i := 0; i < len(v); i += f.geometricDegree {
				j := i / f.geometricDegree
				trace = mxAdd(trace, mxMonomial(mxAt(v, i).Mul(powRationalFunc(f.scale, j)), j))
			}
			out = append(out, mixedExpSpecialPlace{
				group: group, ram: f.r, degree: mxDeg(place.mod) / f.r, eps: -f.sign, value: trace, where: where,
				phi: place.phi, power: f.geometricDegree / f.r, scale: f.scale,
			})
		}
	}
	return out, ""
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

// logDerivativeCoefficient decides whether R ∈ k is c·η' + Σ c_i·δ_i'/δ_i for a constant c, and
// returns the unique c (see the file comment).
func (p *mixedExpProblem) logDerivativeCoefficient(R *polynomial.RationalFunc) (*big.Rat, mixedExpCoefficientStatus) {
	R = R.Simplify()
	if !mixedExpElementOf(R, p.baseField) {
		return nil, mixedExpCoefficientDeclined
	}
	if len(p.baseField.Extensions) > 0 {
		return p.towerLogCoefficient(R)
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

// Subtract the constant coordinate at the reference place. This
// is a constant linear combination of its conjugate values with
// weights summing to one (invert the Vandermonde matrix). Higher
// coordinates are differences with weights summing to zero. If all
// higher η' coefficients vanish, the reference and all its conjugates
// have the same coefficient, including before taking geometric trace.
func (p *mixedExpProblem) forcedCoefficient(pl, ref mixedExpSpecialPlace) (*big.Rat, mixedExpCoefficientStatus) {
	for i := 1; i < len(pl.value); i++ {
		c, status := p.logDerivativeCoefficient(mxAt(pl.value, i))
		if status != mixedExpCoefficientDefined {
			return nil, status
		}
		if c.Sign() != 0 {
			return nil, mixedExpCoefficientDeclined
		}
	}
	return p.logDerivativeCoefficient(mxAt(pl.value, 0).Sub(mxAt(ref.value, 0)).Simplify())
}

// specialValues returns, for every special place, the polynomial v ∈ Q[W] with τ̃_p/r_p = v(ω) at
// the place and v(ω') at its conjugates (mixed_outer_places.go): with the value Σ_j V_j·ω^j,
//
//	v = ε·( [η'](V_0 − V̄_0) + Σ_{j≥1} [η'](V_j)·W^j ),
//
// V̄_0 the constant coordinate at the reference place places[0] and [η'] the coefficient of
// logDerivativeCoefficient. Every coordinate has one when (E₄) has a solution: the V_j, j ≥ 1, and
// V_0 − V̄_0 are combinations, with constant weights summing to zero, of the differences
// v_p(f) − v_p̄(f) over the conjugates (invert the Vandermonde matrix of the ω'), each of which is
// c·η' plus logarithmic derivatives (Def 2.21, Prop 2.22). So a coordinate PROVED to have none
// proves that (E₄) has no solution; at is then the place. A degree-0 v is the rational τ_p/r_p of
// forcedCoefficient.
func (p *mixedExpProblem) specialValues(places []mixedExpSpecialPlace) (values []hzPoly, at int, status mixedExpCoefficientStatus) {
	values = make([]hzPoly, len(places))
	for i, pl := range places {
		eps := big.NewRat(int64(pl.eps), 1)
		v := make(hzPoly, max(len(pl.value), 1))
		// The higher coordinates first, then the constant one: the order of forcedCoefficient.
		for k := range v {
			j := (k + 1) % len(v)
			coord := mxAt(pl.value, j)
			if j == 0 {
				coord = coord.Sub(mxAt(places[0].value, 0)).Simplify()
			}
			c, status := p.logDerivativeCoefficient(coord)
			if status != mixedExpCoefficientDefined {
				return nil, i, status
			}
			v[j] = new(big.Rat).Mul(c, eps)
		}
		values[i] = hzTrim(v)
	}
	return values, -1, mixedExpCoefficientDefined
}

// outerPlace is the special place pl with the irrational value v (specialValues), for the orbit
// engine. ok=false when the residue field of the place is not on record.
func (pl mixedExpSpecialPlace) outerPlace(v hzPoly) (mixedOuterPlace, bool) {
	if hzDeg(pl.phi) < 2 || hzDeg(v) >= hzDeg(pl.phi) || pl.power < 1 || pl.scale == nil {
		return mixedOuterPlace{}, false
	}
	return mixedOuterPlace{
		atInfinity: pl.group.AtInfinity,
		prime:      pl.group.Prime,
		ram:        pl.ram,
		power:      pl.power,
		scale:      pl.scale,
		phi:        pl.phi,
		value:      v,
	}, true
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
	return p.residueDivisorStageOf(fr, basis, true)
}

// residueDivisorStageOf is residueDivisorStage; algebraicResidues = false leaves out the step for
// algebraic residues at the normal places (algebraicResidueStage), which calls back here for the
// remainder it has freed of them.
func (p *mixedExpProblem) residueDivisorStageOf(fr *AlgebraicFunction, basis *IntegralBasis, algebraicResidues bool) (*mixedExpLogPartOutcome, bool) {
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
			if !algebraicResidues {
				return nil, false
			}
			return p.algebraicResidueStage(fr, basis, places, prove)
		}
		groups = append(groups, fin...)
	}

	// Equation (E₄) implies all conjugate differences have the
	// indicated decomposition. Test their coordinates, including
	// those at the reference place.
	values, at, status := p.specialValues(places)
	switch status {
	case mixedExpCoefficientUndefined:
		return p.proveSpecialUndefined(prove, places, at)
	case mixedExpCoefficientDeclined:
		return nil, false
	}
	for i, pl := range places {
		if hzDeg(values[i]) >= 1 {
			// An irrational τ_p at a special place: the orbits of algebraic residues.
			if !algebraicResidues {
				return nil, false
			}
			return p.algebraicResidueStage(fr, basis, places, prove)
		}
		tau := new(big.Rat).Mul(hzCoef(values[i], 0), big.NewRat(int64(pl.ram), 1))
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
				fmt.Sprintf("an elementary solution requires the rational residue divisor D = %s; no positive multiple of D is principal: %s", described, tor.Reason),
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
		logs = append(logs, mixedExpDivisorLog(W, Winv, c))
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
			fmt.Sprintf("an elementary solution requires D = %s, but after removing its logarithm the remainder %v is not in k = %s",
				described, rest, mixedExpFieldName(p.baseField)),
			"Bronstein 1990, Lemmas 1.8 and 2.7 (pp.123, 138), Props 2.22 and 2.24 (pp.154–155)")
	}
	out := &IntegrationResult{RationalPart: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), p.ext), LogTerms: logs, IsElementary: true}
	if r0.IsZero() {
		return &mixedExpLogPartOutcome{Result: out}, true
	}
	base, why := mixedExpIntegrateRemainder(r0, p.baseField, p.ext)
	if base == nil || why != "" {
		return nil, false
	}
	out.RationalPart = base.RationalPart
	out.LogTerms = append(out.LogTerms, base.LogTerms...)
	out.ArctanTerms = append(out.ArctanTerms, base.ArctanTerms...)
	return &mixedExpLogPartOutcome{Result: out}, true
}

// proveSpecialUndefined is the proof for a special place whose value has a coordinate that is not
// c·η' plus logarithmic derivatives (specialValues).
func (p *mixedExpProblem) proveSpecialUndefined(
	prove func(step, reason, theorem string) (*mixedExpLogPartOutcome, bool),
	places []mixedExpSpecialPlace,
	at int,
) (*mixedExpLogPartOutcome, bool) {
	return prove("special residue", fmt.Sprintf("the conjugate values over %s and %s require a coefficient that is not c·η' plus logarithmic derivatives, so (E₄) has no solution", places[at].where, places[0].where), "Bronstein 1990, Lemma 2.20 and Def 2.21 (p.153), Prop 2.22 (p.154)")
}

// algebraicResidueStage is the stage for a reduced integrand with an algebraic residue, at a normal
// place or at a special one: the conjugate sums of mixed_log_part_algebraic.go, then the rational
// stage on the rest (Ferratica-klnpt).
//
// A logarithmic derivative is integral at the special places and has simple poles at the normal
// ones (Lemma 2.20, p.153), so the rest is again reduced. The τ_p at the special places are
// polynomials in the constant ω of the place's residue field (specialValues); the irrational ones
// go to the orbit engine with their places (mixed_outer_places.go).
func (p *mixedExpProblem) algebraicResidueStage(
	fr *AlgebraicFunction,
	basis *IntegralBasis,
	places []mixedExpSpecialPlace,
	prove func(step, reason, theorem string) (*mixedExpLogPartOutcome, bool),
) (*mixedExpLogPartOutcome, bool) {
	setting := mixedOrbitSetting{
		definition: "the values of Def 2.21 (p.153) at the special places, each taken against the constant coordinate of the value at " + places[0].where,
		equation:   "(E₄)",
		theorem:    "Bronstein 1990, Props 2.6 and 2.24, pp.136 and 154–155 (Props 1.16–1.17, pp.129–130)",
	}
	values, at, status := p.specialValues(places)
	switch status {
	case mixedExpCoefficientUndefined:
		return p.proveSpecialUndefined(prove, places, at)
	case mixedExpCoefficientDeclined:
		return nil, false
	}
	for i, pl := range places {
		if hzDeg(values[i]) < 1 {
			setting.rationalElsewhere = setting.rationalElsewhere || !hzIsZero(values[i])
			continue
		}
		outer, ok := pl.outerPlace(values[i])
		if !ok {
			return nil, false
		}
		setting.outer = append(setting.outer, outer)
	}
	logs, ok := mixedAlgebraicResidueLogs(fr, basis, p.D, p.field, setting)
	if !ok {
		return nil, false
	}
	if logs.proof != nil {
		return prove(logs.proof.Step, logs.proof.Reason, logs.proof.Theorem)
	}
	// The derivative of the sums was computed by a trace; check it with the verifier's own
	// differentiation before anything is concluded about the rest.
	if !verifyIntegrationResultExactly(logs.deriv, &IntegrationResult{IsElementary: true, LogTerms: logs.terms}, basis, p.D, p.field) {
		return nil, false
	}
	rest := fr.Add(logs.deriv.Scale(polynomial.NewRationalFuncFromInt(-1)))
	if rest == nil || rest.Rep == nil {
		return nil, false
	}
	sub, ok := p.residueDivisorStageOf(rest, basis, false)
	if !ok || sub == nil {
		return nil, false
	}
	if sub.Proof != nil {
		return prove(sub.Proof.Step,
			fmt.Sprintf("the algebraic residues are those of verified conjugate sums of logarithms (%s), so the integral is elementary iff the integral of the rest is; for the rest: %s",
				strings.Join(logs.notes, "; "), sub.Proof.Reason),
			"Bronstein 1990, Props 2.4 and 2.24, pp.135 and 154–155; "+sub.Proof.Theorem)
	}
	if sub.Result == nil {
		return nil, false
	}
	sub.Result.LogTerms = append(append([]LogTerm(nil), logs.terms...), sub.Result.LogTerms...)
	return sub, true
}

// residuesVanish rechecks that the normal residues and all forced
// special coefficients of the remainder vanish. It is used only as
// a consistency check before a remainder obstruction.
func (p *mixedExpProblem) residuesVanish(rest *AlgebraicFunction, basis *IntegralBasis) bool {
	comps, why := p.components(rest)
	if comps == nil || why != "" || !p.componentsNormal(comps) {
		return false
	}
	places, why := p.specialPlaces(comps)
	if why != "" || len(places) < 2 {
		return false
	}
	for _, pl := range places {
		c, status := p.forcedCoefficient(pl, places[0])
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

// A quadratic generator W=A+B*y and its inverse have opposite relative
// signs between their two coordinates. When the leading terms cancel on
// the positive sheet, evaluating the printed logarithm can lose every
// digit (in particular if θ itself is a nested exponential). Prefer the
// sum on that sheet. Dlog(W)=-Dlog(1/W) on BOTH sheets, independently
// of the signs of any input values. The final field check includes this
// choice, and the public verifier still checks the printed expression.
func mixedExpDivisorLog(w, inv *AlgebraicFunction, c *polynomial.RationalFunc) LogTerm {
	if w.Extension.MinimalPoly.Degree() == 2 && w.Rep.Degree() == 1 && !mxRFZero(w.Rep.Const) {
		ratio := w.Rep.Const.Div(w.Rep.LeadingCoeff()).Simplify()
		sign := func(p *polynomial.PolyMV) int {
			if !polyMVCoefficientsHaveOneSign(p) {
				return 0
			}
			for !p.IsConstant() {
				p = p.Head.Coeff
			}
			return p.Const.Sign()
		}
		if sign(ratio.Num)*sign(ratio.Den) < 0 {
			// A constant sign does not affect Dlog. Prefer a real
			// logarithm when the coordinates are negative on this sheet.
			if a := inv.Rep.Const; !mxRFZero(a) && sign(a.Num)*sign(a.Den) < 0 {
				inv = inv.Scale(mxRatConst(-1))
			}
			return LogTerm{Coeff: c.Neg(), Argument: inv}
		}
	}
	return LogTerm{Coeff: c, Argument: w}
}
