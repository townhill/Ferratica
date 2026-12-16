package polynomial

// Rationalizing a radical generator out of a denominator (Ferratica-j0pq).
//
// Why Step C needs this: solveDerivativeCombinationForAntiderivative clears denominators
// with polyMVLCM, a plain multivariate LCM that treats an algebraic generator as an
// opaque indeterminate. It cannot know that y^16 and y^16 share a factor modulo
// y^5 − (x^5+3), so the "lcm" degenerates into a product and the common denominator's
// y-exponent grows without bound — observed climbing 21 → 37 → 53 → … → 477 on
// (-2+x^5)^2/(3+x^5)^(16/5), which drove candidate derivatives into the
// stepCReductionTooExpensive bail-out. Clearing the generator out of each denominator
// first leaves the LCM to run over K(x), where it is an honest LCM.
//
// SCOPE (deliberate, see §7 of CLAUDE.md). In principle K(x)[y]/(m) is a field for an
// irreducible minimal polynomial m, so ANY invertible denominator could be cleared by
// extended Euclid. That general version was implemented first and had to be withdrawn:
// PolyOverField coefficients are themselves RationalFuncs, so each polynomial division
// inside the Euclidean algorithm triggers multivariate GCD work, and running it on every
// candidate column of every Step C solve turned a passing shard into a >30-minute grind
// (profile: polyReduceMod → polyDivideClassical → polyMVGCDWithContext). Worse, it ran
// BEFORE the cost guard that previously bailed such columns out cheaply.
//
// What remains is the division-free case, which is the one that actually occurs here: a
// denominator that is a single power of a RADICAL generator (m = y^q − g). Then
// y^k = g^a·y^r for k = a·q + r, and
//
//	1/(c·y^k) = y^(q−r) / (c·g^(a+1))   for r > 0,
//	1/(c·y^k) = 1 / (c·g^a)             for r = 0,
//
// which is pure multiplication — no division, no GCD, no Euclidean algorithm. Every
// other shape declines and keeps the previous behaviour (the cost guard still protects
// it). Extending this to non-monomial denominators would need the general inversion
// under a measured cost cap; it is not required for the reported family.

// rationalizeAlgebraicDenominators rewrites r so that its denominator contains no
// radical generator of the field, walking the tower top-down exactly as
// ReduceRationalFuncModuloField does (a rewrite against the top extension can still
// mention lower ones, so the lower passes must come after).
//
// It reports false when the rewrite is not available in the cheap form above, in which
// case r is returned unchanged and the caller must keep its existing behaviour. This is
// a normalization, never a semantic change: the returned value equals r.
func rationalizeAlgebraicDenominators(r *RationalFunc, field *DifferentialField) (*RationalFunc, bool) {
	if r == nil || r.IsZero() || field == nil || len(field.Extensions) == 0 {
		return r, true
	}
	if r.Den == nil || r.Den.IsOne() {
		return r, true
	}
	out := r
	for i := len(field.Extensions) - 1; i >= 0; i-- {
		ext := field.Extensions[i]
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
			continue
		}
		mod := normalizePolyOverFieldInput(ext.MinimalPoly)
		varName := ext.Var
		if varName == "" {
			varName = mod.Var
		}
		if varName == "" {
			return r, false
		}
		next, ok := rationalizeOneRadicalDenominator(out, mod, varName)
		if !ok {
			return r, false
		}
		out = next
	}
	return out, true
}

// rationalizeOneRadicalDenominator clears varName out of r's denominator when that
// denominator is a single power of varName and varName is a radical (m = y^q − g).
func rationalizeOneRadicalDenominator(r *RationalFunc, mod *PolyOverField, varName string) (*RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return r, true
	}
	if r.Den == nil || r.Den.IsOne() || !polyMVContainsVar(r.Den, varName) {
		return r, true
	}

	q, g, ok := radicalMinimalPolynomial(mod)
	if !ok {
		return r, false
	}
	// g must be a polynomial for the powering below to stay in the ring.
	if g.Den == nil || !g.Den.IsOne() || g.Num == nil || g.Num.IsZero() {
		return r, false
	}

	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil {
		return r, false
	}
	coeff, k, ok := singleAlgebraicPowerTerm(denPoly)
	if !ok || coeff == nil || coeff.IsZero() {
		return r, false
	}

	a, rem := k/q, k%q
	exp := a
	if rem > 0 {
		exp = a + 1
	}
	gPow, err := polyMVPowIntegralLimited(g.Num, exp, "rationalize algebraic denominator")
	if err != nil || gPow == nil || gPow.IsZero() {
		return r, false
	}

	// r = Num / (coeff · y^k), coeff = cNum/cDen.
	cNum, cDen := coeff.Num, coeff.Den
	if cNum == nil || cNum.IsZero() {
		return r, false
	}
	if cDen == nil {
		cDen = polyOne
	}

	newNum := r.Num.Mul(cDen)
	if rem > 0 {
		newNum = newNum.Mul(NewPolyMVTerm(varName, q-rem))
	}
	newDen := cNum.Mul(gPow)
	if newDen == nil || newDen.IsZero() {
		return r, false
	}
	if polyMVContainsVar(newDen, varName) {
		return r, false
	}

	out := NewRationalFunc(newNum, newDen)
	if out == nil {
		return r, false
	}
	return out, true
}

// radicalMinimalPolynomial reports (q, g, true) when mod is the binomial y^q − g, i.e.
// when the generator is a pure q-th root of g.
func radicalMinimalPolynomial(mod *PolyOverField) (int, *RationalFunc, bool) {
	if mod == nil || mod.Head == nil {
		return 0, nil, false
	}
	t := mod.Head
	if t.Next != nil || t.Exp < 2 {
		return 0, nil, false
	}
	if t.Coeff == nil || !t.Coeff.IsOne() {
		return 0, nil, false
	}
	if mod.Const == nil || mod.Const.IsZero() {
		return 0, nil, false
	}
	// mod = y^q + Const, so y^q = −Const.
	return t.Exp, mod.Const.Neg(), true
}

// singleAlgebraicPowerTerm reports (coeff, k, true) when p is exactly coeff·y^k with
// k > 0 and no constant term.
func singleAlgebraicPowerTerm(p *PolyOverField) (*RationalFunc, int, bool) {
	if p == nil || p.Head == nil {
		return nil, 0, false
	}
	if p.Const != nil && !p.Const.IsZero() {
		return nil, 0, false
	}
	t := p.Head
	if t.Next != nil || t.Exp <= 0 {
		return nil, 0, false
	}
	return t.Coeff, t.Exp, true
}
