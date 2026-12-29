package polynomial

import (
	"fmt"
	"slices"
	"sort"
)

// tower_ring_check.go: an exact comparison of D(answer) with an integrand in the ring of a tower.
//
// Let L be the field of rational functions in the transcendental generators and the parameters, and
// R = L[y_1..y_m]/(P_1..P_m) the algebra of the tower's radicals. For an answer
//
//	G + sum_i c_i*log(v_i) + sum_j d_j*arctan(w_j),   c_i and d_j constant,
//
// the claim is D(G) + sum_i c_i*D(v_i)/v_i + sum_j d_j*D(w_j)/(1+w_j^2) - f = 0 in R. The left side E is
// formed with the formal derivation on fractions of polynomials. It is the image in R of that expression
// exactly when every denominator that occurs is a unit of R, so the denominators of G and f, both parts of
// every v_i, the denominator of every w_j and the numerator of 1+w_j^2 are PROVED invertible
// (nested_tower_unit.go). The reduced denominator of E divides a product of those
// units and of the denominators of the D(y_l), so E = 0 in R exactly when its numerator has normal form
// zero (nested_tower_ring.go: R is free over L on the monomials y^e, because every P_i is monic). The
// denominators of the D(t), t a logarithm, exponential or tangent above a radical, are not tested here: the
// builder divided by them in the tower, which is a field.
//
// Nothing here assumes that R is a field, and no element is inverted. The check only ever ADDS a
// certificate: a failure, or an answer outside its scope, leaves the result as it was.

// towerRingCheck is the ring of a tower with the derivation of its field.
type towerRingCheck struct {
	field *DifferentialField
	ring  *nestedTowerRing
	// admits reports whether a polynomial has only symbols the ring accounts for.
	admits func(p *PolyMV) bool
}

// isUnit reports whether the image of p in R is PROVED invertible. false is "not proved": it also covers
// a polynomial with symbols the check does not admit.
func (c *towerRingCheck) isUnit(p *PolyMV) bool {
	if p == nil || p.IsZero() || !c.admits(p) {
		return false
	}
	if c.ring.freeOfGens(p) {
		return true // a nonzero element of the field L
	}
	return c.ring.provedUnitPoly(p)
}

// derivationDescends proves that D is a derivation of R: the denominator of each D(y_i) is a proved unit
// and D maps the relation P_i to zero in R. D(P_i) is formed in the polynomial ring with the formal
// D(y_l); its denominator divides a product of those unit denominators and of denominators in L, so it is
// a unit and D(P_i) = 0 in R exactly when its numerator has normal form zero. The string is empty on
// success and names the failure otherwise.
func (c *towerRingCheck) derivationDescends(gens []*Extension, polys []*PolyOverField) string {
	D := c.field.DerivOp
	for i, g := range gens {
		d := D.VarDeriv[g.Var]
		if d == nil {
			return fmt.Sprintf("the derivation is not defined on %s", g.Var)
		}
		if !c.isUnit(d.Den) {
			return fmt.Sprintf("the denominator of D(%s) is not a unit of the tower ring", g.Var)
		}
		rel, err := polyOverFieldToRationalFuncMultivariate(polys[i])
		if err != nil {
			return fmt.Sprintf("the minimal polynomial of %s could not be read as a fraction: %v", g.Var, err)
		}
		if !towerElemIsZero(c.ring.fromPolyMV(D.DerivRationalFunc(rel).Num)) {
			return fmt.Sprintf("the derivation of the tower does not respect the relation of %s", g.Var)
		}
	}
	return ""
}

// verify reports whether res is proved to be an antiderivative of fNum/fDen in the tower ring. why names
// what stopped a check that did not pass.
func (c *towerRingCheck) verify(res *IntegrationResult, fNum, fDen *PolyOverField) (ok bool, why string) {
	if res == nil || !res.IsElementary {
		return false, "the result is not an elementary antiderivative"
	}
	if _, printedAsText := ExtractHyperbolicResult(res); printedAsText || len(res.ExpLogParts) > 0 {
		return false, "the result has terms other than a rational part, logarithms and arctangents"
	}
	D := c.field.DerivOp
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return false, "the integrand is not a fraction of polynomials"
	}
	num, den := res.RationalPartNum, res.RationalPartDen
	if num == nil {
		num = NewPolyOverFieldZero()
	}
	if den == nil {
		den = NewPolyOverFieldConst(rationalOne)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return false, "the rational part is not a fraction of polynomials"
	}
	if !c.isUnit(f.Den) || !c.isUnit(g.Den) {
		return false, "a denominator of the integrand or of the rational part is not a proved unit of the tower ring"
	}
	e := D.DerivRationalFunc(g).Sub(f)
	terms, rootSums, why := c.constantTerms(res)
	if why != "" {
		return false, why
	}
	for _, term := range terms {
		over, refusal := term.arg, "a logarithm's argument is not a proved unit of the tower ring" // D(log v) = D(v)/v
		if term.arctan {                                                                           // D(arctan w) = D(w)/(1+w^2)
			over, refusal = rationalOne.Add(term.arg.Mul(term.arg)), "1 plus the square of an arctangent's argument is not a proved unit of the tower ring"
		}
		if !c.isUnit(term.arg.Den) || !c.isUnit(over.Num) || !c.isUnit(over.Den) {
			return false, refusal
		}
		e = e.Add(term.coeff.Mul(D.DerivRationalFunc(term.arg)).Div(over))
	}
	if !c.admits(e.Num) || !c.admits(e.Den) {
		return false, "the difference involves a symbol outside the tower"
	}
	difference := towerRingFraction{num: c.ring.fromPolyMV(e.Num), den: c.ring.fromPolyMV(e.Den)}
	for _, lp := range rootSums {
		term, why := c.rootSum(lp)
		if why != "" {
			return false, why
		}
		difference = c.ring.addFractions(difference, term)
	}
	if !towerElemIsZero(difference.num) {
		return false, "the derivative of the result differs from the integrand in the tower ring"
	}
	return true, ""
}

// isRootSum reports whether lp is a sum over the roots of its CoeffPoly.
func isRootSum(lp LogPart) bool { return lp.CoeffPoly != nil && lp.CoeffPoly.Degree() > 0 }

// towerRingTerm is coeff*log(arg), or coeff*arctan(arg).
type towerRingTerm struct {
	coeff, arg *RationalFunc
	arctan     bool
}

// constantTerms lists the logarithms and arctangents of res, each with a constant of the tower as its
// coefficient, and apart from them its root sums (tower_ring_root_sum.go). The three lists of a result are disjoint (VerifyIntegrationResult, step 5). The formatter
// prints a real term by the list it is in, so a term whose flag says otherwise is refused.
func (c *towerRingCheck) constantTerms(res *IntegrationResult) (terms []towerRingTerm, rootSums []LogPart, why string) {
	for _, lp := range res.LogParts {
		if isRootSum(lp) {
			rootSums = append(rootSums, lp)
			continue
		}
		if lp.IsArctan || lp.HasAlgebraicCoeff() || lp.RootCoeffPoly != nil || lp.CoeffPoly == nil {
			return nil, nil, "a logarithmic term is an arctangent or has an algebraic number as its coefficient, which this check does not cover"
		}
		v, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
		if err != nil {
			return nil, nil, "a logarithm's argument is not a fraction of polynomials"
		}
		terms = append(terms, towerRingTerm{coeff: coeffAtPolyOverField(lp.CoeffPoly, 0), arg: v})
	}
	for i, list := range [][]*RealLogTerm{res.RealLogParts, res.ArctanParts} {
		for _, term := range list {
			if term == nil || term.Coeff == nil || term.IsArcsin || term.IsArctan != (i == 1) {
				return nil, nil, "a term is neither a logarithm nor an arctangent"
			}
			terms = append(terms, towerRingTerm{coeff: term.Coeff, arg: term.Arg, arctan: term.IsArctan})
		}
	}
	for _, term := range terms {
		if term.arg == nil || term.arg.IsZero() {
			return nil, nil, "the argument of a logarithm or arctangent is zero"
		}
		if !c.ring.freeOfGens(term.coeff.Num) || !c.ring.freeOfGens(term.coeff.Den) || !c.isUnit(term.coeff.Den) ||
			!c.field.DerivOp.DerivRationalFunc(term.coeff).IsZero() {
			return nil, nil, "a coefficient is not a constant"
		}
	}
	return terms, rootSums, ""
}

// newTowerRing builds R from the radicals gens, in tower order, with their monic minimal polynomials. The
// string is empty on success.
func newTowerRing(gens []*Extension, polys []*PolyOverField) (*nestedTowerRing, string) {
	r := newNestedTowerRing()
	for i, g := range gens {
		n := polys[i].Degree()
		rule := make([]towerElem, n)
		for j := 0; j < n; j++ {
			// P_i = y^n + sum_j c_j*y^j is the rule y^n = sum_j (-c_j)*y^j.
			e, err := r.fromRationalFunc(coeffAtPolyOverField(polys[i], j).Neg())
			if err != nil {
				return nil, fmt.Sprintf("the minimal polynomial of %s has no normal form in the tower: %v", g.Var, err)
			}
			rule[j] = e
		}
		if err := r.adjoin(g.Var, n, rule); err != nil {
			return nil, err.Error()
		}
	}
	return r, ""
}

// newMixedTowerRingCheck is the check for a tower that has both radicals and transcendental generators
// (Ferratica-zm7jq). VerifyIntegrationResult skips every field with a radical, so on such a tower
// a correct answer of the exact core came back with no certificate and the request ended "unsupported"
// with the right antiderivative printed: sqrt(x^2+1)*x^(1/3)*log(x^2+1) is one.
//
// SCOPE. A purely algebraic tower is not taken: the algebraic core certifies those itself, by routes that
// also decide which of several forms is shown. A field without a radical is taken for a result with a root sum
// (withRootSum), which VerifyIntegrationResult skips when its coefficients carry parameters. The rank of R is bounded by nestedTowerMaxDegree, the
// bound of the nested towers. The symbols admitted are the generators, x, and constants that are
// indeterminates at their values (ParameterRegistry.IndeterminatesAtTheirValues): a denominator that is a
// nonzero polynomial in log(2) and log(4) could be zero. The imaginary unit and algebraic constants are
// not symbols of L and are declined.
func newMixedTowerRingCheck(field *DifferentialField, withRootSum bool) (*towerRingCheck, string) {
	if field == nil || field.DerivOp == nil {
		return nil, "no field"
	}
	if field.HasAlgebraicConstants() {
		return nil, "the constant field is algebraic"
	}
	gens, polys, rank, transcendental := []*Extension(nil), []*PolyOverField(nil), 1, false
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type != ExtensionAlgebraic {
			transcendental = true
			continue
		}
		if ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 1 || ext.MinimalPoly.Var != ext.Var {
			return nil, fmt.Sprintf("the minimal polynomial of %s is not a polynomial in it", ext.Var)
		}
		lead := ext.MinimalPoly.LeadingCoeff()
		if lead == nil || !lead.IsOne() {
			return nil, fmt.Sprintf("the minimal polynomial of %s is not monic", ext.Var)
		}
		if rank *= ext.MinimalPoly.Degree(); rank > nestedTowerMaxDegree {
			return nil, fmt.Sprintf("the tower's radicals have rank above %d", nestedTowerMaxDegree)
		}
		gens, polys = append(gens, ext), append(polys, ext.MinimalPoly)
	}
	if len(gens) == 0 && !withRootSum || len(gens) > 0 && !transcendental {
		return nil, "the tower does not mix radicals with transcendental generators"
	}
	ring, why := newTowerRing(gens, polys)
	if why != "" {
		return nil, why
	}
	c := &towerRingCheck{field: field, ring: ring, admits: func(p *PolyMV) bool { return fieldAccountsForSymbols(field, p) }}
	return c, c.derivationDescends(gens, polys)
}

// fieldAccountsForSymbols reports whether every symbol of p is the base variable, a generator of field, or
// a constant that is an indeterminate at its value.
func fieldAccountsForSymbols(field *DifferentialField, p *PolyMV) bool {
	var constants []string
	generators := constantGenerators(field, field.DerivOp)
	for v := range collectAllVariablesPolyMV(p) {
		if generators[v] != nil {
			constants = append(constants, v)
			continue
		}
		if v == field.BaseVar || field.GetExtension(v) != nil {
			continue
		}
		if d := field.DerivOp.VarDeriv[v]; d != nil && !d.IsZero() {
			return false
		}
		constants = append(constants, v)
	}
	sort.Strings(constants)
	return field.indeterminatesAtTheirValues(constants)
}

// verifyInMixedTower is the exact check of an elementary result of the core on a tower that mixes radicals
// with transcendental generators, and of one with a root sum on a tower without radicals. nil means that it
// certified nothing.
func verifyInMixedTower(result *IntegrationResult, fNum, fDen *PolyOverField, field *DifferentialField) (*VerificationResult, string) {
	if result == nil || !result.IsElementary {
		return nil, "the result is not an elementary antiderivative"
	}
	check, why := newMixedTowerRingCheck(field, slices.ContainsFunc(result.LogParts, isRootSum))
	if why != "" {
		return nil, why
	}
	if ok, why := check.verify(result, fNum, fDen); !ok {
		return nil, why
	}
	return newVerified("D(result) = integrand in the tower ring: exact ring operations modulo the radicals' defining equations, every denominator proved invertible"), ""
}
