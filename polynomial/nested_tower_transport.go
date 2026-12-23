package polynomial

import (
	"fmt"
)

// nested_tower_transport.go (Ferratica-6nbz4): the two maps of the nested-tower
// re-presentation (nested_tower_representation.go) on integrands and on results.
//
//	tower -> curve:  psi, a polynomial in y_1..y_m to its normal form in R and then through M^-1;
//	curve -> tower:  phi, a polynomial in Y reduced modulo F and then through M.
//
// Both are the mutually inverse ring isomorphisms the representation verified, applied to numerators
// and denominators separately. A denominator that involves the algebraic generator is accepted only
// when it is proved a unit (isTowerUnit, curveUnit), so a fraction is never formed over a zero divisor,
// whether or not the tower is a field.
//
// The ARGUMENT of a logarithm must be a unit as well (curveLogArgumentDefined). When the tower is a
// product of fields, a zero divisor vanishes identically on a component, and its logarithm is not a
// function there: log(y3 - x - y2) on the reducible control y3^2 = (x + y2)^2 is log(0) where
// y3 = x + y2. The formal identity D(log v) = D(v)/v needs v invertible, so a result with such a term
// is refused, not transported. On a tower that is a field every nonzero argument is a unit and the
// proof costs one inverse over Q.
//
// The answer comes back in the input's OWN generators: phi(Y) is the combination of y_1..y_m the
// representation chose, and an element of R is written in the monomial basis y_1^e_1...y_m^e_m. No
// radical is merged, split or extracted (CLAUDE.md §2, Corless-Jeffrey: that would need K = 0), so the
// result denotes the same function of the same radicals the integrand names.

// towerToCurvePoly is psi on a polynomial: its image as a polynomial in Y of degree below N. Symbols
// that are not tower generators are scalars of the coefficient field and are carried along.
func (rep *nestedTowerRepresentation) towerToCurvePoly(p *PolyMV) *PolyOverField {
	return polyOverFieldFromCoeffs(rep.curveVar, rowTimesMatrix(rep.tower.fromPolyMV(p), rep.toCurve))
}

// curveIntegrand maps the wrapper's integrand fNum/fDen to the curve.
func (rep *nestedTowerRepresentation) curveIntegrand(fNum, fDen *PolyOverField) (num, den *PolyOverField, err error) {
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nil, nil, fmt.Errorf("nested tower: integrand is not a fraction of polynomials: %w", err)
	}
	if rationalFuncDependsOnVar(f, rep.curveVar) {
		return nil, nil, fmt.Errorf("nested tower: the integrand already uses the symbol %s chosen for the curve", rep.curveVar)
	}
	num, den = rep.towerToCurvePoly(f.Num), rep.towerToCurvePoly(f.Den)
	if den.IsZero() {
		return nil, nil, fmt.Errorf("nested tower: the denominator of the integrand is zero in the tower")
	}
	return num, den, nil
}

// curveToTowerElem is phi on a polynomial in the curve's symbols: reduction modulo F (by the curve
// ring's multiplication), then the matrix M.
func (rep *nestedTowerRepresentation) curveToTowerElem(p *PolyMV) (towerElem, error) {
	if !rep.tower.freeOfGens(p) {
		return nil, fmt.Errorf("nested tower: a curve polynomial involves a generator of the tower")
	}
	pof, err := polyMVToPolyOverFieldByVar(p, rep.curveVar)
	if err != nil {
		return nil, fmt.Errorf("nested tower: curve polynomial is not a polynomial in %s: %w", rep.curveVar, err)
	}
	return towerElem(rowTimesMatrix(rep.curvePolyElem(pof), rep.toTower)), nil
}

// curveUnit reports whether a polynomial in the curve's symbols is PROVED invertible modulo F.
func (rep *nestedTowerRepresentation) curveUnit(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if !polyMVDependsOnVar(p, rep.curveVar) {
		return true // a nonzero scalar
	}
	if !rep.tower.freeOfGens(p) {
		return false // a tower generator is not a symbol of the curve
	}
	return rep.curve.provedUnitPoly(p)
}

// curveToTowerRational is phi on a fraction of curve polynomials. The denominator must be a unit.
func (rep *nestedTowerRepresentation) curveToTowerRational(r *RationalFunc) (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return rationalZero, nil
	}
	if !rationalFuncDependsOnVar(r, rep.curveVar) {
		return r, nil // an element of the common coefficient field
	}
	if !rep.curveUnit(r.Den) {
		return nil, fmt.Errorf("nested tower: a denominator is not invertible modulo F")
	}
	num, err := rep.curveToTowerElem(r.Num)
	if err != nil {
		return nil, err
	}
	den, err := rep.curveToTowerElem(r.Den)
	if err != nil {
		return nil, err
	}
	return rep.tower.toRationalFunc(num).Div(rep.tower.toRationalFunc(den)), nil
}

// curveToTowerPoly is phi on a polynomial in Y over the coefficient field, returned as a polynomial in
// the tower's top generator whose coefficients are polynomials in the generators below it.
func (rep *nestedTowerRepresentation) curveToTowerPoly(p *PolyOverField) (*PolyOverField, error) {
	if p == nil {
		return nil, nil
	}
	if !polyOverFieldDependsOnVar(p, rep.curveVar) {
		return p, nil
	}
	r, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		return nil, fmt.Errorf("nested tower: curve polynomial is not a fraction of polynomials: %w", err)
	}
	if polyMVDependsOnVar(r.Den, rep.curveVar) {
		return nil, fmt.Errorf("nested tower: a coefficient of a curve polynomial has %s in its denominator", rep.curveVar)
	}
	e, err := rep.curveToTowerElem(r.Num)
	if err != nil {
		return nil, err
	}
	return rep.tower.toPolyOverField(towerElemScale(e, NewRationalFunc(polyOne, r.Den))), nil
}

// transportResult maps a result computed on the curve back to the tower. An elementary result keeps
// its function-field certificate: the certificate is the identity D(G) + sum c_i*D(v_i)/v_i = f in
// C = k(theta)[Y]/(F), and phi is a ring isomorphism onto the tower that commutes with D (file comment
// of nested_tower_representation.go: verifyIsomorphism, checkSquarefree, checkDerivationDescends), so
// phi of both sides is the same identity among the transported terms and the transported integrand.
// Root-sum variables in log coefficients and arguments are scalars for phi. An error means "not
// transported"; the caller then treats the curve's outcome as not handled.
func (rep *nestedTowerRepresentation) transportResult(res *IntegrationResult) (*IntegrationResult, error) {
	if res == nil {
		return nil, fmt.Errorf("nested tower: no result to transport")
	}
	if len(res.ExpLogParts) > 0 || res.WorkingNum != nil || res.WorkingDen != nil || res.WorkingField != nil {
		return nil, fmt.Errorf("nested tower: the curve result has parts this transport does not map")
	}
	out := *res
	if err := rep.transportRationalPart(res, &out); err != nil {
		return nil, err
	}
	out.LogParts = nil
	for _, lp := range res.LogParts {
		moved, err := rep.transportLogPart(lp)
		if err != nil {
			return nil, err
		}
		out.LogParts = append(out.LogParts, moved)
	}
	var err error
	if out.RealLogParts, err = rep.transportRealTerms(res.RealLogParts); err != nil {
		return nil, err
	}
	if out.ArctanParts, err = rep.transportRealTerms(res.ArctanParts); err != nil {
		return nil, err
	}
	if res.NonElementaryPart != nil {
		if out.NonElementaryPart, err = rep.curveToTowerRational(res.NonElementaryPart); err != nil {
			return nil, err
		}
	}
	if res.VarSubstitutions != nil {
		out.VarSubstitutions = make(map[string]string, len(res.VarSubstitutions))
		for k, v := range res.VarSubstitutions {
			out.VarSubstitutions[k] = v
		}
	}
	return &out, nil
}

func (rep *nestedTowerRepresentation) transportRationalPart(res, out *IntegrationResult) error {
	top := rep.topVar()
	num, den := res.RationalPartNum, res.RationalPartDen
	if num == nil {
		num = NewPolyOverFieldZero()
	}
	if den == nil {
		den = NewPolyOverFieldConst(rationalOne)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return fmt.Errorf("nested tower: rational part is not a fraction of polynomials: %w", err)
	}
	moved, err := rep.curveToTowerRational(g)
	if err != nil {
		return err
	}
	if out.RationalPartNum, err = polyMVToPolyOverFieldByVar(moved.Num, top); err != nil {
		return fmt.Errorf("nested tower: transported rational part: %w", err)
	}
	if out.RationalPartDen, err = polyMVToPolyOverFieldByVar(moved.Den, top); err != nil {
		return fmt.Errorf("nested tower: transported rational part: %w", err)
	}
	return nil
}

func (rep *nestedTowerRepresentation) transportLogPart(lp LogPart) (LogPart, error) {
	if lp.HasAlgebraicCoeff() {
		return lp, fmt.Errorf("nested tower: a log term has an algebraic-number coefficient")
	}
	for _, c := range []*PolyOverField{lp.CoeffPoly, lp.RootCoeffPoly} {
		if c != nil && polyOverFieldDependsOnVar(c, rep.curveVar) {
			return lp, fmt.Errorf("nested tower: a log coefficient involves the curve generator")
		}
	}
	if lp.ArgPoly == nil {
		return lp, fmt.Errorf("nested tower: a log term has no argument")
	}
	// A root sum is taken over the roots of CoeffPoly, which occur in the argument: the unit proof
	// is then made with that root adjoined (withRootOf), so it holds at every root.
	ring := rep.curve
	if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() >= 1 {
		var ok bool
		if ring, ok = rep.curve.withRootOf(lp.CoeffPoly); !ok {
			return lp, fmt.Errorf("nested tower: the polynomial of a root sum is not a polynomial over the coefficient field")
		}
	}
	v, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
	if err != nil {
		return lp, fmt.Errorf("nested tower: a log argument is not a fraction of polynomials: %w", err)
	}
	if !rep.curveLogArgumentDefined(ring, v, lp.IsArctan) {
		return lp, fmt.Errorf("nested tower: the argument of a logarithm or arctangent is not proved invertible modulo F")
	}
	arg, err := rep.curveToTowerPoly(lp.ArgPoly)
	if err != nil {
		return lp, err
	}
	lp.ArgPoly = arg
	return lp, nil
}

// curveLogArgumentDefined reports whether c*log(v), or c*arctan(v) when isArctan, is PROVED to have
// the derivative the formal rule gives in the ring: D(v)/v needs the numerator and the denominator of
// v to be units, and D(v)/(1 + v^2) needs the denominator and num^2 + den^2 to be. ring is the curve
// ring, with the root of a root sum adjoined where there is one. false is "not proved".
func (rep *nestedTowerRepresentation) curveLogArgumentDefined(ring *nestedTowerRing, v *RationalFunc, isArctan bool) bool {
	unit := func(p *PolyMV) bool {
		if p == nil || p.IsZero() || !rep.tower.freeOfGens(p) {
			return false // zero, or a tower generator, which is not a symbol of the curve
		}
		if ring.freeOfGens(p) {
			return true // a nonzero element of the coefficient field
		}
		return ring.provedUnitPoly(p)
	}
	if v == nil || !unit(v.Den) {
		return false
	}
	if isArctan {
		return unit(v.Num.Mul(v.Num).Add(v.Den.Mul(v.Den)))
	}
	return unit(v.Num)
}

func (rep *nestedTowerRepresentation) transportRealTerms(terms []*RealLogTerm) ([]*RealLogTerm, error) {
	if terms == nil {
		return nil, nil
	}
	out := make([]*RealLogTerm, 0, len(terms))
	for _, t := range terms {
		if t == nil {
			continue
		}
		if rationalFuncDependsOnVar(t.Coeff, rep.curveVar) {
			return nil, fmt.Errorf("nested tower: a coefficient involves the curve generator")
		}
		if t.IsArcsin {
			// Its derivative has sqrt(1 - Arg^2), an element this ring does not have.
			return nil, fmt.Errorf("nested tower: an arcsine term is not mapped")
		}
		if !rep.curveLogArgumentDefined(rep.curve, t.Arg, t.IsArctan) {
			return nil, fmt.Errorf("nested tower: the argument of a logarithm or arctangent is not proved invertible modulo F")
		}
		arg, err := rep.curveToTowerRational(t.Arg)
		if err != nil {
			return nil, err
		}
		moved := *t
		moved.Arg = arg
		out = append(out, &moved)
	}
	return out, nil
}
