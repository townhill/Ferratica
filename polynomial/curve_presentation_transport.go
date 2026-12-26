package polynomial

import (
	"fmt"
)

// curve_presentation_transport.go (Ferratica-kxyhr): a result computed in the second
// presentation K' = k(theta)(Y) (curve_presentation_plan.go), written in the generators of the tower
// it was asked in.
//
// The map is the inclusion K' -> K: Y and each new theta_j are replaced by the elements of K they
// were defined as (toSource), which planCurvePresentation verified to satisfy the relation and the
// derivation of the new field. It is a homomorphism of differential rings, so it carries the identity
//
//	D(G) + sum c_i * D(v_i)/v_i = f
//
// that the inner call certified in K' to the same identity among the images in K, and the image of
// the mapped integrand is the integrand (verify). The certificate therefore stays with the result.
// A unit goes to a unit, so every denominator and every argument of a logarithm that is defined in
// K' is defined in K. When K' is not a field (the relation of Y is reducible) the relation of the
// tower's own generator is reducible too, and the inner call saw what the caller's call would have:
// this stage builds no curve that is more degenerate than the one it was given.
//
// An error is "not transported", and the caller keeps what it had.

// transportResult writes res, computed in the second presentation, in the source's generators.
func (cp *curvePresentation) transportResult(res *IntegrationResult) (*IntegrationResult, error) {
	if res == nil {
		return nil, fmt.Errorf("curve presentation: no result to transport")
	}
	if len(res.ExpLogParts) > 0 || res.WorkingNum != nil || res.WorkingDen != nil || res.WorkingField != nil {
		return nil, fmt.Errorf("curve presentation: the result has parts this transport does not map")
	}
	out := *res
	if err := cp.transportRationalPart(res, &out); err != nil {
		return nil, err
	}
	out.LogParts = nil
	for _, lp := range res.LogParts {
		moved, err := cp.transportLogPart(lp)
		if err != nil {
			return nil, err
		}
		out.LogParts = append(out.LogParts, moved)
	}
	var err error
	if out.RealLogParts, err = cp.transportRealTerms(res.RealLogParts); err != nil {
		return nil, err
	}
	if out.ArctanParts, err = cp.transportRealTerms(res.ArctanParts); err != nil {
		return nil, err
	}
	if res.NonElementaryPart != nil {
		if out.NonElementaryPart, err = cp.sourceElement(res.NonElementaryPart); err != nil {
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

// sourceElement is toSource with the check that nothing of the new field is left.
func (cp *curvePresentation) sourceElement(r *RationalFunc) (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return rationalZero, nil
	}
	moved := cp.toSource(r).Simplify()
	if cp.mentionsNewSymbol(moved) {
		return nil, fmt.Errorf("curve presentation: a transported element still has a symbol of the second presentation")
	}
	return moved, nil
}

func (cp *curvePresentation) transportRationalPart(res, out *IntegrationResult) error {
	num, den := res.RationalPartNum, res.RationalPartDen
	if num == nil {
		num = NewPolyOverFieldZero()
	}
	if den == nil {
		den = NewPolyOverFieldConst(rationalOne)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return fmt.Errorf("curve presentation: rational part is not a fraction of polynomials: %w", err)
	}
	moved, err := cp.sourceElement(g)
	if err != nil {
		return err
	}
	if out.RationalPartNum, err = polyMVToPolyOverFieldByVar(moved.Num, cp.top.Var); err != nil {
		return fmt.Errorf("curve presentation: transported rational part: %w", err)
	}
	if out.RationalPartDen, err = polyMVToPolyOverFieldByVar(moved.Den, cp.top.Var); err != nil {
		return fmt.Errorf("curve presentation: transported rational part: %w", err)
	}
	return nil
}

// sourcePoly maps a polynomial over the new field, such as the argument of a logarithm, to a
// polynomial in the tower's generator y. One that has no symbol of the new field is returned as it is.
func (cp *curvePresentation) sourcePoly(p *PolyOverField) (*PolyOverField, error) {
	if p == nil {
		return nil, nil
	}
	mentions := false
	for _, s := range cp.newSymbols() {
		mentions = mentions || polyOverFieldDependsOnVar(p, s)
	}
	if !mentions {
		return p, nil
	}
	r, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		return nil, fmt.Errorf("curve presentation: a polynomial of the result is not a fraction of polynomials: %w", err)
	}
	moved, err := cp.sourceElement(r)
	if err != nil {
		return nil, err
	}
	if polyMVDependsOnVar(moved.Den, cp.top.Var) {
		return nil, fmt.Errorf("curve presentation: a transported polynomial has %s in its denominator", cp.top.Var)
	}
	num, err := polyMVToPolyOverFieldByVar(moved.Num, cp.top.Var)
	if err != nil {
		return nil, fmt.Errorf("curve presentation: transported polynomial: %w", err)
	}
	return num.DivByCoeff(NewRationalFunc(moved.Den, polyOne))
}

func (cp *curvePresentation) transportLogPart(lp LogPart) (LogPart, error) {
	if lp.HasAlgebraicCoeff() {
		return lp, fmt.Errorf("curve presentation: a log term has an algebraic-number coefficient")
	}
	// The coefficients are constants, and the roots of a root sum are scalars for the map.
	for _, c := range []*PolyOverField{lp.CoeffPoly, lp.RootCoeffPoly} {
		for _, s := range cp.newSymbols() {
			if c != nil && polyOverFieldDependsOnVar(c, s) {
				return lp, fmt.Errorf("curve presentation: a log coefficient involves a generator of the second presentation")
			}
		}
	}
	if lp.ArgPoly == nil {
		return lp, fmt.Errorf("curve presentation: a log term has no argument")
	}
	arg, err := cp.sourcePoly(lp.ArgPoly)
	if err != nil {
		return lp, err
	}
	lp.ArgPoly = arg
	return lp, nil
}

func (cp *curvePresentation) transportRealTerms(terms []*RealLogTerm) ([]*RealLogTerm, error) {
	if terms == nil {
		return nil, nil
	}
	out := make([]*RealLogTerm, 0, len(terms))
	for _, t := range terms {
		if t == nil {
			continue
		}
		if t.Coeff != nil && cp.mentionsNewSymbol(t.Coeff) {
			return nil, fmt.Errorf("curve presentation: a coefficient involves a generator of the second presentation")
		}
		if t.IsArcsin {
			// Its derivative has sqrt(1 - Arg^2), which is not an element of either field.
			return nil, fmt.Errorf("curve presentation: an arcsine term is not mapped")
		}
		if t.Arg == nil {
			return nil, fmt.Errorf("curve presentation: a logarithm or arctangent has no argument")
		}
		arg, err := cp.sourceElement(t.Arg)
		if err != nil {
			return nil, err
		}
		moved := *t
		moved.Arg = arg
		out = append(out, &moved)
	}
	return out, nil
}
