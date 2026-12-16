package polynomial

// Galois descent of an algebraic integrand over the imaginary unit (Ferratica-sat8k).
//
// THE DEFECT. The algebraic core integrates f in K(x)(y), y^2 = a(x), K = Q(params)(i), while much
// of its arithmetic treats i as a FREE symbol, so it computes on a "lift" in which i is
// transcendental. Over K a pole such as (u-i)^6 sits at one branch point with residue 0; in the lift
// the expanded sextic is squarefree with spurious places, and the integration takes minutes
// (HANG_INVESTIGATION_Tuesday.md, sections 5 and 8).
//
// THE THEOREM (Trager, Appendix A.1, printed pp.289-290; the repository already uses it for the
// y-degree split, algebraic/y_degree_component_split.go). Let F be a differential field, r a radical
// over F of degree n with r^n in F, and omega a primitive n-th root of unity in F. Then
// sigma(r) = omega*r is a differential automorphism of F(r) over F, T_j = (1/n) sum_k sigma^k /
// omega^(jk) are projections, and g = sum_j g_j r^j is integrable in finite terms iff each g_j r^j
// is, the rational part of the integral of g_j r^j being v_j r^j. Apply it with F = k(x, y) (the
// i-FREE function field, k = Q(params)), r = i, n = 2, omega = -1: T_0 = (1+sigma)/2 and
// T_1 = (1-sigma)/2 pick out f0 and f1 in f = f0 + i*f1. The hypothesis is that i has degree 2 over
// F, i.e. i is not in k(x, y), which holds iff y^2 - a stays irreducible over K(x); the caller
// (algebraic/imaginary_conjugate_descent.go) verifies it. Consequences: f is elementary iff f0 and
// f1 both are; a PROOF that f0 (or f1) has no elementary integral is a proof for f; and when both are
// elementary, int f = int f0 + i * int f1.
//
// THE SPLIT of one coefficient c in K(x): reduce c modulo i^2+1, write c = (N0 + i*N1)/(D0 + i*D1)
// with N0, N1, D0, D1 free of i. Then Re c = (N0*D0 + N1*D1)/(D0^2 + D1^2) and Im c = (N1*D0 -
// N0*D1)/(D0^2 + D1^2) (the same formula as integrate_imaginary_unit_conjugate_split.go, which does
// it at the AST level). D0^2 + D1^2 = 0 means c is undefined over K: decline. Every coefficient is
// certified by Re + i*Im - c = 0 modulo i^2+1.
//
// SCOPE. The only algebraic constant of the field is i (i^2+1). The denominator is g*y^k with g free
// of the generator y, as in NormalizeIntegrandOverImaginaryUnit, whose decomposition this reuses.
// Declining is not a proof: every refusal here is "not handled", never a verdict. The combination
// reports a verdict only when it is decisive (both parts elementary, or one part carries a proof).

import (
	"fmt"
)

// ImaginaryUnitSplit is f = f0 + i*f1 with f0, f1 free of the imaginary unit. Each part is the
// fraction PartNum/PartDen, both PolyOverFields in the algebraic generator; a part that is zero has
// a zero numerator.
type ImaginaryUnitSplit struct {
	RealNum, RealDen *PolyOverField
	ImagNum, ImagDen *PolyOverField
	// Unit is the imaginary unit as a rational function (a variable of the constant field).
	Unit *RationalFunc
}

// FieldWithoutImaginaryUnit returns a copy of field whose constant field is Q(params): no algebraic
// constants. It is the field over which the real and imaginary parts of an integrand are
// integrated. The copy keeps the request-local state (routeWork, steps) of field; it is never a
// top-level request.
func FieldWithoutImaginaryUnit(field *DifferentialField) *DifferentialField {
	if field == nil {
		return nil
	}
	out := cloneDifferentialField(field)
	out.ConstField = nil
	out.CanonicalConstantArithmetic = false
	out.TopLevelRequest = false
	return out
}

// imaginaryUnitOnlyConstant returns the variable name of the imaginary unit when it is the ONLY
// algebraic constant of field.
func imaginaryUnitOnlyConstant(field *DifferentialField) (string, bool) {
	if field == nil || field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		return "", false
	}
	ac := field.ConstField.AlgebraicConstants[0]
	if ac == nil || ac.MinimalPoly == nil || !polyMVIsXSquaredPlusOne(ac.MinimalPoly) {
		return "", false
	}
	v := algebraicConstantVariable(ac)
	return v, v != ""
}

// splitCoefficientOverImaginaryUnit returns Re c and Im c for c in K(x), certified.
func splitCoefficientOverImaginaryUnit(c *RationalFunc, ivar string, field *DifferentialField) (re, im *RationalFunc, ok bool) {
	if c == nil || c.IsZero() {
		return NewRationalZero(), NewRationalZero(), true
	}
	reduced, _, err := reduceCoefficientOverConstantField(c, field)
	if err != nil || reduced == nil || reduced.Den == nil || reduced.Den.IsZero() {
		return nil, nil, false
	}
	if reduced.IsZero() {
		return NewRationalZero(), NewRationalZero(), true
	}
	n0, n1, okN := imaginaryComponents(reduced.Num, ivar)
	d0, d1, okD := imaginaryComponents(reduced.Den, ivar)
	if !okN || !okD {
		return nil, nil, false
	}
	norm := d0.Mul(d0).Add(d1.Mul(d1))
	if norm.IsZero() {
		return nil, nil, false // c is undefined over K
	}
	re = NewRationalFunc(n0.Mul(d0).Add(n1.Mul(d1)), norm).Simplify()
	im = NewRationalFunc(n1.Mul(d0).Sub(n0.Mul(d1)), norm).Simplify()
	unit := NewRationalFunc(NewPolyVar(ivar), polyOne)
	if certifyEqualOverConstantField(re.Add(im.Mul(unit)), c, field) != nil {
		return nil, nil, false
	}
	return re, im, true
}

// imaginaryComponents writes p (already reduced modulo i^2+1) as p0 + i*p1 with p0, p1 free of i.
func imaginaryComponents(p *PolyMV, ivar string) (p0, p1 *PolyMV, ok bool) {
	if p == nil || p.IsZero() {
		return polyZero, polyZero, true
	}
	if !polyHasVariable(p, ivar) {
		return p, polyZero, true
	}
	coeffs, deg, ok := polyMVCoeffsByVar(p, ivar)
	if !ok || deg > 1 {
		return nil, nil, false
	}
	p0 = coeffs[0]
	p1 = polyZero
	if deg == 1 {
		p1 = coeffs[1]
	}
	return p0, p1, true
}

// imaginaryIntegrandTerm is one summand c * y^exp of the numerator.
type imaginaryIntegrandTerm struct {
	exp int
	c   *RationalFunc
}

// decomposeIntegrandByGenerator writes fNum/fDen = sum_j c_j y^(j-k) with a y-free coefficient
// field element c_j (denominator g*y^k), returning the terms (c_j = n_j/g) and k. It declines on any
// other y-dependent denominator, exactly as NormalizeIntegrandOverImaginaryUnit does.
func decomposeIntegrandByGenerator(fNum, fDen *PolyOverField, extVar string) (terms []imaginaryIntegrandTerm, denExp int, ok bool) {
	whole, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || whole == nil || whole.IsZero() || whole.Num == nil || whole.Den == nil {
		return nil, 0, false
	}
	denGen := NewRationalFunc(whole.Den, polyOne)
	if polyHasVariable(whole.Den, extVar) {
		denPoly, dErr := polyMVToPolyOverFieldByVar(whole.Den, extVar)
		if dErr != nil || denPoly == nil || denPoly.Head == nil || denPoly.Head.Next != nil ||
			(denPoly.Const != nil && !denPoly.Const.IsZero()) ||
			denPoly.Head.Coeff == nil || denPoly.Head.Coeff.IsZero() {
			return nil, 0, false
		}
		denExp = denPoly.Head.Exp
		denGen = denPoly.Head.Coeff
	}
	numPoly, err := polyMVToPolyOverFieldByVar(whole.Num, extVar)
	if err != nil || numPoly == nil || numPoly.IsZero() {
		return nil, 0, false
	}
	add := func(exp int, c *RationalFunc) {
		if c != nil && !c.IsZero() {
			terms = append(terms, imaginaryIntegrandTerm{exp, NewRationalFunc(c.Num.Mul(denGen.Den), c.Den.Mul(denGen.Num))})
		}
	}
	add(0, numPoly.Const)
	for t := numPoly.Head; t != nil; t = t.Next {
		add(t.Exp, t.Coeff)
	}
	return terms, denExp, len(terms) > 0
}

// SplitIntegrandOverImaginaryUnit writes the algebraic integrand fNum/fDen (a function of the
// generator extVar over K(baseVar), K = Q(params)(i)) as f0 + i*f1 with f0, f1 free of i. It is
// applicable only when the imaginary unit is the field's sole algebraic constant, the integrand
// mentions it, and every coefficient splits with a certified identity; otherwise ok = false and
// nothing is decided. See the header for the theorem that makes the parts integrable separately.
func SplitIntegrandOverImaginaryUnit(
	fNum, fDen *PolyOverField,
	extVar, baseVar string,
	field *DifferentialField,
) (*ImaginaryUnitSplit, bool) {
	ivar, only := imaginaryUnitOnlyConstant(field)
	if !only || fNum == nil || fDen == nil || fNum.IsZero() || fDen.IsZero() || extVar == "" || baseVar == "" {
		return nil, false
	}
	terms, denExp, ok := decomposeIntegrandByGenerator(fNum, fDen, extVar)
	if !ok {
		return nil, false
	}
	mentions := map[string]bool{ivar: true}
	reSum, imSum := NewPolyOverFieldZero(), NewPolyOverFieldZero()
	sawUnit := false
	for _, tm := range terms {
		if polyMVMentionsAny(tm.c.Num, mentions) || polyMVMentionsAny(tm.c.Den, mentions) {
			sawUnit = true
		}
		re, im, okC := splitCoefficientOverImaginaryUnit(tm.c, ivar, field)
		if !okC {
			return nil, false
		}
		reSum = reSum.Add(imaginaryTermPoly(extVar, re, tm.exp))
		imSum = imSum.Add(imaginaryTermPoly(extVar, im, tm.exp))
	}
	if !sawUnit || (reSum.IsZero() && imSum.IsZero()) {
		return nil, false
	}
	den := NewPolyOverFieldConst(NewRationalOne())
	if denExp > 0 {
		den = NewPolyOverFieldMonomial(extVar, NewRationalOne(), denExp)
	}
	return &ImaginaryUnitSplit{
		RealNum: reSum, RealDen: den,
		ImagNum: imSum, ImagDen: den,
		Unit: NewRationalFunc(NewPolyVar(ivar), polyOne),
	}, true
}

func imaginaryTermPoly(extVar string, c *RationalFunc, exp int) *PolyOverField {
	if c == nil || c.IsZero() {
		return NewPolyOverFieldZero()
	}
	if exp == 0 {
		return NewPolyOverFieldConst(c)
	}
	return NewPolyOverFieldMonomial(extVar, c, exp)
}

// scaleIntegrationResultByUnit returns a copy of r multiplied by the constant unit. It declines
// (ok = false) on parts whose meaning it does not know how to scale: algebraic-number coefficients
// and exponential log parts.
func scaleIntegrationResultByUnit(r *IntegrationResult, unit *RationalFunc) (*IntegrationResult, bool) {
	if r == nil || len(r.ExpLogParts) > 0 {
		return nil, false
	}
	out := *r
	unitPoly := NewPolyOverFieldConst(unit)
	if r.RationalPartNum != nil && !r.RationalPartNum.IsZero() {
		out.RationalPartNum = r.RationalPartNum.Mul(unitPoly)
	}
	out.LogParts = make([]LogPart, 0, len(r.LogParts))
	for _, lp := range r.LogParts {
		scaled, ok := scaleLogPartByUnit(lp, unitPoly)
		if !ok {
			return nil, false
		}
		out.LogParts = append(out.LogParts, scaled)
	}
	out.RealLogParts = scaleRealLogTerms(r.RealLogParts, unit)
	out.ArctanParts = scaleRealLogTerms(r.ArctanParts, unit)
	if r.NonElementaryPart != nil {
		out.NonElementaryPart = r.NonElementaryPart.Mul(unit).Simplify()
	}
	return &out, true
}

// scaleLogPartByUnit multiplies the coefficient c(z) of a RootSum log part by the unit: the new
// RootCoeffPoly is unit*c(z), with c(z) = z when RootCoeffPoly is nil. The display-only flags that
// assume a kappa*z coefficient are cleared.
func scaleLogPartByUnit(lp LogPart, unitPoly *PolyOverField) (LogPart, bool) {
	if lp.AlgebraicCoeff != nil || lp.CoeffPoly == nil || lp.CoeffPoly.Var == "" {
		return LogPart{}, false
	}
	base := lp.RootCoeffPoly
	if base == nil {
		base = NewPolyOverFieldVar(lp.CoeffPoly.Var)
	}
	lp.RootCoeffPoly = base.Mul(unitPoly)
	lp.ExplicitQuadratic = false
	lp.ExplicitRootPair = false
	lp.ExplicitRootPairConstantNorm = false
	return lp, true
}

func scaleRealLogTerms(terms []*RealLogTerm, unit *RationalFunc) []*RealLogTerm {
	if len(terms) == 0 {
		return nil
	}
	out := make([]*RealLogTerm, len(terms))
	for i, t := range terms {
		c := *t
		c.Coeff = t.Coeff.Mul(unit)
		out[i] = &c
	}
	return out
}

// CombineImaginaryUnitParts assembles the integral of f = f0 + i*f1 from the results for f0 (re)
// and f1 (im); a nil result stands for a part that is zero. The outcome is DECISIVE only when every
// present part is elementary (then int f = int f0 + i*int f1) or some present part carries a proof
// of non-elementarity (Trager App. A.1, printed pp.289-290: then f has none). Otherwise it returns
// (nil, false): a part that merely declined decides nothing.
func CombineImaginaryUnitParts(re, im *IntegrationResult, unit *RationalFunc) (*IntegrationResult, bool) {
	if (re == nil && im == nil) || unit == nil {
		return nil, false
	}
	parts := []struct {
		name string
		r    *IntegrationResult
	}{{"real", re}, {"imaginary", im}}
	allElementary, proof, proofName := true, "", ""
	for _, p := range parts {
		if p.r == nil {
			continue
		}
		if !p.r.IsElementary {
			allElementary = false
		}
		if !p.r.IsElementary && p.r.NonElementaryReason != "" && proof == "" {
			proof, proofName = p.r.NonElementaryReason, p.name
		}
	}
	if !allElementary && proof == "" {
		return nil, false
	}
	var scaledIm *IntegrationResult
	if im != nil {
		var ok bool
		if scaledIm, ok = scaleIntegrationResultByUnit(im, unit); !ok {
			return nil, false
		}
	}
	return assembleImaginaryUnitParts(re, im, scaledIm, allElementary, proof, proofName), true
}

func assembleImaginaryUnitParts(re, im, scaledIm *IntegrationResult, allElementary bool, proof, proofName string) *IntegrationResult {
	var sum *IntegrationResult
	switch {
	case re == nil:
		sum = scaledIm
	case scaledIm == nil:
		c := *re
		sum = &c
	default:
		sum = combineIntegrationResults(re, scaledIm)
	}
	out := *sum
	out.IsElementary = allElementary
	out.NonElementaryCertificate = nil
	out.NonElementaryReason, out.NonElementarySemantics = "", ""
	if !allElementary {
		out.NonElementaryReason = fmt.Sprintf("Trager App. A.1 (printed pp.289-290): the integrand is f0 + i*f1 over "+
			"the i-free field, and the %s part has no elementary integral: %s", proofName, proof)
		for _, p := range []*IntegrationResult{re, im} {
			if p != nil && !p.IsElementary && p.NonElementaryReason != "" {
				out.NonElementarySemantics = combineNonElementarySemantics(out.NonElementarySemantics, p.NonElementarySemantics)
			}
		}
		// The core's proved results carry no remainder (algebraicResultToPolynomial leaves
		// NonElementaryPart nil). Summing only the remainders that are present would claim
		// f = g' + logs' + (part of the remainder), which is false; keep none instead.
		for _, p := range []*IntegrationResult{re, im} {
			if p != nil && !p.IsElementary && p.NonElementaryPart == nil {
				out.NonElementaryPart = nil
			}
		}
	}
	out.CertifiedInFunctionField = allElementary &&
		(re == nil || re.CertifiedInFunctionField) && (im == nil || im.CertifiedInFunctionField)
	return &out
}
