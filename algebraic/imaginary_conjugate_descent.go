package algebraic

// Galois descent over the imaginary unit at the core entry (Ferratica-sat8k).
//
// Over K = Q(params)(i) the core's arithmetic treats i as a free symbol, so an integrand such as
// 2(u+i)^2/(u-i)^6 * y on y^2 = 1 - u^4 is computed on a lift in which i is transcendental: the
// sextic (u-i)^6, expanded with i free, is squarefree with spurious places (one run took 1010 s),
// while over K its only pole is one branch point with residue 0.
//
// THE THEOREM (Trager, Appendix A.1, printed pp.289-290). With F = k(x, y) the i-free function
// field (k = Q(params)), r = i, n = 2, omega = -1 in F, sigma(i) = -i is a differential automorphism
// of F(i) over F whenever i has degree 2 over F, and f = f0 + i*f1 (f0, f1 in F) is elementary iff
// f0 and f1 both are; the integral is then int f0 + i*int f1, and a proof of non-elementarity for
// one part is a proof for f. The hypothesis i not in k(x, y) holds iff y^2 - a stays irreducible over
// K(x): for a free of i with an odd squarefree kernel of positive degree, a is not a square in
// K̄(x) (squarefree is preserved by extension of constants in characteristic 0), hence not in K(x).
//
// SCOPE. Declines, returning (nil, false) and leaving the caller's pipeline untouched, unless: the
// imaginary unit is the field's only algebraic constant; the model is y^2 - a, monic with no y^1 term,
// a free of i with every symbol other than the base variable a constant of D; a has an odd kernel of
// positive degree; D(x) is nonzero and lies in k(x), D(y) (if present) in k(x, y); and every
// coefficient of the integrand lies in K(x)(y), i.e. mentions only x, y, i and constants of D. The
// last two are the theorem's F = k(x, y): a coefficient or derivative carrying another tower
// generator (a nested radical called with baseVar = y1 over u) is outside it. The split itself
// (polynomial.SplitIntegrandOverImaginaryUnit) declines on any other shape. Recursion terminates
// because the parts are free of i. A part that comes back neither elementary nor proved leaves the
// whole undecided here: declining is not a proof.

import (
	"ferratica/polynomial"
)

// imaginaryDescentModelOK checks the preconditions on the model y^2 - a and on D.
func imaginaryDescentModelOK(minimalPoly *polynomial.PolyOverField, baseVar, extVar, ivar string,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	mp := minimalPoly
	if mp == nil || D == nil || baseVar == "" || extVar == "" || baseVar == extVar ||
		mp.Var != extVar || mp.Degree() != 2 || mp.Head == nil || mp.Head.Exp != 2 || mp.Head.Next != nil ||
		mp.Head.Coeff == nil || !mp.Head.Coeff.Simplify().IsOne() || mp.Const == nil || mp.Const.IsZero() {
		return false
	}
	a := mp.Const.Neg().Simplify()
	if !imaginaryDescentRadicandOK(a, baseVar, extVar, ivar, D, field) {
		return false
	}
	// D(x) in k(x) and D(y) in k(x, y): every other symbol is a constant and i does not occur, so
	// sigma (i -> -i) commutes with D. A coefficient generator such as u in D(y1) = -u/y1 (y1 a
	// radical over u, called with baseVar = y1) means a tower the theorem's F = k(x, y) does not
	// describe (Ferratica-hdo74 trace).
	dx, has := D.VarDeriv[baseVar]
	if !has || dx == nil || dx.Simplify().IsZero() || !imaginaryDescentInField(dx, baseVar, "", "", D, field) {
		return false
	}
	if dy, hasY := D.VarDeriv[extVar]; hasY && dy != nil && !imaginaryDescentInField(dy, baseVar, extVar, "", D, field) {
		return false
	}
	return true
}

// descentSymbolIsConstant reports whether v is a constant of D: declared constant, recorded with
// derivative zero, or a symbolic parameter (a symbol that is not a tower generator of field).
func descentSymbolIsConstant(v string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if D.ConstantVars != nil && D.ConstantVars[v] {
		return true
	}
	if dv, has := D.VarDeriv[v]; has {
		return dv != nil && dv.Simplify().IsZero()
	}
	if field != nil {
		for _, e := range field.Extensions {
			if e != nil && e.Var == v {
				return false // a tower generator with no recorded derivative
			}
		}
	}
	return true // a symbolic parameter
}

// imaginaryDescentInField reports whether every symbol of r is baseVar, extVar (when non-empty),
// the imaginary unit ivar (when non-empty) or a constant of D: r lies in K(x)(y), or in k(x)(y)
// when ivar is empty.
func imaginaryDescentInField(r *polynomial.RationalFunc, baseVar, extVar, ivar string,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	for _, v := range polynomial.RationalFuncVariableNames(r) {
		if v == baseVar || (extVar != "" && v == extVar) || (ivar != "" && v == ivar) {
			continue
		}
		if !descentSymbolIsConstant(v, D, field) {
			return false
		}
	}
	return true
}

// imaginaryDescentIntegrandOK reports whether fNum/fDen lies in K(x)(y): every coefficient
// mentions only the base variable, the generator, the imaginary unit and constants of D.
func imaginaryDescentIntegrandOK(fNum, fDen *polynomial.PolyOverField, baseVar, extVar, ivar string,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	for _, p := range []*polynomial.PolyOverField{fNum, fDen} {
		if p == nil || (p.Var != "" && p.Var != extVar && p.Var != baseVar) {
			return false
		}
		if p.Const != nil && !imaginaryDescentInField(p.Const, baseVar, extVar, ivar, D, field) {
			return false
		}
		for t := p.Head; t != nil; t = t.Next {
			if t.Coeff != nil && !imaginaryDescentInField(t.Coeff, baseVar, extVar, ivar, D, field) {
				return false
			}
		}
	}
	return true
}

// imaginaryDescentRadicandOK: a is free of i, its other symbols are constants of D, and its odd
// kernel has positive degree (so y^2 - a is irreducible over K(x)).
func imaginaryDescentRadicandOK(a *polynomial.RationalFunc, baseVar, extVar, ivar string,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	for _, v := range polynomial.RationalFuncVariableNames(a) {
		if v == baseVar {
			continue
		}
		if v == ivar || v == extVar || !descentSymbolIsConstant(v, D, field) {
			return false
		}
	}
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(a.Num, baseVar)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(a.Den, baseVar)
	if errN != nil || errD != nil || num == nil || den == nil || num.IsZero() || den.IsZero() {
		return false
	}
	_, kNum, errKN := splitSquareAndOddKernel(num)
	_, kDen, errKD := splitSquareAndOddKernel(den)
	if errKN != nil || errKD != nil || kNum == nil || kDen == nil {
		return false
	}
	return kNum.Degree()+kDen.Degree() >= 1
}

// integrateByImaginaryConjugateDescent integrates fNum/fDen on y^2 = a by splitting f = f0 + i*f1
// and integrating each i-free part over the i-free constant field. ok = false means "not handled".
func integrateByImaginaryConjugateDescent(
	fNum, fDen, minimalPoly *polynomial.PolyOverField,
	baseVar, extVar string,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	tracer polynomial.Tracer,
) (*polynomial.IntegrationResult, bool) {
	spec := polynomial.ImaginaryUnitConstantFieldSpec(field)
	if spec == nil || len(field.ConstField.AlgebraicConstants) != 1 ||
		!imaginaryDescentModelOK(minimalPoly, baseVar, extVar, spec.ConstVar, D, field) ||
		!imaginaryDescentIntegrandOK(fNum, fDen, baseVar, extVar, spec.ConstVar, D, field) {
		return nil, false
	}
	split, ok := polynomial.SplitIntegrandOverImaginaryUnit(fNum, fDen, extVar, baseVar, field)
	if !ok {
		return nil, false
	}
	kField := polynomial.FieldWithoutImaginaryUnit(field)
	integrate := func(num, den *polynomial.PolyOverField) (*polynomial.IntegrationResult, bool) {
		if num == nil || num.IsZero() {
			return nil, true
		}
		res, err := integrateFromPolynomial(num, den, minimalPoly, baseVar, extVar, D, kField, tracer)
		return res, err == nil && res != nil
	}
	re, okRe := integrate(split.RealNum, split.RealDen)
	if !okRe {
		return nil, false
	}
	im, okIm := integrate(split.ImagNum, split.ImagDen)
	if !okIm {
		return nil, false
	}
	combined, ok := polynomial.CombineImaginaryUnitParts(re, im, split.Unit)
	if !ok {
		return nil, false
	}
	if tracer != nil {
		tracer.AddStep("Galois descent over i",
			"The integrand is f0 + i*f1 with f0, f1 free of the imaginary unit. i has degree 2 over the "+
				"i-free function field k(x, y) because y^2 - a stays irreducible over K(x), so sigma(i) = -i "+
				"is a differential automorphism and f is elementary iff f0 and f1 both are, with integral "+
				"int f0 + i*int f1; a proof for one part is a proof for f (Trager App. A.1, printed "+
				"pp.289-290). Ferratica-sat8k.", "")
	}
	return combined, true
}
