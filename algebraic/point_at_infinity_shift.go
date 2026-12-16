package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"sync/atomic"
)

// pointAtInfinityShiftDepth guards against nested shifting: the recursive integration
// performed in step 4 below must never itself attempt another point-at-infinity shift.
// Mirrors branchSafeModelShiftDepth (algebraic/integrate.go).
var pointAtInfinityShiftDepth int64

// tryIntegrateByPointAtInfinityShift integrates h dx when Hermite's remainder has poles of
// order > 1 over x = infinity, by Trager's change of variable moving a regular point to
// infinity.
//
// Source: Trager Ch.4 §4.2, printed p.265 (Trager/images/Chapter 4/page_264.png):
//
//	"To simplify matters we will transform the integral so that there are no poles or
//	branch points at infinity. ... Let a be an integer that is neither a root of Q nor a
//	root of the discriminant of f. We can move the point a to infinity by defining
//	z = 1/(x - a) or x = a + 1/z. Our new integral is
//	  Integral of  Sum R_i(a+1/z) y^i / Q(a+1/z) * (-z^{-2})  dz."
//
// WHY THIS WORKS (Trager Ch.4 Thm 4.5 / Cor 4.6, printed p.270, page_269.png): Hermite
// reduction removes every pole of order > 1 EXCEPT those sitting at infinity, because the
// reduction only ever divides by finite-place denominators in K[x]. A remainder with a
// higher-order pole above x = infinity is therefore not a Hermite defect at all -- it is an
// artifact of where "infinity" happens to sit on the model. Moving a to infinity by
// x = a + 1/s turns x = infinity into the FINITE point s = 0 (an ordinary point of the new
// model, chosen unramified and pole-free by construction below), where Hermite reduction
// applies as usual, and turns the old finite point x = a into the point s = infinity, which
// is regular and unramified there (a was chosen to avoid every root of the leading
// coefficient / discriminant / pole denominators) and so contributes nothing that the
// logarithmic step cannot already handle. The integral in s is computed by the ordinary
// pipeline, mapped back through s = 1/(x-a), and re-verified EXACTLY in the original field
// before being trusted -- this function returns ok=false rather than an unverified guess.
func tryIntegrateByPointAtInfinityShift(h *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*IntegrationResult, bool) {
	// --- Step 0: guards -----------------------------------------------------------------
	if h == nil || h.Rep == nil || h.Extension == nil || h.Extension.MinimalPoly == nil {
		return nil, false
	}
	ext := h.Extension
	x := ext.BaseVar
	y := ext.ExtVar
	if x == "" || y == "" {
		return nil, false
	}

	// Base derivation must be d/dx: D==nil means d/dx implicitly; otherwise D(x) must be 1.
	if D != nil {
		dx := D.VarDeriv[x]
		if dx == nil || !dx.IsOne() {
			return nil, false
		}
	}

	if atomic.LoadInt64(&pointAtInfinityShiftDepth) != 0 {
		return nil, false
	}

	// Every variable other than x and y appearing in the coefficients of the minimal
	// polynomial or of h must be a genuine constant of the derivation -- otherwise this is
	// not a plain d/dx over K(x)[y] and the shift below (which only ever substitutes x) is
	// not sound.
	minPolyCoeffs := paisAllCoeffs(ext.MinimalPoly)
	hCoeffs := paisAllCoeffs(h.Rep)
	otherVars := map[string]bool{}
	for _, c := range minPolyCoeffs {
		for v := range polyMVVars(c.Num) {
			otherVars[v] = true
		}
		for v := range polyMVVars(c.Den) {
			otherVars[v] = true
		}
	}
	for _, c := range hCoeffs {
		for v := range polyMVVars(c.Num) {
			otherVars[v] = true
		}
		for v := range polyMVVars(c.Den) {
			otherVars[v] = true
		}
	}
	delete(otherVars, x)
	delete(otherVars, y)
	for v := range otherVars {
		if D == nil {
			return nil, false
		}
		dv := D.VarDeriv[v]
		if dv != nil && !dv.IsZero() {
			return nil, false
		}
	}

	// --- Step 1: choose a0 ---------------------------------------------------------------
	candidates := []int64{0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	var a0 *big.Rat
candidateLoop:
	for _, ci := range candidates {
		a := big.NewRat(ci, 1)
		for _, c := range minPolyCoeffs {
			if !paisDenominatorNonzeroAt(c, x, a, one) {
				continue candidateLoop
			}
		}
		for _, c := range hCoeffs {
			if !paisDenominatorNonzeroAt(c, x, a, one) {
				continue candidateLoop
			}
		}
		lc := ext.MinimalPoly.LeadingCoeff()
		lcVal, err := paisEvalAtX(lc, x, a)
		if err != nil || lcVal == nil || lcVal.IsZero() {
			continue candidateLoop
		}
		M0, err := paisEvalPolyOverFieldAtX(ext.MinimalPoly, x, a)
		if err != nil || M0 == nil || M0.IsZero() || M0.Degree() != ext.MinimalPoly.Degree() {
			continue candidateLoop
		}
		M0p, err := M0.Differentiate()
		if err != nil {
			continue candidateLoop
		}
		g, err := polynomial.PolyGCD(M0, M0p)
		if err != nil || g == nil || g.Degree() != 0 {
			continue candidateLoop
		}
		a0 = a
		break candidateLoop
	}
	if a0 == nil {
		return nil, false
	}

	// --- Step 2: shifted model, x = a0 + 1/s ----------------------------------------------
	sVar := x + "_s"
	usedVars := map[string]bool{}
	for _, c := range minPolyCoeffs {
		for v := range polyMVVars(c.Num) {
			usedVars[v] = true
		}
		for v := range polyMVVars(c.Den) {
			usedVars[v] = true
		}
	}
	for _, c := range hCoeffs {
		for v := range polyMVVars(c.Num) {
			usedVars[v] = true
		}
		for v := range polyMVVars(c.Den) {
			usedVars[v] = true
		}
	}
	for usedVars[sVar] {
		sVar = sVar + "_s"
	}

	xSub := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(sVar).Mul(polynomial.NewPolyConst(a0)).Add(polynomial.NewPolyConst(big.NewRat(1, 1))),
		polynomial.NewPolyVar(sVar),
	)

	Ms, ok := paisComposePolyOverField(ext.MinimalPoly, x, xSub)
	if !ok {
		return nil, false
	}
	extS := NewAlgebraicExtension(Ms, sVar, y)

	extY, invScale, changed, err := integralGeneratorModel(extS)
	if err != nil {
		return nil, false
	}
	if !changed {
		extY = extS
		invScale = polynomial.NewRationalOne()
	}

	// --- Step 3: shifted integrand F = h(a0+1/s, y) * (-1/s^2), rewritten in extY ----------
	negInvSSq := polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(-1, 1)),
		polynomial.NewPolyVar(sVar).Mul(polynomial.NewPolyVar(sVar)),
	)
	repInS := polynomial.NewPolyOverFieldZero()
	if h.Rep.Const != nil && !h.Rep.Const.IsZero() {
		c, cok := paisCompose(h.Rep.Const, x, xSub)
		if !cok {
			return nil, false
		}
		repInS = repInS.Add(polynomial.NewPolyOverFieldConst(c.Mul(negInvSSq)))
	}
	for t := h.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, cok := paisCompose(t.Coeff, x, xSub)
		if !cok {
			return nil, false
		}
		repInS = repInS.Add(polynomial.NewPolyOverFieldMonomial(y, c.Mul(negInvSSq), t.Exp))
	}
	repY := scalePolyVar(repInS, invScale)
	F := NewAlgebraicFunction(repY, extY)

	// --- Step 4: integrate in s, one shift deep only --------------------------------------
	res, err := func() (*IntegrationResult, error) {
		atomic.AddInt64(&pointAtInfinityShiftDepth, 1)
		defer atomic.AddInt64(&pointAtInfinityShiftDepth, -1)
		Ds := polynomial.CreateBaseDiffOperator(sVar)
		return IntegrateWithField(F, nil, Ds, nil)
	}()
	if err != nil || res == nil || !res.IsElementary || len(res.ArctanTerms) > 0 {
		return nil, false
	}

	// --- Step 5: map the result back through s = 1/(x - a0), Y = d(s)*y -------------------
	xMinusA0 := polynomial.NewPolyVar(x).Sub(polynomial.NewPolyConst(a0))
	sBack := polynomial.NewRationalFunc(one, xMinusA0)

	dBack, ok := paisCompose(invScale.Inv(), sVar, sBack)
	if !ok {
		return nil, false
	}
	yImg := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(y, dBack, 1), ext)

	mapAlg := func(a *AlgebraicFunction) (*AlgebraicFunction, bool) {
		if a == nil || a.Rep == nil || a.Rep.IsZero() {
			return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), true
		}
		result := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		addTerm := func(coeff *polynomial.RationalFunc, exp int) bool {
			if coeff == nil || coeff.IsZero() {
				return true
			}
			mappedCoeff, ok := paisCompose(coeff, sVar, sBack)
			if !ok {
				return false
			}
			term := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(mappedCoeff), ext)
			power := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
			for i := 0; i < exp; i++ {
				power = power.Mul(yImg)
			}
			result = result.Add(term.Mul(power))
			return true
		}
		if a.Rep.Const != nil && !addTerm(a.Rep.Const, 0) {
			return nil, false
		}
		for t := a.Rep.Head; t != nil; t = t.Next {
			if !addTerm(t.Coeff, t.Exp) {
				return nil, false
			}
		}
		return result, true
	}

	mentionsShiftVars := func(r *polynomial.RationalFunc) bool {
		if r == nil {
			return false
		}
		return polyMVContainsVar(r.Num, sVar) || polyMVContainsVar(r.Den, sVar) ||
			polyMVContainsVar(r.Num, y) || polyMVContainsVar(r.Den, y)
	}
	polyMentionsShiftVars := func(p *polynomial.PolyOverField) bool {
		if p == nil {
			return false
		}
		for _, c := range paisAllCoeffs(p) {
			if mentionsShiftVars(c) {
				return true
			}
		}
		return false
	}

	mappedLogs := make([]LogTerm, 0, len(res.LogTerms))
	for _, lt := range res.LogTerms {
		if lt.IsArcsin {
			return nil, false
		}
		mapped := lt
		mapped.VerifyAs = nil
		if mentionsShiftVars(lt.Coeff) {
			return nil, false
		}
		if polyMentionsShiftVars(lt.CoeffPoly) {
			return nil, false
		}
		if polyMentionsShiftVars(lt.RootCoeffPoly) {
			return nil, false
		}
		if lt.Argument != nil {
			argMapped, ok := mapAlg(lt.Argument)
			if !ok {
				return nil, false
			}
			mapped.Argument = argMapped
		}
		if lt.AlgArgument != nil {
			// AlgArgument is the .Rep of a function-field element in the CURRENT model
			// (extY): a PolyOverField in the extension variable whose coefficients are
			// RationalFunc that may mention sVar and/or the log term's own RootSum
			// parameter (e.g. genValue.Rep is used directly as AlgArgument at
			// elementary_generator_reduce.go:1010). Map it exactly like any other
			// function-field element; the RootSum parameter is just another symbol
			// mapAlg's substitution leaves untouched.
			algArgFunc := NewAlgebraicFunction(lt.AlgArgument, extY)
			mappedArgFunc, ok := mapAlg(algArgFunc)
			if !ok {
				return nil, false
			}
			mapped.AlgArgument = mappedArgFunc.Rep
		}
		mappedLogs = append(mappedLogs, mapped)
	}

	R, ok := mapAlg(res.RationalPart)
	if !ok {
		return nil, false
	}
	// Present quadratic tangent-contact terms (c(z) = z/k) in bare-root form so they render as
	// explicit radicals / real logs rather than a literal Σ that callers re-parsing the answer
	// (the nested-radical pullback) cannot read. The exact verification below runs on the
	// converted terms, so the conversion is itself certified.
	for i := range mappedLogs {
		mappedLogs[i] = paisBareRootForm(mappedLogs[i])
	}

	// --- Step 6: verify EXACTLY in the original field --------------------------------------
	basis, err := ComputeIntegralBasis(ext)
	if err != nil || basis == nil {
		return nil, false
	}
	D0 := D
	if D0 == nil {
		D0 = polynomial.CreateBaseDiffOperator(x)
	}
	dR, err := R.Deriv(D0)
	if err != nil {
		return nil, false
	}
	rem := h.Add(dR.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))

	if len(mappedLogs) == 0 {
		zero := rem.Rep == nil || rem.Rep.IsZero()
		if !zero && field != nil {
			zero = polyOverFieldZeroInField(rem.Rep, field)
		}
		if !zero {
			return nil, false
		}
	} else {
		// A residue polynomial with coefficients outside Q (a^3·z^2 − 4d^2c^2) is a RELATIVE
		// extension of K; its exact dlog trace needs the coefficient field, and without one
		// the verifier can only answer "unable". The normalised branch integrates with a nil
		// field, so fall back to the plain differential field of the base variable, whose
		// constants include the symbolic parameters.
		verifyField := field
		if verifyField == nil {
			verifyField = polynomial.NewDifferentialField(x)
		}
		verified, mismatch, verr := verifyLogPartDerivative(rem, mappedLogs, basis, D0, verifyField)
		if verr != nil || !verified || mismatch {
			return nil, false
		}
	}

	// --- Step 7: done ----------------------------------------------------------------------
	return &IntegrationResult{
		RationalPart: R,
		LogTerms:     mappedLogs,
		IsElementary: true,
	}, true
}

// paisAllCoeffs returns every coefficient (the constant term and every term's coefficient) of
// p as a flat slice, for scanning variables or evaluating at a point. Named for the "point at
// infinity shift" (pais) family of helpers in this file.
func paisAllCoeffs(p *polynomial.PolyOverField) []*polynomial.RationalFunc {
	if p == nil {
		return nil
	}
	var out []*polynomial.RationalFunc
	if p.Const != nil {
		out = append(out, p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil {
			out = append(out, t.Coeff)
		}
	}
	return out
}

// paisEvalAtX evaluates r at baseVar := a0, using the general multivariate substitution path
// (composeBaseVarRational does not apply to a plain point evaluation since the substitution
// value has no baseVar dependence to homogenize against).
func paisEvalAtX(r *polynomial.RationalFunc, baseVar string, a0 *big.Rat) (*polynomial.RationalFunc, error) {
	if r == nil {
		return polynomial.NewRationalZero(), nil
	}
	return substituteRationalWithMap(r, map[string]*polynomial.RationalFunc{baseVar: polynomial.NewRationalConst(a0)})
}

// paisDenominatorNonzeroAt reports whether c's denominator, evaluated at baseVar := a0, is a
// nonzero rational function (i.e. a0 is not a pole of the coefficient c).
func paisDenominatorNonzeroAt(c *polynomial.RationalFunc, baseVar string, a0 *big.Rat, one *polynomial.PolyMV) bool {
	if c == nil {
		return true
	}
	denAsRF := polynomial.NewRationalFunc(c.Den, one)
	val, err := paisEvalAtX(denAsRF, baseVar, a0)
	return err == nil && val != nil && !val.IsZero()
}

// paisEvalPolyOverFieldAtX evaluates every coefficient of p at baseVar := a0, returning the
// resulting (baseVar-free) polynomial in p.Var.
func paisEvalPolyOverFieldAtX(p *polynomial.PolyOverField, baseVar string, a0 *big.Rat) (*polynomial.PolyOverField, error) {
	if p == nil {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	out := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		c, err := paisEvalAtX(p.Const, baseVar, a0)
		if err != nil {
			return nil, err
		}
		out = out.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := paisEvalAtX(t.Coeff, baseVar, a0)
		if err != nil {
			return nil, err
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return out, nil
}

// paisCompose returns c(baseVar := sub), preferring the exact homogenised composition and
// falling back to the general substitution path when that shape check fails.
func paisCompose(c *polynomial.RationalFunc, baseVar string, sub *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if c == nil {
		return polynomial.NewRationalZero(), true
	}
	if out, ok := composeBaseVarRational(c, baseVar, sub); ok {
		return out, true
	}
	out, err := substituteRationalWithMap(c, map[string]*polynomial.RationalFunc{baseVar: sub})
	if err != nil {
		return nil, false
	}
	return out, true
}

// paisComposePolyOverField returns p with baseVar substituted by sub in every coefficient,
// keeping p's own variable (typically the extension variable y) untouched.
func paisComposePolyOverField(p *polynomial.PolyOverField, baseVar string, sub *polynomial.RationalFunc) (*polynomial.PolyOverField, bool) {
	if p == nil {
		return polynomial.NewPolyOverFieldZero(), true
	}
	out := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := paisCompose(p.Const, baseVar, sub)
		if !ok {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := paisCompose(t.Coeff, baseVar, sub)
		if !ok {
			return nil, false
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return out, true
}

// paisBareRootForm rewrites Σ_{P(z)=0} λ·z·log v(z) (λ a nonzero constant, P quadratic) as
// Σ_{P(w/λ)=0} w·log v(w/λ): w = λ·z runs over the roots of P(w/λ), so the sums agree term by
// term. Anything else is returned unchanged.
func paisBareRootForm(lt LogTerm) LogTerm {
	rc, P := lt.RootCoeffPoly, lt.CoeffPoly
	if rc == nil || P == nil || P.Var == "" || P.Degree() != 2 || rc.Var != P.Var || rc.Degree() != 1 ||
		(rc.Const != nil && !rc.Const.IsZero()) || rc.Head == nil || rc.Head.Next != nil {
		return lt
	}
	lambda := rc.Head.Coeff
	if lambda == nil || lambda.IsZero() || polyMVContainsVar(lambda.Num, P.Var) || polyMVContainsVar(lambda.Den, P.Var) {
		return lt
	}
	if lt.AlgArgument == nil || lt.AlgArgument.Var == P.Var || lt.Argument != nil {
		return lt
	}
	zVar := P.Var
	invLambda := lambda.Inv()
	P2 := polynomial.NewPolyOverFieldZero()
	if P.Const != nil && !P.Const.IsZero() {
		P2 = P2.Add(polynomial.NewPolyOverFieldConst(P.Const))
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		scale := polynomial.NewRationalOne()
		for i := 0; i < t.Exp; i++ {
			scale = scale.Mul(invLambda)
		}
		P2 = P2.Add(polynomial.NewPolyOverFieldMonomial(zVar, t.Coeff.Mul(scale), t.Exp))
	}
	zSub := map[string]*polynomial.RationalFunc{
		zVar: polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1))).Mul(invLambda),
	}
	arg := lt.AlgArgument
	arg2 := polynomial.NewPolyOverFieldZero()
	if arg.Const != nil && !arg.Const.IsZero() {
		c, err := substituteRationalWithMap(arg.Const, zSub)
		if err != nil {
			return lt
		}
		arg2 = arg2.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for t := arg.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := substituteRationalWithMap(t.Coeff, zSub)
		if err != nil {
			return lt
		}
		arg2 = arg2.Add(polynomial.NewPolyOverFieldMonomial(arg.Var, c, t.Exp))
	}
	out := lt
	out.CoeffPoly = P2
	out.AlgArgument = arg2
	out.RootCoeffPoly = nil
	out.VerifyAs = nil
	return out
}
