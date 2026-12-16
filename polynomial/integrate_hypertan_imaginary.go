package polynomial

import (
	"fmt"
	"math/big"
)

// Hypertangent integration when sqrt(-1) is in the constant field (Ferratica-klwpd).
//
// SOURCE. Bronstein, Symbolic Integration I, section 5.10 "The Hypertangent Case", printed p.166
// (repo image Bronstein/Images/Chapter 5/page_182.png): "Note first that if the polynomial X^2+1
// factors over k, then sqrt(-1) in k, so k(t) = k(theta) where theta = (sqrt(-1) - t)/(sqrt(-1) + t)
// is a hyperexponential monomial over k. Hence we can use the algorithm for integrating elements of
// hyperexponential extensions in this case."
//
// WHY THE HYPERTANGENT ALGORITHM CANNOT RUN HERE. IntegrateHypertangent (printed p.172) assumes
// sqrt(-1) NOT in k: its last step returns ... + c*log(t^2+1), which presupposes t^2+1 is
// irreducible over k. With i in k it splits as (t-i)(t+i), so the construction is degenerate
// (Ferratica-7fec). The guard in IntegrateHypertangent keeps declining, but the
// dispatcher (Integrate, case MonomialTypeHypertangent) no longer lets that decline abort the
// integration: it routes the i-in-k case to integrateHypertangentOverImaginaryUnit below.
//
// THE CHANGE OF MONOMIAL. Let t be hypertangent over k, so alpha = Dt/(t^2+1) is in k, and put
//
//	theta = (i - t)/(i + t).
//
// Then, using D(i) = 0 (i is a constant of k),
//
//	Dtheta = (-Dt (i+t) - (i-t) Dt)/(i+t)^2 = -2i Dt/(i+t)^2,
//	Dtheta/theta = -2i Dt/((i+t)(i-t)) = -2i Dt/(i^2 - t^2) = 2i Dt/(t^2+1) = 2i alpha,
//
// an element of k. So theta is hyperexponential over k with eta = Dtheta/theta = 2i*alpha (for
// t = tan(u) this is theta = exp(2iu), eta = 2i Du; the algorithm does not need that reading).
// Solving theta (i+t) = i - t for t gives the inverse t = i(1 - theta)/(1 + theta), and both maps
// are rational, so t |-> i(1-theta)/(1+theta) is a k-isomorphism k(t) -> k(theta). It commutes with
// D, because the two derivations on k(theta) (the one transported from k(t) and the one defined by
// Dtheta = 2i*alpha*theta) agree on k and on theta, hence everywhere. An antiderivative of the
// image of f in k(theta), together with its logarithms, therefore maps back through
// theta |-> (i - t)/(i + t) to an antiderivative of f in k(t) plus logarithms.
//
// LOGARITHMS. The hyperexponential integrator returns terms c*log(A(theta)) with
// A = sum_j a_j theta^j of degree n in theta (c summed over the roots z of a residue polynomial,
// A possibly depending on z). Substituting theta = (i-t)/(i+t),
//
//	A(theta) = A~(t)/(i+t)^n,   A~(t) = sum_j a_j (i-t)^j (i+t)^(n-j),
//
// and D(A/B)/(A/B) = DA/A - DB/B turns that into log A~ - n log(i+t) at the level of logarithmic
// derivatives, which is all an antiderivative needs (the two sides differ by a locally constant
// function). So c*log(A) maps to c*log(A~) plus the compensating term -n*c*log(t+i), the
// compensators of all parts being merged into one log(t+i) whose coefficient is the sum over parts
// of -n*S, S = the sum of c over the roots z (a bare root coefficient c(z) = z gives the trace
// -s_{m-1}/s_m of the residue polynomial; a constant residue polynomial or an algebraic constant
// coefficient is the coefficient itself). A part whose argument does not involve theta (a log of an
// element of k) is unchanged.
//
// WHAT IS DECLINED, and why it is not a verdict. Everything below returns the UNDECIDED
// IntegrationResult encoding (IsElementary=false, no NonElementaryPart, no NonElementaryReason; see
// integrateHypertanWrapper) with a nil error, so the string cascade continues: a missing quantity,
// an unsupported log-part shape (arctan, exponential-weighted, a generalized RootCoeffPoly whose
// trace is not computed here), a failure of the change of variables, a hyperexponential decline or a
// non-elementary report of the hyperexponential integrator (which carries no certified reason), and
// a mapped-back candidate that exact differentiation in the original field does not certify, and a
// hyperexponential ERROR (a budget or a failed sub-step decides nothing).

// hypertangentImaginaryUndecided is the IntegrationResult encoding of an undecided outcome.
func hypertangentImaginaryUndecided() *IntegrationResult {
	return &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		IsElementary:    false,
	}
}

// imaginaryUnitVariable returns the name of the symbol standing for sqrt(-1) in the constant
// field: the variable of the algebraic constant whose minimal polynomial is x^2+1. "" when the
// constant field has none (or when it is not represented by its own variable).
func imaginaryUnitVariable(field *DifferentialField) string {
	if field == nil || field.ConstField == nil {
		return ""
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil || !polyMVIsXSquaredPlusOne(ac.MinimalPoly) {
			continue
		}
		name := ac.MinimalPoly.Var
		if name == "" {
			continue
		}
		// The element must BE that variable, or reduction by x^2+1 would not mean "i^2 = -1" for
		// the symbol we substitute with.
		if ac.Rep != nil && ac.Rep.Var != "" && ac.Rep.Var != name {
			continue
		}
		return name
	}
	return ""
}

// imaginaryTangentUsedNames collects every variable name the working field and the integrand
// mention, so a fresh monomial symbol cannot capture one of them.
func imaginaryTangentUsedNames(field *DifferentialField, fNum, fDen *PolyOverField) map[string]bool {
	used := map[string]bool{}
	addRF := func(r *RationalFunc) {
		for _, v := range collectRationalFuncVariables(r) {
			used[v] = true
		}
	}
	addPOF := func(p *PolyOverField) {
		p = normalizePolyOverFieldInput(p)
		if p == nil {
			return
		}
		if p.Var != "" {
			used[p.Var] = true
		}
		if p.Const != nil {
			addRF(p.Const)
		}
		for t := p.Head; t != nil; t = t.Next {
			addRF(t.Coeff)
		}
	}
	used[field.BaseVar] = true
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		used[ext.Var] = true
		addRF(ext.Operand)
		addRF(ext.Deriv)
		addPOF(ext.MinimalPoly)
	}
	if field.DerivOp != nil {
		for v, d := range field.DerivOp.VarDeriv {
			used[v] = true
			addRF(d)
		}
		for v := range field.DerivOp.ConstantVars {
			used[v] = true
		}
	}
	if field.ConstField != nil {
		used[field.ConstField.ConstVar] = true
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac == nil {
				continue
			}
			for _, v := range collectPolyVariables(ac.MinimalPoly) {
				used[v] = true
			}
			for _, v := range collectPolyVariables(ac.Rep) {
				used[v] = true
			}
		}
	}
	addPOF(fNum)
	addPOF(fDen)
	return used
}

// integrateHypertangentOverImaginaryUnit integrates f = fNum/fDen in k(t), t hypertangent over k
// with sqrt(-1) in k, by the change of monomial theta = (i-t)/(i+t) of Bronstein section 5.10
// (printed p.166), the hyperexponential integrator, and the inverse change on the result. See the
// file comment for the mathematics and for what is declined. topVar must be the top extension.
func integrateHypertangentOverImaginaryUnit(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	topVar string,
	tracer Tracer,
) (*IntegrationResult, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	decline := func(format string, args ...any) (*IntegrationResult, error) {
		tracer.AddStep("Imaginary-Unit Tangent",
			"Declined (no verdict): "+fmt.Sprintf(format, args...),
			"Bronstein section 5.10, printed p.166: k(t) = k(theta), theta = (i-t)/(i+t).")
		return hypertangentImaginaryUndecided(), nil
	}

	if field == nil || field.DerivOp == nil || fNum == nil || fDen == nil {
		return decline("missing field or integrand")
	}
	iVar := imaginaryUnitVariable(field)
	if iVar == "" {
		return decline("sqrt(-1) is not an algebraic constant of the field")
	}
	nExt := len(field.Extensions)
	if nExt == 0 || field.Extensions[nExt-1] == nil || field.Extensions[nExt-1].Var != topVar {
		return decline("%s is not the top extension of the tower", topVar)
	}
	topExt := field.Extensions[nExt-1]

	// alpha = Dt/(t^2+1), which must lie in k for t to be hypertangent.
	alpha := getHypertangentAlpha(field.DerivOp, topVar)
	if alpha == nil || alpha.IsZero() {
		return decline("could not form alpha = Dt/(t^2+1) for %s", topVar)
	}
	alpha = alpha.Simplify()
	if alpha == nil || alpha.IsZero() || rationalFuncDependsOnVar(alpha, topVar) {
		return decline("Dt/(t^2+1) is zero or depends on %s, so %s is not a hypertangent monomial", topVar, topVar)
	}

	iRF := NewRationalFunc(NewPolyVar(iVar), polyOne)
	twoI := iRF.Mul(NewRationalFuncFromInt(2))
	eta := twoI.Mul(alpha) // eta = Dtheta/theta = 2i*alpha
	// alpha may itself contain i (tan(i*x) has alpha = i, so eta = 2i^2): reduce modulo i^2+1
	// before anything reads it.
	if reducedEta, rerr := ReduceRationalFuncModuloField(eta, field); rerr == nil && reducedEta != nil {
		eta = reducedEta
	}
	eta = eta.Simplify()
	if eta == nil || eta.IsZero() {
		return decline("eta = 2i*alpha vanished")
	}

	// A fresh symbol for theta.
	used := imaginaryTangentUsedNames(field, fNum, fDen)
	thetaVar := "theta"
	for k := 1; used[thetaVar]; k++ {
		thetaVar = fmt.Sprintf("theta%d", k)
	}

	// The theta-field: the original tower with its top (tangent) extension replaced by the
	// hyperexponential monomial theta. cloneDifferentialField does not copy TopLevelRequest (the
	// theta-field is a field built for a transformed integrand), and VarDeriv[topVar] is removed so
	// nothing can read the old tangent derivation.
	newField := cloneDifferentialField(field)
	newField.TopLevelRequest = false
	newField.Extensions = newField.Extensions[:len(newField.Extensions)-1]
	delete(newField.DerivOp.VarDeriv, topVar)
	thetaExt := &Extension{
		Var:   thetaVar,
		Type:  ExtensionExp,
		Deriv: eta.Mul(NewRationalFunc(NewPolyVar(thetaVar), polyOne)),
	}
	if topExt.Operand != nil {
		operand := twoI.Mul(topExt.Operand)
		if reduced, rerr := ReduceRationalFuncModuloField(operand, field); rerr == nil && reduced != nil {
			operand = reduced
		}
		thetaExt.Operand = operand.Simplify()
	}
	newField.Extensions = append(newField.Extensions, thetaExt)
	newField.DerivOp.VarDeriv[thetaVar] = thetaExt.Deriv

	tracer.AddStep("Imaginary-Unit Tangent",
		fmt.Sprintf("sqrt(-1) = %s is in the constant field, so %s^2+1 = (%s-%s)(%s+%s) splits and %s is not a genuine hypertangent monomial. "+
			"Changing monomial to theta = (%s-%s)/(%s+%s), which is hyperexponential over k with D(theta)/theta = 2%s*alpha, "+
			"alpha = D%s/(%s^2+1) (Bronstein section 5.10, printed p.166).",
			iVar, topVar, topVar, iVar, topVar, iVar, topVar, iVar, topVar, iVar, topVar, iVar, topVar, topVar),
		fmt.Sprintf("D(theta)/theta = %s", eta.String()))

	// Forward map: f(t) |-> f(i(1-theta)/(1+theta)), reduced modulo i^2+1.
	thetaRF := NewRationalFunc(NewPolyVar(thetaVar), polyOne)
	tOfTheta := iRF.Mul(rationalOne.Sub(thetaRF)).Div(rationalOne.Add(thetaRF))
	integrandRF, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || integrandRF == nil {
		return decline("could not form the integrand as one rational function: %v", err)
	}
	mapped := substituteVarInRationalFunc(integrandRF, topVar, tOfTheta)
	if mapped == nil {
		return decline("substituting %s = %s(1-theta)/(1+theta) failed", topVar, iVar)
	}
	// REPO LESSON: over Q(i) an unreduced multiple of i^2+1 is zero. Reduce before anything reads
	// a degree or tests for zero.
	mapped, err = ReduceRationalFuncModuloField(mapped, newField)
	if err != nil || mapped == nil {
		return decline("could not reduce the mapped integrand modulo i^2+1: %v", err)
	}
	mapped = mapped.Simplify()
	if mapped == nil || mapped.IsZero() {
		return decline("the mapped integrand is zero or could not be simplified")
	}
	newNum := convertPolyMVToPolyOverField(mapped.Num, thetaVar)
	newDen := convertPolyMVToPolyOverField(mapped.Den, thetaVar)
	if newDen == nil || newDen.IsZero() {
		return decline("the mapped integrand has a zero denominator")
	}

	hyp, err := integrateHyperexpWrapper(newNum, newDen, newField, thetaVar)
	if err != nil {
		// A sub-step of the hyperexponential integrator could not be completed (for example a
		// coefficient-work budget in ResidueReduce on a parametric image). That decides nothing, so
		// it is the undecided encoding, not an error that would abort the string cascade.
		return decline("the hyperexponential integrator did not complete: %v", err)
	}
	if hyp == nil {
		return decline("the hyperexponential integrator returned nothing")
	}
	if !hyp.IsElementary {
		return decline("the hyperexponential integrator did not produce an elementary antiderivative " +
			"(its report carries no certified reason, so it is not used as a verdict)")
	}
	if len(hyp.ExpLogParts) > 0 || len(hyp.RealLogParts) > 0 || len(hyp.ArctanParts) > 0 {
		return decline("the hyperexponential result carries exponential-weighted or real/arctan parts")
	}
	tracer.AddStep("Imaginary-Unit Tangent",
		fmt.Sprintf("Hyperexponential integration over k(%s) succeeded; mapping back with %s = (%s-%s)/(%s+%s).",
			thetaVar, thetaVar, iVar, topVar, iVar, topVar), "")

	// Back map, for the rational part.
	tRF := NewRationalFunc(NewPolyVar(topVar), polyOne)
	thetaOfT := iRF.Sub(tRF).Div(iRF.Add(tRF))
	ratNum := NewPolyOverFieldZero()
	ratDen := NewPolyOverFieldConst(rationalOne)
	if hyp.RationalPartNum != nil && !normalizePolyOverFieldInput(hyp.RationalPartNum).IsZero() {
		ratRF, rerr := polyOverFieldFracToRationalFuncMultivariate(hyp.RationalPartNum, hyp.RationalPartDen)
		if rerr != nil || ratRF == nil {
			return decline("could not form the rational part as one rational function: %v", rerr)
		}
		back := substituteVarInRationalFunc(ratRF, thetaVar, thetaOfT)
		if back == nil {
			return decline("substituting %s = (%s-%s)/(%s+%s) in the rational part failed", thetaVar, iVar, topVar, iVar, topVar)
		}
		back, rerr = ReduceRationalFuncModuloField(back, field)
		if rerr != nil || back == nil {
			return decline("could not reduce the mapped-back rational part modulo i^2+1: %v", rerr)
		}
		back = back.Simplify()
		if back != nil && !back.IsZero() {
			ratNum = convertPolyMVToPolyOverField(back.Num, topVar)
			ratDen = convertPolyMVToPolyOverField(back.Den, topVar)
			if ratDen == nil || ratDen.IsZero() {
				return decline("the mapped-back rational part has a zero denominator")
			}
		}
	}

	// Back map, for the logarithmic part.
	tPlusI := NewPolyOverFieldVar(topVar).Add(NewPolyOverFieldConst(iRF))
	iMinusT := NewPolyOverFieldConst(iRF).Sub(NewPolyOverFieldVar(topVar))
	var outLogs []LogPart
	compensation := rationalZero // sum over parts of -n*S, coefficient of log(t+i)
	var algCompensations []LogPart
	for _, lp := range hyp.LogParts {
		if lp.IsArctan {
			return decline("the hyperexponential result carries an arctan part")
		}
		rootCoeff := lp.RootCoeffPoly != nil && !lp.RootCoeffPoly.IsZero()
		arg := normalizePolyOverFieldInput(lp.ArgPoly)
		if arg == nil || arg.IsZero() {
			// log(0) cannot be a log part of an antiderivative; keep it out of the answer rather
			// than guess.
			return decline("a log part has a zero argument")
		}
		if !polyOverFieldDependsOnVar(arg, thetaVar) {
			outLogs = append(outLogs, lp) // a log of an element of k: unchanged
			continue
		}
		if rootCoeff {
			return decline("a log part carries a generalized RootCoeffPoly whose trace is not computed here")
		}
		if arg.Var != thetaVar {
			return decline("a log argument involves %s only through its coefficients", thetaVar)
		}
		n := arg.Degree()
		if n < 1 {
			return decline("a log argument has degree %d in %s", n, thetaVar)
		}

		// A~(t) = sum_j a_j (i-t)^j (i+t)^(n-j).
		powMinus := make([]*PolyOverField, n+1)
		powPlus := make([]*PolyOverField, n+1)
		powMinus[0] = NewPolyOverFieldConst(rationalOne)
		powPlus[0] = NewPolyOverFieldConst(rationalOne)
		for j := 1; j <= n; j++ {
			powMinus[j] = powMinus[j-1].Mul(iMinusT)
			powPlus[j] = powPlus[j-1].Mul(tPlusI)
		}
		tilde := NewPolyOverFieldZero()
		for j := 0; j <= n; j++ {
			aj := coeffAtPolyOverField(arg, j)
			if aj == nil || aj.IsZero() {
				continue
			}
			tilde = tilde.Add(NewPolyOverFieldConst(aj).Mul(powMinus[j]).Mul(powPlus[n-j]))
		}
		tilde, err = ReducePolyOverFieldModuloField(tilde, field)
		if err != nil || tilde == nil {
			return decline("could not reduce a mapped log argument modulo i^2+1: %v", err)
		}
		tilde = normalizePolyOverFieldInput(tilde)
		if tilde.IsZero() {
			return decline("a mapped log argument vanished")
		}

		// The part's coefficient sum S, and the compensator -n*S*log(t+i).
		if lp.HasAlgebraicCoeff() {
			minusN := &AlgebraicNumber{
				MinimalPoly: lp.AlgebraicCoeff.MinimalPoly,
				Rep:         NewPolyConst(big.NewRat(int64(-n), 1)),
				RootIndex:   lp.AlgebraicCoeff.RootIndex,
			}
			scaled := lp.AlgebraicCoeff.Mul(minusN)
			if scaled == nil {
				return decline("could not scale an algebraic log coefficient")
			}
			algCompensations = append(algCompensations, LogPart{AlgebraicCoeff: scaled, ArgPoly: tPlusI})
		} else {
			coeffPoly := normalizePolyOverFieldInput(lp.CoeffPoly)
			if coeffPoly == nil || coeffPoly.IsZero() {
				return decline("a log part has a zero coefficient polynomial")
			}
			// REPO LESSON again: the residue polynomial comes out of the hyperexponential
			// integrator unreduced (powers of i), and its degree and leading coefficient are read
			// below. Reduce first. If reduction changes the degree, the unreduced polynomial
			// claimed a degree it does not have under i^2 = -1 (the Ferratica-7fec
			// shape), and the meaning of the part is not recoverable here: decline.
			reducedCoeff, rerr := ReducePolyOverFieldModuloField(coeffPoly, field)
			if rerr != nil || reducedCoeff == nil {
				return decline("could not reduce a residue polynomial modulo i^2+1: %v", rerr)
			}
			reducedCoeff = normalizePolyOverFieldInput(reducedCoeff)
			if reducedCoeff.IsZero() || reducedCoeff.Degree() != coeffPoly.Degree() {
				return decline("a residue polynomial changes degree under i^2 = -1 (%d -> %d)",
					coeffPoly.Degree(), reducedCoeff.Degree())
			}
			coeffPoly = reducedCoeff
			lp.CoeffPoly = reducedCoeff
			var s *RationalFunc
			if coeffPoly.Degree() == 0 {
				s = coeffPoly.Const // a constant residue polynomial IS the coefficient
			} else if tr, ok := sumOfRoots(coeffPoly); ok {
				s = tr
			}
			if s == nil {
				return decline("could not compute the coefficient sum of a log part")
			}
			compensation = compensation.Add(s.Mul(NewRationalFuncFromInt(-n)))
		}

		// A~ constant in the whole tower contributes log of a constant: derivative zero, dropped.
		if tilde.Head == nil && tilde.Const != nil && IsConstantWithDerivation(tilde.Const, field.DerivOp) {
			continue
		}
		mapped := lp
		mapped.ArgPoly = tilde
		mapped.ExplicitQuadratic = false // a property of the pre-map arguments; display falls back to the generic form
		outLogs = append(outLogs, mapped)
	}

	compensation, err = ReduceRationalFuncModuloField(compensation, field)
	if err != nil || compensation == nil {
		return decline("could not reduce the compensating coefficient modulo i^2+1: %v", err)
	}
	compensation = compensation.Simplify()
	if compensation != nil && !compensation.IsZero() {
		outLogs = append(outLogs, LogPart{CoeffPoly: NewPolyOverFieldConst(compensation), ArgPoly: tPlusI})
	}
	outLogs = append(outLogs, algCompensations...)

	result := &IntegrationResult{
		RationalPartNum: ratNum,
		RationalPartDen: ratDen,
		LogParts:        outLogs,
		IsElementary:    true,
	}

	// ACCEPTANCE. The mapped-back candidate is differentiated exactly in the ORIGINAL field
	// (zero equivalence modulo i^2+1 inside) and must reproduce f. The numeric verifier abstains on
	// integrands containing i, so without this check a bad back-substitution would ship unchecked.
	// A refuted or merely inconclusive check is a decline: the candidate is not returned.
	if vr := VerifyIntegrationResult(result, fNum, fDen, field, nil); vr == nil || !vr.Certifies() {
		detail := "no verification record"
		if vr != nil {
			detail = fmt.Sprintf("%v (%s)", vr.Error, vr.Details)
		}
		return decline("the mapped-back antiderivative was not certified by exact differentiation: %s", detail)
	}
	tracer.AddStep("Imaginary-Unit Tangent",
		"Mapped-back antiderivative certified: D(result) = integrand in the original field, modulo i^2+1.", "")
	return result, nil
}
