package polynomial

import "fmt"

// An algebraic generator placed above an exponential it does not depend on
// (Ferratica-aw8mu; PART3_INVESTIGATION.md §6.1-6.2 and Stage 1).
//
// The builder puts every algebraic generator on top, so exp(x²)·sqrt(x² + e^x) builds the tower
// Q(x)(t)(u)(y) with t = exp(x²), u = e^x and y² = u + x². The algebraic core then meets a curve
// whose integrand depends on t, which it cannot treat. But nothing above t depends on t. Let K be
// the tower of the other generators, here Q(x)(u)(y). Then the field is K(t), and t is still a
// hyperexponential monomial over K:
//
//   - the transcendental generators of the tower are algebraically independent over Q(x) and the
//     algebraic ones are algebraic over those below them, so t is transcendental over K;
//   - every generator is a monomial or algebraic over the field below it, so a constant of the
//     whole field is algebraic over the constants of the base, which lie in K; an element of K(t)
//     algebraic over K is in K, hence Const(K(t)) = Const(K);
//   - Dt/t lies in the field below t, a subfield of K.
//
// (Bronstein, Symbolic Integration I, Def. 3.4.1 and Theorem 5.1.2; the same remark is Prop 1.1 of
// Bronstein 1990, p.119.) The hyperexponential case then applies with coefficient field K
// (Theorem 5.9.1, pp.160-161): for an integrand Σ_e a_e·t^e, a_e ∈ K,
//
//	∫ a_e·t^e = v_e·t^e  iff  Dv_e + e·(Dt/t)·v_e = a_e has a solution v_e ∈ K   (e ≠ 0),
//
// and the coefficient e·(Dt/t) is free of y. For y² = a the equation splits into two Risch
// equations over the field below y, one per power of y, and a certified negative of either is a
// proof (rischDEQuadratic, rde_quadratic_split_certificate.go). The term e = 0 is an integral in K.
//
// The two towers hold the same generators with the same derivations, so the re-presented field is
// the original one with t moved to the top, and a result over it is a result over the original.
//
// CLAUDE.md §7 (partial, Ferratica-aw8mu). The route claims only:
//   - a tower with an algebraic top generator whose other generators are exponentials, logarithms
//     and algebraic ones, and ONE exponential t moved to the top. A primitive t (which needs
//     limited integration over K) is not moved, and only the highest eligible t is tried;
//   - an integrand that is a Laurent polynomial in t over K. With other poles in t the
//     hyperexponential case would factor and take gcds of polynomials in t over K, and those
//     routines are not certified to reduce modulo the minimal polynomial of y; the route declines.
//   - a proof whose certificate carries the certified negative of its Risch equation (Inner), over
//     an integrand whose builder constants the generic proof covers
//     (genericProofCoversBuilderConstants, residue_criterion_verdict.go point 2): the proof treats
//     a constant symbol as an indeterminate, and log(x^2) − 2·log(x) is 0 on Re x > 0, where an
//     integrand can be an exact derivative although it is not for a generic value.
// Everywhere else it reports "not handled" and the caller's own outcome stands.

// extensionDependsOnVar reports whether the definition of ext mentions v: its derivative, its
// operand or its minimal polynomial. undecided is true when that could not be read.
func extensionDependsOnVar(ext *Extension, v string) (depends, undecided bool) {
	if ext == nil || ext.Deriv == nil {
		return false, true
	}
	if rationalFuncDependsOnVar(ext.Deriv, v) || (ext.Operand != nil && rationalFuncDependsOnVar(ext.Operand, v)) {
		return true, false
	}
	if ext.MinimalPoly != nil {
		mp, err := polyOverFieldToRationalFuncMultivariate(ext.MinimalPoly)
		if err != nil || mp == nil {
			return false, true
		}
		if rationalFuncDependsOnVar(mp, v) {
			return true, false
		}
	}
	return false, false
}

// radicalBelowMonomialTower checks the shape and returns the re-presented field K(t): the highest
// exponential t that no generator above it depends on is moved to the top, and K is the tower of
// the remaining generators in their order. yExt is the algebraic top generator of the original
// field (and of K).
func radicalBelowMonomialTower(field *DifferentialField) (reordered *DifferentialField, yExt, tExt *Extension, ok bool) {
	if field == nil || field.DerivOp == nil || len(field.Extensions) < 2 {
		return nil, nil, nil, false
	}
	n := len(field.Extensions)
	yExt = field.Extensions[n-1]
	if yExt == nil || yExt.Type != ExtensionAlgebraic || yExt.MinimalPoly == nil || yExt.Deriv == nil || yExt.OpenDerivative {
		return nil, nil, nil, false
	}
	at := -1
scan:
	for j := n - 2; j >= 0; j-- {
		cand := field.Extensions[j]
		if cand == nil || cand.OpenDerivative || cand.Deriv == nil {
			return nil, nil, nil, false
		}
		switch cand.Type {
		case ExtensionExp:
		case ExtensionLog, ExtensionAlgebraic:
			// A generator the transcendence and constant-field argument above covers; t may
			// still be found below it.
			continue
		default:
			return nil, nil, nil, false
		}
		// Dt/t must lie in the field below t.
		tVar := NewRationalFunc(NewPolyVar(cand.Var), polyOne)
		if rationalFuncDependsOnVar(cand.Deriv.Div(tVar).Simplify(), cand.Var) {
			continue
		}
		for i := j + 1; i < n; i++ {
			depends, undecided := extensionDependsOnVar(field.Extensions[i], cand.Var)
			if undecided {
				return nil, nil, nil, false
			}
			if depends {
				continue scan
			}
		}
		at = j
		break
	}
	if at < 0 {
		return nil, nil, nil, false
	}
	tExt = field.Extensions[at]
	reordered = cloneDifferentialField(field)
	exts := make([]*Extension, 0, n)
	exts = append(exts, field.Extensions[:at]...)
	exts = append(exts, field.Extensions[at+1:]...)
	exts = append(exts, tExt)
	reordered.Extensions = exts
	return reordered, yExt, tExt, true
}

// laurentCoefficientsInVar writes c ∈ F(t) as Σ_e c_e·t^e with c_e free of t. ok is false when the
// denominator of c is not a monomial in t.
func laurentCoefficientsInVar(c *RationalFunc, tVar string) (map[int]*RationalFunc, bool) {
	out := map[int]*RationalFunc{}
	if c == nil || c.IsZero() {
		return out, true
	}
	c = c.Simplify()
	den, err := PolyMVToPolyOverFieldSafe(c.Den, tVar)
	if err != nil || den == nil || den.IsZero() {
		return nil, false
	}
	denExp, denCoeff := 0, den.Const
	switch {
	case den.Head == nil:
	case den.Head.Next == nil && (den.Const == nil || den.Const.IsZero()):
		denExp, denCoeff = den.Head.Exp, den.Head.Coeff
	default:
		return nil, false
	}
	if denCoeff == nil || denCoeff.IsZero() || rationalFuncDependsOnVar(denCoeff, tVar) {
		return nil, false
	}
	num, err := PolyMVToPolyOverFieldSafe(c.Num, tVar)
	if err != nil || num == nil {
		return nil, false
	}
	add := func(e int, coeff *RationalFunc) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		if rationalFuncDependsOnVar(coeff, tVar) {
			return false
		}
		out[e-denExp] = coeff.Div(denCoeff).Simplify()
		return true
	}
	if !add(0, num.Const) {
		return nil, false
	}
	for term := num.Head; term != nil; term = term.Next {
		if !add(term.Exp, term.Coeff) {
			return nil, false
		}
	}
	return out, true
}

// integrandAsLaurentPolynomialOverRadical writes f as (Σ_e a_e·t^(e+m))/t^m with a_e ∈ K, as
// polynomials in t. ok is false when f is not a Laurent polynomial in t over K.
func integrandAsLaurentPolynomialOverRadical(fNum, fDen *PolyOverField, yExt, tExt *Extension) (num, den *PolyOverField, ok bool) {
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil {
		return nil, nil, false
	}
	// The canonical representative Σ_i c_i·y^i, c_i ∈ F(t), deg < [F(y) : F].
	elem, err := rationalFuncToAlgebraicElementPOF(f, yExt.Var, yExt.MinimalPoly)
	if err != nil || elem == nil {
		return nil, nil, false
	}
	y := NewRationalFunc(NewPolyVar(yExt.Var), polyOne)
	byPower := map[int]*RationalFunc{}
	collect := func(c *RationalFunc, yPower *RationalFunc) bool {
		coeffs, ok := laurentCoefficientsInVar(c, tExt.Var)
		if !ok {
			return false
		}
		for e, ce := range coeffs {
			term := ce.Mul(yPower)
			if prev := byPower[e]; prev != nil {
				term = prev.Add(term)
			}
			byPower[e] = term.Simplify()
		}
		return true
	}
	if !collect(elem.Const, rationalOne) {
		return nil, nil, false
	}
	for term := elem.Head; term != nil; term = term.Next {
		yPower := rationalOne
		for i := 0; i < term.Exp; i++ {
			yPower = yPower.Mul(y)
		}
		if !collect(term.Coeff, yPower) {
			return nil, nil, false
		}
	}
	shift := 0
	for e, c := range byPower {
		if c != nil && !c.IsZero() && -e > shift {
			shift = -e
		}
	}
	num = NewPolyOverFieldZero()
	for e, c := range byPower {
		if c == nil || c.IsZero() {
			continue
		}
		num = num.Add(NewPolyOverFieldMonomial(tExt.Var, c, e+shift))
	}
	den = NewPolyOverFieldConst(rationalOne)
	if shift > 0 {
		den = NewPolyOverFieldMonomial(tExt.Var, rationalOne, shift)
	}
	return num, den, true
}

// integrateRadicalBelowTopMonomial integrates f over the re-presented tower K(t). handled is
// true only when the re-presented run produced an elementary integral or a non-elementarity
// certificate; anything else is "not handled", never a verdict.
func integrateRadicalBelowTopMonomial(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (res *IntegrationResult, handled bool) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	if fNum == nil || fDen == nil || fDen.IsZero() || fNum.IsZero() {
		return nil, false
	}
	reordered, yExt, tExt, ok := radicalBelowMonomialTower(field)
	if !ok {
		return nil, false
	}
	num, den, ok := integrandAsLaurentPolynomialOverRadical(fNum, fDen, yExt, tExt)
	if !ok || num.IsZero() {
		return nil, false
	}
	// An integrand free of t is an integral in K: the algebraic core's own business.
	if num.Degree() == 0 && den.Degree() == 0 {
		return nil, false
	}
	tracer.AddStep("Method Selection",
		fmt.Sprintf("No generator above %s depends on it, so the tower is re-presented with %s on top, above %s, and integrated as a hyperexponential monomial (Bronstein §5.9, Thm 5.9.1).",
			tExt.Var, tExt.Var, yExt.Var), "")
	inner, err := Integrate(num, den, reordered, tracer)
	if err != nil || inner == nil {
		return nil, false
	}
	out := liftResultOverReorderedTower(inner)
	if inner.IsElementary {
		return out, true
	}
	// A proof needs the hyperexponential certificate AND, inside it, the certificate of the Risch
	// equation it rests on: without the inner one the negative was not a decision. A reason
	// string alone is not accepted, whatever produced it: over this tower the coefficient field
	// has an algebraic generator, which the other negative routes were not written for.
	cert := inner.NonElementaryCertificate
	if cert == nil || cert.Inner == nil {
		return nil, false
	}
	// The proof treats every constant symbol as an indeterminate. A builder constant is a number,
	// and a locally constant one such as log(x^2) − 2·log(x) is 0 on Re x > 0, where the integrand
	// can be elementary although it is not for a generic value. The verdict is shipped under the
	// same rule as the core's own Theorem 5.9.1 proofs (residue_criterion_verdict.go, point 2).
	if field.DerivOp == nil || field.FreeParameters == nil || field.HasAlgebraicConstants() {
		return nil, false
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	if !ok || !genericProofCoversBuilderConstants(inIntegrand, inDerivation, field) {
		return nil, false
	}
	// Theorem 5.9.1 makes the whole integral non-elementary as soon as one coefficient equation
	// has no solution, so the terms the hyperexponential case did integrate are not part of a
	// verdict: the result carries the proof alone. (The core also returns t^e·∫a_e for the failed
	// coefficient, which is not an antiderivative of anything here.)
	return &IntegrationResult{
		RationalPartNum:          NewPolyOverFieldZero(),
		RationalPartDen:          NewPolyOverFieldConst(rationalOne),
		IsElementary:             false,
		NonElementaryReason:      radicalBelowMonomialProofPrefix + ": " + cert.String(),
		NonElementaryCertificate: cert,
		TrigArg:                  inner.TrigArg,
		VarSubstitutions:         inner.VarSubstitutions,
	}, true
}

// radicalBelowMonomialProofPrefix opens the certified reason of a non-elementarity proof found over
// the re-presented tower.
const radicalBelowMonomialProofPrefix = "certified non-elementary (hyperexponential monomial over an algebraic coefficient field, Bronstein Theorem 5.9.1)"

// liftResultOverReorderedTower re-expresses a result whose polynomials are in t as one over the
// original tower, whose top generator is y: the rational part becomes a coefficient, as in
// liftIntegrationResultAsConstant, and every verdict field is kept.
func liftResultOverReorderedTower(inner *IntegrationResult) *IntegrationResult {
	out := liftIntegrationResultAsConstant(inner)
	out.NonElementaryReason = inner.NonElementaryReason
	out.NonElementaryCertificate = inner.NonElementaryCertificate
	out.NonElementarySemantics = inner.NonElementarySemantics
	return out
}
