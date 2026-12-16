package polynomial

// A certificate for a DECIDED negative of the quadratic basis split in rischDEQuadratic
// (Ferratica-resle).
//
// WHY. RischDEGeneral sends an equation Dy + f*y = g over k = k0(theta), theta^2 = Z, to
// RischDEAlgebraic, and returned its HasSolution = false WITHOUT a certificate. That negative is
// not always a proof: rischDEQuadraticCoupled answers "no" when its bounded search over Q(x) fails
// or when the inputs lie outside its domain, and Bronstein, Symbolic Integration I, p.214, says no
// algorithm is known for a Risch differential equation over a nonconstant algebraic extension. So
// nothing after the core could tell a proved negative from a failed search, and the Theorem 5.9.1
// obstruction that rests on it (IntegrateHyperexponentialPolynomial, p.162) could not be honoured.
// On RUBI 3.3 (g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^(1/2) the core proved in 0.1 s that the
// coefficient of (g+h*x)^m, Dv + (m*h/(g+h*x))*v = y with y^2 = a + b*log(...), has no solution,
// and parallel-Risch Phase 4 then searched for an elementary antiderivative for 450 s.
//
// THE PROOF. Let theta^2 = Z with Z in k0, theta not in k0, f and the coefficients g_0, g_1 of
// g = g_0 + g_1*theta in k0. Then Dtheta/theta = DZ/(2Z) is in k0, 1, theta is a k0-basis of
// k0(theta), and for y = u + v*theta with u, v in k0
//
//	Dy + f*y = (Du + f*u) + (Dv + (f + DZ/(2Z))*v)*theta,
//
// so Dy + f*y = g has a solution in k0(theta) iff Du + f*u = g_0 AND Dv + (f + DZ/(2Z))*v = g_1
// have solutions in k0. A PROVED negative of either component is a proved negative in k0(theta).
// This is the radical case of the basis split of rde_radical_coefficient.go (Ferratica-a4ra7,
// Step B), here over any tower of transcendental monomials rather than over C(x) only.
//
// HOW EACH HYPOTHESIS IS CHECKED.
//   - The component negative is a proof: the component result carries its own certificate. Every
//     Chapter 6 negative of RischDEGeneral does, and an algebraic-top negative does only through
//     this certificate, so an uncertified "no" (a failed search) never qualifies.
//   - theta is not in k0, i.e. Z is not a square in k0. Every generator of k0 is a Log, Exp or Tan
//     monomial over the field below it and the constant field has no algebraic constants, so k0 is
//     a purely transcendental extension of C(x) and a nonzero polynomial in its generators is a
//     nonzero element. Let t be the top generator of k0 (x when k0 = C(x)) and k1 the field below,
//     so k0 = k1(t) with t transcendental over k1. By Bronstein, Definition 4.3.1 and Theorem
//     4.3.1(iii), p.115 (D = k1, an integral domain), nu_inf(w^2) = 2*nu_inf(w) is even for every
//     w in k1(t)*. So Z is not a square in k0 when nu_inf(Z) = deg_t(den Z) - deg_t(num Z) is odd.
//   - theta is the radical the split assumes: the minimal polynomial is theta^2 - Z (monic, no
//     linear term) and the field's Dtheta equals (DZ/(2Z))*theta.
//
// SCOPE: a quadratic radical over a purely transcendental k0 whose radicand is PROVED a non-square
// in k0, either by an odd order at infinity in the top generator or by an odd-multiplicity
// squarefree factor of positive degree in it (radicandHasOddFactorInX, Ferratica-37wae).
// When neither test decides, the negative stays uncertified exactly as before.

const quadraticSplitNoSolutionStep = "RischDE over a quadratic radical (basis split)"

// quadraticSplitNoSolution returns the certificate that Dy + f*y = g has no solution in k0(theta),
// given that the component Dv + fj*v = gj (j = 0 for the coefficient of 1, j = 1 for theta) was
// proved to have no solution in k0. It returns nil, and the negative stays uncertified, unless the
// component result carries a certificate and 1, theta is a certified k0-basis.
func quadraticSplitNoSolution(field *DifferentialField, D *DiffOperator, minPoly *PolyOverField, theta string, Z *RationalFunc, j int, fj, gj *RationalFunc, component *RischDEResultRational) *NoSolutionCertificate {
	if component == nil || component.HasSolution || component.Certificate == nil {
		return nil
	}
	if !quadraticRadicalBasisCertified(field, D, minPoly, theta, Z) {
		return nil
	}
	cert := newNoSolution(quadraticSplitNoSolutionStep,
		"D(u + v*theta) = (Du + f*u) + (Dv + (f + DZ/(2Z))*v)*theta on the k0-basis 1, theta; Z is no square in k0, by its odd order at infinity (Bronstein Thm 4.3.1(iii), p.115) or by a squarefree factor of odd multiplicity",
		"%s^2 = %s; the coefficient of %s^%d forces Dv + (%s)v = %s, which has no solution in k0",
		theta, certValue(Z), theta, j, certValue(fj), certValue(gj))
	return withInner(cert, component.Certificate)
}

// quadraticRadicalBasisCertified reports, as a proof, that theta (the top generator of field) is a
// square root of Z not lying in the field k0 below it, so that 1, theta is a k0-basis of
// k0(theta) and Dtheta/theta = DZ/(2Z). A false result proves nothing.
func quadraticRadicalBasisCertified(field *DifferentialField, D *DiffOperator, minPoly *PolyOverField, theta string, Z *RationalFunc) bool {
	if field == nil || D == nil || minPoly == nil || Z == nil || Z.IsZero() || Z.Num == nil || Z.Den == nil || theta == "" {
		return false
	}
	if field.GetTopVariable() != theta || field.HasAlgebraicConstants() {
		return false
	}
	if ext := field.GetExtension(theta); ext == nil || ext.Type != ExtensionAlgebraic {
		return false
	}
	mp := normalizePolyOverFieldInput(minPoly)
	if mp.Degree() != 2 || mp.Const == nil || !mp.Const.Neg().Sub(Z).Simplify().IsZero() {
		return false
	}
	if lc := getCoeffAtDegree(mp, 2); lc == nil || !lc.Sub(rationalOne).Simplify().IsZero() {
		return false
	}
	if lin := getCoeffAtDegree(mp, 1); lin != nil && !lin.IsZero() {
		return false
	}
	k0 := field.GetSubField()
	if k0 == nil || rationalFuncDependsOnVar(Z, theta) {
		return false
	}
	for _, ext := range k0.Extensions {
		if ext == nil || (ext.Type != ExtensionLog && ext.Type != ExtensionExp && ext.Type != ExtensionTan) {
			return false
		}
	}
	top := k0.GetTopVariable()
	if top == "" {
		return false
	}
	// polyMVDegreeIn is 0 for a nonzero polynomial free of top (polyMVDegreeInVar would say -1).
	// Either test proves that Z is no square in k0 = k1(top): an odd order at infinity, or an
	// odd-multiplicity squarefree factor of positive degree in top (radicandHasOddFactorInX; the
	// generators of k1 are algebraically independent over the constants, so they play the role of
	// its parameters and Gauss's lemma applies in k1[top] as it does in Q(params)[x]). The second
	// covers radicands of even degree such as 1 - x^2 (Ferratica-37wae).
	order := polyMVDegreeIn(Z.Den, top) - polyMVDegreeIn(Z.Num, top)
	if order%2 == 0 && !radicandHasOddFactorInX(Z, top) {
		return false
	}
	// Dtheta = (DZ/(2Z))*theta in the field's own derivation.
	dTheta := D.VarDeriv[theta]
	if dTheta == nil {
		return false
	}
	eta := D.DerivRationalFunc(Z).Div(Z.Mul(NewRationalFuncFromInt(2))).Simplify()
	thetaVar := NewRationalFunc(NewPolyVar(theta), polyOne)
	diff := dTheta.Sub(eta.Mul(thetaVar)).Simplify()
	return diff.IsZero() || IsZeroInField(diff, field)
}
