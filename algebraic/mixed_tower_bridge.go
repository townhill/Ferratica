package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// mixed_tower_bridge.go (Ferratica-6nbz4): the mixed case of Bronstein 1990 on a nested radical
// tower that the polynomial package has re-presented as ONE curve k(theta)[Y]/(F) over a log or exp
// monomial theta (polynomial/nested_tower_representation.go).
//
// CALL FLOW. polynomial.integrateAlgebraicWrapper -> integrateNestedTowerOnCurve
// (polynomial/nested_tower_hook.go) -> integrateMixedTowerFromPolynomial (registered here) ->
// mixedTowerOutcome -> mixedGeneralCurveOutcome (mixed_general_curve_outcome.go), the one mixed-case
// entry for a curve over a log or exp monomial. The answer goes back through
// algebraicResultToPolynomial and is transported to the tower's own generators on the polynomial side.
// A second caller (Ferratica-kxyhr.1, polynomial/curve_presentation_mixed.go) sends a curve
// whose generator had a pole at theta = 0 only, rescaled to the integral model Y = theta^c * y: the
// registered integrator has already run its Trager pipeline on that curve, and its mixed case
// declined because y was not integral over k[theta] (Bronstein 1990, p.130), or was not reached
// (rewriteToStandardBaseDerivation, when integrand and curve are free of the lower generators).
//
// WHY NOT THE REGISTERED INTEGRATOR. integrateFromPolynomial runs the whole Trager pipeline
// (IntegrateWithFieldTraced) before it reaches the mixed case. Trager's algorithm is for a curve over
// constants; over the monomial theta its residue and divisor steps do not apply, and on
// F = Y^4 - 2*x*Y^2 + x^2 - x - theta that pipeline was reported (in this bead's briefing, not
// re-measured here) not to return in 600 s, inside integrateWithInfinityModel ->
// polynomialRouteOutcome -> CoupledODESystem.Solve. Here only the curve model, the integral basis, the
// conversion of the integrand and the mixed case run.
//
// COST. The mixed case takes no deadline. Measured through the public CLI (2026-12-23): on the
// quartic above a decided call took 1 to 2 s; d/dx of an algebraic part plus a logarithm on
// Y^4 - 2*x*Y^2 + x^2 - x - theta^3 took 12 s; curves of degree 6 took 1 to 13 s. The caller bounds how
// often it calls (nestedTowerMaxDeclinedCurveCalls) and which degrees it sends ahead of the wrapper's
// hang guard (nestedTowerMaxDegreeAheadOfHangGuard); nothing here bounds one call.
//
// WHAT COMES BACK. handled=true carries either
//   - an elementary antiderivative verified by exact differentiation against the integrand in
//     k(theta)[Y]/(F) (VerifiedExactly, exported as CertifiedInFunctionField). This needs no field
//     property: F is squarefree, the ring is a product of fields, and an identity verified in the ring
//     holds in each of them (Lang, Algebra, Ch. II Thm 2.1 and Cor 2.2, printed pp.94-95); or
//   - a proof that no elementary integral exists. Bronstein's criteria are theorems about a FIELD
//     k(theta, y), so such a verdict is passed on only when this file has certified that F is
//     irreducible over Q(x, theta) (towerCurveIsCertifiedField). Without that certificate the verdict is
//     withheld and the call declines. The caller applies one more rule before it passes a verdict on:
//     the proof takes every constant symbol for an indeterminate, so it is withheld when the tower
//     carries builder constants such as log(x^2) - 2*log(x)
//     (polynomial/nested_tower_hook.go, genericProofBlockedByConstants).
// Everything else is handled=false: "not decided here", never a statement about the integral.
//
// WHERE VERDICTS COME FROM. A re-presented tower can be a RADICAL curve: sqrt(x*sqrt(x+log(x))) is
// Y with Y^4 = x^2*(x + theta). The drivers then take their radical path, which decides: such integrands
// are proved non-elementary with the proof the same function gets when written with one radical,
// (x^2*(x+log(x)))^(1/4), and their elementary siblings are integrated, logarithms included. On a
// general curve (sqrt(x+sqrt(x+log(x))) is Y^4 - 2*x*Y^2 + x^2 - x - theta) the entry runs Hermite
// reduction, then reads the residues of the remainder once: the log part of Prop 2.13, accepted only
// after exact differentiation, and the resultant criterion of Prop 2.9, the one negative verdict, which
// needs its own certificate that F is irreducible (mixed_general_curve.go).

func init() {
	polynomial.RegisterMixedTowerIntegrator(integrateMixedTowerFromPolynomial)
	polynomial.RegisterMixedFibreLogIntegrator(integrateMixedFibreLogsFromPolynomial)
}

// integrateMixedFibreLogsFromPolynomial is the polynomial.MixedFibreLogIntegrator: the two logarithm
// constructions of the exponential mixed case on a radical curve y^n = g over θ = exp(η), without
// residues or divisors. Over an algebraic k the algebraic part is removed first when they fail on the
// integrand itself (mixedExponentialAlgebraicBaseCase). It returns only an answer verified exactly on the curve.
func integrateMixedFibreLogsFromPolynomial(fNum, fDen, minimalPoly *polynomial.PolyOverField, theta, curveVar string,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, bool) {
	if fNum == nil || fDen == nil || minimalPoly == nil || D == nil || field == nil {
		return nil, false
	}
	ext := NewAlgebraicExtension(minimalPoly, theta, curveVar)
	if !isRadicalMinimalPoly(ext) || !mixedExponentialExtension(ext, D, field) {
		return nil, false
	}
	f, err := mixedTowerIntegrand(fNum, fDen, ext)
	if err != nil || f.Rep == nil {
		return nil, false
	}
	basis, err := ComputeIntegralBasis(ext)
	if err != nil || basis == nil {
		return nil, false
	}
	monomial := mixedExponentialMonomial(ext, D, field)
	res, ok := mixedExponentialFibreLogs(f, basis, D, field, monomial, tracer)
	if !ok && !monomial {
		res, ok = mixedExponentialAlgebraicBaseCase(f, basis, D, field, tracer)
	}
	if !ok || !res.VerifiedExactly || mixedTowerResultNotConvertedWhole(res) != "" {
		return nil, false
	}
	out, err := algebraicResultToPolynomial(res, ext.BaseVar)
	return out, err == nil && out != nil
}

const mixedTowerSection = "Mixed case on the re-presented tower (Bronstein 1990)"

// integrateMixedTowerFromPolynomial is the polynomial.MixedTowerIntegrator: fNum/fDen is the integrand
// on the curve k(theta)[curveVar]/(minimalPoly), D and field the curve's derivation and tower.
func integrateMixedTowerFromPolynomial(fNum, fDen, minimalPoly *polynomial.PolyOverField, theta, curveVar string,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, bool) {
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	if fNum == nil || fDen == nil || minimalPoly == nil || D == nil || field == nil {
		return nil, false
	}
	tracer.PushSection(mixedTowerSection)
	defer tracer.PopSection()
	decline := func(why string) (*polynomial.IntegrationResult, bool) {
		tracer.AddStep("Mixed case declined", why+" This is a decline, not a statement about the integral.", "")
		return nil, false
	}

	ext := NewAlgebraicExtension(minimalPoly, theta, curveVar)
	tracer.AddStep("Curve model",
		fmt.Sprintf("k(%s)[%s]/(F): the whole algebraic part of the tower as one curve over the monomial %s (Bronstein 1990, p.119: y algebraic over k(θ), θ an elementary monomial over k)", theta, curveVar, theta),
		minimalPoly.String())
	basis, err := ComputeIntegralBasis(ext)
	if err != nil || basis == nil {
		return decline(fmt.Sprintf("The integral basis of the curve over k[%s] was not computed (%v).", theta, err))
	}
	tracer.AddStep("Integral basis",
		fmt.Sprintf("computed %d module generators for the integral closure of k[%s] in the curve's function ring", len(basis.Elements), theta), "")
	f, err := mixedTowerIntegrand(fNum, fDen, ext)
	if err != nil {
		return decline(fmt.Sprintf("The integrand is not an element of the curve's ring (%v).", err))
	}

	res, ok := mixedTowerOutcome(f, basis, D, field, tracer)
	if !ok || res == nil {
		return decline(mixedTowerDeclineNote(basis, D, field))
	}
	if !res.IsElementary {
		if res.Certificate == nil || !res.Certificate.provesNonElementary() {
			return decline("The mixed case ended without an antiderivative and without a proof.")
		}
		if !towerCurveIsCertifiedField(ext, D, field) {
			return decline("The mixed case reported a proof that no elementary integral exists, but F was not certified irreducible here, so the tower is not known to be a field and the verdict is withheld.")
		}
	} else if !res.VerifiedExactly {
		// The same exact check the drivers use for their own answers; it never changes the answer.
		if !verifyIntegrationResultExactly(f, res, basis, D, field) {
			return decline("The mixed case returned an antiderivative that exact differentiation on the curve did not confirm.")
		}
		res.VerifiedExactly = true
	}
	if why := mixedTowerResultNotConvertedWhole(res); why != "" {
		return decline("The result could not be written for the polynomial layer without loss (" + why + ").")
	}
	traceAlgebraicOutcome(tracer, res, nil)
	out, err := algebraicResultToPolynomial(res, ext.BaseVar)
	if err != nil || out == nil {
		return decline(fmt.Sprintf("The result could not be written for the polynomial layer (%v).", err))
	}
	return out, true
}

// mixedTowerResultNotConvertedWhole says why algebraicResultToPolynomial would not carry an elementary
// result over term for term, or "" when it would. That conversion skips an arctan term whose argument
// it cannot convert, keeps only the constant coefficient of an arcsin argument, and reads the argument
// of a rational-coefficient logarithm without a nil check, while the result keeps the certificate of
// the exact check made BEFORE the conversion. The mixed case on a curve is not expected to return such
// a term; if it does, the bridge declines, because a certified answer with a term missing is a wrong
// answer.
func mixedTowerResultNotConvertedWhole(res *IntegrationResult) string {
	if res == nil || !res.IsElementary {
		return ""
	}
	for i, lt := range res.LogTerms {
		hasArgument := lt.Argument != nil && lt.Argument.Rep != nil
		switch {
		case lt.IsArcsin:
			return fmt.Sprintf("term %d is an arcsin, whose argument the conversion cuts to its constant coefficient", i+1)
		case lt.IsArctan:
			if !hasArgument {
				return fmt.Sprintf("arctan term %d has no argument", i+1)
			}
			if rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lt.Argument.Rep); err != nil || rf == nil {
				return fmt.Sprintf("the argument of arctan term %d is not a rational function of the generators", i+1)
			}
		case !lt.IsAlgebraic() && !hasArgument:
			return fmt.Sprintf("logarithm %d has no argument", i+1)
		}
	}
	return ""
}

// mixedTowerOutcome is the ONE place the mixed-case entry is called for a re-presented tower:
// mixedGeneralCurveOutcome (mixed_general_curve_outcome.go), which runs Bronstein 1990, Part 2, the
// logarithmic case (pp. 139-148) when theta is a logarithm and the exponential case (pp. 148-159) when
// it is an exponential (page ranges as in docs/bronstein_1990_mixed_case.md), and the exact sequence
// Hermite reduction -> log part -> Prop 2.9 where the driver's own scope test fails (a second monomial
// below theta). ok=false is a decline; ok=true is an elementary result or a typed proof.
//
// To switch a re-presented tower to another mixed-case entry, change the call in this function only.
func mixedTowerOutcome(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if f == nil || f.Extension == nil || basis == nil || D == nil || field == nil {
		return nil, false
	}
	theta := field.GetExtension(f.Extension.BaseVar)
	if theta == nil {
		return nil, false
	}
	switch theta.Type {
	case polynomial.ExtensionLog, polynomial.ExtensionExp:
		return mixedGeneralCurveOutcome(f, basis, D, field, tracer)
	}
	return nil, false
}

// mixedTowerIntegrand converts fNum/fDen to an element of the curve's ring. A denominator that is a
// zero divisor there has no inverse, and the conversion fails instead of dividing by it.
func mixedTowerIntegrand(fNum, fDen *polynomial.PolyOverField, ext *AlgebraicExtension) (*AlgebraicFunction, error) {
	// A polynomial whose only term is a constant in the main variable can still carry the curve
	// generator inside that constant; write it as a polynomial in the generator, as
	// integrateFromPolynomial does.
	if fNum.Var == "" && fNum.Const != nil && polyMVContainsVar(fNum.Const.Num, ext.ExtVar) {
		fNum = reformulateMixedPolynomial(fNum.Const.Num, ext.ExtVar)
	}
	if fDen.Var == "" && fDen.Const != nil && polyMVContainsVar(fDen.Const.Num, ext.ExtVar) {
		fDen = reformulateMixedPolynomial(fDen.Const.Num, ext.ExtVar)
	}
	f, err := rationalToAlgebraicFunction(fNum, fDen, ext)
	if err != nil {
		return nil, fmt.Errorf("convert integrand to the curve: %w", err)
	}
	return f, nil
}

// towerCurveIsCertifiedField requires a certificate over the actual
// coefficient field, including every generator below θ.
func towerCurveIsCertifiedField(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	cv, ok := mixedIntegrationCurveBase(ext, D, field)
	return ok && cv.certifyField(ext.MinimalPoly)
}

// mixedTowerDeclineNote says, for the trace, how far the drivers' own scope tests let the curve in. The
// drivers do not report which later step declined. A re-presented tower can be a radical curve
// (sqrt(x*sqrt(x+log(x))) is Y^4 = x^2*(x + theta)), which the drivers take on their radical path.
func mixedTowerDeclineNote(basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	ext := basis.Extension
	theta := field.GetExtension(ext.BaseVar)
	if theta == nil {
		return fmt.Sprintf("%s is not a generator of the curve's tower.", ext.BaseVar)
	}
	radical := isRadicalMinimalPoly(ext)
	curve := "a general curve"
	if radical {
		curve = "a radical curve y^n = g"
	}
	if theta.Type == polynomial.ExtensionLog {
		if why, ok := mixedLogCaseInScope(basis, D, field); !ok {
			return "The logarithmic mixed case does not take this curve: " + why + "."
		}
		return fmt.Sprintf("The logarithmic mixed case took the curve (%s over a logarithm) and did not decide the integrand: one of its steps (Hermite reduction, the residues, the log part, or the algebraic part of the remainder) declined.", curve)
	}
	if !mixedExponentialMonomial(ext, D, field) {
		return fmt.Sprintf("The exponential mixed case does not take this curve: %s is not an exponential monomial it accepts.", ext.BaseVar)
	}
	if !radical {
		if _, ok := mixedIntegrationCurveBase(ext, D, field); !ok {
			return "The exponential mixed case does not take this curve: the general curve needs a certified lower tower."
		}
	}
	return fmt.Sprintf("The exponential mixed case took the curve (%s over an exponential) and did not decide the integrand: one of its steps (the special-fibre logarithms, the resultant criterion, the reduction at the special and normal places, or the log part) declined.", curve)
}
