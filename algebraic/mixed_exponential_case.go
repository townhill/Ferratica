package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// mixedExponentialBase certifies θ = exp(η) as a monomial over Q(x) with D(x) = 1.
// For nonconstant rational η, Dη cannot be the logarithmic derivative of a radical of Q(x):
// at a finite pole of η its derivative has order at least two, and if η is polynomial its
// nonzero derivative does not decay at infinity. Logarithmic derivatives of rational functions
// (and rational multiples of them) have only simple poles and decay at infinity. See Bronstein,
// Symbolic Integration I §5.1, Theorem 5.1.2. Callers check that their coefficients lie in this
// subfield, so the argument does not assume independence from other generators in the request.
func mixedExponentialBase(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if ext == nil || D == nil || field == nil || field.HasAlgebraicConstants() {
		return false
	}
	base := field.GetExtension(ext.BaseVar)
	x := field.BaseVar
	dx, dt := D.VarDeriv[x], D.VarDeriv[ext.BaseVar]
	if base == nil || base.Type != polynomial.ExtensionExp || base.Operand == nil || dx == nil || !dx.IsOne() || dt == nil {
		return false
	}
	vars, closed := splitFibreLowerFieldVars([]*polynomial.RationalFunc{base.Operand}, "", "", D)
	if !closed || len(vars) != 1 || vars[0] != x {
		return false
	}
	etaPrime := D.DerivRationalFunc(base.Operand).Simplify()
	theta := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	return !etaPrime.IsZero() && dt.Sub(theta.Mul(etaPrime)).Simplify().IsZero()
}

// The rational-operand shortcut certifies the subfield Q(x)(θ).
// For a larger coefficient field the full prefix must be certified.
func mixedExponentialMonomial(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	return mixedExpCoefficientField(ext, D, field) != nil
}

// mixedExponentialExtension reports that θ is adjoined as exp(η), with η free of θ and y and
// Dθ = θ·Dη. It does not certify θ as a monomial: a nonelementary verdict needs that
// (mixedExponentialMonomial), an answer needs only D(R) = f, which its caller checks exactly.
//
// So the constants of k may be any field K of characteristic 0 here: numeric radicals, pi and free
// parameters. Lemma 2.20 and Prop 2.24 (Bronstein 1990, pp.153–155), the source of the logarithms
// over θ = 0, do not restrict the constants either (Ferratica-k4jxt). The caller applies
// this only where θ is not a symbolic power (mixedExponentFreeOfLogarithms).
func mixedExponentialExtension(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	base := field.GetExtension(ext.BaseVar)
	dt := D.VarDeriv[ext.BaseVar]
	if base == nil || base.Type != polynomial.ExtensionExp || base.Operand == nil || dt == nil ||
		rationalFuncHasVar(base.Operand, ext.BaseVar) || rationalFuncHasVar(base.Operand, ext.ExtVar) {
		return false
	}
	d := D.DerivRationalFunc(base.Operand)
	return d != nil && dt.Sub(mxVarRF(ext.BaseVar).Mul(d)).Simplify().IsZero()
}

// mixedExponentFreeOfLogarithms reports that the exponent η of θ = exp(η) depends, directly or
// through the generators below θ, only on x, on constants, on exponentials and on algebraic
// generators. θ is then not a symbolic power u^c = exp(c·log u).
//
// It is the scope of the constructions over a constant field beyond Q (Ferratica-k4jxt).
// The mathematics does not need it: Lemma 2.20 and Prop 2.24 hold for any η. The pipeline does.
// A symbolic power has routes of its own after the core, which print closed forms, and a core
// that answers first takes their rows: 1/(x*sqrt(a+b*x^n)) came back as
//
//	Σ_{z: z^2 - 1/(n^2*a) = 0} z*log(-n*a*z + sqrt(a + exp(log(x)*n)*b))
//
// in place of (2/n)*arctan(sqrt(a+b*x^n)/sqrt(-a))/sqrt(-a), and so did 17 more RUBI rows over
// x^n, (c*x)^n, sin(x)^n and cosh(x)^n. CLAUDE.md §7: over such a tower the constructions stay as
// they were, with rational constants only. The complete version runs them over K as well, after
// the power routes have declined (Ferratica-filvg).
func mixedExponentFreeOfLogarithms(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	base := field.GetExtension(ext.BaseVar)
	if base == nil || base.Type != polynomial.ExtensionExp || base.Operand == nil {
		return false
	}
	seen := map[string]bool{}
	var free func(r *polynomial.RationalFunc) bool
	free = func(r *polynomial.RationalFunc) bool {
		if r == nil {
			return false
		}
		vars := map[string]bool{}
		polyMVVariablesInto(r.Num, vars)
		polyMVVariablesInto(r.Den, vars)
		for v := range vars {
			if v == field.BaseVar || seen[v] {
				continue
			}
			seen[v] = true
			if d, known := D.VarDeriv[v]; !known || d == nil || d.IsZero() {
				continue // a constant, whatever built it: log(2) is a number
			}
			e := field.GetExtension(v)
			if e == nil {
				return false
			}
			switch e.Type {
			case polynomial.ExtensionExp:
				if !free(e.Operand) {
					return false
				}
			case polynomial.ExtensionAlgebraic:
				if e.MinimalPoly == nil {
					return false
				}
				for _, c := range polyOverFieldCoefficients(e.MinimalPoly) {
					if c != nil && !free(c) {
						return false
					}
				}
			default:
				return false
			}
		}
		return true
	}
	return free(base.Operand)
}

// mixedConstantsAreIndeterminates reports that the constant symbols of the curve, of the derivation
// and of the given elements take values at which "nonzero as a symbol" means nonzero: declared
// parameters, algebraic numbers (reduced exactly modulo their minimal polynomials), and at most
// one other constant, of known transcendental value (ParameterRegistry.IndeterminatesAtTheirValues).
//
// The logarithms built over a constant field K divide by elements of K, and the exact check of
// D(R) = f is an identity in the symbols. It cannot see a relation between two constants: with e
// and exp(1) carried as independent symbols, (e*x-2)/sqrt((exp(1)-e)*x^2+exp(e*x)) came back
// "certified" as a root sum over z^2 + 1/(e - exp(1)), which divides by zero
// (Ferratica-k4jxt, review). A field that fails this test gets the constructions only with
// rational numbers, as before they ran over K.
//
// A symbol counts as a constant by its derivative, not by its place in the tower: exp(1) can be
// an extension of the field and is still a number.
func mixedConstantsAreIndeterminates(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	elements ...*polynomial.RationalFunc) bool {
	vars := map[string]bool{}
	addVars := func(r *polynomial.RationalFunc) {
		if r != nil {
			polyMVVariablesInto(r.Num, vars)
			polyMVVariablesInto(r.Den, vars)
		}
	}
	for _, e := range elements {
		addVars(e)
	}
	for _, c := range polyOverFieldCoefficients(ext.MinimalPoly) {
		addVars(c)
	}
	for _, d := range D.VarDeriv {
		addVars(d)
	}
	algebraicNumber := map[string]bool{}
	for _, e := range field.Extensions {
		if e == nil {
			return false
		}
		addVars(e.Operand)
		if e.MinimalPoly == nil {
			continue
		}
		for _, c := range polyOverFieldCoefficients(e.MinimalPoly) {
			addVars(c)
		}
		if e.Type == polynomial.ExtensionAlgebraic && (e.Deriv == nil || e.Deriv.IsZero()) {
			algebraicNumber[e.Var] = true
		}
	}
	if field.ConstField != nil {
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac == nil || ac.Rep == nil || ac.MinimalPoly == nil {
				return false
			}
			algebraicNumber[ac.Rep.Var] = true
			polyMVVariablesInto(ac.MinimalPoly, vars)
		}
	}
	var constants []string
	for v := range vars {
		if v == field.BaseVar || algebraicNumber[v] {
			continue
		}
		if d, known := D.VarDeriv[v]; known && d != nil && !d.IsZero() {
			continue // a generator of the tower
		}
		constants = append(constants, v)
	}
	return field.FreeParameters.IndeterminatesAtTheirValues(constants)
}

// mixedConstantInField returns c in a form free of nonconstant variables, or ok = false when c is
// not visibly a constant of k that the constructions may divide by. A rational number always is.
// Any other constant is one only over an exponential that is not a symbolic power
// (mixedExponentFreeOfLogarithms), and only when the constants of the field and of c are
// independent at their values (mixedConstantsAreIndeterminates). With algebraic constants the ratio of two
// proportional elements can keep x until it is reduced modulo their minimal polynomials, so the
// canonical form is tried too.
func mixedConstantInField(c *polynomial.RationalFunc, ext *AlgebraicExtension, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (*polynomial.RationalFunc, bool) {
	isConstant := func(r *polynomial.RationalFunc) bool {
		vars := map[string]bool{}
		polyMVVariablesInto(r.Num, vars)
		polyMVVariablesInto(r.Den, vars)
		for v := range vars {
			if D.ConstantVars != nil && D.ConstantVars[v] {
				continue
			}
			if d, ok := D.VarDeriv[v]; !ok || d == nil || !d.IsZero() {
				return false
			}
		}
		return true
	}
	if c == nil {
		return nil, false
	}
	if polynomial.IsConstantRational(c) {
		return c, true
	}
	if !mixedExponentFreeOfLogarithms(ext, D, field) {
		return nil, false
	}
	n := c
	if field.HasAlgebraicConstants() {
		var err error
		if n, err = kNormalize(c, field); err != nil || n == nil {
			return nil, false
		}
		if polynomial.IsConstantRational(n) {
			return n, true
		}
	}
	if !isConstant(n) || !mixedConstantsAreIndeterminates(ext, D, field, n) {
		return nil, false
	}
	return n, true
}

// mixedExponentialCaseOutcome runs the exponential mixed case of Bronstein 1990, Part 2, for an
// algebraic curve over k(θ), θ = exp(η). Two direct routes come first: the special-fibre
// construction, which supplies a verified logarithm, and the resultant criterion at the normal
// places (Prop 2.9), which can prove that no elementary integral exists. Both concern f itself.
// Then the general driver (mixedExponentialGeneralCase) runs. Over a k with algebraic generators only
// verified answers are possible (mixedExponentialAlgebraicBaseCase).
//
// On a curve that is not a radical the criterion is not applied to f here: the residues are read
// once, from the reduced remainder, by the step that also builds the log part from them
// (mixedExponentialGeneralCurve, Ferratica-6nbz4).
func mixedExponentialCaseOutcome(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if f == nil || f.Rep == nil || f.Extension == nil || basis == nil || D == nil || field == nil {
		return nil, false
	}
	monomial := mixedExponentialMonomial(f.Extension, D, field)
	if res, ok := mixedExponentialFibreLogs(f, basis, D, field, monomial, tracer); ok {
		return res, true
	}
	if !monomial {
		return mixedExponentialAlgebraicBaseCase(f, basis, D, field, tracer)
	}
	if !isRadicalMinimalPoly(f.Extension) {
		return mixedExponentialGeneralCurve(f, basis, D, field, tracer)
	}
	if res, ok := mixedExponentialIntegrandCriterion(f, D, field, tracer); ok {
		return res, true
	}
	return mixedExponentialGeneralCase(f, basis, D, field, tracer)
}

// mixedExponentialFibreLogs runs the two logarithm constructions on f, and nothing else: it returns
// an answer verified exactly against f or declines, and it never proves non-elementarity. θ need not
// be a certified monomial over a log/exp tower: an exponent free of logarithms over any field of
// constants is in scope, and so is a certified prefix with algebraic generators, whose exponent may
// contain logarithms (mixedAlgebraicPrefix).
func mixedExponentialFibreLogs(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, monomial bool, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if !monomial && !mixedExponentialFibreScope(f, D, field) {
		return nil, false
	}
	if res, ok := mixedZeroFibreLog(f, basis, D, field); ok {
		if tracer != nil {
			tracer.AddStep("Exponential mixed case (special fibre)",
				"Constructed logarithms from the sheets over θ = 0 and verified the full derivative identity exactly.", "")
		}
		return res, true
	}
	return mixedNormalFibreLog(f, basis, D, field)
}

func mixedExponentialFibreScope(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if mixedExponentFreeOfLogarithms(f.Extension, D, field) {
		return mixedExponentialExtension(f.Extension, D, field) &&
			mixedConstantsAreIndeterminates(f.Extension, D, field, polyOverFieldCoefficients(f.Rep)...)
	}
	lower, known, ok := mixedAlgebraicPrefix(f.Extension, D, field)
	if !ok {
		return false
	}
	known[f.Extension.BaseVar] = true
	for _, c := range append(polyOverFieldCoefficients(f.Rep), polyOverFieldCoefficients(f.Extension.MinimalPoly)...) {
		if !mixedPrefixDefined(c, known, lower) {
			return false
		}
	}
	return true
}

// mixedExponentialIntegrandCriterion applies the resultant criterion of Prop 2.9 (Bronstein 1990,
// p.138) to f as it stands. ok = false means that the criterion does not apply or proves nothing.
func mixedExponentialIntegrandCriterion(f *AlgebraicFunction, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	T, _ := mixedPoleDenominator(f, f.Extension.BaseVar)
	if T == nil || T.Degree() < 1 {
		return nil, false
	}
	cert, _ := certifyMixedResultantCriterion(f, T, D, field)
	if cert == nil {
		return nil, false
	}
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	// This proof is about f directly. There is no extracted part or second-kind decomposition.
	res := buildNonElementaryResultWithReason(zero, f, nil, nil, D, mixedResultantExpReasonPrefix+cert.Description)
	if res == nil || res.Certificate == nil {
		return nil, false
	}
	res.Certificate.MixedResultantCriterion = cert
	if tracer != nil {
		tracer.AddStep("Exponential mixed resultant criterion", cert.Proof, cert.Description)
	}
	return res, true
}

// mixedExponentialGeneralCase is the driver of the exponential case (Bronstein 1990, pp.148–155;
// docs/bronstein_1990_mixed_case.md §5.4) for y^n = a(θ) over a certified log/exp tower k:
//
//  1. remove the poles over θ = 0 by (S_exp2) (mixed_exponential_special_poles.go), so that the
//     special factor θ is not a repeated pole for step 2;
//  2. Hermite reduction at the normal places (Prop 2.2, pp.132–134);
//  3. remove the poles over θ = 0 and θ = ∞ of the normal remainder: what is left is REDUCED (p.148);
//  4. the residues at the normal and the special places, the residue divisor, its torsion and the
//     remainder in k (Props 2.22–2.24; mixed_exponential_residue_divisor.go).
//
// f = G' + (reduced remainder) is re-checked exactly before any verdict, a proof is returned only
// from a step that proves it, and an elementary answer only after exact differentiation against f.
//
// On other curves over Q(x), mixed_curve_reduction.go solves the coupled
// (S_exp) in local coordinates, and the residues of the reduced remainder
// give the log part or the Prop 2.9 verdict (mixedExponentialCurveDriver).
func mixedExponentialGeneralCase(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if f != nil && f.Extension != nil && !isRadicalMinimalPoly(f.Extension) {
		res, ok, _ := mixedExponentialCurveDriver(f, D, field, tracer)
		return res, ok
	}
	prob, _ := newMixedExpProblem(f, D, field)
	if prob == nil {
		return nil, false
	}
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	first, _ := prob.reduceSpecialPoles(f, false)
	if first == nil {
		return nil, false
	}
	if first.Proof != nil {
		return mixedExponentialNonElementary(zero, f, basis, D, first.Proof, tracer)
	}
	g, h, err := HermiteReduceWithField(first.Rest, basis, D, field)
	if err != nil || h == nil {
		return nil, false
	}
	if g == nil {
		g = zero
	}
	hermite := first.V.Add(g)
	if !decomposesExactly(f, hermite, h, D, field) {
		return nil, false
	}
	second, _ := prob.reduceSpecialPoles(h, true)
	if second == nil {
		return nil, false
	}
	if second.Proof != nil {
		return mixedExponentialNonElementary(hermite, h, basis, D, second.Proof, tracer)
	}
	G, reduced := hermite.Add(second.V), second.Rest
	if !decomposesExactly(f, G, reduced, D, field) {
		return nil, false
	}
	out, ok := prob.residueDivisorStage(reduced, basis)
	if !ok {
		return nil, false
	}
	if out.Proof != nil {
		return mixedExponentialNonElementary(G, reduced, basis, D, out.Proof, tracer)
	}
	res := out.Result
	res.RationalPart = G.Add(res.RationalPart)
	res, ok = verifyMixedCaseResult(f, res, basis, D, field)
	if ok && tracer != nil {
		tracer.AddStep("Exponential mixed case",
			fmt.Sprintf("Bronstein 1990: %d special-place term(s) removed by (S_exp2), Hermite reduction at the normal places, the residue divisor over the normal and special places, and the remainder in k; verified by exact differentiation.",
				first.Steps+second.Steps), "")
	}
	return res, ok
}

// mixedExponentialNonElementary builds the non-elementary result for a proof about h. The caller
// has checked f = g' + h exactly, so the proof transfers to f.
func mixedExponentialNonElementary(g, h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	cert *MixedExponentialCaseCertificate, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	res := buildNonElementaryResultWithReason(g, h, nil, basis, D, mixedExponentialProofPrefix+": "+cert.String())
	if res == nil || res.Certificate == nil {
		return nil, false
	}
	res.Certificate.MixedExponentialCase = cert
	if tracer != nil {
		tracer.AddStep("Exponential mixed case", cert.Reason, cert.Theorem)
	}
	return res, true
}

// mixedFibreUnit uses the fact that for monic P, Res(P,p) is the determinant of multiplication by p.
// Iterating norms tests invertibility even for reducible presentations.
// Denominators of each P are checked before adjoining its generator.
func mixedFibreUnit(p *polynomial.PolyMV, lower []*polynomial.Extension) bool {
	for i := len(lower) - 1; i >= 0; i-- {
		e := lower[i]
		q, err := polyMVToPolyOverField(p, e.Var)
		if err != nil || q == nil || q.IsZero() {
			return false
		}
		if q.Degree() == 0 {
			continue
		}
		norm, why := mixedResultantStep(e.MinimalPoly, q)
		if why != "" || norm == nil || norm.IsZero() {
			return false
		}
		p = norm.Num
	}
	return p != nil && !p.IsZero()
}

// mixedAlgebraicFibreDefined checks the domain of the special-fibre construction over a prefix with
// algebraic generators (mixedAlgebraicPrefix). When every generator below θ is algebraic, a
// nonconstant η has a pole on each component, so exp(η) is transcendental there (its logarithmic
// derivative dη has a pole of order > 1), and no independence of the algebraic generators is
// assumed. With logarithms or exponentials below θ the prefix certificate supplies it. Either way θ
// may be treated as an indeterminate in the norm checks.
func mixedAlgebraicFibreDefined(ext *AlgebraicExtension, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, g, g0 *polynomial.RationalFunc, coeff []*polynomial.RationalFunc) bool {
	lower, known, ok := mixedAlgebraicPrefix(ext, D, field)
	if !ok {
		return false
	}
	invertible := func(a *polynomial.RationalFunc) bool {
		return mixedPrefixDefined(a, known, lower) && mixedFibreUnit(a.Num, lower)
	}
	if !invertible(D.DerivRationalFunc(field.GetExtension(ext.BaseVar).Operand)) {
		return false
	}
	known[ext.BaseVar] = true
	for _, a := range coeff {
		if !mixedPrefixDefined(a, known, lower) {
			return false
		}
	}
	// y^n = g and the product of the sheet factors is g-g0.
	// The weights divide by Dg - g Dg0/g0 (or its multiple by b).
	if !invertible(g) || !invertible(g0) || !invertible(g.Sub(g0)) {
		return false
	}
	return invertible(D.DerivRationalFunc(g).Sub(g.Mul(D.DerivRationalFunc(g0)).Div(g0)))
}

// mixedZeroFibreLog constructs a generator from a split special fibre. On y² = g
// with g(0) = b² ≠ 0, y−b and y+b separate the two unramified places over θ = 0. Their ratio W
// gives a principal multiple of the difference of the two sheets when g−b² is a monomial in θ. This is a
// constructive case of the divisor step of Bronstein 1990, Prop. 2.24 (pp.154–155); Lemma 2.20
// (p.153) accounts for the logarithmic derivative at the special places. When the factors also
// meet other places, their log derivatives are still admissible if the full identity holds.
//
// In the power basis the coefficient of y in D(W)/W is (b·Dg − 2g·Db)/(g·(g−b²)), and its even
// coefficient is zero. Comparing the odd coefficients gives the unique possible rational scale.
// The independent field verification of both log terms with that scale is required to ship.
func mixedZeroFibreLog(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (*IntegrationResult, bool) {
	ext := f.Extension
	F := ext.MinimalPoly
	if F == nil || F.Degree() < 2 || !isRadicalMinimalPoly(ext) || !F.LeadingCoeff().Simplify().IsOne() ||
		F.Const == nil || f.Rep.Degree() < 1 || f.Rep.Degree() >= F.Degree() || (f.Rep.Const != nil && !f.Rep.Const.IsZero()) {
		return nil, false
	}
	g := F.Const.Neg().Simplify()
	coeff := coeffsFromPoly(f.Rep, F.Degree())
	vars, closed := splitFibreLowerFieldVars(append(coeff, g), ext.BaseVar, "", D)
	if !closed {
		return nil, false
	}
	if field.HasAlgebraicConstants() && !mixedExponentFreeOfLogarithms(ext, D, field) {
		return nil, false
	}
	gPoly, ok := rationalFuncAsPolyInVar(g, ext.BaseVar, ext.ExtVar)
	if !ok || gPoly.Degree() < 1 {
		return nil, false
	}
	g0 := coeffsFromPoly(gPoly, 1)[0]
	for _, v := range vars {
		if mixedResultantLowerVarKnown(v, D, field) != "" {
			// A constructive identity can also be checked over an algebraic
			// coefficient field. Keep the resultant obstruction's hypotheses
			// unchanged: this certificate is only for the logarithms below.
			if !mixedAlgebraicFibreDefined(ext, D, field, g, g0, coeff) {
				return nil, false
			}
			break
		}
	}
	if F.Degree() > 2 {
		if res, ok := mixedConjugateFibreLog(f, basis, D, field, g, g0, coeff, nil); ok {
			return res, true
		}
		// A rational power may present a repeated radicand. Apply
		// Trager App. A.2 in the existing field. A fresh principal
		// radical could select a different branch.
		if squarefreeInMainVar(gPoly) {
			return nil, false
		}
		plan, ok := smallerRadicalModel(ext, F.Degree(), g)
		if !ok {
			return nil, false
		}
		rep, ok := plan.toNew(f.Rep)
		if !ok {
			return nil, false
		}
		g0, ok = thetaValueAtZero(plan.newRad, ext.BaseVar)
		if !ok {
			return nil, false
		}
		return mixedConjugateFibreLog(f, basis, D, field, plan.newRad, g0, coeffsFromPoly(rep, F.Degree()), plan)
	}
	a := coeff[1].Simplify()
	b, ok := sqrtInLowerField(g0)
	if !ok {
		return mixedConjugateFibreLog(f, basis, D, field, g, g0, coeff, nil)
	}
	if b.IsZero() {
		return nil, false
	}
	Dg, Db := D.DerivRationalFunc(g), D.DerivRationalFunc(b)
	num := b.Mul(Dg).Sub(g.Add(g).Mul(Db)).Simplify()
	if num.IsZero() {
		return nil, false
	}
	c := a.Mul(g).Mul(g.Sub(g0)).Div(num).Simplify()
	if c, ok = mixedReduceLower(c, ext, D, field); !ok {
		return nil, false
	}
	c, ok = mixedConstantInField(c, ext, D, field)
	if !ok || c.IsZero() || !squarefreeInMainVar(gPoly) {
		return nil, false
	}
	y := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1)
	shift := polynomial.NewPolyOverFieldConst(b)
	return verifyMixedCaseResult(f, &IntegrationResult{
		IsElementary: true,
		LogTerms: []LogTerm{
			{Coeff: c, Argument: NewAlgebraicFunction(y.Sub(shift), ext)},
			{Coeff: c.Neg(), Argument: NewAlgebraicFunction(y.Add(shift), ext)},
		},
	}, basis, D, field)
}

// Over a normal fibre the sheet values can be recovered from the
// poles of the input. In the identity below, g times each nonzero
// coefficient has denominator dividing g−g0. For a single fibre, g mod the common
// denominator is a scalar g0. Otherwise separate the pole groups before
// recovering the weights. No choice of an individual root is needed.
func mixedNormalFibreLog(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*IntegrationResult, bool) {
	ext := f.Extension
	n, g, ok := simpleRadicalRadicand(ext)
	if !ok || n < 2 || f.Rep == nil || f.Rep.Degree() < 1 || f.Rep.Degree() >= n ||
		(field.HasAlgebraicConstants() && !mixedExponentFreeOfLogarithms(ext, D, field)) {
		return nil, false
	}
	coeff := coeffsFromPoly(f.Rep, n)
	if !coeff[0].IsZero() {
		return nil, false
	}
	P, ok := rationalFuncAsPolyInVar(g, ext.BaseVar, ext.ExtVar)
	if !ok || P.Degree() < 1 {
		return nil, false
	}
	T, why := mixedPoleDenominator(f.Scale(g), ext.BaseVar)
	if why != "" || T == nil || T.Degree() < 1 {
		return nil, false
	}
	_, rem, err := polynomial.PolyDivide(P, T)
	if err != nil || rem == nil {
		return nil, false
	}
	if rem.Degree() > 0 {
		return mixedSeparateFibres(f, basis, D, field, g, P, T, coeff)
	}
	if rem.Const == nil || rem.Const.IsZero() {
		return nil, false
	}
	g0 := rem.Const.Simplify()
	if rationalFuncHasVar(g0, ext.BaseVar) || rationalFuncHasVar(g0, ext.ExtVar) {
		return nil, false
	}
	if !g0.Sub(coeffsFromPoly(P, 1)[0]).Simplify().IsZero() {
		if res, ok := mixedConjugateFibreLog(f, basis, D, field, g, g0, coeff, nil); ok {
			return res, true
		}
	}
	// Polynomial terms in g*f disappear on reduction at the poles.
	// Recover the weights there even when the global quotient varies.
	terms, ok := mixedFibreTerms(ext, D, field, g, g0, coeff, T)
	if !ok {
		return nil, false
	}
	return mixedCompleteFibreLogs(f, basis, D, field, terms)
}

// mixedSeparateFibres applies the partial fraction decomposition of
// Trager, Appendix A.2, to each power coordinate. For a factor H of T
// with g = b mod H, multiplying g*a_k by (g-b)/(Dg-g*Db/b) kills the
// contributions regular at H. Its residue class is the required scalar
// d_k. Distinct primes over b belong to the same trace. The global
// derivative check also accounts for the polynomial part at infinity.
func mixedSeparateFibres(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, g *polynomial.RationalFunc, P, T *polynomial.PolyOverField, coeff []*polynomial.RationalFunc) (*IntegrationResult, bool) {
	factors, err := factorPolyOverKx(T, "")
	if err != nil || len(factors) < 2 {
		return nil, false
	}
	var seen []*polynomial.RationalFunc
	var terms []LogTerm
	for _, H := range factors {
		_, r, err := polynomial.PolyDivide(P, H)
		if err != nil || r == nil || r.Degree() != 0 || r.Const == nil || r.Const.IsZero() {
			return nil, false
		}
		b := r.Const.Simplify()
		duplicate := false
		for _, prev := range seen {
			if prev.Sub(b).Simplify().IsZero() {
				duplicate = true
				break
			}
		}
		if duplicate {
			continue
		}
		seen = append(seen, b)
		part, ok := mixedFibreTerms(f.Extension, D, field, g, b, coeff, H)
		if !ok {
			return nil, false
		}
		terms = append(terms, part...)
	}
	return mixedCompleteFibreLogs(f, basis, D, field, terms)
}

// Remove the trace in the original field and solve (E3) for the
// remainder, as in mixedLogCaseWithLogTerm. Only a positive result
// transfers. A failed reconstruction gives no residue obstruction.
func mixedCompleteFibreLogs(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, terms []LogTerm) (*IntegrationResult, bool) {
	if len(terms) == 0 {
		return nil, false
	}
	if res, ok := verifyMixedCaseResult(f, &IntegrationResult{IsElementary: true, LogTerms: terms}, basis, D, field); ok {
		return res, true
	}
	if _, ok := mixedLogCaseInScope(basis, D, field); !ok {
		return nil, false
	}
	h := f
	for _, term := range terms {
		v, ok, err := logTermDerivative(term, basis, D, field)
		if err != nil || !ok || v == nil {
			return nil, false
		}
		h = h.Add(v.Scale(polynomial.NewRationalFuncFromInt(-1)))
	}
	alg := SolveLogarithmicGlobalAlgebraicPart(h, D, field)
	if alg.Status != GlobalAlgebraicPartSolved {
		return nil, false
	}
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	return mixedLogCaseElementary(f, zero, alg, basis, D, field, terms...)
}

// A regular quotient N/D represents a lower-field scalar d at H iff
// N mod H = d (D mod H). Cancel before reduction to remove the pole.
func mixedFibreScalar(v *polynomial.RationalFunc, H *polynomial.PolyOverField) (*polynomial.RationalFunc, bool) {
	num, den, ok := thetaFraction(v, H.Var)
	if !ok {
		return nil, false
	}
	_, a, e1 := polynomial.PolyDivide(num, H)
	_, b, e2 := polynomial.PolyDivide(den, H)
	if e1 != nil || e2 != nil || a == nil || b == nil || b.IsZero() {
		return nil, false
	}
	if a.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	if a.Degree() != b.Degree() {
		return nil, false
	}
	d := a.LeadingCoeff().Div(b.LeadingCoeff()).Simplify()
	return d, polyOverFieldVanishes(a.Sub(b.Mul(polynomial.NewPolyOverFieldConst(d))))
}

// For b^n=g0≠0 in the lower field, differentiation of log(y−b) gives, in
// coordinate y^k, 0<k<n, the coefficient
//
//	b^(n−k) (Dg − g Dg0/g0) / (n g (g−g0)).
//
// Sum these logs with weights z=d/b^(n−k). Orthogonality of the
// n-th roots of unity cancels every other coordinate, including the
// scalar one. Matching the target coefficient determines d. Put
// e=gcd(n,k), m=n/e and h=(n−k)/e. The distinct weights satisfy
// z^m=d^m/g0^h, which must be constant. Each occurs e times, and
// the product of the e arguments for one weight is y^e−b^e.
// Recover b^e = z^j g0^((1+h*j)/m) / d^j with h*j ≡ −1 mod m.
// Work orbit by orbit and check the sum of all logarithmic derivatives
// independently in the input field (Bronstein 1990, Lemma 2.20).
func mixedConjugateFibreLog(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, g, g0 *polynomial.RationalFunc, coeff []*polynomial.RationalFunc, plan *radicalExponentNormalization) (*IntegrationResult, bool) {
	ext := f.Extension
	if plan != nil {
		ext = plan.newExt
	}
	terms, ok := mixedFibreTerms(ext, D, field, g, g0, coeff, nil)
	if !ok {
		return nil, false
	}
	if plan != nil {
		for i, term := range terms {
			old, ok := plan.mapLogTermToOld(term)
			if !ok {
				return nil, false
			}
			terms[i] = old
		}
	}
	return verifyMixedCaseResult(f, &IntegrationResult{IsElementary: true, LogTerms: terms}, basis, D, field)
}

func mixedFibreTerms(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	g, g0 *polynomial.RationalFunc, coeff []*polynomial.RationalFunc, H *polynomial.PolyOverField) ([]LogTerm, bool) {
	if g0 == nil || g0.IsZero() {
		return nil, false
	}
	den := D.DerivRationalFunc(g).Sub(g.Mul(D.DerivRationalFunc(g0)).Div(g0)).Simplify()
	if den.IsZero() {
		return nil, false
	}
	n := ext.MinimalPoly.Degree()
	var terms []LogTerm
	for k, a := range coeff {
		if k == 0 || a == nil || a.IsZero() {
			continue
		}
		d := a.Mul(g).Mul(g.Sub(g0)).Div(den).Simplify()
		if H != nil {
			var ok bool
			d, ok = mixedFibreScalar(d, H)
			if !ok {
				return nil, false
			}
			if d.IsZero() {
				continue
			}
		}
		if d.IsZero() {
			return nil, false
		}
		e := gcdInt(n, k)
		m, h := n/e, (n-k)/e
		q, ok := mixedReduceLower(powRationalFunc(d, m).Div(powRationalFunc(g0, h)).Simplify(), ext, D, field)
		if !ok {
			return nil, false
		}
		q, ok = mixedConstantInField(q, ext, D, field)
		if !ok || q.IsZero() {
			return nil, false
		}
		if n == 2 {
			b, ok := mixedReduceLower(g0.Div(d).Neg(), ext, D, field)
			if !ok {
				return nil, false
			}
			terms = append(terms, mixedQuadraticTrace(ext, field, q, mxVarRF(ext.ExtVar), b))
			continue
		}
		j := 1
		for (1+h*j)%m != 0 {
			j++
		}
		B, ok := mixedReduceLower(powRationalFunc(g0, (1+h*j)/m).Div(powRationalFunc(d, j)).Simplify(), ext, D, field)
		if !ok {
			return nil, false
		}
		z := "z"
		for z == field.BaseVar || z == ext.ExtVar || field.GetExtension(z) != nil || rationalFuncHasVar(g, z) || rationalFuncHasVar(B, z) {
			z += "z"
		}
		P := polynomial.NewPolyOverFieldMonomial(z, polynomial.NewRationalOne(), m).Sub(polynomial.NewPolyOverFieldConst(q))
		factors, err := factorResiduePolynomial(P, field)
		if err != nil || len(factors) == 0 {
			return nil, false
		}
		arg := polynomial.NewPolyOverFieldConst(powRationalFunc(mxVarRF(ext.ExtVar), e)).Sub(polynomial.NewPolyOverFieldMonomial(z, B, j))
		for _, factor := range factors {
			if factor.Degree() == 1 {
				c := factor.Const.Neg().Div(factor.LeadingCoeff()).Simplify()
				v := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), e).Sub(polynomial.NewPolyOverFieldConst(B.Mul(powRationalFunc(c, j))))
				terms = append(terms, LogTerm{Coeff: c, Argument: NewAlgebraicFunction(v, ext)})
				continue
			}
			_, r, err := polynomial.PolyDivide(arg, factor)
			if err != nil || r == nil || r.IsZero() {
				return nil, false
			}
			pair := factor.Degree() == 2 && coeffsFromPoly(factor, 3)[1].IsZero() && r.Degree() == 1
			terms = append(terms, LogTerm{CoeffPoly: factor, AlgArgument: r, ExplicitRootPair: pair})
		}
	}
	return terms, len(terms) > 0
}
