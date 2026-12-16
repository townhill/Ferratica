package polynomial

import (
	"fmt"
)

// Squarefree factorization and partial fractions over a constant field with algebraic generators.
//
// THE DEFECT. K = Q(params)(alpha), alpha^2 = R, is a field when R is not a square (Lang, Algebra,
// Ch. VI §9 Thm 9.1, printed p.297), and Trager Ch.5 §5.2 (printed p.276) lets the coefficient field
// be exactly that: "additional parameters or algebraic numbers". Hermite reduction needs the
// squarefree factorization of the denominator in k[t] (Bronstein Thm 5.3.1, printed p.138, "using
// only the extended Euclidean algorithm in k[t]") and ResidueReduce needs f simple (box, printed
// p.153). The core computes both with alpha as an indeterminate, so a multiplicity that exists only
// modulo alpha^2 - R is invisible:
//
//	(b+c)*E^2 + 2*alpha*E + (b-c) = ((b+c)*E + alpha)^2/(b+c)  when alpha^2 = (b+c)(b-c),
//
// but with alpha free it is squarefree. Hermite then leaves the double pole in place and the
// Rothstein-Trager resultant Res(d, a - z*Dd) has leading coefficient Res(d, Dd), the discriminant,
// which is zero in K: a root sum over a polynomial with no roots.
//
// THE MATHEMATICS is that of integrate_imaginary_partial_fractions.go (Ferratica-klwpd),
// which proves it for K = Q(i)(params) and nowhere uses that i is special: lowest terms over K,
// division with remainder, Yun with every gcd in K[t], and the Chinese remainder theorem give
//
//	N/D = P + sum_k a_k / D_k^k,   D_k squarefree and coprime to a_k over K,
//
// and a nonzero element of K is a nonzero polynomial in alpha, so each piece is squarefree and
// coprime with alpha free as well, and the ordinary code is correct on it. The denominator reaches
// the core as the FREE product D_k * ... * D_k, whose multiplicity the free gcds can see. The split
// is over the top generator t of the tower: for a transcendental t, K(x, lower generators)[t] is a
// polynomial ring over a field in which alpha is still algebraic of the same degree, and integration
// is linear, so each piece goes back through Integrate.
//
// SCOPE AND SAFETY.
//   - Only an integrand mentioning an algebraic constant other than sqrt(-1), which keeps its own
//     paths, and only when a lower algebraic generator does not occur in the coefficients: its
//     relation is not known to this arithmetic.
//   - The ordinary code runs unchanged unless the structure over K differs from the free one
//     (constantFieldSplitNeeded), and that is decided at a specialization first: a parametric gcd
//     over Q(params)(alpha) is expensive, and an integrand with no hidden structure must not pay it.
//   - The decomposition is certified modulo the relations (certifyKDecomposition). Any error, a failed
//     certificate, or a piece the integrator does not finish means "not handled". Declining is not a
//     proof of anything.
//   - CLAUDE.md §7 override: the Euclidean algorithm over Q(params)(alpha)[t] swells, so the K[t]
//     arithmetic of one integrand runs under constantFieldSplitWorkBudget and a degree cap, and over
//     either it declines. What should change this is a specialize-and-lift squarefree factorization
//     over K, which needs no gcd over Q(params)(alpha). The ordinary code then sees the free
//     structure, as it always has, and radicalRelationDefect withholds a degenerate answer.

// constantFieldSplitMaxDegree bounds the degree in the top generator of the numerator and of the
// denominator that tryIntegrateOverConstantField hands to parametric K[t] arithmetic.
const constantFieldSplitMaxDegree = 16

// constantFieldSplitWorkBudget bounds the K[t] arithmetic of one integrand, in the coefficient
// weights of fieldWorkMeter.
var constantFieldSplitWorkBudget = 200000

// constantFieldSplitSpendLog is a test hook: it receives the work one completed split spent.
var constantFieldSplitSpendLog func(spent int)

// newConstantFieldArith returns exact K[t] arithmetic over the algebraic constants of field, with t
// = mainVar, under constantFieldSplitWorkBudget. The arithmetic field carries the constants and no
// extensions, so everything else in a coefficient is an indeterminate over K.
func newConstantFieldArith(field *DifferentialField, mainVar string) *kArith {
	if field == nil || mainVar == "" || !field.HasAlgebraicConstants() {
		return nil
	}
	af := NewDifferentialField(mainVar)
	af.ConstField = field.ConstField
	return &kArith{field: af, baseVar: mainVar, meter: newFieldWorkMeter(constantFieldSplitWorkBudget)}
}

// constantFieldNonImaginaryGenerators returns the constant-field generators other than sqrt(-1).
func constantFieldNonImaginaryGenerators(field *DifferentialField) map[string]bool {
	gens := map[string]bool{}
	if field == nil || field.ConstField == nil {
		return gens
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac != nil && ac.MinimalPoly != nil && ac.Rep != nil && ac.Rep.Var != "" && !polyMVIsXSquaredPlusOne(ac.MinimalPoly) {
			gens[ac.Rep.Var] = true
		}
	}
	return gens
}

// constantFieldSplitNeeded reports whether the structure of num/den over K differs from the one the
// core sees with the constants free: a degree that drops under the relations, or a gcd of num and
// den, or of den and den', of higher degree over K.
//
// Specialize, then certify. With sigma a specialization of the parameters and the relations that
// keeps the degrees and presents a field (constantFieldPointAt),
//
//	deg gcd_free <= deg gcd_K <= deg gcd_K at sigma.
//
// The first inequality holds because a free common factor reduces to a common factor over K of the
// same degree: by Gauss's lemma in Q[params, alpha][t] its leading coefficient divides lc(den) up to
// content, and lc(den) does not vanish in K once the degrees are known to agree (a coefficient
// denominator that vanishes in K makes canon fail, which is a decline). The second is the argument
// of gcdModuloFieldTrivialAtSpecialization. So a
// point at which the K-gcds are no larger than the free gcds proves the structures equal, with no
// arithmetic over Q(params)(alpha); only a larger gcd at every point tried reaches the parametric
// gcds. A degree that drops at no point proves it does not drop generically.
func (k *kArith) constantFieldSplitNeeded(num, den *PolyOverField) (bool, error) {
	dF, err := den.Differentiate()
	if err != nil {
		return false, err
	}
	freeDegree := func(a, b *PolyOverField) int {
		if a.IsZero() || b.IsZero() {
			return 0
		}
		g, gerr := PolyGCD(a, b)
		if gerr != nil || g == nil || g.IsZero() {
			return 0
		}
		return g.Degree()
	}
	for attempt, usable := 0, 0; attempt < constantFieldPointAttempts(k.field) && usable < 2; attempt++ {
		pt, ok := constantFieldPointAt(attempt, k.baseVar, k.field, num, den, dF)
		if !ok {
			continue
		}
		usable++
		atPoint := &kArith{field: pt.field, baseVar: k.baseVar}
		gND, gerr := atPoint.gcd(pt.polys[0], pt.polys[1])
		if gerr != nil {
			continue
		}
		gDD, gerr := atPoint.gcd(pt.polys[1], pt.polys[2])
		if gerr != nil {
			continue
		}
		if gND.Degree() == 0 && gDD.Degree() == 0 {
			return false, nil
		}
		if gND.Degree() <= freeDegree(num, den) && gDD.Degree() <= freeDegree(den, dF) {
			return false, nil
		}
	}
	numK, err := k.canon(num)
	if err != nil {
		return false, err
	}
	denK, err := k.canon(den)
	if err != nil {
		return false, err
	}
	if denK.IsZero() {
		return false, nil
	}
	// Before the test below: a denominator that collapses to a constant has lost its whole degree.
	if numK.Degree() != num.Degree() || denK.Degree() != den.Degree() {
		return true, nil
	}
	if denK.Degree() < 1 {
		return false, nil
	}
	if !numK.IsZero() {
		gK, gerr := k.gcd(numK, denK)
		if gerr != nil {
			return false, gerr
		}
		if gK.Degree() > freeDegree(num, den) {
			return true, nil
		}
	}
	dK, err := k.deriv(denK)
	if err != nil {
		return false, err
	}
	if dK.IsZero() {
		return false, nil
	}
	sK, err := k.gcd(denK, dK)
	if err != nil {
		return false, err
	}
	return sK.Degree() > freeDegree(den, dF), nil
}

// tryIntegrateOverConstantField integrates fNum/fDen, polynomials in mainVar over a coefficient
// field with algebraic constants, piece by piece when the structure over K differs from the free
// one (see the file comment). integrate is the ordinary integrator of the pieces. ok = false means
// "not handled": the caller runs its ordinary code. Never a verdict.
func tryIntegrateOverConstantField(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	mainVar string,
	tracer Tracer,
	integrate func(num, den *PolyOverField) (*IntegrationResult, error),
) (*IntegrationResult, bool) {
	if field == nil || mainVar == "" || fNum == nil || fDen == nil || fNum.IsZero() || fDen.IsZero() ||
		fDen.Var != mainVar || fDen.Degree() < 1 || fDen.Degree() > constantFieldSplitMaxDegree {
		return nil, false
	}
	gens := constantFieldNonImaginaryGenerators(field)
	if len(gens) == 0 || (!polyOverFieldMentionsAny(fNum, gens) && !polyOverFieldMentionsAny(fDen, gens)) {
		return nil, false
	}
	coefficientVars := map[string]bool{}
	collectPolyOverFieldCoeffVars(fNum, coefficientVars)
	collectPolyOverFieldCoeffVars(fDen, coefficientVars)
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic && coefficientVars[ext.Var] {
			return nil, false
		}
	}
	num := fNum
	if num.Var != "" && num.Var != mainVar {
		// A numerator free of the top generator is a constant of K[t].
		rf, err := polyOverFieldFracToRationalFuncMultivariate(num, NewPolyOverFieldConst(rationalOne))
		if err != nil || rf == nil || rationalFuncDependsOnVar(rf, mainVar) {
			return nil, false
		}
		num = NewPolyOverFieldConst(rf)
	}
	if num.Degree() > constantFieldSplitMaxDegree {
		return nil, false
	}
	k := newConstantFieldArith(field, mainVar)
	if k == nil {
		return nil, false
	}
	needed, err := k.constantFieldSplitNeeded(num, fDen)
	if err != nil || !needed {
		return nil, false
	}
	dec, err := k.decomposeRationalOverK(num, fDen)
	if err != nil || dec == nil {
		return nil, false
	}
	var result *IntegrationResult
	add := func(n, d *PolyOverField) bool {
		pr, perr := integrate(n, d)
		if perr != nil || pr == nil || !pr.IsElementary ||
			(pr.NonElementaryPart != nil && !pr.NonElementaryPart.IsZero()) {
			return false
		}
		if result == nil {
			result = pr
		} else {
			result = combineIntegrationResults(result, pr)
		}
		return true
	}
	if dec.poly != nil && !dec.poly.IsZero() && !add(dec.poly, NewPolyOverFieldConst(rationalOne)) {
		return nil, false
	}
	for _, p := range dec.pieces {
		// A piece is squarefree and coprime over K, so it cannot split again. The check makes
		// termination a certificate rather than a consequence of the argument above.
		if again, aerr := k.constantFieldSplitNeeded(p.num, p.den); aerr != nil || again {
			return nil, false
		}
		if !add(p.num, p.den) {
			return nil, false
		}
	}
	if result == nil {
		result = &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    true,
		}
	}
	if constantFieldSplitSpendLog != nil {
		constantFieldSplitSpendLog(k.meter.spentWork())
	}
	if tracer != nil {
		tracer.AddStep("Squarefree partial fractions over the constant field",
			"The constant field has an algebraic generator, and the squarefree structure of the integrand over K "+
				"(gcds taken in K["+mainVar+"], modulo its defining relations) differs from the one seen with the generator as an "+
				"indeterminate. The integrand is put into lowest terms over K, split as P + sum_k a_k/D_k^k with D = prod D_k^k "+
				"the squarefree factorization over K and a_k by the Chinese remainder theorem (Bronstein, Symbolic Integration I, "+
				"sections 1.7, 2.2 and Thm 5.3.1, printed p.138; Trager Ch.5 §5.2, printed p.276), the decomposition is certified "+
				"modulo the relations, and each piece is integrated separately.",
			fmt.Sprintf("%d piece(s), polynomial part: %v", len(dec.pieces), dec.poly != nil && !dec.poly.IsZero()))
	}
	return result, true
}

// reduceLogPartsModuloConstants writes the root-sum polynomials and log arguments of parts modulo the
// constants' relations, for a field that asked for that arithmetic. The monomial integrators compute
// the resultant in the free ring (ResidueReduce with no field), where it is correct once the
// denominator is squarefree over K: only the printed form is left to reduce, sqrt(b^2-c^2)^2 to
// b^2-c^2. No inversion is performed. A part that would lose degree is kept as it is rather than
// silently dropping a residue; radicalRelationDefect withholds such an answer.
func reduceLogPartsModuloConstants(parts []LogPart, field *DifferentialField) []LogPart {
	if len(parts) == 0 || !field.UseCanonicalConstantArithmetic() {
		return parts
	}
	af := NewDifferentialField(field.BaseVar)
	af.ConstField = field.ConstField
	reduceKeepingDegree := func(p *PolyOverField) *PolyOverField {
		if p == nil || p.IsZero() {
			return p
		}
		r, err := ReducePolyOverFieldModuloField(p, af)
		if err != nil || r == nil || r.IsZero() || r.Degree() != p.Degree() {
			return p
		}
		return r
	}
	out := make([]LogPart, len(parts))
	for i, lp := range parts {
		lp.CoeffPoly = reduceKeepingDegree(lp.CoeffPoly)
		lp.ArgPoly = reduceKeepingDegree(lp.ArgPoly)
		out[i] = lp
	}
	return out
}
