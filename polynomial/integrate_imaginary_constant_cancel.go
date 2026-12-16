package polynomial

import (
	"fmt"
)

// Lowest terms over K = Q(i)(params) for an algebraic integrand (Ferratica-klwpd).
//
// THE DEFECT. The exact core integrates algebraic functions whose coefficients contain the
// imaginary unit while treating i as a FREE symbol in the coefficient arithmetic. A factor that
// is common to numerator and denominator only modulo i^2+1 is then not cancelled. Example:
//
//	sqrt(d*x)*(a+i*a*x)/(1+x^2)
//
// Over K = Q(i)(a,d), 1+x^2 = (1+i*x)(1-i*x) and a+i*a*x = a(1+i*x), so the integrand is
// a*sqrt(d*x)/(1-i*x). Presented with the uncancelled quotient, the Rothstein-Trager residue
// polynomial is computed from a denominator that carries the spurious pole 1+i*x, and the answer
// is a degenerate root sum
//
//	Sum_{z: 16 z^4 - 16 i d a^2 z^2 + (i^4+2 i^2+1) d^2 a^4 = 0} z*log(... + (-i^2-1) d a^2 + ...)
//
// whose constant term (i^2+1)^2 d^2 a^4 vanishes at i^2 = -1: two roots are z = 0 and their log
// argument is (-i^2-1) d a^2 = 0, i.e. log(0). The RUBI tangent rows 4.3.2.1 / 4.3.3 with
// (a +- i*a*tan(e+f*x)) hit the same defect through the monomial t = tan(e+f*x), because the base
// derivation D(t) = f*(1+t^2) puts the factor 1+t^2 = (1+i*t)(1-i*t) into the denominator.
//
// THE MATHEMATICS. Cancelling a common factor of numerator and denominator of a rational function
// over the ACTUAL coefficient field K does not change the function; it only presents it in lowest
// terms over K, which is the representation Trager's algorithm assumes of its input (Trager Ch.4
// printed p.266, conditions (4), and Ch.5: the residue polynomial is computed from the REDUCED
// representation f = sum_j (A_j/B_j) w_j with gcd(A_j, B_j) = 1 over K). The gcd must be taken in
// K[x], i.e. modulo the minimal polynomial i^2+1 of the imaginary unit: Euclid over the number
// field (PolyGCDModuloField), then exact division in K[x] (PolyDivideModuloField). Over Q(i) the
// monic gcd of a(1+i*x) and 1+x^2 is x-i, and the lowest-terms quotient is (i*a)/(x+i) = a/(1-i*x).
//
// THE REPRESENTATIVE (Ferratica-cz847). Lowest terms alone is not enough: the coefficients
// must be elements of K[x], not of a lift in which i is transcendental. The Euler-chart image of
// 1/((e*sec(c+d*x))^(7/2)*(a+i*a*tan(c+d*x))) arrives with the denominator
// a*w^5*((i^2-1)*w^2 - (i^2+1)); its gcd with the numerator over K is 1, so cancelling changed
// nothing, and the core integrated the lift. Over K that denominator is -2*a*w^7: the lift has a
// spurious pole at w^2 = (i^2+1)/(i^2-1), a pole of the wrong order at w = 0, and a Riemann-Roch
// search span of 42 functions instead of 10, which took ~380 s per search (HANG_INVESTIGATION.md).
// Reduction modulo i^2+1 does not commute with degrees, leading or trailing coefficients,
// square-free structure or divisors, so it must come FIRST: each coefficient is reduced modulo the
// minimal polynomials of the algebraic constants, and the gcd is taken of the reduced forms. A
// reduced denominator that is zero means the coefficient is undefined over K, and it is left as
// given.
//
// SCOPE. This is an OPTIONAL normalization of the presentation, never a decision:
//   - It runs only when the constant field contains sqrt(-1) (constantFieldContainsImaginaryUnit).
//   - It needs the denominator g(x, params) * y^k with g free of the algebraic generator y (k = 0 or
//     a pure power, as in 1/sqrt(d+x) = y^-1): f = sum_j c_j y^(j-k) with c_j = n_j/g in K(x)(params).
//     If the denominator is any other function of y, the normalization declines and the integrand is
//     left unchanged (rationalizing a y-denominator is a different transformation, not attempted).
//   - A coefficient is touched only when its numerator or denominator mentions an algebraic
//     constant. Otherwise K[x] is the extension of scalars of Q(params)[x] by constants that do not
//     occur, and the gcd over K equals the gcd over Q(params), which the ordinary simplification
//     already cancelled.
//   - Every changed coefficient (reduced, cancelled or both) is certified by cross-multiplication
//     modulo i^2+1 (new*Den - old == 0 in K); a failed certificate, or any error in the gcd/division,
//     leaves the coefficient unchanged. Declining is not a proof of anything: nothing here yields a
//     verdict.
//   - The degree guard (imaginaryCancelMaxDegree) bounds the gcd only. Reduction is a remainder by
//     a quadratic in i and is always done.

// imaginaryCancelMaxDegree bounds the degree in the base variable of the numerator and of the
// denominator that cancelCoefficientOverConstantField will hand to the K[x] Euclidean algorithm.
const imaginaryCancelMaxDegree = 48

// constantFieldAlgebraicVariables returns the variable names of the field's algebraic constants.
func constantFieldAlgebraicVariables(field *DifferentialField) map[string]bool {
	vars := make(map[string]bool)
	if field == nil || field.ConstField == nil {
		return vars
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil {
			continue
		}
		if v := ac.MinimalPoly.Var; v != "" {
			vars[v] = true
		}
		if ac.Rep != nil && ac.Rep.Var != "" {
			vars[ac.Rep.Var] = true
		}
	}
	return vars
}

// polyMVMentionsAny reports whether p depends on any variable in names.
func polyMVMentionsAny(p *PolyMV, names map[string]bool) bool {
	for v := range names {
		if polyHasVariable(p, v) {
			return true
		}
	}
	return false
}

// cancelCoefficientOverConstantField presents c = Num/Den as an element of K(baseVar), K the
// constant field of `field`: first reduced modulo the minimal polynomials of the algebraic
// constants (Ferratica-cz847), then in lowest terms in K[baseVar]. It returns (c, false,
// nil) when c is already in that form, or is undefined over K (its denominator vanishes modulo the
// relations); otherwise a replacement with changed = true, certified equal to c in K(baseVar).
func cancelCoefficientOverConstantField(
	c *RationalFunc,
	baseVar string,
	field *DifferentialField,
	constVars map[string]bool,
) (*RationalFunc, bool, error) {
	if c == nil || c.IsZero() || c.Num == nil || c.Den == nil {
		return c, false, nil
	}
	if !polyMVMentionsAny(c.Num, constVars) && !polyMVMentionsAny(c.Den, constVars) {
		return c, false, nil
	}
	reduced, didReduce, err := reduceCoefficientOverConstantField(c, field)
	if err != nil {
		// The denominator vanishes modulo the relations: c is not an element of K(baseVar).
		return c, false, nil
	}
	candidate, didCancel, err := lowestTermsOverConstantField(reduced, baseVar, field, constVars)
	if err != nil {
		return c, false, err
	}
	if !didCancel && didReduce && !candidate.IsZero() {
		// The K-gcd did not run on the reduced form, or found nothing: cancel over Q(params), which
		// for a representative with every constant below the degree of its minimal polynomial is a
		// cancellation of factors that are nonzero in K.
		candidate = candidate.Simplify()
	}
	if !didReduce && !didCancel {
		return c, false, nil
	}
	if err := certifyEqualOverConstantField(candidate, c, field); err != nil {
		return c, false, err
	}
	return candidate, true, nil
}

// reduceCoefficientOverConstantField reduces c modulo the minimal polynomials of the algebraic
// constants when its representative carries a constant at or above the degree of its minimal
// polynomial (i^2, i^3, ... for i^2+1), and reports whether it did. The reduced numerator and
// denominator are the remainders of c's, so the quotient is the same element of K(baseVar)
// whenever the reduced denominator is nonzero; a zero one is an error.
func reduceCoefficientOverConstantField(c *RationalFunc, field *DifferentialField) (*RationalFunc, bool, error) {
	if !coefficientNeedsConstantReduction(c, field) {
		return c, false, nil
	}
	reduced, err := reduceRationalFuncModuloConstants(c, field)
	if err != nil {
		return nil, false, err
	}
	if reduced == nil || reduced.Den == nil || reduced.Den.IsZero() {
		return nil, false, fmt.Errorf("constant-field reduction: degenerate denominator")
	}
	if reduced.Num == nil || reduced.Num.IsZero() {
		return NewRationalZero(), true, nil
	}
	return reduced, true, nil
}

// coefficientNeedsConstantReduction reports whether c's numerator or denominator has an algebraic
// constant at or above the degree of that constant's minimal polynomial, i.e. whether reducing c
// modulo the constant-field relations changes its representative.
func coefficientNeedsConstantReduction(c *RationalFunc, field *DifferentialField) bool {
	if field == nil || !field.HasAlgebraicConstants() {
		return false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		v := algebraicConstantVariable(ac)
		if v == "" {
			continue
		}
		n := polyMVDegreeInVar(ac.MinimalPoly, v)
		if n <= 0 {
			continue
		}
		if polyMVDegreeInVar(c.Num, v) >= n || polyMVDegreeInVar(c.Den, v) >= n {
			return true
		}
	}
	return false
}

// certifyEqualOverConstantField checks candidate == c in K(baseVar): candidate.Num*c.Den -
// candidate.Den*c.Num reduces to zero modulo the relations.
func certifyEqualOverConstantField(candidate, c *RationalFunc, field *DifferentialField) error {
	if candidate == nil || candidate.Num == nil || candidate.Den == nil || candidate.Den.IsZero() {
		return fmt.Errorf("constant-field normalization: degenerate candidate")
	}
	cross := NewRationalFunc(candidate.Num.Mul(c.Den).Sub(candidate.Den.Mul(c.Num)), polyOne)
	crossReduced, err := ReduceRationalFuncModuloField(cross, field)
	if err != nil {
		return err
	}
	if crossReduced == nil || !crossReduced.IsZero() {
		return fmt.Errorf("constant-field normalization: cross-multiplication certificate failed")
	}
	return nil
}

// lowestTermsOverConstantField cancels gcd(Num, Den) in K[baseVar] from a coefficient whose
// representative is already reduced modulo the relations. It returns (c, false, nil) when the gcd
// is trivial or the gcd is not attempted: a numerator or denominator free of baseVar (a unit of
// K[baseVar], nothing to cancel), no algebraic constant left (the gcd over K is then the gcd over
// Q(params), left to Simplify), or a degree above imaginaryCancelMaxDegree.
func lowestTermsOverConstantField(
	c *RationalFunc,
	baseVar string,
	field *DifferentialField,
	constVars map[string]bool,
) (*RationalFunc, bool, error) {
	if c.IsZero() || !polyHasVariable(c.Den, baseVar) || !polyHasVariable(c.Num, baseVar) {
		return c, false, nil
	}
	if !polyMVMentionsAny(c.Num, constVars) && !polyMVMentionsAny(c.Den, constVars) {
		return c, false, nil
	}
	num := PolyMVToPolyOverField(c.Num, baseVar)
	den := PolyMVToPolyOverField(c.Den, baseVar)
	if num == nil || den == nil || num.IsZero() || den.IsZero() {
		return c, false, nil
	}
	// CLAUDE.md section 7 override (Ferratica-klwpd): a work guard on an OPTIONAL
	// normalization. The Euclidean algorithm over K(params)[x] below swells with the degree, so a
	// numerator or denominator of degree above imaginaryCancelMaxDegree is not normalized (the
	// coefficient is returned unchanged, which decides nothing). The correct version has no cap: it
	// would run the same gcd with a bit-metered work budget (fieldWorkMeter) instead of a degree.
	if num.Degree() > imaginaryCancelMaxDegree || den.Degree() > imaginaryCancelMaxDegree {
		return c, false, nil
	}
	// The denominator must be a nonzero element of K[baseVar] (not 0 modulo the relations).
	denReduced, err := CanonicalizePolyOverFieldInConstantField(den, field)
	if err != nil {
		return c, false, err
	}
	if denReduced == nil || denReduced.IsZero() {
		return c, false, nil
	}
	g, err := PolyGCDModuloField(num, den, field)
	if err != nil {
		return c, false, err
	}
	if g == nil || g.IsZero() || g.Degree() <= 0 {
		return c, false, nil
	}
	candidate, err := quotientByGCDOverConstantField(num, den, g, field)
	if err != nil {
		return c, false, err
	}
	// The caller certifies candidate == c against the coefficient it was given.
	return candidate, true, nil
}

// quotientByGCDOverConstantField divides num and den by their common factor g exactly in K[x] and
// returns (num/g)/(den/g), reduced modulo the relations.
func quotientByGCDOverConstantField(num, den, g *PolyOverField, field *DifferentialField) (*RationalFunc, error) {
	numQuot, numRem, err := PolyDivideModuloField(num, g, field)
	if err != nil {
		return nil, err
	}
	denQuot, denRem, err := PolyDivideModuloField(den, g, field)
	if err != nil {
		return nil, err
	}
	if numRem == nil || !numRem.IsZero() || denRem == nil || !denRem.IsZero() ||
		numQuot == nil || numQuot.IsZero() || denQuot == nil || denQuot.IsZero() {
		return nil, fmt.Errorf("constant-field cancellation: the gcd did not divide exactly")
	}
	numRF, err := PolyOverFieldToRationalFuncMultivariate(numQuot)
	if err != nil {
		return nil, err
	}
	denRF, err := PolyOverFieldToRationalFuncMultivariate(denQuot)
	if err != nil {
		return nil, err
	}
	if numRF == nil || denRF == nil || denRF.IsZero() {
		return nil, fmt.Errorf("constant-field cancellation: degenerate quotient")
	}
	candidate := &RationalFunc{Num: numRF.Num.Mul(denRF.Den), Den: numRF.Den.Mul(denRF.Num)}
	// Reduce only modulo the relations; the canonicalizing variant (CancelRationalFuncModuloField)
	// would multiply by the conjugate of the denominator and reintroduce the cancelled factor.
	candidate, err = ReduceRationalFuncModuloField(candidate, field)
	if err != nil {
		return nil, err
	}
	if candidate == nil || candidate.IsZero() || candidate.Den == nil || candidate.Den.IsZero() {
		return nil, fmt.Errorf("constant-field cancellation: degenerate reduced quotient")
	}
	return candidate, nil
}

// NormalizeIntegrandOverImaginaryUnit puts the algebraic integrand fNum/fDen, a rational function
// of the algebraic generator extVar over K(baseVar) with K = Q(i)(params), into lowest terms over K
// coefficientwise: f = sum_j c_j extVar^j with each c_j = A_j/B_j reduced to gcd(A_j, B_j) = 1 in
// K[baseVar]. See the header of this file for the mathematics and the scope.
//
// changed = false means the integrand is returned as given (not applicable, nothing to cancel, or
// declined); the normalization is a presentation change and never a decision.
func NormalizeIntegrandOverImaginaryUnit(
	fNum, fDen *PolyOverField,
	extVar, baseVar string,
	field *DifferentialField,
	tracer Tracer,
) (newNum, newDen *PolyOverField, changed bool) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	if fNum == nil || fDen == nil || fNum.IsZero() || fDen.IsZero() ||
		extVar == "" || baseVar == "" || field == nil ||
		!constantFieldContainsImaginaryUnit(field) {
		return fNum, fDen, false
	}
	constVars := constantFieldAlgebraicVariables(field)
	if len(constVars) == 0 {
		return fNum, fDen, false
	}
	whole, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || whole == nil || whole.IsZero() || whole.Num == nil || whole.Den == nil {
		return fNum, fDen, false
	}
	// The denominator is g(x, params) * y^k with g free of the algebraic generator y (k = 0 is the
	// y-free case); any other y-dependent denominator declines. The y^k factor is carried through
	// unchanged: the coefficient of y^(j-k) in f is n_j/g, and only that K(x)-coefficient is
	// cancelled, which is independent of how the powers of y are arranged.
	denGen := NewRationalFunc(whole.Den, polyOne)
	denExp := 0
	if polyHasVariable(whole.Den, extVar) {
		denPoly, dErr := polyMVToPolyOverFieldByVar(whole.Den, extVar)
		if dErr != nil || denPoly == nil || denPoly.Head == nil || denPoly.Head.Next != nil ||
			(denPoly.Const != nil && !denPoly.Const.IsZero()) ||
			denPoly.Head.Coeff == nil || denPoly.Head.Coeff.IsZero() {
			return fNum, fDen, false
		}
		denExp = denPoly.Head.Exp
		denGen = denPoly.Head.Coeff
	}
	// Cheap exit: nothing to do when no algebraic constant occurs anywhere.
	if !polyMVMentionsAny(whole.Num, constVars) && !polyMVMentionsAny(whole.Den, constVars) {
		return fNum, fDen, false
	}
	numPoly, err := polyMVToPolyOverFieldByVar(whole.Num, extVar)
	if err != nil || numPoly == nil || numPoly.IsZero() {
		return fNum, fDen, false
	}

	type coeffTerm struct {
		exp int
		c   *RationalFunc
	}
	var terms []coeffTerm
	if numPoly.Const != nil && !numPoly.Const.IsZero() {
		terms = append(terms, coeffTerm{0, numPoly.Const})
	}
	for t := numPoly.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			terms = append(terms, coeffTerm{t.Exp, t.Coeff})
		}
	}

	cancelledAny := false
	result := NewPolyOverFieldZero()
	for _, tm := range terms {
		// c_j = n_j / g with n_j = Num/Den (a RationalFunc coefficient) and g = denGen.
		cj := NewRationalFunc(tm.c.Num.Mul(denGen.Den), tm.c.Den.Mul(denGen.Num))
		cancelled, did, cErr := cancelCoefficientOverConstantField(cj, baseVar, field, constVars)
		if cErr != nil {
			// An optional normalization: on any error keep the coefficient as given.
			cancelled, did = cj, false
		}
		if did {
			cancelledAny = true
		}
		if tm.exp == 0 {
			result = result.Add(NewPolyOverFieldConst(cancelled))
		} else {
			result = result.Add(NewPolyOverFieldMonomial(extVar, cancelled, tm.exp))
		}
	}
	if !cancelledAny {
		return fNum, fDen, false
	}
	if result.IsZero() {
		// Every coefficient is zero in K. That is a statement about the integrand, not a
		// presentation of it; leave it to the caller's own zero handling (decline here).
		return fNum, fDen, false
	}
	tracer.AddStep("Constant-field normalization",
		"The constant field contains sqrt(-1), so the integrand is presented over K = Q(i)(params): each "+
			"coefficient's numerator and denominator are reduced modulo i^2+1 (a denominator a*x^5*((i^2-1)*x^2-(i^2+1)) "+
			"is -2*a*x^7 in K[x]), then their gcd is taken in K[x] and divided out. A factor common to both only "+
			"modulo i^2+1 (for example 1+x^2 = (1+i*x)(1-i*x) against a+i*a*x) is cancelled. Neither step changes the "+
			"function; together they give the representation Trager's algorithm assumes, A_j/D with A_j, D in K[x] "+
			"(Trager Ch.4 printed p.266, Ch.5). Every changed coefficient is certified by cross-multiplication in K.",
		"")
	if denExp > 0 {
		return result, NewPolyOverFieldMonomial(extVar, NewRationalOne(), denExp), true
	}
	return result, NewPolyOverFieldConst(NewRationalOne()), true
}
