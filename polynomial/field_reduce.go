package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
)

// ZeroInFieldStatus is a certified three-valued zero-equivalence result.
//
// Risch algorithms need exact zero decisions, but elementary-constant zero
// equivalence is undecidable in full generality. Callers that affect
// correctness should distinguish "proved nonzero" from "unknown" instead of
// treating every failed zero proof as a nonzero certificate.
type ZeroInFieldStatus int

const (
	ZeroInFieldUnknown ZeroInFieldStatus = iota
	ZeroInFieldZero
	ZeroInFieldNonZero
)

func (s ZeroInFieldStatus) String() string {
	switch s {
	case ZeroInFieldZero:
		return "zero"
	case ZeroInFieldNonZero:
		return "nonzero"
	default:
		return "unknown"
	}
}

// ZeroInFieldCertificate records how a zero-equivalence decision was made.
type ZeroInFieldCertificate struct {
	Status  ZeroInFieldStatus
	Reason  string
	Reduced *RationalFunc
	Err     error
}

// ReduceRationalFuncModuloField reduces r by all algebraic minimal polynomials
// in the field tower, returning a simplified representative in the quotient field.
// Note: This function does not call Simplify() internally for performance.
// Caller should call Simplify() on the result if needed.
func ReduceRationalFuncModuloField(r *RationalFunc, field *DifferentialField) (*RationalFunc, error) {
	return reduceRationalFuncModuloFieldOpt(r, field, false, nil)
}

// CanonicalizeRationalFuncInConstantField reduces r modulo every algebraic relation in
// the tower AND rewrites each algebraic-CONSTANT quotient a(alpha)/b(alpha) as its unique
// power-basis representative in K = Q(alpha).
//
// This is a strictly stronger (and strictly more expensive) normal form than
// ReduceRationalFuncModuloField: obtaining it requires inverting b(alpha) modulo the
// minimal polynomial, which for coefficients that are themselves rational functions of the
// remaining tower variables costs a multiplication-matrix solve per call.
//
// Use it ONLY at boundaries that genuinely require an element of K[x] rather than a formal
// quotient — exact K[x] division/gcd, and residue polynomials handed to number-field
// factorization. Do NOT use it on general reduction paths: predicates such as
// CertifyZeroInField only need the numerator's reduction, so canonicalizing there pays the
// inversion for nothing (it turned int(1/(cos(x)+sin(x))) from ~1s into a non-terminating
// Bareiss solve over Q(sqrt(2))(tan(x/2))).
func CanonicalizeRationalFuncInConstantField(r *RationalFunc, field *DifferentialField) (*RationalFunc, error) {
	return reduceRationalFuncModuloFieldOpt(r, field, true, nil)
}

// reduceRationalFuncModuloFieldOpt is the shared body. meter, when non-nil, is charged with the
// work of every canonicalization step (fieldWorkMeter); the budgeted residue resultant passes
// one, every other caller passes nil and is unchanged.
func reduceRationalFuncModuloFieldOpt(
	r *RationalFunc,
	field *DifferentialField,
	canonicalizeConstants bool,
	meter *fieldWorkMeter,
) (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return r, nil
	}
	if field == nil || (len(field.Extensions) == 0 && !field.HasAlgebraicConstants()) {
		return r, nil
	}

	reduced, err := reduceRationalFuncModuloConstantsOpt(r, field, canonicalizeConstants, meter)
	if err != nil {
		return nil, err
	}

	// Reduce in tower order from top extension down to base:
	// Kn = K0(t1,...,tn) where tn is the last (top) extension added.
	// We must reduce modulo the minimal polynomial of tn first (coeffs in Kn-1),
	// then tn-1, etc. Doing this bottom-up can leave remainders containing earlier
	// extension variables that won't get reduced again.
	for i := len(field.Extensions) - 1; i >= 0; i-- {
		ext := field.Extensions[i]
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
			continue
		}
		mod := normalizePolyOverFieldInput(ext.MinimalPoly)
		varName := ext.Var
		if varName == "" {
			varName = mod.Var
		}
		if varName == "" {
			return nil, fmt.Errorf("ReduceRationalFuncModuloField: algebraic extension missing variable")
		}
		reduced, err = reduceRationalFuncModuloAlgebraic(reduced, mod, varName, false, meter)
		if err != nil {
			return nil, err
		}
		// Don't simplify in the loop - expensive and usually unnecessary
	}

	return reduced, nil
}

// algebraicConstantVariable is the variable an algebraic constant is written in: the variable of
// its representation, else the only variable of its minimal polynomial, else "".
func algebraicConstantVariable(ac *AlgebraicNumber) string {
	if ac == nil || ac.MinimalPoly == nil {
		return ""
	}
	if ac.Rep != nil && ac.Rep.Var != "" {
		return ac.Rep.Var
	}
	if vars := collectPolyVariables(ac.MinimalPoly); len(vars) == 1 {
		return vars[0]
	}
	return ""
}

// reduceRationalFuncModuloConstants reduces r by the minimal polynomials of the field's algebraic
// CONSTANTS only, leaving the tower's algebraic extensions alone, and without canonicalizing a
// constant quotient (see CanonicalizeRationalFuncInConstantField). It fails when the denominator
// reduces to zero.
func reduceRationalFuncModuloConstants(r *RationalFunc, field *DifferentialField) (*RationalFunc, error) {
	return reduceRationalFuncModuloConstantsOpt(r, field, false, nil)
}

// reduceRationalFuncModuloConstantsOpt is the algebraic-constant half of
// reduceRationalFuncModuloFieldOpt, which calls it before reducing by the tower's extensions.
func reduceRationalFuncModuloConstantsOpt(
	r *RationalFunc,
	field *DifferentialField,
	canonicalizeConstants bool,
	meter *fieldWorkMeter,
) (*RationalFunc, error) {
	if r == nil || r.IsZero() || field == nil || !field.HasAlgebraicConstants() {
		return r, nil
	}
	reduced := r
	for i := len(field.ConstField.AlgebraicConstants) - 1; i >= 0; i-- {
		ac := field.ConstField.AlgebraicConstants[i]
		if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() || ac.Rep == nil {
			continue
		}
		varName := algebraicConstantVariable(ac)
		if varName == "" {
			return nil, fmt.Errorf("ReduceRationalFuncModuloField: algebraic constant missing variable")
		}
		mod, err := polyMVToPolyOverFieldByVar(ac.MinimalPoly, varName)
		if err != nil {
			return nil, err
		}
		reduced, err = reduceRationalFuncModuloAlgebraic(reduced, mod, varName, canonicalizeConstants, meter)
		if err != nil {
			return nil, err
		}
	}
	return reduced, nil
}

// ReducePolyOverFieldModuloField reduces every RationalFunc coefficient in p
// by all algebraic minimal polynomials in the field tower.
// Source: Trager/images/Chapter 1/page_245.png, "Any function that is algebraic over K(x)
// satisfies a unique monic irreducible polynomial..." (work in the quotient field).
func ReducePolyOverFieldModuloField(p *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	return reducePolyOverFieldModuloFieldOpt(p, field, false, nil)
}

// CanonicalizePolyOverFieldInConstantField reduces p coefficientwise and puts every
// algebraic-constant coefficient into its power-basis representative, so that p is an
// honest element of K[p.Var] with K = Q(alpha). Required before relative (number-field)
// factorization; see CanonicalizeRationalFuncInConstantField for the cost caveat.
func CanonicalizePolyOverFieldInConstantField(p *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	return reducePolyOverFieldModuloFieldOpt(p, field, true, nil)
}

func reducePolyOverFieldModuloFieldOpt(
	p *PolyOverField,
	field *DifferentialField,
	canonicalizeConstants bool,
	meter *fieldWorkMeter,
) (*PolyOverField, error) {
	if p == nil || p.IsZero() || field == nil {
		return p, nil
	}
	res := &PolyOverField{
		Var:   p.Var,
		Const: NewRationalZero(),
	}
	if p.Const != nil && !p.Const.IsZero() {
		reduced, err := reduceRationalFuncModuloFieldOpt(p.Const, field, canonicalizeConstants, meter)
		if err != nil {
			return nil, err
		}
		if err := meter.chargeRF(reduced); err != nil {
			return nil, err
		}
		res.Const = reduced
	}
	for t := p.Head; t != nil; t = t.Next {
		coeff := t.Coeff
		if coeff != nil {
			reduced, err := reduceRationalFuncModuloFieldOpt(coeff, field, canonicalizeConstants, meter)
			if err != nil {
				return nil, err
			}
			if err := meter.chargeRF(reduced); err != nil {
				return nil, err
			}
			coeff = reduced
		}
		term := NewPolyOverFieldMonomial(p.Var, coeff, t.Exp)
		res = res.Add(term)
	}
	return res, nil
}

// reducePolyOverFieldForExactArithmetic reduces p for exact K[x] arithmetic, canonicalizing
// algebraic-constant coefficients only when the field explicitly requests it (see
// DifferentialField.CanonicalConstantArithmetic). Plain reduction is the default so that
// fields carrying only the imaginary unit keep their historical behaviour.
func reducePolyOverFieldForExactArithmetic(p *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	return reducePolyOverFieldForExactArithmeticMetered(p, field, nil)
}

// reducePolyOverFieldForExactArithmeticMetered is reducePolyOverFieldForExactArithmetic with the
// canonicalization work charged to meter (Ferratica-nsczg).
func reducePolyOverFieldForExactArithmeticMetered(p *PolyOverField, field *DifferentialField, meter *fieldWorkMeter) (*PolyOverField, error) {
	if err := meter.err(); err != nil {
		return nil, err
	}
	return reducePolyOverFieldModuloFieldOpt(p, field, field.UseCanonicalConstantArithmetic(), meter)
}

// PolyDivideModuloField performs Euclidean division in K[x], reducing every
// coefficient after each arithmetic step by the algebraic relations recorded
// in field. Unlike PolyDivide, algebraic constants are elements of K rather
// than independent polynomial variables.
func PolyDivideModuloField(
	dividend, divisor *PolyOverField,
	field *DifferentialField,
) (*PolyOverField, *PolyOverField, error) {
	return polyDivideModuloFieldMetered(dividend, divisor, field, nil)
}

// polyDivideModuloFieldMetered is PolyDivideModuloField with its canonicalization work charged to
// meter. A nil meter never declines.
func polyDivideModuloFieldMetered(
	dividend, divisor *PolyOverField,
	field *DifferentialField,
	meter *fieldWorkMeter,
) (*PolyOverField, *PolyOverField, error) {
	dividend = normalizePolyOverFieldInput(dividend)
	divisor = normalizePolyOverFieldInput(divisor)
	if divisor.IsZero() {
		return nil, nil, errors.New("polynomial: division by zero")
	}
	if field == nil || !field.HasAlgebraicConstants() {
		return PolyDivide(dividend, divisor)
	}

	varName, err := resolveFieldVarErr(divisor, dividend)
	if err != nil {
		return nil, nil, err
	}
	dividend, err = reducePolyOverFieldModuloFieldOpt(dividend, field, true, meter)
	if err != nil {
		return nil, nil, err
	}
	divisor, err = reducePolyOverFieldModuloFieldOpt(divisor, field, true, meter)
	if err != nil {
		return nil, nil, err
	}
	if divisor == nil || divisor.IsZero() { // zero only modulo the relations of the constants
		return nil, nil, errors.New("polynomial: division by a polynomial that is zero in the coefficient field")
	}

	quotient := NewPolyOverFieldZero()
	remainder := dividend
	maxSteps := maxDivisionIterations(dividend.Degree(), divisor.Degree())
	for step := 0; !remainder.IsZero() && remainder.Degree() >= divisor.Degree(); step++ {
		if step >= maxSteps {
			return nil, nil, fmt.Errorf(
				"polynomial: coefficient-field division exceeded %d steps (deg dividend=%d, deg divisor=%d)",
				maxSteps,
				dividend.Degree(),
				divisor.Degree(),
			)
		}

		previousDegree := remainder.Degree()
		if err := meter.chargeRFProduct(remainder.LeadingCoeff(), divisor.LeadingCoeff()); err != nil {
			return nil, nil, err
		}
		lead := remainder.LeadingCoeff().Div(divisor.LeadingCoeff())
		lead, err = reduceRationalFuncModuloFieldOpt(lead, field, true, meter)
		if err != nil {
			return nil, nil, fmt.Errorf("polynomial: coefficient-field leading division failed: %w", err)
		}
		if lead == nil || lead.IsZero() {
			return nil, nil, errors.New("polynomial: coefficient-field leading quotient reduced to zero")
		}

		term := NewPolyOverFieldMonomial(varName, lead, previousDegree-divisor.Degree())
		quotient = quotient.Add(term)
		quotient, err = reducePolyOverFieldModuloFieldOpt(quotient, field, true, meter)
		if err != nil {
			return nil, nil, err
		}
		if err := meter.chargeProduct(divisor, term); err != nil {
			return nil, nil, err
		}
		remainder = remainder.Sub(divisor.Mul(term))
		remainder, err = reducePolyOverFieldModuloFieldOpt(remainder, field, true, meter)
		if err != nil {
			return nil, nil, err
		}
		if !remainder.IsZero() && remainder.Degree() >= previousDegree {
			return nil, nil, fmt.Errorf(
				"polynomial: coefficient-field division did not lower degree (before=%d, after=%d)",
				previousDegree,
				remainder.Degree(),
			)
		}
	}
	return quotient, remainder, nil
}

// PolyGCDModuloField computes the monic gcd in K[x], where K is the exact
// algebraic constant field represented by field.
func PolyGCDModuloField(a, b *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	return polyGCDModuloFieldMetered(a, b, field, nil)
}

// polyGCDModuloFieldMetered is PolyGCDModuloField with its canonicalization work charged to meter.
// A nil meter never declines.
func polyGCDModuloFieldMetered(a, b *PolyOverField, field *DifferentialField, meter *fieldWorkMeter) (*PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if field == nil || !field.HasAlgebraicConstants() {
		return PolyGCD(a, b)
	}

	var err error
	a, err = reducePolyOverFieldModuloFieldOpt(a, field, true, meter)
	if err != nil {
		return nil, err
	}
	b, err = reducePolyOverFieldModuloFieldOpt(b, field, true, meter)
	if err != nil {
		return nil, err
	}

	// Specialize, then certify (Ferratica-g85c4): with parameters in the coefficients the
	// Euclidean algorithm below canonicalizes every intermediate into the power basis, and its
	// denominators swell without bound even when the gcd is 1 (the RUBI row
	// (f+g*x+h*x^2+i*x^3+j*x^4)/(a+b*x+c*x^2)^(5/2), i the imaginary unit, never returned). A trivial
	// gcd at one degree-preserving specialization of the parameters proves the generic gcd trivial,
	// so the constant 1 is returned at once; only a nontrivial gcd at the point runs the algorithm.
	if gcdModuloFieldTrivialAtSpecialization(a, b, field) {
		return NewPolyOverFieldConst(NewRationalOne()), nil
	}

	maxSteps := a.Degree() + b.Degree() + 3
	for step := 0; !b.IsZero(); step++ {
		if step >= maxSteps {
			return nil, fmt.Errorf("polynomial: coefficient-field gcd exceeded %d steps", maxSteps)
		}
		_, remainder, divErr := polyDivideModuloFieldMetered(a, b, field, meter)
		if divErr != nil {
			return nil, divErr
		}
		a, b = b, remainder
	}
	if a.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if a.Degree() == 0 {
		return NewPolyOverFieldConst(NewRationalOne()), nil
	}

	leadInv := a.LeadingCoeff().Inv()
	leadInv, err = reduceRationalFuncModuloFieldOpt(leadInv, field, true, meter)
	if err != nil {
		return nil, fmt.Errorf("polynomial: coefficient-field gcd normalization failed: %w", err)
	}
	monic := a.Mul(NewPolyOverFieldConst(leadInv))
	return reducePolyOverFieldModuloFieldOpt(monic, field, true, meter)
}

// gcdModuloFieldTrivialAtSpecialization reports whether gcd(a, b) over K(params)[x] is PROVED to be 1
// by a specialization of the parameters (Ferratica-g85c4). a and b are canonical (their
// degrees are their true degrees over K). The parameters are every coefficient variable other than
// the main variable and the algebraic constants; variables of algebraic tower extensions are not
// independent indeterminates, so a or b mentioning one declines. Transcendental tower generators
// and the lower variables are algebraically independent over K and are specialized like
// parameters.
//
// Proof. Let R = K[params], F = K(params), and let D_a, D_b in R clear the coefficient denominators
// of a and b. If gcd(a, b) in F[x] has degree d >= 1, Gauss's lemma gives a primitive G in R[x] of
// degree d dividing D_a*a and D_b*b in R[x]. For an evaluation sigma: R -> K with D_a, D_b and
// both leading coefficients nonzero at sigma, sigma(G) divides sigma(a) and sigma(b) in K[x], and
// deg sigma(G) = d because lc(G) divides lc(D_a*a) whose image is nonzero. So the gcd at the
// point has degree >= d, and a gcd of degree 0 at the point proves d = 0. The points are the
// deterministic small primes of the K-aware partial-fractions route (kArith.specializeParameters);
// a point where a coefficient denominator vanishes, a denominator is zero modulo the relations,
// or a degree drops is skipped, and no usable point means "not decided" (false).
//
// A relation can carry parameters too, K = Q(params)(alpha), alpha^2 = b^2 - c^2. Then R is the
// ring generated over Q by the parameters and alpha, and sigma must also substitute into the
// relations to be a homomorphism onto the point's ring, which must be a field for "nonzero" to mean
// "unit" (constantFieldPointAt).
func gcdModuloFieldTrivialAtSpecialization(a, b *PolyOverField, field *DifferentialField) bool {
	if a == nil || b == nil || a.IsZero() || b.IsZero() || field == nil || !field.HasAlgebraicConstants() {
		return false
	}
	mainVar := a.Var
	if mainVar == "" {
		mainVar = b.Var
	}
	if mainVar == "" {
		return false
	}
	if len(constantFieldGeneratorVariables(field)) == 0 {
		return false
	}
	params := map[string]bool{}
	collectPolyOverFieldCoeffVars(a, params)
	collectPolyOverFieldCoeffVars(b, params)
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic && ext.Var != "" && params[ext.Var] {
			return false
		}
	}
	for attempt := 0; attempt < constantFieldPointAttempts(field); attempt++ {
		pt, ok := constantFieldPointAt(attempt, mainVar, field, a, b)
		if !ok {
			continue
		}
		g, err := PolyGCDModuloField(pt.polys[0], pt.polys[1], pt.field)
		if err != nil || g == nil || g.IsZero() {
			return false
		}
		return g.Degree() == 0
	}
	return false
}

// constantFieldPoint is one specialization of the parameters of K = Q(params)(alpha...) and of the
// polys handed to constantFieldPointAt: every value substituted, the constants' relations included.
type constantFieldPoint struct {
	field *DifferentialField // over mainVar, with the specialized relations and no tower
	polys []*PolyOverField   // canonical over field, each of its original degree
}

// constantFieldGeneratorVariables returns the names of the constant field's generators: the variable
// each algebraic constant is represented by. A relation's own main variable is not used: for
// c1^2 - (b^2 - c^2) it can be a parameter, since PolyMV picks its main variable by name.
func constantFieldGeneratorVariables(field *DifferentialField) map[string]bool {
	vars := make(map[string]bool)
	if field == nil || field.ConstField == nil {
		return vars
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac != nil && ac.MinimalPoly != nil && ac.Rep != nil && ac.Rep.Var != "" {
			vars[ac.Rep.Var] = true
		}
	}
	return vars
}

// constantRelationsCarryParameters reports whether some relation mentions a variable that is not a
// generator of the constant field: sqrt(b^2-c^2) does, sqrt(2) and sqrt(-1) do not.
func constantRelationsCarryParameters(field *DifferentialField) bool {
	gens := constantFieldGeneratorVariables(field)
	if field == nil || field.ConstField == nil {
		return false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil {
			continue
		}
		for _, v := range collectPolyVariables(ac.MinimalPoly) {
			if !gens[v] {
				return true
			}
		}
	}
	return false
}

// constantFieldPointAttempts is how many points to try. A relation with parameters needs more than
// the three that suffice for a number field: b^2-c^2 is a rational square at some of the points,
// and those are skipped.
func constantFieldPointAttempts(field *DifferentialField) int {
	if constantRelationsCarryParameters(field) {
		return 8
	}
	return 3
}

// constantFieldPointAt specializes polys and the relations of field at the deterministic point
// number attempt. ok = false when there is nothing to specialize, a coefficient denominator
// vanishes, a degree drops, or the point is not usable for the constant field.
//
// WHY THE RELATIONS TOO. The specialization argument (gcdModuloFieldTrivialAtSpecialization) needs a
// ring homomorphism. Substituting into the coefficients but reducing modulo the unspecialized
// c1^2 - (b^2 - c^2) is not one: it read gcd(x + c1, x^2 - b^2 + c^2) = x + c1 as trivial, because
// at b = 3, c = 5 the second polynomial became x^2 + 16 while c1^2 stayed b^2 - c^2.
//
// A specialized relation must still present a field. T^2 - 16 is the product Q x Q, where a nonzero
// leading coefficient need not be a unit, so the degree argument fails; such a point is skipped
// (Lang, Algebra, Ch. VI §9 Thm 9.1, printed p.297: T^n - v is irreducible over Q unless v is a p-th
// power for a prime p | n, or -4 times a fourth power when 4 | n; constantRelationIsFieldAtPoint).
func constantFieldPointAt(attempt int, mainVar string, field *DifferentialField, polys ...*PolyOverField) (*constantFieldPoint, bool) {
	gens := constantFieldGeneratorVariables(field)
	names := map[string]bool{}
	for _, p := range polys {
		collectPolyOverFieldCoeffVars(p, names)
	}
	if field != nil && field.ConstField != nil {
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac != nil && ac.MinimalPoly != nil {
				for _, v := range collectPolyVariables(ac.MinimalPoly) {
					names[v] = true
				}
			}
		}
	}
	for g := range gens {
		delete(names, g)
	}
	delete(names, mainVar)
	if len(names) == 0 {
		return nil, false
	}
	sorted := make([]string, 0, len(names))
	for n := range names {
		sorted = append(sorted, n)
	}
	sort.Strings(sorted)
	primes := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
	assign := make(map[string]*big.Rat, len(sorted))
	for j, n := range sorted {
		assign[n] = big.NewRat(primes[(j+7*attempt)%len(primes)]*int64(attempt+1), 1)
	}
	spec, ok := constantFieldSpecAtPoint(field.ConstField, gens, assign)
	if !ok {
		return nil, false
	}
	kf := NewDifferentialField(mainVar)
	kf.ConstField = spec
	out := make([]*PolyOverField, len(polys))
	for j, p := range polys {
		sp, spOK := specializePolyOverFieldCoeffs(p, assign)
		if !spOK || sp == nil {
			return nil, false
		}
		c, err := CanonicalizePolyOverFieldInConstantField(sp, kf)
		if err != nil || c == nil || (!p.IsZero() && (c.IsZero() || c.Degree() != p.Degree())) {
			return nil, false
		}
		out[j] = c
	}
	return &constantFieldPoint{field: kf, polys: out}, true
}

// constantFieldSpecAtPoint substitutes assign into the relations. A relation with no assigned
// variable is kept as it is, so a number field is returned unchanged.
func constantFieldSpecAtPoint(spec *ConstantFieldSpec, gens map[string]bool, assign map[string]*big.Rat) (*ConstantFieldSpec, bool) {
	if spec == nil {
		return nil, true
	}
	out := &ConstantFieldSpec{ConstVar: spec.ConstVar, CombinedMinPoly: spec.CombinedMinPoly}
	for _, ac := range spec.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil {
			out.AlgebraicConstants = append(out.AlgebraicConstants, ac)
			continue
		}
		specialized := substituteRatAssignmentPolyMV(ac.MinimalPoly, assign)
		if polyMVEqual(specialized, ac.MinimalPoly) {
			out.AlgebraicConstants = append(out.AlgebraicConstants, ac)
			continue
		}
		if ac.Rep == nil || !constantRelationIsFieldAtPoint(specialized, ac.MinimalPoly, ac.Rep.Var) {
			return nil, false
		}
		out.AlgebraicConstants = append(out.AlgebraicConstants,
			&AlgebraicNumber{MinimalPoly: specialized, Rep: ac.Rep, RootIndex: ac.RootIndex})
	}
	return out, true
}

// constantRelationIsFieldAtPoint reports whether the specialized relation of generator gen still
// defines a field: univariate in gen, of the original degree, and irreducible over Q by a certified
// factorization. A nested relation, which still mentions another generator, is not decided here.
func constantRelationIsFieldAtPoint(specialized, original *PolyMV, gen string) bool {
	if specialized == nil || specialized.IsZero() || gen == "" {
		return false
	}
	vars := collectPolyVariables(specialized)
	if len(vars) != 1 || vars[0] != gen {
		return false
	}
	at := convertPolyMVToPolyOverField(specialized, gen)
	orig, err := polyMVToPolyOverFieldByVar(original, gen)
	if err != nil || at == nil || orig == nil || at.Degree() != orig.Degree() {
		return false
	}
	factors, certified, err := FactorUnivariateQCertified(at)
	if err != nil || !certified {
		return false
	}
	nonConstant := 0
	for _, f := range factors {
		if f != nil && f.Degree() > 0 {
			nonConstant++
		}
	}
	return nonConstant == 1
}

// CancelRationalFuncModuloField cancels common factors in K[x] while treating
// represented algebraic constants as coefficients in K. The returned element
// is exact in the quotient field and is reduced modulo the constant-field
// relations.
func CancelRationalFuncModuloField(
	r *RationalFunc,
	mainVar string,
	field *DifferentialField,
) (*RationalFunc, error) {
	if r == nil || r.IsZero() || field == nil || !field.HasAlgebraicConstants() || mainVar == "" {
		return r, nil
	}
	reduced, err := CanonicalizeRationalFuncInConstantField(r, field)
	if err != nil {
		return nil, err
	}
	num := PolyMVToPolyOverField(reduced.Num, mainVar)
	den := PolyMVToPolyOverField(reduced.Den, mainVar)
	if num == nil || den == nil || den.IsZero() {
		return nil, errors.New("polynomial: invalid rational function during coefficient-field cancellation")
	}
	gcd, err := PolyGCDModuloField(num, den, field)
	if err != nil {
		return nil, err
	}
	if gcd == nil || gcd.IsZero() || gcd.Degree() <= 0 {
		return reduced, nil
	}

	numQuot, numRem, err := PolyDivideModuloField(num, gcd, field)
	if err != nil || numRem == nil || !numRem.IsZero() {
		return nil, fmt.Errorf("polynomial: numerator cancellation was not exact: %w", err)
	}
	denQuot, denRem, err := PolyDivideModuloField(den, gcd, field)
	if err != nil || denRem == nil || !denRem.IsZero() {
		return nil, fmt.Errorf("polynomial: denominator cancellation was not exact: %w", err)
	}

	numRF, err := PolyOverFieldToRationalFuncMultivariate(numQuot)
	if err != nil {
		return nil, err
	}
	denRF, err := PolyOverFieldToRationalFuncMultivariate(denQuot)
	if err != nil {
		return nil, err
	}
	if denRF == nil || denRF.IsZero() {
		return nil, errors.New("polynomial: zero denominator after coefficient-field cancellation")
	}
	result := &RationalFunc{
		Num: numRF.Num.Mul(denRF.Den),
		Den: numRF.Den.Mul(denRF.Num),
	}
	return CanonicalizeRationalFuncInConstantField(result, field)
}

// CancelledDenominatorModuloField returns the denominator of r as an element of K[mainVar]
// after exact cancellation — WITHOUT the final power-basis canonicalization that
// CancelRationalFuncModuloField applies.
//
// That canonicalization forces the denominator back into Q[mainVar] by multiplying through by
// the conjugates, which is the right normal form for a coefficient but the WRONG object for a
// pole denominator: it re-multiplies in factors that were just cancelled. For
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) the true K(x) denominator is
// (x^3+1)(x^3+10+6*sqrt(3)) of degree 6, but canonicalizing reintroduces the conjugate
// (x^3+10-6*sqrt(3)) and yields x^9+21x^6+12x^3-8 of degree 9. The extra places carry zero
// residue so the result stays correct, but the Trager norm degree doubles (R(z) of degree 18
// instead of ~12) and six spurious places are handed to the residue place-finder.
//
// Returns ok=false when there is nothing to do (no algebraic constants, or r is not a
// well-formed quotient), so callers can fall back to their existing denominator.
func CancelledDenominatorModuloField(
	r *RationalFunc,
	mainVar string,
	field *DifferentialField,
) (*PolyOverField, bool, error) {
	if r == nil || r.IsZero() || field == nil || !field.HasAlgebraicConstants() || mainVar == "" {
		return nil, false, nil
	}
	reduced, err := CanonicalizeRationalFuncInConstantField(r, field)
	if err != nil {
		return nil, false, err
	}
	num := PolyMVToPolyOverField(reduced.Num, mainVar)
	den := PolyMVToPolyOverField(reduced.Den, mainVar)
	if num == nil || den == nil || den.IsZero() {
		return nil, false, nil
	}
	gcd, err := PolyGCDModuloField(num, den, field)
	if err != nil {
		return nil, false, err
	}
	if gcd == nil || gcd.IsZero() || gcd.Degree() <= 0 {
		return den, true, nil
	}
	denQuot, denRem, err := PolyDivideModuloField(den, gcd, field)
	if err != nil || denRem == nil || !denRem.IsZero() || denQuot == nil || denQuot.IsZero() {
		return nil, false, nil
	}
	return denQuot, true, nil
}

// CertifyZeroInField returns a three-valued zero-equivalence certificate for r
// in the algebraic tower of field.
func CertifyZeroInField(r *RationalFunc, field *DifferentialField) ZeroInFieldCertificate {
	if r == nil || r.IsZero() {
		return ZeroInFieldCertificate{
			Status: ZeroInFieldZero,
			Reason: "nil or structural zero rational function",
		}
	}
	simplified := r.Simplify()
	if simplified.IsZero() {
		return ZeroInFieldCertificate{
			Status:  ZeroInFieldZero,
			Reason:  "syntactic rational simplification proved zero",
			Reduced: simplified,
		}
	}
	if field == nil || (len(field.Extensions) == 0 && !field.HasAlgebraicConstants()) {
		return ZeroInFieldCertificate{
			Status:  ZeroInFieldNonZero,
			Reason:  "canonical rational representative is nonzero in the base field",
			Reduced: simplified,
		}
	}
	reduced, err := ReduceRationalFuncModuloField(r, field)
	if err != nil || reduced == nil {
		return ZeroInFieldCertificate{
			Status:  ZeroInFieldUnknown,
			Reason:  "algebraic field reduction failed; zero equivalence is not certified",
			Reduced: simplified,
			Err:     err,
		}
	}
	reduced = reduced.Simplify()
	if reduced.IsZero() {
		return ZeroInFieldCertificate{
			Status:  ZeroInFieldZero,
			Reason:  "algebraic field reduction proved zero",
			Reduced: reduced,
		}
	}
	return ZeroInFieldCertificate{
		Status:  ZeroInFieldNonZero,
		Reason:  "algebraic field normal representative is nonzero",
		Reduced: reduced,
	}
}

func IsCertifiedZeroInField(r *RationalFunc, field *DifferentialField) bool {
	return CertifyZeroInField(r, field).Status == ZeroInFieldZero
}

// certifyZeroInFieldMetered is IsCertifiedZeroInField with the field reduction charged to meter
// (Ferratica-6kmsn). It reports true only on a proof of zero. A reduction that fails or
// overruns the meter is "not proved zero", as in CertifyZeroInField; the caller reads the overrun
// from the meter.
func certifyZeroInFieldMetered(r *RationalFunc, field *DifferentialField, meter *fieldWorkMeter) bool {
	if r == nil || r.IsZero() {
		return true
	}
	simplified := r.Simplify()
	if simplified.IsZero() {
		return true
	}
	if field == nil || (len(field.Extensions) == 0 && !field.HasAlgebraicConstants()) {
		return false
	}
	reduced, err := reduceRationalFuncModuloFieldOpt(r, field, false, meter)
	if err != nil || reduced == nil {
		return false
	}
	return reduced.Simplify().IsZero()
}

// IsZeroInField reports whether r is zero in the algebraic tower of field.
//
// Compatibility note: this is intentionally conservative. It returns true
// only when the new tri-state certificate proves zero; unknown is reported as
// false so legacy callers do not accidentally accept an unproved equality.
func IsZeroInField(r *RationalFunc, field *DifferentialField) bool {
	return IsCertifiedZeroInField(r, field)
}

// reduceRationalFuncModuloAlgebraic reduces r modulo mod in varName. canonicalizeFieldElement
// additionally rewrites the result as the unique power-basis representative; it is meaningful
// only for algebraic CONSTANTS (elements of a number field K), never for transcendental tower
// generators, and it costs a modular inversion — see CanonicalizeRationalFuncInConstantField.
func reduceRationalFuncModuloAlgebraic(
	r *RationalFunc,
	mod *PolyOverField,
	varName string,
	canonicalizeFieldElement bool,
	meter *fieldWorkMeter,
) (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return r, nil
	}
	if mod == nil || mod.IsZero() {
		return r.Simplify(), nil
	}
	if varName == "" {
		return nil, fmt.Errorf("reduceRationalFuncModuloAlgebraic: missing variable")
	}

	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil {
		return nil, err
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil {
		return nil, err
	}

	numRem, err := polyReduceMod(numPoly, mod)
	if err != nil {
		return nil, err
	}
	denRem, err := polyReduceMod(denPoly, mod)
	if err != nil {
		return nil, err
	}
	if denRem.IsZero() {
		return nil, fmt.Errorf("reduceRationalFuncModuloAlgebraic: denominator reduces to zero")
	}
	if err := meter.chargePOF(numRem); err != nil {
		return nil, err
	}
	if err := meter.chargePOF(denRem); err != nil {
		return nil, err
	}

	// Algebraic constants are coefficients in a number field K=Q(alpha), not
	// rational functions in a transcendental alpha. Put every quotient into its
	// unique power-basis representative by multiplying by denRem^{-1} mod mod.
	// This is required before number-field factorization: leaving (a(alpha)) /
	// (b(alpha)) as a formal fraction makes exact K-polynomials look like
	// polynomials with functional coefficients.
	if canonicalizeFieldElement {
		denInv, invErr := invertModMinimalPolynomialMetered(denRem, mod, varName, nil, meter)
		if invErr != nil {
			if errors.Is(invErr, errPolynomialCoefficientWorkBudget) {
				return nil, invErr
			}
			return nil, fmt.Errorf("reduceRationalFuncModuloAlgebraic: denominator is not invertible in the algebraic constant field: %w", invErr)
		}
		// Charge the product and the reassembly BEFORE doing them: their cost is at least the
		// product estimate, and the reassembly (PolyOverFieldToRationalFuncMultivariate clears
		// the coefficient denominators by their lcm) is where a swollen representative is
		// paid for (Ferratica-nsczg).
		if err := meter.chargeProduct(numRem, denInv); err != nil {
			return nil, err
		}
		numTimesInv := numRem.Mul(denInv)
		product := reduceModMinPoly(numTimesInv, mod, varName)
		product = simplifyPolyOverFieldCoeffs(product)
		if err := meter.charge(polyOverFieldCoefficientWeight(product, 0) * (product.Degree() + 1)); err != nil {
			return nil, err
		}
		out, rerr := PolyOverFieldToRationalFuncMultivariate(product)
		if rerr != nil {
			return nil, rerr
		}
		if err := meter.chargeRF(out); err != nil {
			return nil, err
		}
		return out, nil
	}

	return polyOverFieldFracToRationalFuncMultivariate(numRem, denRem)
}
