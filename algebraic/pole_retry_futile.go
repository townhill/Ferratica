package algebraic

import (
	"errors"

	"ferratica/polynomial"
)

// The pole-diversion retry (integrateWithFieldTracedWhole) runs the polynomial route on a remainder
// h that the first pass diverted: h is polynomial in y, but its coefficients have poles at
// unramified finite places, so the first pass sent it to the logarithmic part instead. The retry
// can return an answer the first pass did not only through that route (see
// errPoleRetryRepeatsFirstPass below), so it starts from the state the first pass recorded at the
// diversion (poleRetrySeed) and runs the route alone.
//
// On degree >= 3 that route (integratePolynomialInExtensionGeneralWithField: the radical and the
// general coupled systems) returns a rational part g and no logarithms, and the candidate is
// accepted only if D(g) = h exactly. That is impossible when h has a pole of exact order 1 at an
// unramified finite place P (Trager Ch.4, B.M. Trager, Integration of Algebraic Functions):
//   - Lemma 4.2 (printed p.267): if v_P(g) != 0 at a finite place P with ramification index r,
//     then v_P(g') = v_P(g) - r. With r = 1 and v_P(g) < 0 this is v_P(g) - 1 <= -2.
//   - Lemma 4.1 (printed p.266): v_P(w) >= 0 and v_P(z - a) > 0 give v_P((z - a)w') > 0, so
//     v_P(w') >= 0 when v_P(z - a) = 1 (r = 1). Over the algebraic closure of the constants (a
//     constant-field extension is unramified, Stichtenoth Thm 3.6.3, p.114) every place over a
//     root a of the denominator has degree one, so the lemma applies as stated.
//
// So v_P(D(g)) is never -1 at such a place, and the retry is the first pass's failed work over
// again. On RootOf(y^5+y-x,y)/(x-sqrt(2)) it ran the coupled system for more than 9 minutes
// (differential Gaussian elimination over a three-level square-root tower, Ferratica-
// p2uku) before failing as it must. The retry now declines at once in that case; the first pass's
// outcome stands, so no verdict changes, and a decline is never a non-elementary proof.
//
// errPoleRetryRepeatsFirstPass is the retry's decline when it can only repeat the first pass
// (Ferratica-l50rt). The retry used to run integrateWithInfinityModel a second time with
// the diversion switched off. That pass computes the same g and h as the first, since no step
// before the diversion decision depends on it. After it, the passes differ in two steps only: the
// polynomial route (taken by the second pass alone when the first diverted h) and the branch-safe
// model shift (taken by the first pass alone, and it can only return an elementary result). So:
//   - when the first pass did not divert h (h is not polynomial in y, or it is and has no finite
//     unramified base-coefficient pole), isPoly is the same on both passes and the retry repeats
//     the first pass step for step;
//   - when it did, and the retry's polynomial route returns no verified result, the rest of the
//     retry is the first pass's logarithmic part on the same h, whose outcome was not elementary.
//
// The router (integrateWithFieldTracedWhole) uses the retry only when it is elementary, so in
// both cases it returns the first pass's outcome, as before: no verdict changes, and a decline is
// never a non-elementary proof. What changes is the cost. On RUBI 4.3.4 line 50 the retry of the
// tangent-chart image u^2/((a+b*u^2+c*u^4)^(3/2)*(1+u^2)) repeated a residue interpolation of five
// nodes over Q(a,b,c) that the first pass had already run to the same "unsupported" decline. The retry
// now runs the polynomial route on the recorded remainder and nothing else.
var errPoleRetryRepeatsFirstPass = errors.New("algebraic integration: the pole-diversion retry repeats the first pass (the first pass did not divert the remainder, or the polynomial route returned no verified result), so the first pass's outcome stands")

var errPoleRetryCannotDiffer = errors.New("algebraic integration: the pole-diversion retry cannot differ from the first pass (the remainder has a simple pole at an unramified finite place, which no D(g) has: Trager Ch.4 Lemmas 4.1-4.2, pp.266-267)")

// poleRetrySeed is the router state at the diversion: the integrand f as the router holds it there,
// the Hermite split f = D(g) + h, and the basis, derivation and field the polynomial route reads.
// The first pass fills it (record) only when it diverts h; an unfilled seed means the retry would
// repeat the first pass.
type poleRetrySeed struct {
	diverted bool
	f, g, h  *AlgebraicFunction
	basis    *IntegralBasis
	D        *polynomial.DiffOperator
	field    *polynomial.DifferentialField
}

// record keeps the diverted remainder for the retry. g and h get their own term chains, so a later
// step of the first pass that relinks a chain in place cannot change what the retry reads (the
// coefficients are shared: RationalFuncs are not mutated once built).
func (s *poleRetrySeed) record(f, g, h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) {
	s.diverted = true
	s.f, s.basis, s.D, s.field = f, basis, D, field
	s.g = cloneAlgebraicFunctionChain(g)
	s.h = cloneAlgebraicFunctionChain(h)
}

func cloneAlgebraicFunctionChain(a *AlgebraicFunction) *AlgebraicFunction {
	if a == nil || a.Rep == nil {
		return a
	}
	return &AlgebraicFunction{Rep: clonePolyOverFieldChain(a.Rep), Extension: a.Extension}
}

// retryDivertedRemainder is the pole-diversion retry: the polynomial route on the remainder the
// first pass diverted. It returns an elementary result verified against f, or an error that leaves
// the first pass's outcome standing: errPoleRetryRepeatsFirstPass when the first pass did not
// divert or the route returns no verified result, and errPoleRetryCannotDiffer when the route
// provably cannot verify (polynomialRouteCannotVerify).
func retryDivertedRemainder(seed *poleRetrySeed, tracer polynomial.Tracer) (*IntegrationResult, error) {
	if seed == nil || !seed.diverted {
		return nil, errPoleRetryRepeatsFirstPass
	}
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	// When the route provably returns nothing that verifies (degree >= 3, and h has a simple pole
	// at an unramified finite place, which no D(g) has), the retry declines here instead of running
	// a coupled-system solve that cannot succeed and can run for many minutes (Ferratica-p2uku).
	if polynomialRouteCannotVerify(seed.h, seed.D, seed.field) {
		tracer.AddStep("Pole-diversion retry",
			"Skipped: the remainder has a simple pole at an unramified finite place, and no derivative D(g) of an algebraic function has one (Trager Ch.4 Lemmas 4.1-4.2, pp.266-267), so the polynomial route cannot verify and the first pass's outcome stands.",
			"")
		return nil, errPoleRetryCannotDiffer
	}
	if res, ok := polynomialRouteOutcome(seed.f, seed.g, seed.h, seed.basis, seed.D, seed.field, tracer); ok {
		return res, nil
	}
	tracer.AddStep("Pole-diversion retry",
		"The polynomial route on the diverted remainder returned no verified result; the rest of the retry would repeat the first pass's logarithmic part on the same remainder, so the first pass's outcome stands.",
		"")
	return nil, errPoleRetryRepeatsFirstPass
}

// polynomialRouteCannotVerify reports, only on proof, that the polynomial route of the router
// returns no candidate that verifies against h: the extension has degree >= 3 (the route returns
// a rational part only) and h has a pole of exact order 1 at an unramified finite place.
func polynomialRouteCannotVerify(h *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if h == nil || h.Rep == nil || h.Extension == nil || h.Extension.MinimalPoly == nil {
		return false
	}
	if h.Extension.MinimalPoly.Degree() < 3 {
		return false
	}
	return hasExactSimplePoleAtUnramifiedFinitePlace(h, D, field)
}

// hasExactSimplePoleAtUnramifiedFinitePlace reports, only on proof, that h = sum b_i(x) y^i has a
// pole of exact order 1 at some place over a finite x = a where the curve P(x, y) = 0 is
// unramified and y is integral.
//
// Let d be the least common denominator of the reduced b_i, and r an irreducible factor of d with
// r || d, r prime to disc_y(P) and to lc_y(P), P with coefficients in K[x]. Then the power basis
// {1, y, ..., y^(n-1)} is integral at r and P mod r is squarefree, so by Kummer's theorem
// (Stichtenoth Thm 3.3.7, p.86) the places over r correspond to the irreducible factors g_j of
// P mod r, each with e = 1. Write d*h = sum c_i y^i with c_i = b_i d in K[x]. Some b_i has r in
// its reduced denominator, and for that i the residue c_i mod r is nonzero. The polynomial
// sum (c_i mod r) Y^i has degree < n = deg P, so it is not divisible by every g_j (their product
// is P mod r); at the place of a g_j it misses, v(d*h) = 0 and v(h) = -v(d) = -1.
//
// The test needs D(x) = 1 and coefficients whose other variables are constants of K: declared
// parameters (D.ConstantVars) or algebraic constants of the constant field, handled by arithmetic
// modulo the field. Anything else (a lower extension, a transcendental generator) returns false.
// Every conversion, gcd and division must succeed exactly; a failure returns false, which keeps
// the retry.
func hasExactSimplePoleAtUnramifiedFinitePlace(h *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if h == nil || h.Rep == nil || h.Extension == nil || h.Extension.MinimalPoly == nil {
		return false
	}
	if !simplePoleTestApplies(h, D, field) {
		return false
	}
	ops := newFieldPolyOps(field)
	x := h.Extension.BaseVar
	d, ok := reducedDenominatorLCM(polyOverFieldCoefficients(h.Rep), x, ops)
	if !ok {
		return false
	}
	d1, ok := multiplicityOnePart(d, ops)
	if !ok {
		return false
	}
	d1, ok = stripRamificationSupport(d1, h.Extension.MinimalPoly, x, ops)
	return ok && d1.Degree() > 0
}

// simplePoleTestApplies checks the hypotheses of the test: D(x) = 1, every variable of h and P
// other than x and y a constant of K, and P with coefficients in K[x].
func simplePoleTestApplies(h *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	ext := h.Extension
	x := ext.BaseVar
	if x == "" || ext.ExtVar == "" {
		return false
	}
	if D == nil && field != nil {
		D = field.DerivOp
	}
	if D == nil || D.VarDeriv == nil || D.VarDeriv[x] == nil || !D.VarDeriv[x].IsOne() {
		return false
	}
	isConstant := constantOfK(x, D, field)
	pCoefficients := polyOverFieldCoefficients(ext.MinimalPoly)
	for _, c := range append(polyOverFieldCoefficients(h.Rep), pCoefficients...) {
		if !rationalFuncOverConstants(c, isConstant) {
			return false
		}
	}
	// P must have coefficients in K[x]: a denominator in x would hide poles of y.
	for _, c := range pCoefficients {
		if c != nil && c.Den != nil && polyMVContainsVar(c.Den, x) {
			return false
		}
	}
	return true
}

// constantOfK reports whether a variable is x or a constant of K: a declared parameter with
// derivative zero, or an algebraic constant of the constant field.
func constantOfK(x string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) func(string) bool {
	algebraicConstants := field != nil && field.HasAlgebraicConstants()
	return func(v string) bool {
		if v == x {
			return true
		}
		if D.ConstantVars[v] {
			d := D.VarDeriv[v]
			return d == nil || d.IsZero()
		}
		return algebraicConstants && field.GetAlgebraicConstant(v) != nil
	}
}

// rationalFuncOverConstants reports whether every variable of r passes isConstant.
func rationalFuncOverConstants(r *polynomial.RationalFunc, isConstant func(string) bool) bool {
	if r == nil {
		return true
	}
	for _, p := range []*polynomial.PolyMV{r.Num, r.Den} {
		for v := range polyMVVars(p) {
			if !isConstant(v) {
				return false
			}
		}
	}
	return true
}

// reducedDenominatorLCM is the least common multiple d in K[x] of the reduced denominators of the
// coefficients. It returns false when a step fails or no coefficient has a finite pole.
func reducedDenominatorLCM(coefficients []*polynomial.RationalFunc, x string, ops fieldPolyOps) (*polynomial.PolyOverField, bool) {
	var d *polynomial.PolyOverField
	for _, c := range coefficients {
		if c == nil || c.Num == nil || c.Num.IsZero() || c.Den == nil || !polyMVContainsVar(c.Den, x) {
			continue
		}
		den, ok := reducedDenominator(c, x, ops)
		if !ok {
			return nil, false
		}
		if den.Degree() <= 0 {
			continue // the pole cancelled against the numerator
		}
		if d == nil {
			d = den
			continue
		}
		g, err := ops.gcd(d, den)
		if err != nil || g == nil || g.IsZero() {
			return nil, false
		}
		cofactor, ok := ops.exactQuotient(den, g)
		if !ok {
			return nil, false
		}
		d = d.Mul(cofactor)
	}
	return d, d != nil && d.Degree() > 0
}

// reducedDenominator is the denominator of c in K[x] after cancelling its gcd with the numerator.
func reducedDenominator(c *polynomial.RationalFunc, x string, ops fieldPolyOps) (*polynomial.PolyOverField, bool) {
	num, ok := polyInBaseVar(c.Num, x)
	if !ok {
		return nil, false
	}
	den, ok := polyInBaseVar(c.Den, x)
	if !ok || den.IsZero() {
		return nil, false
	}
	common, err := ops.gcd(num, den)
	if err != nil || common == nil || common.IsZero() {
		return nil, false
	}
	if common.Degree() <= 0 {
		return den, true
	}
	return ops.exactQuotient(den, common)
}

// multiplicityOnePart is the product of the irreducible factors of d of multiplicity exactly one:
// s = d / gcd(d, d') is the product of the distinct factors, and gcd(s, gcd(d, d')) the product of
// those of multiplicity >= 2.
func multiplicityOnePart(d *polynomial.PolyOverField, ops fieldPolyOps) (*polynomial.PolyOverField, bool) {
	dPrime, err := d.Differentiate()
	if err != nil || dPrime == nil || dPrime.IsZero() {
		return nil, false
	}
	repeated, err := ops.gcd(d, dPrime)
	if err != nil || repeated == nil || repeated.IsZero() {
		return nil, false
	}
	s, ok := ops.exactQuotient(d, repeated)
	if !ok {
		return nil, false
	}
	multiple, err := ops.gcd(s, repeated)
	if err != nil || multiple == nil || multiple.IsZero() {
		return nil, false
	}
	d1, ok := ops.exactQuotient(s, multiple)
	if !ok || d1.Degree() <= 0 {
		return nil, false
	}
	return d1, true
}

// stripRamificationSupport removes from d1 the support of disc_y(P) and lc_y(P), where the power
// basis may fail to be integral or P mod r may fail to be squarefree.
func stripRamificationSupport(d1, minimal *polynomial.PolyOverField, x string, ops fieldPolyOps) (*polynomial.PolyOverField, bool) {
	disc, err := polynomial.ComputeDiscriminant(minimal)
	if err != nil || disc == nil || disc.Num == nil || disc.Num.IsZero() {
		return nil, false
	}
	for _, support := range []*polynomial.PolyMV{disc.Num, leadingCoefficientNumerator(minimal)} {
		if support == nil || !polyMVContainsVar(support, x) {
			continue
		}
		supportPoly, ok := polyInBaseVar(support, x)
		if !ok || supportPoly.IsZero() {
			return nil, false
		}
		rest, ok := stripDiscriminantSupport(d1, supportPoly, ops.gcd, ops.divide)
		if !ok || rest == nil {
			return nil, false
		}
		d1 = rest
	}
	return d1, true
}

// polyInBaseVar converts p to K[x]. It fails closed: a conversion error, or a result that lost x
// (PolyMVToPolyOverField falls back to a constant that still contains x), returns false.
func polyInBaseVar(p *polynomial.PolyMV, x string) (*polynomial.PolyOverField, bool) {
	out, err := polynomial.PolyMVToPolyOverFieldSafe(p, x)
	if err != nil || out == nil {
		return nil, false
	}
	if polyMVContainsVar(p, x) && out.Degree() <= 0 {
		return nil, false
	}
	return out, true
}

// fieldPolyOps is exact gcd and division in K[x], taken modulo the constant field's relations
// when K carries algebraic constants.
type fieldPolyOps struct {
	field              *polynomial.DifferentialField
	algebraicConstants bool
}

func newFieldPolyOps(field *polynomial.DifferentialField) fieldPolyOps {
	return fieldPolyOps{field: field, algebraicConstants: field != nil && field.HasAlgebraicConstants()}
}

func (o fieldPolyOps) gcd(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
	if o.algebraicConstants {
		return polynomial.PolyGCDModuloField(a, b, o.field)
	}
	return polynomial.PolyGCD(a, b)
}

func (o fieldPolyOps) divide(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, *polynomial.PolyOverField, error) {
	if o.algebraicConstants {
		return polynomial.PolyDivideModuloField(a, b, o.field)
	}
	return polynomial.PolyDivide(a, b)
}

// exactQuotient is a/b when b divides a exactly.
func (o fieldPolyOps) exactQuotient(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	q, rem, err := o.divide(a, b)
	if err != nil || q == nil || rem == nil || !rem.IsZero() {
		return nil, false
	}
	return q, true
}

// leadingCoefficientNumerator is the numerator of lc_y(P), or nil.
func leadingCoefficientNumerator(p *polynomial.PolyOverField) *polynomial.PolyMV {
	if p == nil {
		return nil
	}
	lc := p.LeadingCoeff()
	if lc == nil {
		return nil
	}
	return lc.Num
}
