// Trager App. A.1 over a monomial base K(u) (bead Ferratica-s3bey).
//
// THE PROBLEM. The two isotypic splits (integrate_sqrt_compositum_isotypic.go and
// integrate_radical_compositum_isotypic.go) are Trager's Appendix A.1 construction
// for F = K(x), y_1..y_k radical over F, with D = d/dx. Their gates therefore require
// D(baseVar) = 1 and EVERY tower extension algebraic. A radical compositum sitting over a
// transcendental monomial u, as in
//
//	cos(c+d*x)^p * (A + B*cos + C*cos^2) * sqrt(a + a*cos(c+d*x)),
//
// whose pipeline tower is x, u1 = tan((c+d*x)/2) (D u1 = (d/2)(1+u1^2)), y2 = sqrt(cos) with
// y2^2 = (1-u1^2)/(1+u1^2), y3 = sqrt(a+a*cos) with y3^2 = 2a/(1+u1^2), fails both gates:
// u1 is not algebraic, and D(u1) is not 1. The integrand does not involve x at all; it lies in
// K(u1)(y2, y3). The algebraic core is then handed only the top generator y3 over K(u1), with
// the non-constant y2 left sitting in the coefficients and D(u1) != 1, so the factor
// V = 1 + u1^2 is SPECIAL (D V = V_u * D(u1) is divisible by V) and Trager's local system (6)
// is identically zero modulo V: "inconsistent linear system mod V".
//
// THE FIX. Both obstructions disappear in Trager's own setting.
//
//   - Trager App. A.1 (Trager/images/Appendix/page_286.png and page_287.png, printed pp.289-290)
//     reads "Let F be ANY differential field with K its field of constants and y radical over
//     F". The isotypic splitting is therefore valid over F = K(u), not only over F = K(x).
//   - Bronstein, Symbolic Integration I, Theorem 3.2.3 (a derivation of F extends uniquely to a
//     separable algebraic extension) and the theorem right after it, part (i) (field
//     automorphisms over K commute with D). K(u) is a differential field with constants K and
//     D = h(u) d/du, h = D(u). By uniqueness, the extension of D to K(u)(y_1..y_k) is
//     h(u) d/du, where d/du is THE extension of d/du from K(u). Hence, for G in K(u)(y):
//     D(G) = f  iff  dG/du = f/h. The problem "integrate f with D" is the SAME problem as
//     "integrate f/h with d/du" over K(u)(y), and G is the same field element in both, so the
//     antiderivative needs no transport (the substitution u = tan(t/2) / u = exp(t) in classical
//     form). Only a non-elementary REMAINDER, which is an integrand, is scaled back by h.
//     A certified non-elementary verdict transfers too: x = ∫ du/h(u) with 1/h in K(u) is a
//     rational-function integral, hence elementary over K(u) (rational part plus logarithms
//     over the algebraic closure of K), so an antiderivative elementary over the original tower
//     K(x)(u)(y) is already elementary over K(u)(y).
//   - Trager Ch.4 printed p.266 conditions (4) and p.267 (Trager/images/Chapter 4/page_265.png,
//     page_266.png): in Trager's setting K(z) with d/dz, system (6) "always has a unique
//     solution". An inconsistent system mod V is therefore never a fact about the integrand; it
//     only signals a violated precondition (algebraic/hermite.go: ErrHermiteLocalSystemInconsistent).
//
// So this route rebuilds the tower as F2 = K(u) with D(u) = 1, adds the SAME algebraic
// generators (same names, same minimal polynomials, same order), divides the integrand by h,
// and hands the result to the two existing App. A.1 splits unchanged. The splits' own exact
// self-verification (differentiate, reduce modulo every y_i^n = R_i, compare) then runs in F2
// with d/du against f/h, which certifies D(G) = f in the original tower by the equivalence
// above.
//
// SCOPE. All applicability conditions are required; anything else returns (nil, false, nil) and
// the caller continues exactly as before. A decline from either split decides nothing.
//   - Exactly one non-constant, non-algebraic symbol u occurs in the integrand and in the
//     minimal polynomials of the algebraic extensions, and u is not the base variable
//     (the integrand lies in K(u)(y), no x).
//   - h = D(u) is nonzero, not 1, and mentions only u and constants (so D = h d/du on K(u)).
//   - Every algebraic extension's minimal polynomial mentions only u, algebraic generators and
//     constants.
//   - At least two algebraic extensions and the integrand mentions one other than the top
//     generator. The single-radical case stays with the core's own rewrite
//     (algebraic/base_derivation_rewrite.go, bead 47d15).
package polynomial

import (
	"sort"
	"strings"
)

// integrateRadicalCompositumOverMonomialBase integrates an integrand lying in a radical
// compositum K(u)(y_1..y_k), k >= 2, over a transcendental monomial u by the base change
// described above. handled=false means "not applicable, or declined": the caller must
// continue exactly as before.
func integrateRadicalCompositumOverMonomialBase(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (res *IntegrationResult, handled bool, err error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	if field == nil || fNum == nil || fDen == nil || fDen.IsZero() ||
		field.BaseVar == "" || field.DerivOp == nil || field.DerivOp.VarDeriv == nil {
		return nil, false, nil
	}
	// The constants of the new base field are copied verbatim below; algebraic constants make the
	// splits decline anyway (their gate G2), so decline here before building anything.
	if field.HasAlgebraicConstants() {
		return nil, false, nil
	}

	// Algebraic extensions in tower order; at least two.
	var algExts []*Extension
	algVars := make(map[string]bool)
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic {
			algExts = append(algExts, ext)
			algVars[ext.Var] = true
		}
	}
	if len(algExts) < 2 {
		return nil, false, nil
	}
	topExt := field.GetTopExtension()
	if topExt == nil || topExt.Type != ExtensionAlgebraic {
		return nil, false, nil
	}
	topVar := topExt.Var

	// (a) The variables of the integrand and of every algebraic extension's minimal polynomial.
	integrandRF, convErr := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if convErr != nil || integrandRF == nil {
		return nil, false, nil
	}
	occurring := make(map[string]bool)
	for _, v := range collectRationalFuncVariables(integrandRF) {
		occurring[v] = true
	}
	for _, ext := range algExts {
		if ext.MinimalPoly == nil {
			return nil, false, nil
		}
		mpRF, mpErr := polyOverFieldToRationalFuncMultivariate(ext.MinimalPoly)
		if mpErr != nil || mpRF == nil {
			return nil, false, nil
		}
		for _, v := range collectRationalFuncVariables(mpRF) {
			occurring[v] = true
		}
	}

	// (b) Exactly one non-constant, non-algebraic symbol u, and it is not the base variable.
	// The integrand mentions another algebraic generator than the top one (the single-radical
	// case is the core's own 47d15 rewrite).
	u := ""
	hasOtherAlgVar := false
	var constants []string
	for v := range occurring {
		switch {
		case algVars[v]:
			if v != topVar {
				hasOtherAlgVar = true
			}
		case monomialBaseIsConstantSymbol(field, v):
			constants = append(constants, v)
		default:
			if u != "" {
				return nil, false, nil // two non-constant symbols: not a K(u)(y) integrand
			}
			u = v
		}
	}
	sort.Strings(constants)
	if u == "" || u == field.BaseVar {
		return nil, false, nil
	}
	uExt := field.GetExtension(u)
	if uExt == nil || uExt.Type == ExtensionAlgebraic {
		return nil, false, nil
	}
	if !hasOtherAlgVar {
		return nil, false, nil
	}
	// The integrand itself must involve a generator other than the top one. hasOtherAlgVar was
	// collected over the minimal polynomials too, so test the integrand alone.
	integrandMentionsOther := false
	for _, v := range collectRationalFuncVariables(integrandRF) {
		if algVars[v] && v != topVar {
			integrandMentionsOther = true
			break
		}
	}
	if !integrandMentionsOther {
		return nil, false, nil
	}

	// (c) h = D(u) is nonzero, not 1, and mentions only u and constants.
	h, ok := field.DerivOp.VarDeriv[u]
	if !ok || h == nil || h.IsZero() {
		return nil, false, nil
	}
	h = h.Simplify()
	if h.IsZero() || h.IsOne() {
		return nil, false, nil
	}
	for _, v := range collectRationalFuncVariables(h) {
		if v != u && !monomialBaseIsConstantSymbol(field, v) {
			return nil, false, nil // D(u) involves another generator: D is not h(u) d/du on K(u)
		}
	}

	// (d) Each algebraic extension's minimal polynomial mentions only u, algebraic generators
	// and constants. `occurring` was collected over the integrand AND every algebraic extension's
	// minimal polynomial and holds exactly one non-constant, non-algebraic symbol (u), so this
	// already holds; the explicit test keeps the base variable out should the classification
	// above ever change.
	if occurring[field.BaseVar] {
		return nil, false, nil
	}

	tracer.PushSection("Radical compositum over a monomial base (Trager App. A.1 over K(u))")
	defer tracer.PopSection()
	baseChange := strings.NewReplacer("{u}", u, "{h}", h.String(), "{y}", strings.Join(sortedKeys(algVars), ", ")).Replace(
		"The integrand lies in K({u})({y}) with D({u}) = {h}, not the standard derivation d/d{u}. " +
			"Trager App. A.1 (printed pp.289-290, page_286.png/page_287.png) holds over ANY differential field F " +
			"with constants K, so it applies over F = K({u}). A derivation extends uniquely to a separable algebraic " +
			"extension (Bronstein, Symbolic Integration I, Thm 3.2.3), hence D = D({u})·d/d{u} on K({u})({y}) and " +
			"D(G) = f iff dG/d{u} = f/D({u}): the integrand f/D({u}) with d/d{u} is the same problem, with the same " +
			"antiderivative G. The factors of D({u}) are special under D (D V = 0 mod V), which Trager's local " +
			"Hermite system (Ch.4 printed p.266, conditions (4)) excludes; over d/d{u} they are not.")
	tracer.AddStep("Base change", baseChange, "")

	// F2 = K(u) with D(u) = 1: same constants, same request-level flags, same parameters. The
	// flags are copied exactly as algebraic/base_derivation_rewrite.go does. TopLevelRequest is
	// read only by the algebraic bridge, which never sees F2 here (the splits integrate the
	// descended terms in fresh fields), so it is inert on this route.
	field2 := NewDifferentialField(u)
	// Same request (Ferratica-s3x40): the splits hand this to their descended fields, so
	// the memo of the algebraic integrator (algebraic_core_memo.go) covers the terms they integrate.
	field2.routeWork = field.routeWork
	field2.ConstField = field.ConstField
	field2.CanonicalConstantArithmetic = field.CanonicalConstantArithmetic
	field2.TopLevelRequest = field.TopLevelRequest
	for _, v := range constants {
		field2.DerivOp.VarDeriv[v] = NewRationalZero()
	}
	if field.DerivOp.ConstantVars != nil {
		field2.DerivOp.ConstantVars = make(map[string]bool, len(field.DerivOp.ConstantVars))
		for v, c := range field.DerivOp.ConstantVars {
			field2.DerivOp.ConstantVars[v] = c
		}
	}
	for _, ext := range algExts {
		if aErr := field2.AddAlgebraicExtension(ext.MinimalPoly, ext.Var); aErr != nil {
			tracer.AddStep("Base change", "Could not rebuild the algebraic generator "+ext.Var+" over K("+u+"); declining.", aErr.Error())
			return nil, false, nil
		}
	}
	// Consistency of the two derivations on the generators: the tower's D(y) must be h·(the
	// d/du-derivative of y obtained from the minimal polynomial). This is the uniqueness theorem
	// (Bronstein Thm 3.2.3) read off on the generators; a mismatch means the tower carries a
	// presentation of D(y) this route cannot compare, and it declines (decides nothing).
	for _, ext := range algExts {
		d1 := field.DerivOp.VarDeriv[ext.Var]
		if d1 == nil {
			d1 = ext.Deriv // see DifferentialField.SyncDerivationFromExtensions
		}
		d2 := field2.DerivOp.VarDeriv[ext.Var]
		if d1 == nil || d2 == nil {
			return nil, false, nil
		}
		if !d1.Sub(d2.Mul(h)).Simplify().IsZero() {
			tracer.AddStep("Base change",
				"D("+ext.Var+") of the tower is not "+h.String()+" times the d/d"+u+"-derivative of "+ext.Var+"; declining.", "")
			return nil, false, nil
		}
	}

	// f/h: multiply the denominator by h.Num and the numerator by h.Den (the top generator
	// stays the main variable of both).
	hNumRF := NewRationalFunc(h.Num, polyOne)
	hDenRF := NewRationalFunc(h.Den, polyOne)
	f2Num := fNum.Mul(NewPolyOverFieldConst(hDenRF))
	f2Den := fDen.Mul(NewPolyOverFieldConst(hNumRF))

	if r, done, _ := integrateSqrtCompositumByIsotypicComponents(f2Num, f2Den, field2, tracer); done && r != nil {
		tracer.AddStep("Outcome", "The square-root compositum split handled the integrand over K("+u+").", "")
		return scaleMonomialBaseRemainder(r, h), true, nil
	}
	if r, done, _ := integrateRadicalCompositumByIsotypicComponents(f2Num, f2Den, field2, tracer); done && r != nil {
		tracer.AddStep("Outcome", "The general-index radical compositum split handled the integrand over K("+u+").", "")
		return scaleMonomialBaseRemainder(r, h), true, nil
	}
	tracer.AddStep("Outcome",
		"Neither isotypic split handled the integrand over K("+u+"); this route decides nothing and the "+
			"caller continues with the ordinary algebraic route.", "")
	return nil, false, nil
}

// monomialBaseIsConstantSymbol reports whether v is a constant symbol (a parameter) for the
// base change: not the base variable, not an algebraic generator, and either listed in
// DiffOperator.ConstantVars or without a derivative entry / with a zero one. This is the same
// notion of "parameter" the isotypic splits use (isSqrtCompositumParameter).
func monomialBaseIsConstantSymbol(field *DifferentialField, v string) bool {
	if field == nil || v == field.BaseVar {
		return false
	}
	if ext := field.GetExtension(v); ext != nil && ext.Type == ExtensionAlgebraic {
		return false
	}
	if field.DerivOp == nil {
		return true
	}
	if field.DerivOp.ConstantVars != nil && field.DerivOp.ConstantVars[v] {
		return true
	}
	if field.DerivOp.VarDeriv == nil {
		return true
	}
	d, present := field.DerivOp.VarDeriv[v]
	return !present || d == nil || d.IsZero()
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// scaleMonomialBaseRemainder maps a result obtained for the integrand f/h with d/du back to the
// original problem f with D = h d/du. The remainder NonElementaryPart is an INTEGRAND: with
// respect to D it is h times the d/du integrand. Every other field of the result (rational part,
// log, real-log and arctan parts) is ANTIDERIVATIVE-valued: the same field element G in both
// settings (D(G) = f iff dG/du = f/h), so none of them is scaled.
func scaleMonomialBaseRemainder(r *IntegrationResult, h *RationalFunc) *IntegrationResult {
	if r == nil || h == nil {
		return r
	}
	if !r.IsElementary && r.NonElementaryPart != nil && !r.NonElementaryPart.IsZero() {
		r.NonElementaryPart = r.NonElementaryPart.Mul(h).Simplify()
	}
	return r
}
