package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Ferratica-ua9ub: the record behind the trace's "Certified verdict" for an elementary
// core result.
//
// Most steps of integrateWithFieldTracedRouted verify what they build against the REMAINDER h they
// were given, not against the integrand f: the polynomial step, the infinite-place reduction, the
// log-part gate and its completions, the residue-free solve, the Pell and hyperelliptic infinity
// routes, the point-at-infinity shift. The rewrites that produce h from f run before them, and
// several are identities by construction only: reducePolynomialNumeratorQuadratic,
// extractExactPartQuadratic, reduceQuadraticPolynomialRemainder, and the coefficient rewrites of
// h (reduction modulo the tower's algebraic relations, the quadratic reciprocal rationalization).
// A step's check therefore says nothing about f until f = D(g) + h is checked too.
//
// The composition is Hermite's: ∫f = g + ∫h (Trager Ch.4 eq. (3), printed p.266, iterated). If
// f = D(g) + h exactly and the step proved h = D(R) + Σ c_i D(v_i)/v_i exactly, then, D being
// additive, f = D(g + R) + Σ c_i D(v_i)/v_i: the returned result differentiates back to f. The
// check of f = D(g) + h differentiates only the rational part g, never a logarithmic term, so it
// adds no RootSum derivative to the step's own check.

// recordVerifiedOverRemainder marks res verified against f when f = D(g) + h holds exactly. The
// caller must have verified, by exact differentiation, that the part of res beyond g integrates h:
// res.RationalPart = g + R with h = D(R) + (the derivatives of res's log, arctan and arcsin terms).
// It passes the very g and h that check used. Nothing is recorded when the decomposition check
// declines or fails, so an unrecorded result is only unverified, never refuted.
func recordVerifiedOverRemainder(res *IntegrationResult, f, g, h *AlgebraicFunction,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField) *IntegrationResult {
	if res != nil && res.IsElementary && decomposesExactly(f, g, h, D, field) {
		res.verifiedInCore = true
	}
	return res
}

// decomposesExactly reports whether f = D(g) + h holds exactly in the function field, reducing
// modulo the coefficient field's relations (algebraicFunctionIsZeroInField, fail-closed: an
// undecided coefficient is not zero). A nil or zero g or h stands for 0.
func decomposesExactly(f, g, h *AlgebraicFunction, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) bool {
	if f == nil || f.Rep == nil || f.Extension == nil || D == nil {
		return false
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	resid := f
	if h != nil && h.Rep != nil && !h.Rep.IsZero() {
		if h.Extension != f.Extension {
			return false
		}
		resid = resid.Add(h.Scale(minusOne))
	}
	if g != nil && g.Rep != nil && !g.Rep.IsZero() {
		if g.Extension != f.Extension {
			return false
		}
		dg, err := g.Deriv(D)
		if err != nil || dg == nil || dg.Extension != f.Extension {
			return false
		}
		resid = resid.Add(dg.Scale(minusOne))
	}
	return algebraicFunctionIsZeroInField(resid, field)
}

// logTermsVerifiableAtBoundedCost reports whether verifyIntegrationResultExactly can differentiate
// every term at bounded cost, by the guard the genus-0 completion applies to its own answers
// (parametricRootSumVerifiable).
func logTermsVerifiableAtBoundedCost(terms []LogTerm) bool {
	for _, lt := range terms {
		if !parametricRootSumVerifiable(lt) {
			return false
		}
	}
	return true
}

// maxRecordOnlyResidueDegree bounds the residue fields a check that exists only for the record may
// trace over; see logTermsCheapToRecord.
const maxRecordOnlyResidueDegree = 2

// logTermsCheapToRecord reports whether a check that exists only for the record may differentiate
// these terms. A plain c·log(v), arctan or arcsin term costs one derivative. A RootSum costs a
// trace over its residue field, and the trace swells with the residue degree and with the
// coefficient field: on the tangent-chart rows of RUBI's sec/tan family the tower inverse ran for
// minutes over residue polynomials such as 8z^4 + 4z^2 + 1, and over Q(i)(a, c, d, A, B) even a
// quadratic one did (sqrt(tan(c+d*x))*(a+i*a*tan(c+d*x))^(3/2)*(A+B*tan(c+d*x)): 3 s before the
// check, more than 4 minutes with it). So a RootSum is traced only over Q: residue degree at most
// maxRecordOnlyResidueDegree, residue polynomial, argument and coefficient mentioning no symbol
// but x, y and the root, and a field without algebraic constants. CLAUDE.md §7 note: anything else
// is left unrecorded (labelled unverified), never declined; the correct version is a trace whose
// cost is bounded over Q(params) and number fields too.
func logTermsCheapToRecord(terms []LogTerm, ext *AlgebraicExtension, field *polynomial.DifferentialField) bool {
	if !logTermsVerifiableAtBoundedCost(terms) {
		return false
	}
	for _, lt := range terms {
		if lt.CoeffPoly == nil {
			continue
		}
		P := lt.CoeffPoly
		if ext == nil || P.Var == "" || P.Degree() > maxRecordOnlyResidueDegree ||
			(field != nil && field.HasAlgebraicConstants()) {
			return false
		}
		overQ := map[string]bool{ext.BaseVar: true, ext.ExtVar: true, P.Var: true}
		var arg *polynomial.PolyOverField
		if lt.Argument != nil {
			arg = lt.Argument.Rep
		}
		for _, q := range []*polynomial.PolyOverField{P, arg, lt.AlgArgument, lt.RootCoeffPoly} {
			if !polyOverFieldOnlyMentions(q, overQ) {
				return false
			}
		}
		if !logTermsCheapToRecord(lt.VerifyAs, ext, field) {
			return false
		}
	}
	return true
}

// polyOverFieldOnlyMentions reports whether p's variable and every symbol of its coefficients are
// in allowed. A nil p mentions nothing.
func polyOverFieldOnlyMentions(p *polynomial.PolyOverField, allowed map[string]bool) bool {
	if p == nil {
		return true
	}
	if p.Var != "" && !allowed[p.Var] {
		return false
	}
	coeffOK := func(r *polynomial.RationalFunc) bool {
		return r == nil || (polyMVOnlyMentions(r.Num, allowed) && polyMVOnlyMentions(r.Den, allowed))
	}
	if !coeffOK(p.Const) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !coeffOK(t.Coeff) {
			return false
		}
	}
	return true
}

// verifiedAgainstIntegrand reports whether this elementary result was differentiated exactly
// against the integrand it answers: by the route that exports the record to the polynomial layer
// (VerifiedExactly) or by the core's own record (verifiedInCore).
func (r *IntegrationResult) verifiedAgainstIntegrand() bool {
	return r != nil && r.IsElementary && (r.VerifiedExactly || r.verifiedInCore)
}
