package algebraic

import (
	"ferratica/polynomial"
)

// The mixed case on a general curve, as one entry point (Ferratica-6nbz4).
//
// K = k(θ)[y]/(F): θ a logarithmic or exponential monomial over k and F ∈ k[θ][y] monic in y, not
// necessarily a binomial y^n − g. A nested radical such as sqrt(x + sqrt(x + log(x))) is this
// case, with F = y^4 − 2x·y^2 + x^2 − x − θ.
//
// mixedGeneralCurveOutcome runs the driver of the monomial: mixedLogCaseOutcome (mixed_log_case.go)
// or mixedExponentialCaseOutcome (mixed_exponential_case.go). On a curve that is not a radical
// both reach mixedCurveRemainderOf (mixed_curve_reduction.go) with a remainder h, f = g' + h, and
// that step reads the residues of h through mixedGeneralCurveResidueRoute below.
//
// Those drivers solve their algebraic part only over k = Q(x) (mrCurveBase). When the driver's
// SCOPE test fails, for instance k = Q(x, exp(x)) under θ = log(x), the entry point runs the part
// of the algorithm that needs no solver over k, each step exact
// (mixedGeneralCurveExactSequence):
//
//  1. Hermite reduction f = g' + h (Bronstein 1990, Prop 2.2, pp.132-134), re-checked exactly;
//  2. h = 0: the answer is g;
//  3. the residue route on h.
//
// THE RESIDUE ROUTE reads the residue data of h, R(z) of Prop 2.6 (pp.136-137) and the norm it
// comes from (mixedCurveResidues), which is computed ONCE per call and shared by its two steps:
//
//   - the log part of Prop 2.13 (pp.141-142; mixed_general_log_part.go), whose candidate terms
//     count only through an exact check against f;
//   - the resultant criterion of Prop 2.9 (p.138), where F has an irreducibility certificate:
//     the only negative verdict.
//
// The log part comes first. The order cannot change an outcome: the criterion is a necessary
// condition for an elementary integral, so it proves nothing about an f whose answer has been
// verified, and the log part declines at once when R(z) has a root outside Q, which is the only
// case where the criterion has something to prove.
//
// A remainder that is not 0 after the log part still needs the algebraic part (E₃). The drivers
// solve it over k = Q(x); the exact sequence does not and declines. ok = false is a decline, never
// a verdict. Every elementary result has passed an exact differentiation against f:
// mixedLogTermsAnswer here, verifyMixedCaseResult elsewhere.

// The reasons of a Prop 2.9 verdict, as the radical paths word them (log_part.go and
// mixed_exponential_case.go).
const (
	mixedResultantLogReasonPrefix = "certified non-elementary (Bronstein 1990 Prop 2.9, mixed resultant criterion): "
	mixedResultantExpReasonPrefix = "certified non-elementary (Bronstein 1990 Prop 2.9, exponential mixed resultant criterion): "
)

// mixedGeneralCurveOutcome decides ∫f on K = k(θ)[y]/(F). ok = true comes with an elementary
// result verified exactly against f, or with a non-elementary result carrying its certificate;
// ok = false is a decline.
func mixedGeneralCurveOutcome(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if f == nil || f.Rep == nil || f.Extension == nil || basis == nil || basis.Extension != f.Extension ||
		D == nil || field == nil {
		return nil, false
	}
	ext := f.Extension
	base := field.GetExtension(ext.BaseVar)
	if base == nil {
		return nil, false
	}
	switch {
	case base.Type == polynomial.ExtensionLog:
		if _, inScope := mixedLogCaseInScope(basis, D, field); inScope {
			return mixedLogCaseOutcome(f, basis, D, field)
		}
		return mixedGeneralCurveExactSequence(f, basis, D, field, true, tracer)
	case mixedExponentialMonomial(ext, D, field):
		return mixedExponentialCaseOutcome(f, basis, D, field, tracer)
	}
	return nil, false
}

// mixedExponentialGeneralCurve is the exponential case on a curve that is not a radical, after
// the special-fibre constructions of mixedExponentialCaseOutcome: the driver over a certified tower where
// it applies, and the exact sequence of the file comment otherwise.
func mixedExponentialGeneralCurve(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if res, ok, ran := mixedExponentialCurveDriver(f, D, field, tracer); ran {
		return res, ok
	}
	return mixedGeneralCurveExactSequence(f, basis, D, field, false, tracer)
}

// mixedExponentialCurveDriver is the driver of the exponential case for a curve over k
// that is not a radical (Bronstein 1990, pp.148-155): the coupled reduction (S_exp) in local
// coordinates with the Hermite reduction between its two passes (reduceCurveLaurent), then the
// reduced remainder (mixedCurveRemainderOf). ran = false when the curve or f is outside that
// scope or the reduction declined; nothing has then been decided about f.
func mixedExponentialCurveDriver(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	tracer polynomial.Tracer) (res *IntegrationResult, ok, ran bool) {
	cv, inScope := mixedIntegrationCurveBase(f.Extension, D, field)
	if !inScope || !cv.isExp || !cv.validCoefficients(f.Rep, f.Extension.ExtVar) {
		return nil, false, false
	}
	out, b := cv.reduceCurveLaurent(f, field)
	if out == nil {
		return nil, false, false
	}
	if out.Proof != nil {
		res, ok = mixedExponentialNonElementary(NewAlgebraicFunction(nil, f.Extension), f, b, D, out.Proof, tracer)
		return res, ok, true
	}
	residues := newMixedCurveResidues(out.Rest, D, field)
	if res, ok = mixedCurveRemainderOf(residues, f, out.V, out.Rest, b, D, field, false, tracer); ok || residues != nil {
		return res, ok, true
	}
	// No residue was read from the remainder: it has no pole over a finite θ, or it is outside
	// the scope of the criterion (its numerator need not lie in k[θ][y] when the basis has
	// denominators). f itself may be inside, and Prop 2.9 is about any normal integrand.
	res, ok = mixedExponentialIntegrandCriterion(f, D, field, tracer)
	return res, ok, true
}

// mixedGeneralCurveExactSequence is steps 1-3 of the file comment.
func mixedGeneralCurveExactSequence(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, log bool, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	g, h, err := HermiteReduceWithField(f, basis, D, field)
	if err != nil || h == nil {
		return nil, false
	}
	if g == nil {
		g = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	}
	if !decomposesExactly(f, g, h, D, field) {
		return nil, false
	}
	if h.Rep == nil || polyOverFieldVanishes(h.Rep) {
		return verifyMixedCaseResult(f, &IntegrationResult{RationalPart: g, IsElementary: true}, basis, D, field)
	}
	res := newMixedCurveResidues(h, D, field)
	if res == nil && !log {
		// As in mixedExponentialCurveDriver: f itself may be inside the scope of the criterion.
		return mixedExponentialIntegrandCriterion(f, D, field, tracer)
	}
	// finish = nil: the algebraic part (E₃) of a remainder that the log part leaves needs a
	// solver over this k.
	return mixedGeneralCurveResidueRoute(res, f, g, h, basis, D, field, log, tracer, nil)
}

// mixedGeneralCurveResidueRoute is the residue route of the file comment on the remainder h of
// f = g' + h, with the residue data res of h. finish, when not nil, completes a candidate log
// part that leaves a remainder: it solves the algebraic part of rest = h − Σ c_i·D(u_i)/u_i and
// verifies the whole answer against f.
func mixedGeneralCurveResidueRoute(res *mixedCurveResidues, f, g, h *AlgebraicFunction, basis *IntegralBasis,
	D *polynomial.DiffOperator, field *polynomial.DifferentialField, log bool, tracer polynomial.Tracer,
	finish func(rest *AlgebraicFunction, terms []LogTerm) (*IntegrationResult, bool)) (*IntegrationResult, bool) {
	if res == nil {
		return nil, false
	}
	if terms, ok := mixedGeneralCurveLogPartOf(res, h, basis); ok && len(terms) > 0 {
		if ans, ok := mixedLogTermsAnswer(res, f, g, terms, D, field); ok {
			return ans, true
		}
		if finish != nil {
			if rest, ok := logPartRemainderAfterTerms(h, terms, basis, D, field); ok && rest != nil {
				if ans, ok := finish(rest, terms); ok {
					return ans, true
				}
			}
		}
	}
	return mixedGeneralCurveResultantVerdict(res, f, g, h, D, field, log, tracer)
}

// mixedGeneralCurveResultantVerdict applies Prop 2.9 (Bronstein 1990, p.138) to the remainder h of
// f = g' + h: ∫f is elementary iff ∫h is, so a certificate for h is one for f. The decomposition
// is re-checked exactly here, so that the verdict never rests on a caller's bookkeeping. The
// residue data has checked every hypothesis (newMixedCurveResidues): θ a monomial, the pole
// denominator squarefree and normal, and F irreducible over k(θ).
func mixedGeneralCurveResultantVerdict(res *mixedCurveResidues, f, g, h *AlgebraicFunction, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, log bool, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	if res == nil || f == nil || h == nil || h.Extension != f.Extension {
		return nil, false
	}
	cert, _ := res.in.witness(res.R)
	if cert == nil || !decomposesExactly(f, g, h, D, field) {
		return nil, false
	}
	prefix := mixedResultantExpReasonPrefix
	if log {
		prefix = mixedResultantLogReasonPrefix
	}
	// No basis is passed: the proof is about h as it stands, and a second-kind decomposition of
	// the remainder is not part of it (as in mixedExponentialCaseOutcome).
	out := buildNonElementaryResultWithReason(g, h, nil, nil, D, prefix+cert.Description)
	if out == nil || out.Certificate == nil {
		return nil, false
	}
	out.Certificate.MixedResultantCriterion = cert
	if tracer != nil {
		tracer.AddStep("Mixed resultant criterion", cert.Proof, cert.Description)
	}
	return out, true
}
