package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// Driver for the logarithmic MIXED case (Ferratica-pasar): the integrand lies in
// K = k(θ, y), θ = log(η) a monomial over the differential field k, and y algebraic over k(θ).
// Source: M. Bronstein, "Integration of elementary functions", J. Symbolic Computation 9 (1990)
// 117–173 (pdf/Bronstein_Integration_of_Elementary_Functions_JSC_1990.pdf; reading notes in
// docs/bronstein_1990_mixed_case.md). The steps follow the logarithmic case of Part 2:
//
//  1. Hermite reduction on k(θ, y) (Prop 2.2, pp.132–134): f = g' + h with h normal. For a primitive
//     θ every place over a finite point of k(θ) is normal (Def 1.3, p.121), so h has only simple
//     poles at every finite place.
//  2. τ_p(h) at the finite places, read off the residue polynomial R(z) (Def 2.3 and Prop 2.6,
//     pp.135–136). The resultant criterion (Prop 2.9, p.138) is a separate certificate.
//  3. τ_p(h) at the infinite places (Def 2.10, p.140; mixed_infinite_residues.go). A τ_p PROVED
//     undefined proves that ∫f is not elementary (Prop 2.11, p.140).
//  4. Σ deg(p)·τ_p(h) = 0 over all places (Prop 2.12, p.141); a certified nonzero sum is a proof.
//  5. When every τ_p(h) is zero there is no logarithmic part over K: in (E₂),
//     f = v' + Σ d_j v_j'/v_j + Σ c_i u_i'/u_i with the c_i linearly independent over Q, Prop 2.11
//     gives Σ c_i ν_p(u_i) = τ_p = 0, so ν_p(u_i) = 0 at every place and each u_i, having no zero
//     and no pole, is a constant of the function field, i.e. lies in k̄. Its term joins the
//     Σ d_j v_j'/v_j with v_j ∈ k̄, and ∫h is elementary iff (E₃) h = v' + Σ d_j v_j'/v_j is
//     solvable. (E₃) is decided by the global approach for radicals (Prop 2.15, (S_log2), p.146;
//     mixed_global_algebraic_part.go), whose answer is verified exactly.
//
//  6. A nonzero τ_p goes to the log part of Prop 2.13 (p.141; mixed_log_part.go): the residue
//     divisor, its torsion order, the log term, and (E₃) for the rest. CLAUDE.md §7 (partial
//     implementation): the rational procedure needs every τ_p in Q (so the Q-span V of the residues
//     is one-dimensional). The normalized finite and infinite coordinates also separate
//     partially ramified radical fibres. For odd quadratic remainders a twist
//     handles independent square-root directions (mixed_quadratic_residue.go). When both
//     decline, residues that are algebraic numbers of any degree go to
//     mixed_log_part_algebraic.go: one divisor per Q-irreducible factor of R(z), over the number
//     field of one root, the log terms summed over the roots, and the rational procedure for the
//     rest. Q-dependent residues are proved non-elementary by the divisor of a linear form
//     (mixed_log_part_trace.go). Still declining: algebraic residues at the places over θ = ∞,
//     and an elementary integrand whose logarithms need several one-root divisors combined. The
//     correct version takes a Q-basis of V over Q̄ (Bronstein 1990, Prop 2.13; Schultz §3,
//     pp.5-6) and one divisor per basis element.
//
// Every failure of a step is a decline; a non-elementary verdict is returned only from a step that
// PROVES it, and only after f = g' + h is re-checked exactly. Elementary results of the pipeline
// above on such a field are verified exactly too (certifyMixedRadicalResult).

// MixedLogCaseCertificate records a proof, from the logarithmic mixed case of Bronstein 1990, that
// the integrand has no elementary integral.
type MixedLogCaseCertificate struct {
	// Step names the step that proved it: "infinite residue", "residue sum", "log part" or
	// "algebraic part".
	Step string
	// Reason is the step's own proof.
	Reason string
	// Theorem cites the results the proof rests on.
	Theorem string
}

func (c *MixedLogCaseCertificate) String() string {
	if c == nil {
		return ""
	}
	return fmt.Sprintf("%s: %s (%s)", c.Step, c.Reason, c.Theorem)
}

// mixedLogCaseInScope reports whether f is in the scope of this driver: a field tower in which the
// curve's base variable θ is a logarithm (ExtensionLog). General curves use the trace system
// over Q(x). The finer conditions on radical layers and the arithmetic of k are checked by
// the steps themselves, each of which declines outside its scope.
func mixedLogCaseInScope(basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (string, bool) {
	if basis == nil || basis.Extension == nil || D == nil || field == nil {
		return "the logarithmic mixed case needs the integral basis, the derivation and the field tower", false
	}
	theta := basis.Extension.BaseVar
	fe := field.GetExtension(theta)
	if fe == nil || fe.Type != polynomial.ExtensionLog {
		return fmt.Sprintf("%s is not a logarithm of the field tower", theta), false
	}
	if !isRadicalMinimalPoly(basis.Extension) {
		if _, ok := mrCurveBase(basis.Extension, D, field); !ok {
			return "the general curve needs a logarithmic monomial over Q(x)", false
		}
	}
	return "", true
}

// isRadicalMinimalPoly reports whether ext's minimal polynomial is y^n − A with n ≥ 2.
func isRadicalMinimalPoly(ext *AlgebraicExtension) bool {
	if ext == nil || ext.MinimalPoly == nil {
		return false
	}
	F := ext.MinimalPoly
	n := F.Degree()
	if n < 2 {
		return false
	}
	fc := coeffsFromPoly(F, n+1)
	for i := 1; i < n; i++ {
		if fc[i] != nil && !fc[i].IsZero() {
			return false
		}
	}
	return true
}

// mixedLogCaseOutcome runs the logarithmic mixed case on f. ok=false is a decline and leaves the
// caller's previous outcome; ok=true is either an elementary result verified exactly against f or
// a non-elementary result carrying a MixedLogCaseCertificate.
func mixedLogCaseOutcome(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	return mixedLogCaseOutcomeOf(f, basis, D, field, true)
}

// mixedLogCaseOutcomeOf is mixedLogCaseOutcome; algebraicResidues = false leaves out the step for
// algebraic residues (mixed_log_part_algebraic.go), which calls back here for the remainder it
// has freed of them.
func mixedLogCaseOutcomeOf(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	algebraicResidues bool,
) (*IntegrationResult, bool) {
	if f == nil || f.Extension == nil {
		return nil, false
	}
	if _, ok := mixedLogCaseInScope(basis, D, field); !ok {
		return nil, false
	}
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
	if h.Rep == nil || h.Rep.IsZero() {
		// f = g' exactly: Hermite reduction alone integrates f.
		return verifyMixedCaseResult(f, &IntegrationResult{RationalPart: g, IsElementary: true}, basis, D, field)
	}
	if !isRadicalMinimalPoly(f.Extension) {
		return mixedCurveRemainder(f, g, h, basis, D, field, true)
	}
	inf := MixedInfiniteResidues(h, basis, D, field)
	if proved, why := inf.ProvesNonElementary(); proved {
		return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
			Step:    "infinite residue",
			Reason:  why,
			Theorem: "Bronstein 1990, Def 2.10 and Prop 2.11, p.140",
		})
	}
	finiteZero, why := mixedFiniteResiduesAllZero(h, basis, D, field)
	if why != "" {
		return nil, false
	}
	if finiteZero {
		sum := CheckMixedResidueSum(nil, true, inf)
		if sum.ProvesNonElementary {
			return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
				Step:    "residue sum",
				Reason:  "every finite τ_p is zero, so Σ deg(p)·τ_p is the sum over the infinite places: " + sum.Reason,
				Theorem: "Bronstein 1990, Props 2.6 and 2.12, pp.136 and 141",
			})
		}
		if mixedInfiniteResiduesAllZero(inf) {
			return mixedLogCaseAlgebraicPart(f, g, h, basis, D, field)
		}
	}
	// A nonzero τ_p: the log part of Prop 2.13 (mixed_log_part.go).
	if result, ok := mixedLogCaseLogPart(f, g, h, basis, D, field, inf, finiteZero); ok {
		return result, true
	}
	if result, ok := mixedQuadraticResidueDescent(f, g, h, basis, D, field, inf); ok {
		return result, true
	}
	// The conjugate log identity uses Dg and Dg(0), with no
	// assumption that θ is exponential. For a logarithm, θ=0
	// is normal. Only a verified elementary answer transfers.
	if res, ok := mixedZeroFibreLog(f, basis, D, field); ok {
		return res, true
	}
	if res, ok := mixedNormalFibreLog(f, basis, D, field); ok {
		return res, true
	}
	if !algebraicResidues {
		return nil, false
	}
	// An algebraic residue of any degree: Prop 2.13 one orbit of residues at a time, over the
	// number field of the orbit (mixed_log_part_algebraic.go). It runs last, so that everything
	// the steps above decide keeps its answer.
	return mixedAlgebraicResidueLogPart(f, g, h, basis, D, field, inf)
}

// certifyMixedRadicalResult marks an elementary result of the pipeline on k(θ, y)
// as verified once it passes exact differentiation against f. It never changes the answer; an
// answer that fails the check keeps its unverified status.
func certifyMixedRadicalResult(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, res *IntegrationResult) {
	if res == nil || !res.IsElementary || res.VerifiedExactly || f == nil {
		return
	}
	if _, ok := mixedLogCaseInScope(basis, D, field); !ok {
		// A successful first pass can already contain the exponential
		// fibre trace. Check that result before the public display
		// rewrites it, just as on the logarithmic route.
		if basis == nil || basis.Extension == nil || !isRadicalMinimalPoly(basis.Extension) {
			return
		}
		if !purelyAlgebraicOverExponential(res, basis.Extension, field) &&
			(len(res.LogTerms) == 0 || !mixedExponentialMonomial(basis.Extension, D, field)) {
			return
		}
	}
	if res.verifiedInCore || verifyIntegrationResultExactly(f, res, basis, D, field) {
		res.VerifiedExactly = true
		res.verifiedInCore = true
	}
}

// purelyAlgebraicOverExponential reports whether res is a function R of k(θ, y) alone, with no
// logarithmic or arctangent term, over a base variable θ that the tower adjoins as an exponential.
//
// It does not ask for mixedExponentialMonomial. That condition proves that θ is transcendental over
// k with no new constants, which a non-elementary verdict needs. An answer needs only D(R) = f, an
// identity of rational functions in x, θ, y and the parameters that the caller checks exactly.
// So θ = x^n = exp(n*log(x)) qualifies although Dη = n/x has only a simple pole: before the basis
// was normalized over k(θ)'s coefficient field, (x^(4*(n-1))*(a+b*x^n))^(1/4) declined in the
// integral basis, and once it was answered here its exact check was not exported.
func purelyAlgebraicOverExponential(res *IntegrationResult, ext *AlgebraicExtension, field *polynomial.DifferentialField) bool {
	if res == nil || len(res.LogTerms) > 0 || len(res.ArctanTerms) > 0 ||
		res.RationalPart == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.IsZero() ||
		ext == nil || field == nil {
		return false
	}
	base := field.GetExtension(ext.BaseVar)
	return base != nil && base.Type == polynomial.ExtensionExp
}

// mixedInfiniteResiduesAllZero reports whether every infinite place has a defined τ_p equal to 0.
func mixedInfiniteResiduesAllZero(inf *MixedInfiniteResidueResult) bool {
	if inf == nil || inf.Reason != "" || len(inf.Places) == 0 {
		return false
	}
	for _, p := range inf.Places {
		if p.Status != InfiniteResidueDefined {
			return false
		}
		for _, c := range p.Tau {
			if c != nil && !c.IsZero() {
				return false
			}
		}
	}
	return true
}

// mixedLogCaseAlgebraicPart is step 5: with every τ_p zero, ∫h is elementary iff (E₃) is solvable.
func mixedLogCaseAlgebraicPart(
	f, g, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	alg := SolveLogarithmicGlobalAlgebraicPart(h, D, field)
	switch alg.Status {
	case GlobalAlgebraicPartSolved:
		return mixedLogCaseElementary(f, g, alg, basis, D, field)
	case GlobalAlgebraicPartNoSolution:
		return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
			Step: "algebraic part",
			Reason: fmt.Sprintf("every τ_p of the Hermite remainder is zero, so ∫f is elementary iff (E₃) is solvable; equation %d of (S_log2): %s",
				alg.Equation, alg.Reason),
			Theorem: "Bronstein 1990, Props 2.11 and 2.13, pp.140–141; " + alg.Theorem + "; " + globalAlgebraicPartTheorem,
		})
	default:
		return nil, false
	}
}

// mixedLogCaseElementary assembles g + v + Σ d_j log v_j, plus the log terms of Prop 2.13 when
// there are any, and returns it only once it is verified exactly against f.
func mixedLogCaseElementary(
	f, g *AlgebraicFunction,
	alg *GlobalAlgebraicPartResult,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	logPart ...LogTerm,
) (*IntegrationResult, bool) {
	if alg.Result == nil || alg.V == nil {
		return nil, false
	}
	return verifyMixedCaseResult(f, &IntegrationResult{
		RationalPart: g.Add(alg.V),
		LogTerms:     append(append([]LogTerm(nil), logPart...), alg.LogTerms...),
		ArctanTerms:  append([]*polynomial.RealLogTerm(nil), alg.ArctanTerms...),
		IsElementary: true,
	}, basis, D, field)
}

// verifyMixedCaseResult returns res only once it is verified exactly against f.
func verifyMixedCaseResult(
	f *AlgebraicFunction,
	res *IntegrationResult,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	if !verifyIntegrationResultExactly(f, res, basis, D, field) {
		return nil, false
	}
	res.VerifiedExactly = true
	res.verifiedInCore = true
	return res, true
}

// mixedLogCaseNonElementary builds the non-elementary result for a proof about h. The caller has
// checked f = g' + h exactly, so the proof transfers to f.
func mixedLogCaseNonElementary(
	g, h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	cert *MixedLogCaseCertificate,
) (*IntegrationResult, bool) {
	res := buildNonElementaryResultWithReason(g, h, nil, basis, D,
		polynomial.MixedLogCaseProofPrefix+": "+cert.String())
	if res == nil || res.Certificate == nil {
		return nil, false
	}
	res.Certificate.MixedLogCase = cert
	return res, true
}

// mixedFiniteResiduesAllZero decides whether τ_p(h) = 0 at every finite place, from the residue
// polynomial R(z) = res_θ(res_y(A − z·T', F), T) of Prop 2.6 (p.136), whose roots are the τ_p(h)/r_p
// at the places over the roots of the pole denominator T (mixed_resultant_criterion.go computes it
// exactly). All τ_p vanish iff R = lc(R)·z^m. A remainder with no pole over a finite θ lies in
// k[θ][y], which is integral over k[θ], so it has no finite pole and every finite τ_p is 0. It
// returns a non-empty reason when it could not decide (and then the bool means nothing).
func mixedFiniteResiduesAllZero(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (bool, string) {
	T, why := mixedPoleDenominator(h, basis.Extension.BaseVar)
	if T == nil {
		return false, why
	}
	if T.Degree() < 1 {
		return true, ""
	}
	in, why := newMixedResultantInput(h, T, D, field)
	if in == nil {
		groups, why := mixedNormalizedResidues(h, D, field)
		return why == "" && len(groups) == 0, why
	}
	R, why := in.residuePolynomial()
	if R == nil {
		return false, "R(z): " + why
	}
	m := R.Degree()
	for i, c := range coeffsFromPoly(R, m+1) {
		if i < m && c != nil && !c.Simplify().IsZero() {
			return false, ""
		}
	}
	return true, ""
}

// mixedPoleDenominator returns the monic least common multiple in k[θ] of the θ-denominators of
// h's coefficients in the power basis: the T of Prop 2.6, or 1 when h has no pole over a finite θ.
func mixedPoleDenominator(h *AlgebraicFunction, theta string) (*polynomial.PolyOverField, string) {
	if h == nil || h.Rep == nil {
		return nil, "no remainder"
	}
	var denoms []*polynomial.PolyOverField
	addDen := func(c *polynomial.RationalFunc) string {
		if c == nil || c.IsZero() {
			return ""
		}
		d, err := polyMVToPolyOverField(c.Simplify().Den, theta)
		if err != nil || d == nil {
			return fmt.Sprintf("a denominator of h is not a polynomial in %s over k", theta)
		}
		if d.Degree() >= 1 {
			denoms = append(denoms, d)
		}
		return ""
	}
	if why := addDen(h.Rep.Const); why != "" {
		return nil, why
	}
	for term := h.Rep.Head; term != nil; term = term.Next {
		if why := addDen(term.Coeff); why != "" {
			return nil, why
		}
	}
	if len(denoms) == 0 {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ""
	}
	T, err := polynomial.PolyLCMList(denoms)
	if err != nil || T == nil || T.Degree() < 1 {
		return nil, "the pole denominator could not be formed"
	}
	lc := T.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, "the pole denominator has no leading coefficient"
	}
	return T.Mul(polynomial.NewPolyOverFieldConst(lc.Inv())), ""
}
